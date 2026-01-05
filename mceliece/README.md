# McEliece-348864 in Lean 4

A pure Lean 4 implementation of the McEliece-348864 Key Encapsulation Mechanism (KEM), designed for compilation to Go using the lean2go toolchain.

## Overview

This project implements the **mceliece348864** parameter set from the [Classic McEliece](https://classic.mceliece.org/) post-quantum cryptographic standard. McEliece is one of the oldest public-key cryptosystems (1978) and is considered resistant to quantum computer attacks.

### Parameters (mceliece348864)

| Parameter | Value | Description |
|-----------|-------|-------------|
| n | 3488 | Code length |
| k | 2720 | Code dimension |
| t | 64 | Error correction capability |
| Field | GF(2^12) | Galois field for Goppa polynomial |
| m | 12 | Field extension degree (gfbits) |
| pk_nrows | 768 | Number of rows in public key (n - k = t * m) |
| pk_ncols | 2720 | Number of columns in public key (k) |
| Public key | 261,120 bytes | Matrix rows for syndrome computation |
| Secret key | 6,492 bytes | Goppa polynomial + control bits |
| Ciphertext | 128 bytes | Syndrome (96 bytes) + hash (32 bytes) |
| Shared secret | 32 bytes | SHAKE256 hash |

## Project Structure

```
mceliece/
├── README.md           # This file
└── lean/
    ├── lakefile.lean   # Lake build configuration
    ├── lean-toolchain  # Lean version (v4.27.0-rc1)
    │
    │── Core Data Structures
    ├── Vec.lean        # Fixed-size typed vectors
    ├── Mat.lean        # 2D matrices
    ├── ByteVec.lean    # Fixed-size byte arrays
    ├── BVec.lean       # Fixed-size bit vectors
    │
    │── Finite Field Arithmetic
    ├── GF.lean         # GF(2^12) Galois Field
    ├── Poly.lean       # Polynomials over GF(2^12)
    ├── Exp.lean        # Exponentiation for monoids
    │
    │── Permutation Operations
    ├── Perm.lean       # Random permutation generation
    │                   # Control bits computation
    │                   # Benes network operations
    │
    │── Cryptographic Primitives
    ├── Keccak.lean     # Keccak-f[1600] permutation
    ├── Shake256.lean   # SHAKE256 XOF
    ├── Drbg.lean       # SHAKE256-based DRBG
    │
    │── McEliece KEM
    ├── Mceliece.lean   # Key generation, encryption, decryption
    │
    │── Utilities
    ├── Range.lean      # Range iteration helpers
    ├── Hadamard.lean   # Element-wise product typeclass
    ├── UInt8Ext.lean   # UInt8 extensions (hex conversion)
    │
    └── Main.lean       # Test program
```

## Building

### Prerequisites

- [Lean 4](https://leanprover.github.io/lean4/doc/setup.html) (v4.27.0-rc1 or compatible)
- [Lake](https://github.com/leanprover/lake) (included with Lean)

### Build Commands

```bash
cd lean

# Build all modules
lake build

# Build and run the test executable
lake build mceliece
.lake/build/bin/mceliece
```

### Expected Output

```
McEliece-348864 Key Encapsulation Mechanism
===========================================

Generating keypair...
Key pair generated successfully!
Public key size: 261120 bytes
Secret key size: 6492 bytes

Encapsulating...
Encapsulation successful!
Shared secret (encap): 72 F1 E7 2F EE C3 3E 7A ...

Decapsulating...
Decapsulation successful!
Shared secret (decap): 72 F1 E7 2F EE C3 3E 7A ...

SUCCESS: Shared secrets match!
```

## Algorithm Deep Dive

### Key Generation

1. **Generate random Goppa polynomial g(z)** of degree t=64 over GF(2^12)
   - Coefficients are derived from DRBG output
   - Must be irreducible and suitable for the code

2. **Generate random permutation π** of all 4096 elements in GF(2^12)
   - Uses Fisher-Yates shuffle with random uint32 values
   - Rejects if duplicate random values (would bias result)

3. **Compute Benes network control bits** from permutation
   - The Benes network allows constant-time permutation application
   - Control bits (5888 bytes) encode which pairs to swap at each layer

4. **Build parity check matrix H** from g and support L
   - Support L[i] = π(i).bitrev (bit-reversed permutation)
   - H[row][j] = L[j]^(row/12) / g(L[j]), with bit (row % 12) extracted
   - This gives a (t*m × n) = (768 × 3488) binary matrix

5. **Gaussian elimination** to get systematic form H_sys = [I | P]
   - I is the 768×768 identity matrix
   - P is the 768×2720 public key matrix

6. **Output:**
   - Public key = P (the non-identity columns)
   - Secret key = (g, π, control bits, seed)

### Encryption (Encapsulation)

1. **Generate random error vector e** with exactly t=64 ones in n=3488 positions
   - Uses DRBG to generate random GF elements as positions
   - Rejects if duplicates or positions out of range

2. **Compute syndrome s = H_sys * e**
   - Since H_sys = [I | P], we have:
     ```
     s[i] = e[i] XOR (P[i] · e[768:3488])
     ```
   - This gives 768 syndrome bits

3. **Compute confirmation hash** = SHAKE256(2 || e)
   - 32 bytes to verify error recovery during decapsulation

4. **Output ciphertext** = (syndrome, hash) = 96 + 32 = 128 bytes

5. **Compute shared secret** = SHAKE256(1 || e || ciphertext)

### Decryption (Decapsulation) - Critical Details

This is the most complex part. The goal is to recover the error vector e from the syndrome bits.

#### Step 1: Reconstruct Support L from Control Bits

```lean
let L := supportGen sk.controlbits
```

The support L is reconstructed by:
1. Building the permutation from control bits using the Benes network
2. Applying bit-reversal: `L[i] = testPerm(controlbits)[i].bitrev`

#### Step 2: Extend Syndrome Bits

```lean
let synExtended := c.syndrome ++ BVec.zero (codeN - pk_nrows)
```

The 768 syndrome bits are extended to 3488 bits by appending zeros. This extended vector has the same H-syndrome as the original error vector because:
- H_sys * (syndrome || 0) = syndrome (due to the identity portion of H_sys)

#### Step 3: Compute Syndrome Power Sums (THE CRITICAL PART)

**THIS IS WHERE THE BUG WAS.** The syndrome power sums S_j are computed as:

```
S_j = Σ_{i: synExtended[i]=1} L[i]^j / g(L[i])²
```

**IMPORTANT:** The denominator is `g(L[i])²` (SQUARED), not `g(L[i])`.

The reference McEliece implementation's `synd` function uses:
```c
e_inv = gf_inv(gf_sq(e));   // 1/g(L[i])^2, NOT 1/g(L[i])
```

**Why squared?** This relates to how the syndrome is derived from the algebraic structure of the Goppa code. The syndrome polynomial for a Goppa code satisfies certain properties that require the squared denominator when working with syndrome bits.

In our implementation:
- `syndFromError` uses `1/g(L[i])` - for computing syndrome from actual error positions
- `syndFromSyndromeBits` uses `1/g(L[i])²` - for computing syndrome from syndrome bits

**The decrypt function MUST use `syndFromSyndromeBits`, not `syndFromError`.**

```lean
-- CORRECT:
let syndrome := syndFromSyndromeBits g L synExtended

-- WRONG (gives only 2 errors instead of 64):
let syndrome := syndFromError g L synExtended
```

#### Step 4: Berlekamp-Massey Algorithm

The Berlekamp-Massey algorithm finds the error locator polynomial σ(z) from the syndrome sequence S_0, S_1, ..., S_{2t-1}.

```lean
let locator := berlekampMassey syndrome
```

The error locator polynomial has roots at 1/L[i] for each error position i.

#### Step 5: Find Error Positions

Evaluate the locator polynomial at the inverse of each support element:

```lean
let e := BVec.generateMsb codeN (fun i =>
  let li := L.get i
  let liInv := if li.val == 0 then (0 : GF) else GF.inv li
  let val := polyEval locator liInv
  val.val == 0)  -- Error at position i if locator(1/L[i]) = 0
```

**Important:** We evaluate at `1/L[i]`, not at `L[i]` directly, because the Berlekamp-Massey algorithm produces a locator with roots at the inverses.

#### Step 6: Verification

1. **Weight check:** Error vector must have exactly t=64 ones
2. **Hash check:** `SHAKE256(2 || e)` must match ciphertext hash
3. **Shared secret:** `SHAKE256(1 || e || ciphertext)`

## Debugging History: The Syndrome Bug

### Symptoms
- Key generation worked
- Encryption worked
- Decapsulation failed: found 2 error positions instead of 64

### Root Cause Analysis

When we compared syndromes computed from:
1. **Actual error positions** using `syndFromError(g, L, actualE)` - correct syndrome
2. **Syndrome bits** using `syndFromError(g, L, syndromeExtended)` - WRONG syndrome

We found they produced DIFFERENT results (only 65/128 syndrome elements matched).

The key insight was that syndrome bits (376 bits set) are NOT the same as error positions (64 bits set). They encode parity check information via H_sys * e.

### The Fix

Changed `decrypt` in `Mceliece.lean` line 534:

```lean
-- Before (WRONG):
let syndrome := syndFromError g L synExtended

-- After (CORRECT):
let syndrome := syndFromSyndromeBits g L synExtended
```

The difference is in the denominator:
- `syndFromError`: uses `1/g(L[i])`
- `syndFromSyndromeBits`: uses `1/g(L[i])²` (matches reference implementation)

### Test Results After Fix

```
Error weight using 1/g: 2 (expected: 64)    -- WRONG
Error weight using 1/g^2: 64 (expected: 64) -- CORRECT
```

## Module Documentation

### GF.lean - Galois Field GF(2^12)

Implements arithmetic in GF(2^12) = GF(4096) using the irreducible polynomial:
```
f(x) = x^12 + x^3 + 1
```

**Key operations:**
- `GF.add` / `GF.sub` - Addition/subtraction (XOR in characteristic 2)
- `GF.mul` - Multiplication with polynomial reduction
- `GF.sq` - Optimized squaring using bit interleaving
- `GF.inv` - Multiplicative inverse via Fermat's little theorem (a^4094)
- `GF.bitrev` - Bit reversal within 12 bits

**Implementation notes:**
- Elements stored as `UInt16` with invariant that only lower 12 bits are used
- Multiplication uses schoolbook algorithm followed by reduction
- Reduction exploits: x^12 = x^3 + 1 (mod f(x))

### Poly.lean - Polynomial Operations

Polynomials over GF(2^12) for Goppa code computations.

**Key types:**
```lean
abbrev PolyT := Vec sys_t GF           -- Degree ≤ 63 (64 coefficients)
abbrev PolyT1 := Vec (sys_t + 1) GF    -- Degree ≤ 64 (65 coefficients, monic)
abbrev Poly2T := Vec (2 * sys_t - 1) GF  -- For multiplication products
abbrev Syndrome := Vec (2 * sys_t) GF  -- 128 syndrome coefficients
```

**Key operations:**
- `polyFullMul` - Full polynomial multiplication (degree m+n-2)
- `polyReduce` - Reduction modulo Goppa polynomial g(z) = z^64 + z^3 + z + 1
- `polyMul` - Multiplication with reduction
- `polyEval` - Horner's method evaluation
- `genPolyGen` - Goppa polynomial generation via Gaussian elimination
- `berlekampMassey` - Error locator polynomial computation

**Goppa polynomial for mceliece348864:**
```
g(z) = z^64 + z^3 + z + 1
```

### Perm.lean - Permutation Operations

Handles permutation generation and the Benes network for constant-time permutation application.

**Key operations:**
- `randomPermutation` - Generate permutation from random uint32 array
- `controlBitsFromPermutation` - Compute Benes network control bits
- `benesLayer` - Apply one layer of the Benes network
- `benesDataLayer` - Apply butterfly operations to data
- `testPerm` - Verify control bits by applying permutation
- `supportGen` - Reconstruct support from control bits

**Benes Network:**
- 23 layers (2 * gfbits - 1 = 23 for gfbits=12)
- Each layer has 2048 control bits
- Total control bits: 47104 bits = 5888 bytes

### BVec.lean - Bit Vectors

Fixed-size bit vectors stored as arrays of UInt64 words.

**Key operations:**
- `msbGet` / `msbSet` - Bit access (MSB-first indexing)
- `xor` / `and` / `or` - Bitwise operations
- `popCount` - Count set bits
- `foldLsb` / `foldMsb` - Fold over bits
- `append` / `extractN` - Concatenation and extraction
- `toBytes` / `fromBytes` - Byte conversion

### Mceliece.lean - Main KEM

The complete Key Encapsulation Mechanism.

**Key types:**
```lean
structure PublicKey where
  rows : Vec pk_nrows (BVec pk_ncols)

structure SecretKey where
  seed : ByteVec 32
  goppa : PolyT
  permutation : Vec permSize GF
  controlbits : ByteVec condBytes
  rest : ByteVec (codeN / 8)

structure Ciphertext where
  syndrome : BVec pk_nrows
  hash : ByteVec 32
```

**Key functions:**
- `mkCryptoKemKeypair` - Generate key pair using DRBG
- `kemEncap` - Encapsulate: generate shared secret and ciphertext
- `kemDecap` - Decapsulate: recover shared secret from ciphertext
- `syndFromError` - Compute syndrome from actual error (uses 1/g)
- `syndFromSyndromeBits` - Compute syndrome from syndrome bits (uses 1/g²)
- `extractSyndPoly` - Extract syndrome polynomial from syndrome bits
- `extendSyndrome` - Extend t to 2t coefficients using Newton's identities

## Current Status

### Working
- All modules compile with Lean 4.27.0-rc1
- Key generation produces valid keys
- Encapsulation produces correct ciphertext and shared secret
- **Decapsulation works correctly** (after the syndrome bug fix)
- Shared secrets match between encap and decap
- SHAKE256 and DRBG work correctly

### Proofs Using `sorry`
The following use `sorry` for proof obligations:
- Size proofs in Vec, Mat, ByteVec, BVec constructors
- GF element validity proofs
- Array bounds proofs
- Polynomial reduction correctness

These don't affect runtime behavior - they're proof obligations that would be needed for verified correctness but don't change the executed code.

## Design Decisions

### Why Not Use Lean's Built-in Types?

1. **BitVec**: Lean 4's `BitVec` conflicts with our naming; we use `BVec`
2. **Vector**: Lean 4's `Vector` exists but we needed custom operations; we use `Vec`
3. **Proofs**: We use `sorry` for proofs to focus on executable code

### Why Pure Lean?

This implementation is designed for translation to Go using lean2go:
- No FFI dependencies
- No Mathlib dependencies
- Simple, imperative-style code that translates well

### Type-Level Size Encoding

All container types encode their size in the type:
```lean
structure Vec (n : Nat) (α : Type) where
  data : Array α
  size_proof : data.size = n
```

This provides compile-time size checking while the proofs (via `sorry`) don't affect runtime.

## Common Pitfalls

### 1. Syndrome Computation for Decryption

**WRONG:**
```lean
let syndrome := syndFromError g L synExtended  -- Uses 1/g(L[i])
```

**RIGHT:**
```lean
let syndrome := syndFromSyndromeBits g L synExtended  -- Uses 1/g(L[i])²
```

### 2. Error Locator Root Finding

The Berlekamp-Massey locator has roots at **inverses** of support elements:
```lean
-- Evaluate at 1/L[i], not L[i]
let liInv := GF.inv li
let val := polyEval locator liInv
```

### 3. Bit Ordering

BVec uses MSB-first indexing. When converting between bits and bytes, be careful about the ordering:
- `msbGet! 0` is the FIRST (most significant) bit
- `toBytes` and `fromBytes` must be consistent

### 4. Support Generation

The support is NOT just the permutation - it includes bit reversal:
```lean
L[i] = testPerm(controlbits)[i].bitrev
```

## References

- [Classic McEliece](https://classic.mceliece.org/) - Official specification
- [NIST PQC](https://csrc.nist.gov/projects/post-quantum-cryptography) - Post-quantum standardization
- [Original McEliece Paper](https://ipnpr.jpl.nasa.gov/progress_report2/42-44/44N.PDF) - R. McEliece, 1978
- [Reference Implementation](https://classic.mceliece.org/software.html) - C reference code

## License

This implementation is provided for educational and research purposes.

## Future Work

1. ~~Debug decapsulation to achieve full correctness~~ **DONE**
2. Export IR and generate Go code via lean2go
3. Add test vectors from the McEliece specification
4. Optimize critical paths (Benes network, polynomial operations)
5. Replace `sorry` with actual proofs for verified implementation
6. Add constant-time implementation notes for side-channel resistance
