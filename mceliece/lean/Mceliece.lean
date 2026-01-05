/-
  McEliece-348864 Key Encapsulation Mechanism (KEM).

  This implements the mceliece348864 parameter set from the Classic McEliece
  post-quantum cryptographic standard.

  Parameters:
  - n = 3488 (code length)
  - k = 2720 (code dimension)
  - t = 64 (error correction capability)
  - GF(2^12) (field for Goppa polynomial)

  Reference: https://classic.mceliece.org/
-/

import GF
import Poly
import Perm
import BVec
import ByteVec
import Vec
import Mat
import Shake256
import Drbg
import Range

namespace Mceliece

open Shake256

open Mceliece

/-! ## Key Sizes -/

/-- Public key size in bytes -/
def publicKeyBytes : Nat := pk_nrows * (pk_ncols / 8)  -- 261120

/-- Secret key size in bytes -/
def secretKeyBytes : Nat := 40 + 2 * sys_t + condBytes + codeN / 8  -- 6492

/-- Random bytes needed for key generation -/
def keygenRandomBytes : Nat := codeN / 8 + 4 * permSize + sys_t * 2 + 32

/-! ## Key Structures -/

/-- Public key: matrix rows for syndrome computation -/
structure PublicKey where
  rows : Vec pk_nrows (BVec pk_ncols)
deriving Inhabited

namespace PublicKey

/-- Create public key from reduced row echelon matrix -/
def fromMatrix (m : Vec pk_nrows (BVec codeN)) : PublicKey :=
  ⟨Vec.generate pk_nrows (fun r =>
    (m.get r).takeLsb pk_ncols)⟩

/-- Convert public key to bytes -/
def toBytes (pk : PublicKey) : ByteVec publicKeyBytes := Id.run do
  let rowBytes := pk_ncols / 8
  ByteVec.generate publicKeyBytes (fun i =>
    let r := i.val / rowBytes
    let c := i.val % rowBytes
    let row := pk.rows.get! r
    let bytes := row.toBytes
    bytes.get! c)

end PublicKey

/-- Secret key components -/
structure SecretKey where
  seed : ByteVec 32
  goppa : PolyT
  permutation : Vec permSize GF
  controlbits : ByteVec condBytes
  rest : ByteVec (codeN / 8)
deriving Inhabited

namespace SecretKey

/-- Convert secret key to bytes -/
def toBytes (sk : SecretKey) : ByteVec secretKeyBytes := Id.run do
  -- seed (32) + padding (8) + goppa (128) + controlbits (5888) + rest (436)
  let padding : ByteVec 8 := ByteVec.generate 8 (fun _ => 0xFF)

  -- Convert goppa polynomial to bytes
  let goppaBytes : ByteVec (2 * sys_t) := ByteVec.generate (2 * sys_t) (fun i =>
    let idx := i.val / 2
    let gf := sk.goppa.get! idx
    if i.val % 2 == 0 then
      gf.val.toUInt8
    else
      (gf.val >>> 8).toUInt8)

  sk.seed ++ padding ++ goppaBytes ++ sk.controlbits ++ sk.rest

end SecretKey

/-- Key pair -/
structure KeyPair where
  pk : PublicKey
  sk : SecretKey

/-! ## Gaussian Elimination -/

/--
Perform Gaussian elimination on a matrix to get reduced row echelon form.

Returns None if the matrix is not full rank.
-/
def gaussianElim (m : Vec pk_nrows (BVec codeN)) : Option (Vec pk_nrows (BVec codeN)) := Id.run do
  let mut mat := m

  for row in [0 : pk_nrows] do
    -- Find pivot
    let mut pivotRow := row
    let mut found := mat.get! row |>.msbGet! row

    if !found then
      for k in [row + 1 : pk_nrows] do
        if mat.get! k |>.msbGet! row then
          pivotRow := k
          found := true
          -- break

    if !found then
      return none

    -- Swap rows if needed
    if pivotRow != row then
      let temp := mat.get! row
      mat := mat.set! row (mat.get! pivotRow)
      mat := mat.set! pivotRow temp

    -- Eliminate in other rows
    let pivotRowData := mat.get! row
    for k in [0 : pk_nrows] do
      if k != row && (mat.get! k).msbGet! row then
        mat := mat.set! k (mat.get! k ^^^ pivotRowData)

  some mat

/-! ## Matrix Initialization -/

/--
Initialize the matrix for Gaussian elimination.

Each row represents the evaluation of the Goppa polynomial at field elements.
-/
def initMat (g : PolyT) (L : Vec codeN GF) : Vec pk_nrows (BVec codeN) := Id.run do
  let g' := g.push (1 : GF)

  -- Compute inv0 = 1/g(L_i) for each i
  let inv0 := Vec.generate codeN (fun i =>
    GF.inv (polyEval g' (L.get i)))

  -- Generate rows
  Vec.generate pk_nrows (fun row =>
    let i := row.val / gfbits
    let k := row.val % gfbits

    BVec.generateMsb codeN (fun j =>
      -- Compute inv0[j] * L[j]^i and get bit k
      let inv := inv0.get j * expIter (L.get j) i
      inv.bit k))

/-! ## Key Generation -/

/--
Load GF elements from bytes (little-endian pairs).
-/
def loadGfArray {n : Nat} (r : ByteVec (2 * n)) : Vec n GF :=
  Vec.generate n (fun i => loadGF r.data (2 * i.val))

/--
Load UInt32 values from bytes.
-/
def load4 {n : Nat} (r : ByteVec n) (i : Nat) : UInt32 :=
  let b (j : Nat) (s : UInt32) : UInt32 :=
    UInt32.ofNat (r.get! (i + j)).toNat <<< s
  b 0 0 ||| b 1 8 ||| b 2 16 ||| b 3 24

def load4Array {n : Nat} (r : ByteVec (4 * n)) : Vec n UInt32 :=
  Vec.generate n (fun i => load4 r (4 * i.val))

/--
Make a public key from Goppa polynomial and permutation.
-/
def mkPublicKey (g : PolyT) (pi : Vec permSize GF) : Option PublicKey := do
  let L := Vec.generate codeN (fun i => (pi.get! i.val).bitrev)
  let mat := initMat g L
  let reduced ← gaussianElim mat
  some (PublicKey.fromMatrix reduced)

/--
Try to generate a key pair from random bytes.

May return None if the random values don't produce a valid key.
-/
def tryCryptoKemKeypair (seed : ByteVec 32) (r : ByteVec keygenRandomBytes) : Option KeyPair := do
  dbg_trace "DEBUG: tryCryptoKemKeypair starting..."

  -- Extract goppa polynomial from random bytes
  let goppaStart := codeN / 8 + 4 * permSize
  let goppaBytes : ByteVec (2 * sys_t) := r.extractN! goppaStart (2 * sys_t)
  dbg_trace "DEBUG: calling genPolyGen..."
  let g ← genPolyGen (loadGfArray goppaBytes)
  dbg_trace "DEBUG: genPolyGen done"

  -- Extract permutation from random bytes
  let permStart := codeN / 8
  let permBytes : ByteVec (4 * permSize) := r.extractN! permStart (4 * permSize)
  dbg_trace "DEBUG: calling randomPermutation..."
  let pi ← randomPermutation (load4Array permBytes)
  dbg_trace "DEBUG: randomPermutation done"

  -- Compute control bits
  dbg_trace "DEBUG: calling controlBitsFromPermutation..."
  let cb ← controlBitsFromPermutation pi
  dbg_trace "DEBUG: controlBitsFromPermutation done"

  -- Compute public key
  dbg_trace "DEBUG: calling mkPublicKey..."
  let pk ← mkPublicKey g pi
  dbg_trace "DEBUG: mkPublicKey done"

  -- Build secret key
  let rest := r.extractN! 0 (codeN / 8)
  let sk := {
    seed := seed
    goppa := g
    permutation := pi
    controlbits := cb
    rest := rest
  }

  dbg_trace "DEBUG: tryCryptoKemKeypair complete!"
  some { pk := pk, sk := sk }

/--
Generate a key pair using DRBG for randomness.
-/
def mkCryptoKemKeypair (drbg : Drbg.State) (attempts : Nat := 10) : Option (KeyPair × Drbg.State) := Id.run do
  dbg_trace "DEBUG: mkCryptoKemKeypair starting..."
  let mut currentDrbg := drbg

  for _ in [0 : attempts] do
    dbg_trace "DEBUG: mkCryptoKemKeypair loop iteration"
    let (drbg', seedBytes) := Drbg.generate currentDrbg 32
    dbg_trace "DEBUG: Drbg.generate done"
    currentDrbg := drbg'

    -- Generate random bytes using SHAKE256
    let input : Array UInt8 := #[64] ++ seedBytes
    dbg_trace "DEBUG: calling shake256..."
    let randomBytesArr := shake256 input keygenRandomBytes
    dbg_trace "DEBUG: shake256 done"

    let seed : ByteVec 32 := ⟨⟨seedBytes⟩, by sorry⟩
    let randomBytes : ByteVec keygenRandomBytes := ⟨⟨randomBytesArr⟩, by sorry⟩

    dbg_trace "DEBUG: calling tryCryptoKemKeypair..."
    match tryCryptoKemKeypair seed randomBytes with
    | some kp => return some (kp, currentDrbg)
    | none =>
      dbg_trace "DEBUG: tryCryptoKemKeypair returned none, retrying..."
      -- Use last 32 bytes of randomBytes as new seed for retry
      let newSeed := randomBytes.takeFromEnd 32
      currentDrbg := Drbg.reseed currentDrbg newSeed.data.toList.toArray

  none

/-! ## Encryption -/

/-- Ciphertext structure -/
structure Ciphertext where
  syndrome : BVec pk_nrows
  hash : ByteVec 32
deriving Inhabited

namespace Ciphertext

/-- Convert ciphertext to bytes -/
def toBytes (c : Ciphertext) : ByteVec ((pk_nrows + 7) / 8 + 32) :=
  c.syndrome.toBytes ++ c.hash

/-- Compute hash of error vector -/
def mkHash (e : BVec codeN) : ByteVec 32 :=
  let input : Array UInt8 := #[2] ++ e.toBytes.data.toList.toArray
  ⟨⟨shake256 input 32⟩, by sorry⟩

end Ciphertext

/-- Plaintext (shared secret) -/
structure Plaintext where
  e : BVec codeN
  c : Ciphertext

namespace Plaintext

/-- Compute shared secret -/
def toBytes (p : Plaintext) : ByteVec 32 :=
  let input : Array UInt8 := #[1] ++
    p.e.toBytes.data.toList.toArray ++
    p.c.toBytes.data.toList.toArray
  ⟨⟨shake256 input 32⟩, by sorry⟩

end Plaintext

/--
Compute syndrome from error vector and public key.
-/
def computeSyndrome (pk : PublicKey) (e : BVec codeN) : BVec pk_nrows :=
  BVec.generateMsb pk_nrows (fun i => Id.run do
    -- Syndrome bit i is the parity of (identity row i) AND e XOR (pk row i) AND e[pk_nrows..]
    let identityBit := e.msbGet! i.val
    let pkRow := pk.rows.get! i.val
    -- Compute parity of pkRow AND e[pk_nrows..codeN]
    let mut parity := identityBit
    for j in [0 : pk_ncols] do
      if pkRow.msbGet! j && e.msbGet! (pk_nrows + j) then
        parity := !parity
    parity)

/--
Generate random error vector with exactly sys_t ones.
-/
def tryGenerateErrors (drbg : Drbg.State) : Option (BVec codeN) × Drbg.State := Id.run do
  let (drbg', bytes) := Drbg.generate drbg (4 * sys_t)
  let input : Vec (2 * sys_t) GF := loadGfArray ⟨⟨bytes⟩, by sorry⟩

  let mut positions : Array Nat := Array.mkEmpty sys_t

  for gf in input.data do
    let pos := gf.val.toNat
    if pos < codeN then
      positions := positions.push pos
      if positions.size == sys_t then
        -- Check for duplicates
        let sorted := positions.qsort (· < ·)
        for i in [0 : sys_t - 1] do
          if sorted[i]! == sorted[i + 1]! then
            return (none, drbg')

        -- Build error vector
        let e := BVec.generateMsb codeN (fun i =>
          positions.any (· == i.val))
        return (some e, drbg')

  (none, drbg')

/--
Encrypt: generate shared secret and ciphertext.
-/
def encrypt (drbg : Drbg.State) (pk : PublicKey) (attempts : Nat := 10) : Option ((Plaintext × Ciphertext) × Drbg.State) := Id.run do
  let mut currentDrbg := drbg

  for _ in [0 : attempts] do
    match tryGenerateErrors currentDrbg with
    | (some e, drbg') =>
      currentDrbg := drbg'
      let syndrome := computeSyndrome pk e
      let ct := {
        syndrome := syndrome
        hash := Ciphertext.mkHash e
      }
      let pt := { e := e, c := ct }
      return some ((pt, ct), currentDrbg)
    | (none, drbg') =>
      currentDrbg := drbg'

  none

/-! ## Decryption -/

/--
Generate support from control bits (for decryption).

This reconstructs the field element ordering from the control bits
using the Benes network.
-/
def supportGen (controlbits : ByteVec condBytes) : Vec codeN GF := Id.run do
  -- Build control bit vectors for each layer
  let d : Vec 23 (ByteVec 256) := Vec.generate 23 (fun i =>
    controlbits.extractN! (256 * i.val) 256)

  -- Apply Benes network to compute support
  -- (simplified - full implementation would use bit-sliced operations)
  let pi := testPerm controlbits
  Vec.generate codeN (fun i => (pi.get! i.val).bitrev)

/--
Compute syndrome from error pattern and Goppa polynomial.

For Goppa codes, S_j = sum_{i: e_i=1} L[i]^j / g(L[i])
This matches the standard syndrome definition used in Patterson decoding.
-/
def syndFromError
    (g : PolyT)
    (L : Vec codeN GF)
    (e : BVec codeN)
    : Syndrome := Id.run do
  let mut out : Syndrome := Vec.replicate (2 * sys_t) (0 : GF)
  let f := g.push (1 : GF)

  for i in [0 : codeN] do
    if e.msbGet! i then
      let eval := polyEval f (L.get! i)
      let mut t := GF.inv eval  -- 1/g(L[i]), not 1/g(L[i])^2
      for j in [0 : 2 * sys_t] do
        out := out.set! j (out.get! j + t)
        t := t * L.get! i

  out

/--
Extract syndrome GF elements from syndrome bits.

The syndrome bits are constructed such that bits [i*12 + k] for k=0..11
represent the GF element S_i = sum_{errors} L^i / g(L), with bit k being
the k-th bit (LSB = bit 0) of S_i.
-/
def extractSyndPoly (synBits : BVec pk_nrows) : PolyT := Id.run do
  let mut s : PolyT := Vec.replicate sys_t (0 : GF)
  for i in [0 : sys_t] do
    let mut val : UInt16 := 0
    for k in [0 : gfbits] do
      -- Bit k of S_i is at syndrome position i*12+k
      if synBits.msbGet! (i * gfbits + k) then
        val := val ||| (1 <<< k.toUInt16)  -- bit k goes to position k (not 11-k)
    s := s.set! i (GF.ofNat val.toNat)
  s

/--
Extend syndrome from t to 2t elements using Newton's identities.
S_{t+k} = -sum_{j=0}^{t-1} g_j * S_{k+j}  for k = 0..t-1
In characteristic 2, -x = x.
-/
def extendSyndrome (s : PolyT) (g : PolyT) : Syndrome := Id.run do
  let mut out : Syndrome := Vec.replicate (2 * sys_t) (0 : GF)

  -- Copy first t elements
  for i in [0 : sys_t] do
    out := out.set! i (s.get! i)

  -- Extend using Newton's identities
  for k in [0 : sys_t] do
    let mut val : GF := (0 : GF)
    for j in [0 : sys_t] do
      val := val + g.get! j * out.get! (k + j)
    out := out.set! (sys_t + k) val

  out

/--
Convert syndrome bits to syndrome power sums for Berlekamp-Massey.

The syndrome bits are the same as what extractSyndPoly extracts, but
this function extends them to 2t elements using Newton's identities.
-/
def syndFromBits
    (synBits : BVec pk_nrows)
    (g : PolyT)
    (L : Vec codeN GF)
    : Syndrome :=
  let syndFirst := extractSyndPoly synBits
  extendSyndrome syndFirst g

/--
Apply Gaussian elimination and track row operations.
Returns (reduced matrix, transformation applied to syndrome).
-/
def gaussianElimWithSyndrome
    (mat : Vec pk_nrows (BVec codeN))
    (synd : BVec pk_nrows)
    : Option (Vec pk_nrows (BVec codeN) × BVec pk_nrows) := Id.run do
  let mut m := mat
  let mut s := synd

  for row in [0 : pk_nrows] do
    -- Find pivot
    let mut pivotRow := row
    for i in [row : pk_nrows] do
      if (m.get! i).msbGet! row then
        pivotRow := i
        break

    if !((m.get! pivotRow).msbGet! row) then
      return none

    -- Swap rows if needed
    if pivotRow != row then
      let temp := m.get! row
      m := m.set! row (m.get! pivotRow)
      m := m.set! pivotRow temp
      -- Also swap syndrome bits
      let sRow := s.msbGet! row
      let sPivot := s.msbGet! pivotRow
      s := s.msbSet! row sPivot
      s := s.msbSet! pivotRow sRow

    -- Eliminate in other rows
    let pivotRowData := m.get! row
    let sPivotBit := s.msbGet! row
    for k in [0 : pk_nrows] do
      if k != row && (m.get! k).msbGet! row then
        m := m.set! k (m.get! k ^^^ pivotRowData)
        -- Also XOR syndrome bits
        let sKBit := s.msbGet! k
        s := s.msbSet! k (sKBit != sPivotBit)  -- XOR in Bool

  some (m, s)

/--
Compute syndrome power sums from extended syndrome bits (reference implementation approach).

Uses 1/g(L[i])^2 as in the reference implementation.
-/
def syndFromSyndromeBits
    (g : PolyT)
    (L : Vec codeN GF)
    (synBits : BVec codeN)  -- syndrome bits extended with zeros
    : Syndrome := Id.run do
  let mut out : Syndrome := Vec.replicate (2 * sys_t) (0 : GF)
  let f := g.push (1 : GF)

  for i in [0 : codeN] do
    if synBits.msbGet! i then
      let eval := polyEval f (L.get! i)
      let evalSq := GF.sq eval
      let mut t := GF.inv evalSq  -- 1/g(L[i])^2 as in reference
      for j in [0 : 2 * sys_t] do
        out := out.set! j (out.get! j + t)
        t := t * L.get! i

  out

/--
Decrypt ciphertext to recover shared secret.

This uses a simplified approach: compute syndrome from syndrome bits extended
with zeros, treating them as pseudo-error positions.
-/
def decrypt (c : Ciphertext) (sk : SecretKey) : Option Plaintext := Id.run do
  let g := sk.goppa
  let L := supportGen sk.controlbits

  -- Extend syndrome bits with zeros to codeN bits
  let synExtended := c.syndrome ++ BVec.zero (codeN - pk_nrows)

  -- Compute syndrome power sums (using 1/g(L[i])^2 as in reference implementation)
  let syndrome := syndFromSyndromeBits g L synExtended

  -- Run Berlekamp-Massey to find error locator polynomial
  let locator := berlekampMassey syndrome

  -- Find error positions by evaluating locator at 1/L[i]
  let e := BVec.generateMsb codeN (fun i =>
    let li := L.get i
    let liInv := if li.val == 0 then (0 : GF) else GF.inv li
    let val := polyEval locator liInv
    val.val == 0)

  -- Verify weight
  let weight := e.popCount
  if weight != sys_t then
    return none
  else if Ciphertext.mkHash e != c.hash then
    return none
  else
    return some { e := e, c := c }

/-! ## Full KEM Operations -/

/-- KEM encapsulation result -/
structure EncapResult where
  sharedSecret : ByteVec 32
  ciphertext : Ciphertext

/--
KEM encapsulation: generate shared secret and ciphertext.
-/
def kemEncap (drbg : Drbg.State) (pk : PublicKey) : Option (EncapResult × Drbg.State) := do
  let ((pt, ct), drbg') ← encrypt drbg pk
  some ({
    sharedSecret := pt.toBytes
    ciphertext := ct
  }, drbg')

/--
KEM decapsulation: recover shared secret from ciphertext.
-/
def kemDecap (c : Ciphertext) (sk : SecretKey) : Option (ByteVec 32) := do
  let pt ← decrypt c sk
  some pt.toBytes

end Mceliece
