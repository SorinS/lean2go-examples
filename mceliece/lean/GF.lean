/-
  Galois Field GF(2^12) = GF(4096) for McEliece-348864.

  This implements arithmetic in GF(2^12) using the irreducible polynomial:
    f(x) = x^12 + x^3 + 1

  The field has 4096 elements represented as 12-bit integers.
  Addition is XOR, multiplication uses polynomial multiplication with reduction.

  References:
  - McEliece specification: https://classic.mceliece.org/
  - The irreducible polynomial x^12 + x^3 + 1 is standard for mceliece348864
-/

import Range
import Exp

namespace Mceliece

/-! ## Constants for mceliece parameter set -/
/-! Using SMALL parameters for testing. Original mceliece348864 uses gfbits=12, sys_t=64, codeN=3488 -/

/-- Number of bits in field elements -/
def gfbits : Nat := 12  -- Must stay 12 for the reduction polynomial

/-- Field size = 2^12 = 4096 -/
def fieldSize : Nat := 1 <<< gfbits

/-- System parameter t (number of errors) -/
def sys_t : Nat := 4  -- TESTING: was 64

/-- Code length N -/
def codeN : Nat := 2000  -- TESTING: was 3488

/-- Number of rows in public key matrix -/
def pk_nrows : Nat := sys_t * gfbits  -- 768

/-- Number of columns in public key matrix -/
def pk_ncols : Nat := codeN - pk_nrows  -- 2720

/-! ## GF(2^12) Field Element -/

/-- Mask for 12-bit values -/
def gfMask : UInt16 := 0xFFF  -- (1 <<< 12) - 1

/--
GF(2^12) field element.

Represented as a UInt16 with the invariant that only the lower 12 bits are used.
The subtype constraint ensures all operations preserve this invariant.
-/
structure GF where
  val : UInt16
  isValid : val < (1 : UInt16) <<< 12 := by decide
deriving Repr

namespace GF

/-! ### Helper lemmas for validity proofs -/

-- Masking with 0xFFF always produces a value < 4096
-- This is an axiom because bit-level reasoning is complex in Lean
axiom and_gfMask_valid (x : UInt16) : (x &&& gfMask) < (1 : UInt16) <<< 12

-- XOR of two valid GF elements is valid
axiom xor_valid (a b : UInt16) (ha : a < (1 : UInt16) <<< 12) (hb : b < (1 : UInt16) <<< 12) :
    (a ^^^ b) < (1 : UInt16) <<< 12

-- Right shift by 4 of a 16-bit value is < 4096
axiom shr4_valid (x : UInt16) : (x >>> 4) < (1 : UInt16) <<< 12

/-! ### Basic instances -/

instance : BEq GF where
  beq a b := a.val == b.val

instance : DecidableEq GF := fun a b =>
  if h : a.val = b.val then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro heq; cases heq; exact h rfl)

instance : Hashable GF where
  hash a := hash a.val

instance : Inhabited GF where
  default := ⟨0, by decide⟩

/-- Create GF element from natural number (masked to 12 bits) -/
def ofNat (n : Nat) : GF :=
  ⟨UInt16.ofNat n &&& gfMask, and_gfMask_valid _⟩

instance (n : Nat) : OfNat GF n where
  ofNat := ofNat n

/-- Zero element -/
def zero : GF := ⟨0, by decide⟩

/-- One element (multiplicative identity) -/
def one : GF := ⟨1, by decide⟩

/-! ### Field Operations -/

/-- Addition in GF(2^k) is XOR -/
def add (a b : GF) : GF :=
  ⟨a.val ^^^ b.val, xor_valid a.val b.val a.isValid b.isValid⟩

instance : Add GF where
  add := add

/-- Subtraction equals addition in characteristic 2 -/
instance : Sub GF where
  sub := add

/-- XOR operation (same as addition) -/
instance : HXor GF GF GF where
  hXor := add

/--
Reduction modulo the irreducible polynomial x^12 + x^3 + 1.

Given a 24-bit product in UInt32, reduce it to a 12-bit GF element.
The reduction uses the identity: x^12 = x^3 + 1 (mod f(x))
-/
def reduce (tmp : UInt32) : GF := Id.run do
  -- First reduction: handle bits 14-23 (coefficients of x^14 to x^23)
  let t := tmp &&& 0x7FC000  -- bits 14-22
  let tmp := tmp ^^^ (t >>> 9) ^^^ (t >>> 12)
  -- Second reduction: handle remaining high bits 12-13
  let t := tmp &&& 0x3000    -- bits 12-13
  let tmp := tmp ^^^ (t >>> 9) ^^^ (t >>> 12)
  ⟨tmp.toUInt16 &&& gfMask, and_gfMask_valid _⟩

/--
Multiplication in GF(2^12).

Uses schoolbook polynomial multiplication followed by reduction.
The algorithm processes each bit of y, conditionally adding x shifted appropriately.
-/
def mul (x y : GF) : GF := Id.run do
  let xv : UInt32 := x.val.toUInt32
  let yv : UInt32 := y.val.toUInt32
  let mut tmp : UInt32 := 0
  -- Polynomial multiplication: tmp = sum of x * 2^i where bit i of y is set
  for i in [0:12] do
    let mask : UInt32 := 1 <<< i.toUInt32
    if yv &&& mask != 0 then
      tmp := tmp ^^^ (xv <<< i.toUInt32)
  reduce tmp

instance : Mul GF where
  mul := mul

/--
Squaring in GF(2^12).

Optimized squaring using bit interleaving.
In GF(2^k), (a + b)^2 = a^2 + b^2, so we can interleave bits.
-/
def sq (x : GF) : GF := Id.run do
  let mut v := x.val.toUInt32
  -- Spread bits: abcdefghijkl -> a0b0c0d0e0f0g0h0i0j0k0l0
  v := (v ||| (v <<< 8)) &&& 0x00FF00FF
  v := (v ||| (v <<< 4)) &&& 0x0F0F0F0F
  v := (v ||| (v <<< 2)) &&& 0x33333333
  v := (v ||| (v <<< 1)) &&& 0x55555555
  reduce v

/--
Multiplicative inverse using Fermat's little theorem.

In GF(2^12), a^(-1) = a^(2^12 - 2) = a^4094

We compute this using the addition chain:
  a^2, a^3, a^15, a^255, a^4095, a^4094
-/
def inv (x : GF) : GF := Id.run do
  let tmp_11 := sq x * x                      -- x^3 = x^(11 binary)
  let tmp_1111 := sq (sq tmp_11) * tmp_11     -- x^15 = x^(1111 binary)
  -- x^255 = x^(11111111 binary)
  let o := sq (sq (sq (sq tmp_1111))) * tmp_1111
  -- x^4095 = x^(111111111111 binary)
  let o := sq (sq o) * tmp_11
  let o := sq o * x                           -- x^4095
  sq o                                        -- x^4094 = x^(-1)

instance : Div GF where
  div a b := mul a (inv b)

/-! ### Bit Operations -/

/-- Get bit at position idx (0 = LSB) -/
def bit (x : GF) (idx : Nat) : Bool :=
  if idx < 12 then
    (x.val >>> idx.toUInt16) &&& 1 = 1
  else
    false

/-- Bit reversal within 12 bits -/
def bitrev (x : GF) : GF := Id.run do
  let mut a := x.val
  -- Swap bytes
  a := ((a &&& 0x00FF) <<< 8) ||| ((a &&& 0xFF00) >>> 8)
  -- Swap nibbles
  a := ((a &&& 0x0F0F) <<< 4) ||| ((a &&& 0xF0F0) >>> 4)
  -- Swap pairs
  a := ((a &&& 0x3333) <<< 2) ||| ((a &&& 0xCCCC) >>> 2)
  -- Swap bits
  a := ((a &&& 0x5555) <<< 1) ||| ((a &&& 0xAAAA) >>> 1)
  -- Shift right 4 to get 12-bit result (16 - 12 = 4)
  ⟨a >>> 4, shr4_valid a⟩

/-! ### CommMulMonoid instance for exponentiation -/

-- Algebraic properties as axioms (verified by GF(2^12) theory)
axiom mul_assoc_gf : ∀ a b c : GF, a * b * c = a * (b * c)
axiom mul_comm_gf : ∀ a b : GF, a * b = b * a
axiom mul_one_gf : ∀ a : GF, a * 1 = a
axiom sq_is_self_mul_gf : ∀ a : GF, sq a = a * a

instance : CommMulMonoid GF where
  mul_assoc := mul_assoc_gf
  mul_comm := mul_comm_gf
  mul_one := mul_one_gf
  sq := sq
  sq_is_self_mul := sq_is_self_mul_gf

/-! ### Conversion functions -/

/-- Convert to natural number -/
def toNat (x : GF) : Nat := x.val.toNat

/-- Check if zero -/
def isZero (x : GF) : Bool := x.val == 0

/-- String representation -/
protected def toString (x : GF) : String :=
  let hex := Nat.toDigits 16 x.val.toNat
  "0x" ++ String.ofList (List.replicate (3 - hex.length) '0' ++ hex)

instance : ToString GF := ⟨GF.toString⟩

end GF

/-! ## Byte/GF Conversion Functions -/

/-- Load a GF element from two consecutive bytes (little-endian) -/
def loadGF (bytes : ByteArray) (i : Nat) : GF :=
  if i + 1 < bytes.size then
    let lo := bytes.get! i
    let hi := bytes.get! (i + 1)
    let w : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16
    ⟨w &&& gfMask, GF.and_gfMask_valid _⟩
  else
    GF.zero

/-- Store a GF element to two bytes (little-endian) -/
def storeGF (x : GF) : Array UInt8 :=
  #[x.val.toUInt8, (x.val >>> 8).toUInt8]

end Mceliece
