/-
  Fixed-size bit vectors for McEliece.

  This implements bit vectors as arrays of UInt64 words.
  Named BVec to avoid conflict with Lean's built-in BitVec.
-/

import Range
import ByteVec
import Vec

namespace Mceliece

/-! ## Bit Vector Structure -/

/--
Bit vector of n bits.
Stored as an array of UInt64 words (MSB-first indexing).
-/
structure BVec (n : Nat) where
  data : Array UInt64
  size_proof : data.size = (n + 63) / 64

namespace BVec

/-- Number of words needed for n bits -/
def numWords (n : Nat) : Nat := (n + 63) / 64

/-- Create a zero bit vector -/
def zero (n : Nat) : BVec n :=
  ⟨Array.mkEmpty (numWords n) |>.append (List.replicate (numWords n) 0).toArray, by sorry⟩

instance (n : Nat) : Inhabited (BVec n) := ⟨zero n⟩

/-- Get bit at position idx (MSB-first ordering) -/
def msbGet {n : Nat} (v : BVec n) (idx : Nat) : Bool :=
  if idx >= n then false
  else
    let wordIdx := idx / 64
    let bitIdx := 63 - (idx % 64)
    ((v.data[wordIdx]!) >>> bitIdx.toUInt64) &&& 1 == 1

/-- Get bit at position idx, unchecked -/
def msbGet! {n : Nat} (v : BVec n) (idx : Nat) : Bool :=
  let wordIdx := idx / 64
  let bitIdx := 63 - (idx % 64)
  ((v.data[wordIdx]!) >>> bitIdx.toUInt64) &&& 1 == 1

/-- Set bit at position idx (MSB-first ordering) -/
def msbSet {n : Nat} (v : BVec n) (idx : Nat) (b : Bool) : BVec n :=
  if idx >= n then v
  else
    let wordIdx := idx / 64
    let bitIdx := 63 - (idx % 64)
    let mask : UInt64 := 1 <<< bitIdx.toUInt64
    let word := v.data[wordIdx]!
    let newWord := if b then word ||| mask else word &&& (~~~mask)
    ⟨v.data.set! wordIdx newWord, by sorry⟩

/-- Set bit at position idx, unchecked -/
def msbSet! {n : Nat} (v : BVec n) (idx : Nat) (b : Bool) : BVec n :=
  let wordIdx := idx / 64
  let bitIdx := 63 - (idx % 64)
  let mask : UInt64 := 1 <<< bitIdx.toUInt64
  let word := v.data[wordIdx]!
  let newWord := if b then word ||| mask else word &&& (~~~mask)
  ⟨v.data.set! wordIdx newWord, by sorry⟩

/-- Generate a bit vector from a function (MSB-first indexing) -/
def generateMsb (n : Nat) (f : Fin n → Bool) : BVec n := Id.run do
  let nWords := numWords n
  let mut arr : Array UInt64 := Array.mkEmpty nWords
  for _ in [0 : nWords] do
    arr := arr.push 0
  for i in [0 : n] do
    if h : i < n then
      if f ⟨i, h⟩ then
        let wordIdx := i / 64
        let bitIdx := 63 - (i % 64)
        let mask : UInt64 := 1 <<< bitIdx.toUInt64
        arr := arr.set! wordIdx (arr[wordIdx]! ||| mask)
  ⟨arr, by sorry⟩

/-- Generate a bit vector from a function (LSB-first indexing) -/
def generateLsb (n : Nat) (f : Fin n → Bool) : BVec n :=
  generateMsb n (fun i => f ⟨n - 1 - i.val, by sorry⟩)

/-! ## Bitwise Operations -/

/-- XOR of two bit vectors -/
def xor {n : Nat} (a b : BVec n) : BVec n := Id.run do
  let nWords := numWords n
  let mut arr : Array UInt64 := Array.mkEmpty nWords
  for i in [0 : nWords] do
    arr := arr.push (a.data[i]! ^^^ b.data[i]!)
  ⟨arr, by sorry⟩

instance (n : Nat) : HXor (BVec n) (BVec n) (BVec n) where
  hXor := xor

/-- AND of two bit vectors -/
def and {n : Nat} (a b : BVec n) : BVec n := Id.run do
  let nWords := numWords n
  let mut arr : Array UInt64 := Array.mkEmpty nWords
  for i in [0 : nWords] do
    arr := arr.push (a.data[i]! &&& b.data[i]!)
  ⟨arr, by sorry⟩

instance (n : Nat) : HAnd (BVec n) (BVec n) (BVec n) where
  hAnd := and

/-- OR of two bit vectors -/
def or {n : Nat} (a b : BVec n) : BVec n := Id.run do
  let nWords := numWords n
  let mut arr : Array UInt64 := Array.mkEmpty nWords
  for i in [0 : nWords] do
    arr := arr.push (a.data[i]! ||| b.data[i]!)
  ⟨arr, by sorry⟩

instance (n : Nat) : HOr (BVec n) (BVec n) (BVec n) where
  hOr := or

/-- Complement of a bit vector -/
def complement {n : Nat} (a : BVec n) : BVec n := Id.run do
  let nWords := numWords n
  let mut arr : Array UInt64 := Array.mkEmpty nWords
  for i in [0 : nWords] do
    arr := arr.push (~~~a.data[i]!)
  ⟨arr, by sorry⟩

/-! ## Fold Operations -/

/-- Fold over all bits from LSB to MSB -/
def foldLsb {α : Type} {n : Nat} (f : α → Bool → α) (init : α) (v : BVec n) : α := Id.run do
  let mut acc := init
  for i in [0 : n] do
    let idx := n - 1 - i
    acc := f acc (v.msbGet! idx)
  acc

/-- Fold over all bits from MSB to LSB -/
def foldMsb {α : Type} {n : Nat} (f : α → Bool → α) (init : α) (v : BVec n) : α := Id.run do
  let mut acc := init
  for i in [0 : n] do
    acc := f acc (v.msbGet! i)
  acc

/-- Helper: count bits in a UInt64 -/
private def popCount64 (x : UInt64) : Nat := Id.run do
  let mut count : Nat := 0
  let mut v := x
  for _ in [0 : 64] do
    if v &&& 1 == 1 then
      count := count + 1
    v := v >>> 1
  count

/-- Count number of set bits -/
def popCount {n : Nat} (v : BVec n) : Nat :=
  v.data.foldl (fun acc w => acc + popCount64 w) 0

/-! ## Extraction and Concatenation -/

/-- Extract m bits starting at position s -/
def extractN {n : Nat} (v : BVec n) (s m : Nat) : BVec m := Id.run do
  let mut result := zero m
  for i in [0 : m] do
    if s + i < n then
      result := result.msbSet! i (v.msbGet! (s + i))
  result

/-- Concatenate two bit vectors -/
def append {m n : Nat} (a : BVec m) (b : BVec n) : BVec (m + n) := Id.run do
  let mut result := zero (m + n)
  for i in [0 : m] do
    result := result.msbSet! i (a.msbGet! i)
  for i in [0 : n] do
    result := result.msbSet! (m + i) (b.msbGet! i)
  result

instance {m n : Nat} : HAppend (BVec m) (BVec n) (BVec (m + n)) where
  hAppend := append

/-- Take the least significant m bits -/
def takeLsb {n : Nat} (v : BVec n) (m : Nat) : BVec m :=
  v.extractN (n - m) m

/-! ## Byte Conversion -/

/-- Convert bit vector to bytes (MSB-first) -/
def toBytes {n : Nat} (v : BVec n) : ByteVec ((n + 7) / 8) := Id.run do
  let numBytes := (n + 7) / 8
  let mut arr := ByteArray.empty
  for i in [0 : numBytes] do
    let mut byte : UInt8 := 0
    for j in [0 : 8] do
      let bitIdx := i * 8 + j
      if bitIdx < n then
        if v.msbGet! bitIdx then
          byte := byte ||| (1 <<< (7 - j).toUInt8)
    arr := arr.push byte
  ⟨arr, by sorry⟩

/-- Create bit vector from bytes (MSB-first) -/
def fromBytes {m : Nat} (bytes : ByteVec m) (n : Nat) : BVec n := Id.run do
  let mut result := zero n
  for i in [0 : n] do
    let byteIdx := i / 8
    let bitIdx := 7 - (i % 8)
    if byteIdx < m then
      let byte := bytes.get! byteIdx
      if (byte >>> bitIdx.toUInt8) &&& 1 == 1 then
        result := result.msbSet! i true
  result

/-- Convert to UInt8 (for small bit vectors) -/
def toUInt8 (v : BVec 8) : UInt8 := Id.run do
  let mut result : UInt8 := 0
  for i in [0 : 8] do
    if v.msbGet! i then
      result := result ||| (1 <<< (7 - i).toUInt8)
  result

/-- Get underlying Nat value -/
def toNat {n : Nat} (v : BVec n) : Nat := Id.run do
  let mut result : Nat := 0
  for i in [0 : n] do
    result := result <<< 1
    if v.msbGet! i then
      result := result ||| 1
  result

/-! ## Equality -/

instance (n : Nat) : BEq (BVec n) where
  beq a b := a.data == b.data

instance (n : Nat) : DecidableEq (BVec n) := fun a b =>
  if h : a.data = b.data then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro heq; cases heq; exact h rfl)

end BVec

end Mceliece
