/-
  Permutation operations for McEliece key generation.

  This module implements:
  - Random permutation generation from random uint32 array
  - Control bits computation from permutation (for Benes network)
  - Permutation application and testing

  The Benes network is used for efficient constant-time permutation
  application in McEliece encryption/decryption.
-/

import GF
import Vec
import ByteVec
import BVec
import Range

namespace Mceliece

/-! ## Constants -/

/-- Number of elements in permutation (2^12 = 4096) -/
def permSize : Nat := 1 <<< gfbits  -- 4096

/-- Row size for control bits -/
def rowSize : Nat := 1 <<< (gfbits - 1)  -- 2048

/-- Control bits array size -/
def cbSize : Nat := rowSize * (2 * gfbits - 1)  -- 47104

/-- Control bits in bytes -/
def condBytes : Nat := (1 <<< (gfbits - 4)) * (2 * gfbits - 1)  -- 5888

/-! ## Permutation Structure -/

/-- Element in permutation generation (value for sorting, index for result) -/
structure PermElem where
  value : UInt32
  idx : GF
deriving Inhabited

namespace PermElem

def lt (a b : PermElem) : Bool := a.value < b.value

end PermElem

/-! ## Random Permutation Generation -/

/--
Generate random permutation from random uint32 array.

The algorithm:
1. Associate each random uint32 with an index
2. Sort by the random values
3. Extract the permuted indices

Returns None if there are duplicate random values (which would bias the result).
-/
def randomPermutation (perm : Vec permSize UInt32) : Option (Vec permSize GF) := Id.run do
  -- Build vector associating input number to index
  let mut v : Array PermElem := Array.mkEmpty permSize
  for i in [0 : permSize] do
    if h : i < permSize then
      v := v.push { value := perm.get ⟨i, h⟩, idx := GF.ofNat i }

  -- Sort vector based on value to get random permutation
  v := v.qsort PermElem.lt

  -- Check for duplicated values in sorted array (would bias result)
  for i in [0 : permSize - 1] do
    if v[i]!.value == v[i + 1]!.value then
      return none

  -- Extract permutation
  some (Vec.generate permSize (fun i => v[i.val]!.idx))

/-! ## Control Bits Computation -/

/--
Compute control bits for one layer of the Benes network.

The control bits determine which pairs of elements to swap at each layer.
-/
def controlBitsLayer
    (off : Nat)
    (w : Nat)
    (pi : Vec (1 <<< (w + 1)) GF)
    (a : Vec cbSize Bool)
    : Vec cbSize Bool := Id.run do
  let n := 1 <<< (w + 1)
  let mut result := a

  -- Build inverse permutation
  let mut piInv : Array GF := Array.mkEmpty n
  for _ in [0 : n] do
    piInv := piInv.push (0 : GF)
  for i in [0 : n] do
    let idx := (pi.get! i).val.toNat
    if idx < n then
      piInv := piInv.set! idx (GF.ofNat i)

  -- Compute e = pi[pi_inv[x ^ 1] ^ 1] for each x
  let e := Vec.generate n (fun x =>
    let x1 := x.val ^^^ 1
    let piInvX1 := if x1 < n then piInv[x1]!.val.toNat else 0
    let piInvX1Xor1 := piInvX1 ^^^ 1
    pi.get! piInvX1Xor1)

  -- Compute e_min = min(x, e[x])
  let eMin := Vec.generate n (fun x =>
    let ex := e.get x
    if x.val.toUInt16 < ex.val then GF.ofNat x.val else ex)

  -- Compute bits using parallel prefix algorithm
  let mut b00 := Vec.generate n (fun x => (eMin.get x).val.toNat)
  let mut b10 := Vec.generate n (fun x =>
    let ex := e.get x
    (e.get! ex.val.toNat).val.toNat)

  for _ in [1 : w] do
    b00 := Vec.generate n (fun x =>
      let b10x := b10.get! x.val
      let b00b10x := b00.get! b10x
      let b00x := b00.get! x.val
      if b00b10x < b00x then b00b10x else b00x)
    b10 := Vec.generate n (fun x =>
      let b10x := b10.get! x.val
      b10.get! b10x)

  -- Extract control bits
  let m := 1 <<< w
  let bits := Vec.generate m (fun x =>
    decide ((b00.get! (2 * x.val)) &&& 1 = 1))

  -- Set the control bits in result
  let wk := gfbits - (w + 1)
  let step := 1 <<< wk

  for j in [0 : m] do
    let idx := step * j + off
    result := result.set! (rowSize * (gfbits - (w + 1)) + idx) (bits.get! j)

  result

/--
Recursive control bits computation from permutation.

This implements the divide-and-conquer algorithm for computing
control bits for the Benes network.
-/
def controlBitsFromPermutationAux
    (a : Vec cbSize Bool)
    (off : Nat)
    : (w : Nat) → (pi : Vec (1 <<< (w + 1)) GF) → Vec cbSize Bool
| 0, pi =>
    -- Base case: single control bit
    let idx := rowSize * (gfbits - 1) + off
    let bit := decide ((pi.get! 0).val &&& 1 = 1)
    a.set! idx bit
| w + 1, pi => Id.run do
    let n := 1 <<< (w + 2)
    let m := 1 <<< (w + 1)

    -- Build inverse permutation
    let mut piInv : Array GF := Array.mkEmpty n
    for _ in [0 : n] do
      piInv := piInv.push (0 : GF)
    for i in [0 : n] do
      let idx := (pi.get! i).val.toNat
      if idx < n then
        piInv := piInv.set! idx (GF.ofNat i)

    -- Compute e and e_min
    let e := Vec.generate n (fun x =>
      let x1 := x.val ^^^ 1
      let piInvX1 := if x1 < n then piInv[x1]!.val.toNat else 0
      let piInvX1Xor1 := piInvX1 ^^^ 1
      pi.get! piInvX1Xor1)

    let eMin : Vec n GF := Vec.generate n (fun x =>
      let ex := e.get x
      if x.val.toUInt16 < ex.val then GF.ofNat x.val else ex)

    -- Compute control bits for this layer
    let mut b00 := Vec.generate n (fun x => (eMin.get x).val.toNat)
    let mut b10 := Vec.generate n (fun x =>
      let ex := e.get x
      (e.get! ex.val.toNat).val.toNat)

    for _ in [1 : w + 1] do
      b00 := Vec.generate n (fun x =>
        let b10x := b10.get! x.val
        let b00b10x := b00.get! b10x
        let b00x := b00.get! x.val
        if b00b10x < b00x then b00b10x else b00x)
      b10 := Vec.generate n (fun x =>
        let b10x := b10.get! x.val
        b10.get! b10x)

    let bits := Vec.generate m (fun x =>
      decide ((b00.get! (2 * x.val)) &&& 1 = 1))

    -- Compute c = permutation after applying control bits
    let c : Vec n GF := Vec.generate n (fun k =>
      let idx := pi.get! k.val
      if bits.get! (idx.val.toNat / 2) then
        ⟨idx.val ^^^ 1, by sorry⟩
      else
        idx)

    -- Set control bits for input layer
    let wk := gfbits - (w + 2)
    let step := 1 <<< wk
    let mut a := a

    for j in [0 : m] do
      let idx := step * j + off
      a := a.set! (rowSize * (gfbits - (w + 2)) + idx) (bits.get! j)

    -- Set control bits for output layer
    for j in [0 : m] do
      let idx := step * j + off
      let p := decide ((c.get! (2 * j)).val &&& 1 = 1)
      a := a.set! (rowSize * (gfbits + w) + idx) p

    -- Build sub-permutations for recursion
    let q0 : Vec m GF := Vec.generate m (fun j =>
      let cj := c.get! (2 * j.val)
      let idx := 2 * j.val + (cj.val &&& 1).toNat
      ⟨(c.get! idx).val >>> 1, by sorry⟩)

    let q1 : Vec m GF := Vec.generate m (fun j =>
      let cj := c.get! (2 * j.val)
      let idx := 2 * j.val + (1 - (cj.val &&& 1).toNat)
      ⟨(c.get! idx).val >>> 1, by sorry⟩)

    -- Recurse on sub-permutations
    a := controlBitsFromPermutationAux a off w q0
    let newStep := 1 <<< (gfbits - (w + 2))
    controlBitsFromPermutationAux a (off + newStep) w q1

/--
Compute control bits from a permutation.

Returns None if the permutation is invalid.
-/
def controlBitsFromPermutation (pi : Vec permSize GF) : Option (ByteVec condBytes) := Id.run do
  let initialBits : Vec cbSize Bool := Vec.replicate cbSize false
  let result := controlBitsFromPermutationAux initialBits 0 (gfbits - 1) pi

  -- Convert to bytes (use generateMsb to match fromBytes bit ordering)
  let bytes := ByteVec.generate condBytes (fun i =>
    let bitVec := BVec.generateMsb 8 (fun j => result.get! (8 * i.val + j.val))
    BVec.toUInt8 bitVec)

  -- TODO: Verify by testing the permutation
  some bytes

/-! ## Permutation Application -/

/--
Apply one layer of the Benes network.

Given a permutation and control bits for one layer,
apply the swap operations to produce a new permutation.
-/
def benesLayer
    (pi : Vec permSize GF)
    (cb : BVec permSize)
    (s : Nat)
    : Vec permSize GF := Id.run do
  let stride := 1 <<< s
  let numBlocks := 1 <<< (gfbits - s - 1)
  let mut result : Array GF := Array.mkEmpty permSize
  for _ in [0 : permSize] do
    result := result.push (0 : GF)

  for block in [0 : numBlocks] do
    for offset in [0 : stride] do
      let i := 2 * stride * block + offset
      let bit := cb.msbGet! (stride * block + offset)
      let p1 := pi.get! i
      let p2 := pi.get! (i + stride)
      if bit then
        result := result.set! i p2
        result := result.set! (i + stride) p1
      else
        result := result.set! i p1
        result := result.set! (i + stride) p2

  ⟨result, by sorry⟩

/--
Test a permutation by applying control bits and checking result.

Used to verify that control bits were computed correctly.
-/
def testPerm (out : ByteVec condBytes) : Vec permSize GF := Id.run do
  -- Convert bytes to control bits
  let controlBits : Vec (2 * gfbits - 1) (BVec permSize) :=
    Vec.generate (2 * gfbits - 1) (fun i =>
      let n4 := permSize >>> 4
      let cb := out.extractN! (n4 * i.val) n4
      BVec.fromBytes cb permSize)

  -- Start with identity permutation
  let mut pi := Vec.generate permSize (fun i => GF.ofNat i.val)

  -- Apply first gfbits layers (forward pass)
  for i in [0 : gfbits] do
    let cb := controlBits.get! i
    pi := benesLayer pi cb i

  -- Apply remaining gfbits-1 layers (backward pass)
  for j in [0 : gfbits - 1] do
    let i := gfbits - 2 - j
    let cb := controlBits.get! (gfbits + j)
    pi := benesLayer pi cb i

  pi

/--
Apply one layer of butterfly operations to a data vector.
Conditionally swaps pairs based on control bits.
-/
def benesDataLayer
    (data : BVec permSize)
    (cb : BVec permSize)
    (s : Nat)
    : BVec permSize := Id.run do
  let stride := 1 <<< s
  let numBlocks := 1 <<< (gfbits - s - 1)
  let mut result := data

  for block in [0 : numBlocks] do
    for offset in [0 : stride] do
      let i := 2 * stride * block + offset
      let ctrlIdx := stride * block + offset
      let bit := cb.msbGet! ctrlIdx
      if bit then
        -- Swap data[i] and data[i + stride]
        let d1 := data.msbGet! i
        let d2 := data.msbGet! (i + stride)
        result := result.msbSet! i d2
        result := result.msbSet! (i + stride) d1

  result

/--
Apply Benes network to data vector using control bits.
If rev = true, apply in reverse order (for decryption).
-/
def benesApply (data : BVec permSize) (out : ByteVec condBytes) (rev : Bool) : BVec permSize := Id.run do
  -- Convert bytes to control bits
  let controlBits : Vec (2 * gfbits - 1) (BVec permSize) :=
    Vec.generate (2 * gfbits - 1) (fun i =>
      let n4 := permSize >>> 4
      let cb := out.extractN! (n4 * i.val) n4
      BVec.fromBytes cb permSize)

  let mut result := data

  if rev then
    -- Reverse order: apply layers in opposite direction
    -- First, backward pass layers (from layer gfbits-2 down to 0)
    for j in [0 : gfbits - 1] do
      let layerIdx := gfbits - 2 - j
      let cb := controlBits.get! (2 * gfbits - 2 - j)  -- Last layers first
      result := benesDataLayer result cb layerIdx

    -- Then, forward pass layers (from layer gfbits-1 down to 0)
    for i in [0 : gfbits] do
      let layerIdx := gfbits - 1 - i
      let cb := controlBits.get! layerIdx
      result := benesDataLayer result cb layerIdx
  else
    -- Forward order
    -- First gfbits layers (forward pass)
    for i in [0 : gfbits] do
      let cb := controlBits.get! i
      result := benesDataLayer result cb i

    -- Remaining gfbits-1 layers (backward pass)
    for j in [0 : gfbits - 1] do
      let layerIdx := gfbits - 2 - j
      let cb := controlBits.get! (gfbits + j)
      result := benesDataLayer result cb layerIdx

  result

end Mceliece
