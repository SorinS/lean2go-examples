/-
  Mat - 2D array with dimensions encoded in type.
  Simplified implementation for lean2go.
  Named "Mat" to be consistent with "Vec".
-/

import Range
import Vec

structure Mat (r c : Nat) (α : Type) where
  data : Array α
  size_proof : data.size = r * c

namespace Mat

protected def generate {α : Type} (m n : Nat) (f : Fin m → Fin n → α) : Mat m n α := Id.run do
  let mut arr : Array α := Array.mkEmpty (m * n)
  for i in [0:m] do
    for j in [0:n] do
      if hi : i < m then
        if hj : j < n then
          arr := arr.push (f ⟨i, hi⟩ ⟨j, hj⟩)
  ⟨arr, by sorry⟩

protected def replicate {α : Type} (r c : Nat) (d : α) : Mat r c α := Id.run do
  let mut arr : Array α := Array.mkEmpty (r * c)
  for _ in [0 : r * c] do
    arr := arr.push d
  ⟨arr, by sorry⟩

protected def get! {α : Type} [Inhabited α] {r c : Nat} (x : Mat r c α) (i j : Nat) : α :=
  x.data[i * c + j]!

protected def set! {α : Type} {r c : Nat} (x : Mat r c α) (i j : Nat) (v : α) : Mat r c α :=
  ⟨x.data.set! (i * c + j) v, by sorry⟩

protected def col! {α : Type} [Inhabited α] {m n : Nat} (mat : Mat m n α) (c : Nat) (off : Nat := 0) (len : Nat := m) : Vec len α :=
  Vec.generate len (fun i => mat.get! (off + i) c)

protected def row! {α : Type} [Inhabited α] {m n : Nat} (mat : Mat m n α) (r : Nat) (off : Nat := 0) (len : Nat := n) : Vec len α :=
  Vec.generate len (fun i => mat.get! r (off + i))

instance {α : Type} [Inhabited α] (r c : Nat) : Inhabited (Mat r c α) :=
  ⟨Mat.replicate r c default⟩

protected def ofRows {α : Type} [Inhabited α] {m n : Nat} (v : Vec m (Vec n α)) : Mat m n α := Id.run do
  let mut arr : Array α := Array.mkEmpty (m * n)
  for i in range 0 m do
    arr := arr ++ (Vec.get! v i).data
  ⟨arr, by sorry⟩

protected def ofCols {α : Type} [Inhabited α] {m n : Nat} (v : Vec n (Vec m α)) : Mat m n α :=
  Mat.generate _ _ fun i j => (v.get j).get i

protected def unfoldBy {α : Type} {r c : Nat} (f : Vec c α → Vec c α) (v0 : Vec c α) : Mat (r + 1) c α := Id.run do
  let mut m : Array α := Array.mkEmpty (r * c)
  let mut v := v0
  for _ in range 0 r do
    m := m ++ v.data
    v := f v
  ⟨m ++ v.data, by sorry⟩

-- XOR a row with another vector
def xorRow! {α : Type} [Inhabited α] {m n : Nat} (mat : Mat m n α) (row : Nat) (v : Vec n α) (xorOp : α → α → α) : Mat m n α := Id.run do
  let mut result := mat
  for j in [0:n] do
    let val := xorOp (mat.get! row j) (v.get! j)
    result := result.set! row j val
  result

-- Swap two rows
def swapRows! {α : Type} [Inhabited α] {m n : Nat} (mat : Mat m n α) (r1 r2 : Nat) : Mat m n α := Id.run do
  let mut result := mat
  for j in [0:n] do
    let v1 := mat.get! r1 j
    let v2 := mat.get! r2 j
    result := result.set! r1 j v2
    result := result.set! r2 j v1
  result

end Mat
