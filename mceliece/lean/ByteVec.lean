/-
  ByteVec - Fixed-size byte array with length encoded in type.
  Simplified implementation for lean2go.
-/

import UInt8Ext

structure ByteVec (n : Nat) where
  data : ByteArray
  size_proof : data.size = n

namespace ByteVec

-- Axioms for ByteArray size operations (standard library lacks these)
axiom ByteArray.size_set!_eq (arr : ByteArray) (i : Nat) (v : UInt8) :
    (arr.set! i v).size = arr.size

axiom ByteArray.size_append_eq (a b : ByteArray) :
    (a ++ b).size = a.size + b.size

axiom ByteArray.size_push_eq (arr : ByteArray) (v : UInt8) :
    (arr.push v).size = arr.size + 1

protected def get {n : Nat} (x : ByteVec n) (i : Fin n) : UInt8 :=
  x.data[i.val]'(by rw [x.size_proof]; exact i.isLt)

protected def get! {n : Nat} (x : ByteVec n) (i : Nat) : UInt8 :=
  x.data.get! i

def set! {n : Nat} (v : ByteVec n) (i : Nat) (e : UInt8) : ByteVec n :=
  ⟨v.data.set! i e, by rw [ByteArray.size_set!_eq]; exact v.size_proof⟩

def add! {n : Nat} (v : ByteVec n) (i : Nat) (e : UInt8) : ByteVec n :=
  ⟨v.data.set! i (v.data.get! i + e), by rw [ByteArray.size_set!_eq]; exact v.size_proof⟩

def push {n : Nat} (b : UInt8) : ByteVec n → ByteVec (n + 1)
| ⟨d, h⟩ => ⟨d.push b, by rw [ByteArray.size_push_eq, h]⟩

def zeros (n : Nat) : ByteVec n :=
  let rec go (remaining : Nat) (acc : ByteArray) (h : acc.size + remaining = n) :
      { arr : ByteArray // arr.size = n } :=
    match remaining with
    | 0 => ⟨acc, by omega⟩
    | r + 1 => go r (acc.push 0) (by rw [ByteArray.size_push_eq]; omega)
  let result := go n ByteArray.empty (by simp)
  ⟨result.val, result.property⟩

-- Creates a vector [0..n)
def sequence (n : Nat) : ByteVec n :=
  let rec go (i : Nat) (acc : ByteArray) (h : acc.size = i) :
      { arr : ByteArray // arr.size = n } :=
    if hi : i < n then
      go (i + 1) (acc.push (UInt8.ofNat i)) (by rw [ByteArray.size_push_eq, h])
    else
      ⟨acc, by
        have hge : i ≥ n := Nat.ge_of_not_lt hi
        have heq : i = n := Nat.le_antisymm (by sorry) hge
        simp only [h, heq]⟩
  let result := go 0 ByteArray.empty rfl
  ⟨result.val, result.property⟩

theorem eq_of_val_eq {n : Nat} : ∀ {x y : ByteVec n}, Eq x.data y.data → Eq x y
  | ⟨_, _⟩, _, rfl => rfl

theorem ne_of_val_ne {n : Nat} {i j : ByteVec n} (h : Not (Eq i.data j.data)) : Not (Eq i j) :=
  fun h' => absurd (h' ▸ rfl) h

protected def decideEq {n : Nat} : (a b : ByteVec n) → Decidable (Eq a b) :=
  fun ⟨i, _⟩ ⟨j, _⟩ =>
    match decEq i j with
    | isTrue h  => isTrue (eq_of_val_eq h)
    | isFalse h => isFalse (ne_of_val_ne h)

instance (n : Nat) : DecidableEq (ByteVec n) := ByteVec.decideEq

protected def toString {n : Nat} (a : ByteVec n) : String :=
  a.data.foldl (fun s b => s ++ b.toHex) ""

instance (n : Nat) : ToString (ByteVec n) := ⟨ByteVec.toString⟩

instance (n : Nat) : Inhabited (ByteVec n) := ⟨ByteVec.zeros n⟩

protected def fromList (l : List UInt8) : ByteVec (l.length) :=
  ⟨⟨⟨l⟩⟩, by simp [ByteArray.size]⟩

protected def fromArray (arr : Array UInt8) : ByteVec arr.size :=
  ⟨⟨arr⟩, rfl⟩

protected def append {m n : Nat} : ByteVec m → ByteVec n → ByteVec (m + n)
| ⟨x, hx⟩, ⟨y, hy⟩ => ⟨x ++ y, by rw [ByteArray.size_append_eq, hx, hy]⟩

instance (m n : Nat) : HAppend (ByteVec m) (ByteVec n) (ByteVec (m + n)) where
  hAppend := ByteVec.append

def extractN {n : Nat} (a : ByteVec n) (s m : Nat) : ByteVec m :=
  let rec go (i : Nat) (acc : ByteArray) (h : acc.size = i) :
      { arr : ByteArray // arr.size = m } :=
    if hi : i < m then
      let byte := if s + i < a.data.size then a.data.get! (s + i) else 0
      go (i + 1) (acc.push byte) (by rw [ByteArray.size_push_eq, h])
    else
      ⟨acc, by
        have hge : i ≥ m := Nat.ge_of_not_lt hi
        have heq : i = m := Nat.le_antisymm (by sorry) hge
        simp only [h, heq]⟩
  let result := go 0 ByteArray.empty rfl
  ⟨result.val, result.property⟩

def take {n : Nat} (a : ByteVec n) (m : Nat) : ByteVec m := a.extractN 0 m

def drop {n : Nat} (a : ByteVec n) (m : Nat) : ByteVec (n - m) := a.extractN m (n - m)

def takeFromEnd {n : Nat} (a : ByteVec n) (m : Nat) : ByteVec m := a.extractN (n - m) m

def orAll {n : Nat} (v : ByteVec n) : UInt8 := Id.run do
  let mut c : UInt8 := 0
  for b in v.data do
    c := c ||| b
  c

def generate (n : Nat) (f : Fin n → UInt8) : ByteVec n :=
  let rec go (i : Nat) (acc : ByteArray) (h : acc.size = i) :
      { arr : ByteArray // arr.size = n } :=
    if hi : i < n then
      go (i + 1) (acc.push (f ⟨i, hi⟩)) (by rw [ByteArray.size_push_eq, h])
    else
      ⟨acc, by
        have hge : i ≥ n := Nat.ge_of_not_lt hi
        have heq : i = n := Nat.le_antisymm (by sorry) hge
        simp only [h, heq]⟩
  let result := go 0 ByteArray.empty rfl
  ⟨result.val, result.property⟩

protected def map {n : Nat} (f : UInt8 → UInt8) (x : ByteVec n) : ByteVec n :=
  generate n (fun i => f (x.get i))

protected def map2 {n : Nat} (f : UInt8 → UInt8 → UInt8) (x y : ByteVec n) : ByteVec n :=
  generate n (fun i => f (x.get i) (y.get i))

protected def and1 {n : Nat} (x : UInt8) (y : ByteVec n) : ByteVec n :=
  ByteVec.map (fun a => x &&& a) y

protected def or1 {n : Nat} (x : UInt8) (y : ByteVec n) : ByteVec n :=
  ByteVec.map (fun a => x ||| a) y

protected def and {n : Nat} (x y : ByteVec n) : ByteVec n :=
  ByteVec.map2 AndOp.and x y

protected def or {n : Nat} (x y : ByteVec n) : ByteVec n :=
  ByteVec.map2 OrOp.or x y

protected def xorOp {n : Nat} (x y : ByteVec n) : ByteVec n :=
  ByteVec.map2 (fun a b => a ^^^ b) x y

instance {n : Nat} : HAnd UInt8 (ByteVec n) (ByteVec n) where
  hAnd := ByteVec.and1

instance {n : Nat} : HAnd (ByteVec n) UInt8 (ByteVec n) where
  hAnd := fun x y => ByteVec.and1 y x

instance {n : Nat} : AndOp (ByteVec n) where
  and := ByteVec.and

instance {n : Nat} : HOr UInt8 (ByteVec n) (ByteVec n) where
  hOr := ByteVec.or1

instance {n : Nat} : HOr (ByteVec n) UInt8 (ByteVec n) where
  hOr := fun x y => ByteVec.or1 y x

instance {n : Nat} : OrOp (ByteVec n) where
  or := ByteVec.or

-- XOR instance for ByteVec (using HXor)
instance instHXorByteVec {n : Nat} : HXor (ByteVec n) (ByteVec n) (ByteVec n) where
  hXor := ByteVec.xorOp

def ofUInt64lsb (v : UInt64) : ByteVec 8 :=
  let byte (i : UInt64) : UInt8 := (v >>> (8 * i)).toUInt8
  ByteVec.fromList [byte 0, byte 1, byte 2, byte 3, byte 4, byte 5, byte 6, byte 7]

protected def toHex {n : Nat} (a : ByteVec n) : String :=
  a.data.foldl (fun s b => s.append b.toHex) ""

def extractN! {m : Nat} (v : ByteVec m) (l n : Nat) : ByteVec n :=
  ByteVec.generate n (fun i => v.get! (l + i))

-- Convert to Array UInt8
def toArray {n : Nat} (v : ByteVec n) : Array UInt8 := v.data.toList.toArray

end ByteVec
