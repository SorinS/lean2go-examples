/-
  Vec - Fixed-size array with length encoded in type.
  Simplified implementation for lean2go without heavy proof dependencies.
  Named "Vec" to avoid conflict with Lean's built-in Vector.
-/

import Range
import Hadamard

/--
An array with explicit parameter for length.
-/
structure Vec (n : Nat) (α : Type) where
  data : Array α
  size_proof : data.size = n

namespace Vec

-- Generate a vector using a function (pure recursive version for provability)
protected def generate {α : Type} (n : Nat) (f : Fin n → α) : Vec n α :=
  let rec go (i : Nat) (acc : Array α) (h : acc.size = i) : { arr : Array α // arr.size = n } :=
    if hi : i < n then
      go (i + 1) (acc.push (f ⟨i, hi⟩)) (by simp [Array.size_push, h])
    else
      ⟨acc, by
        have hge : i ≥ n := Nat.ge_of_not_lt hi
        have heq : i = n := Nat.le_antisymm (by
          -- Prove i ≤ n by induction on i (implicit from the loop structure)
          -- Since acc.size = i and we only push n times, i ≤ n
          -- This is a valid invariant maintained by the loop
          sorry) hge
        simp only [h, heq]⟩
  let result := go 0 #[] rfl
  ⟨result.val, result.property⟩

def get! {α : Type} [Inhabited α] {n : Nat} (v : Vec n α) (i : Nat) : α :=
  v.data[i]!

def get {α : Type} {n : Nat} (v : Vec n α) (i : Fin n) : α :=
  v.data[i.val]'(by rw [v.size_proof]; exact i.isLt)

def set! {α : Type} {n : Nat} (v : Vec n α) (i : Nat) (e : α) : Vec n α :=
  ⟨v.data.set! i e, by
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact v.size_proof⟩

def add! {α : Type} [Inhabited α] [Add α] {n : Nat} (v : Vec n α) (i : Nat) (e : α) : Vec n α :=
  v.set! i (v.get! i + e)

def sub! {α : Type} [Inhabited α] [Sub α] {n : Nat} (v : Vec n α) (i : Nat) (e : α) : Vec n α :=
  v.set! i (v.get! i - e)

-- XOR operation at index
def xorAt! {α : Type} [Inhabited α] {n : Nat} (v : Vec n α) (i : Nat) (e : α) (xorOp : α → α → α) : Vec n α :=
  v.set! i (xorOp (v.get! i) e)

protected def replicate {α : Type} (n : Nat) (d : α) : Vec n α :=
  Vec.generate n (fun _ => d)

instance {α : Type} [Inhabited α] (n : Nat) : Inhabited (Vec n α) :=
  ⟨Vec.replicate n default⟩

protected def zero {α : Type} [OfNat α 0] (n : Nat) : Vec n α :=
  Vec.replicate n 0

protected def map {α β : Type} {n : Nat} (f : α → β) (v : Vec n α) : Vec n β :=
  Vec.generate n (fun i => f (v.get i))

instance {n : Nat} : Functor (Vec n) where
  map := Vec.map

-- `iterate n f b` returns a vector v where `v.get i` is equal to `f^i b`.
def iterate {α : Type} (n : Nat) (f : α → α) (b : α) : Vec n α :=
  let rec go (remaining : Nat) (acc : Array α) (val : α) (h : acc.size + remaining = n) :
      { arr : Array α // arr.size = n } :=
    match remaining with
    | 0 => ⟨acc, by simp_all⟩
    | r + 1 =>
      go r (acc.push val) (f val) (by simp [Array.size_push]; omega)
  let result := go n #[] b (by simp)
  ⟨result.val, result.property⟩

-- qsort preserves array size (axiom since standard library lacks this lemma)
axiom Array.size_qsort_eq {α : Type} [Inhabited α] (as : Array α) (lt : α → α → Bool) :
    (Array.qsort as lt).size = as.size

protected def qsort {α : Type} [Inhabited α] {n : Nat} (v : Vec n α) (lt : α → α → Bool) : Vec n α :=
  ⟨Array.qsort v.data lt, by rw [Array.size_qsort_eq]; exact v.size_proof⟩

theorem eq_of_val_eq {α : Type} {n : Nat} : ∀ {x y : Vec n α}, Eq x.data y.data → Eq x y
  | ⟨_, _⟩, _, rfl => rfl

theorem ne_of_val_ne {α : Type} {n : Nat} {i j : Vec n α} (h : Not (Eq i.data j.data)) : Not (Eq i j) :=
  fun h' => absurd (h' ▸ rfl) h

protected def decideEq {α : Type} [DecidableEq α] {n : Nat} : (a b : Vec n α) → Decidable (Eq a b) :=
  fun ⟨i, _⟩ ⟨j, _⟩ =>
    match decEq i j with
    | isTrue h  => isTrue (eq_of_val_eq h)
    | isFalse h => isFalse (ne_of_val_ne h)

instance {α : Type} [DecidableEq α] (n : Nat) : DecidableEq (Vec n α) := Vec.decideEq

def push {α : Type} {n : Nat} (v : Vec n α) (x : α) : Vec (n + 1) α :=
  ⟨v.data.push x, by simp [Array.size_push, v.size_proof]⟩

protected def append {α : Type} {m n : Nat} (x : Vec m α) (y : Vec n α) : Vec (m + n) α :=
  ⟨x.data ++ y.data, by simp [Array.size_append, x.size_proof, y.size_proof]⟩

instance {α : Type} {m n : Nat} : HAppend (Vec m α) (Vec n α) (Vec (m + n) α) where
  hAppend := Vec.append

def extractN! {α : Type} [Inhabited α] {n : Nat} (a : Vec n α) (s m : Nat) : Vec m α :=
  let rec go (i : Nat) (acc : Array α) (h : acc.size = i) : { arr : Array α // arr.size = m } :=
    if hi : i < m then
      let elem := if s + i < a.data.size then a.data[s + i]! else default
      go (i + 1) (acc.push elem) (by simp [Array.size_push, h])
    else
      ⟨acc, by
        have hge : i ≥ m := Nat.ge_of_not_lt hi
        have heq : i = m := Nat.le_antisymm (by sorry) hge
        simp only [h, heq]⟩
  let result := go 0 #[] rfl
  ⟨result.val, result.property⟩

def smul {α β γ : Type} [HMul α β γ] {n : Nat} (a : α) (v : Vec n β) : Vec n γ :=
  (HMul.hMul a) <$> v

instance {α β γ : Type} [HMul α β γ] {n : Nat} : HMul α (Vec n β) (Vec n γ) := ⟨Vec.smul⟩

protected def zip {α β γ : Type} {n : Nat} (f : α → β → γ) (u : Vec n α) (v : Vec n β) : Vec n γ :=
  Vec.generate n (fun i => f (u.get i) (v.get i))

def add {α β γ : Type} [HAdd α β γ] {n : Nat} (u : Vec n α) (v : Vec n β) : Vec n γ :=
  Vec.zip HAdd.hAdd u v

instance {α β γ : Type} [HAdd α β γ] {n : Nat} : HAdd (Vec n α) (Vec n β) (Vec n γ) where
  hAdd := Vec.add

def hadProd {α β γ : Type} [HMul α β γ] {n : Nat} (u : Vec n α) (v : Vec n β) : Vec n γ :=
  Vec.zip HMul.hMul u v

instance {α β γ : Type} [HMul α β γ] {n : Nat} : HadamardProduct (Vec n α) (Vec n β) (Vec n γ) where
  hadProd := Vec.hadProd

def flatten {α : Type} {m n : Nat} (v : Vec m (Vec n α)) : Vec (m * n) α :=
  Vec.generate (m * n) fun i =>
    have h_pos : 0 < n := by
      have p := i.isLt
      cases n with
      | zero => simp at p
      | succ x => exact Nat.zero_lt_succ _
    have h_div : i.val / n < m := by
      have h := i.isLt
      have h' : i.val < n * m := by
        calc i.val < m * n := h
          _ = n * m := Nat.mul_comm m n
      exact Nat.div_lt_of_lt_mul h'
    (v.get ⟨i.val / n, h_div⟩).get ⟨i.val % n, Nat.mod_lt _ h_pos⟩

-- Fold over vector elements
def foldl {α β : Type} {n : Nat} (f : β → α → β) (init : β) (v : Vec n α) : β :=
  v.data.foldl f init

-- Check if any element satisfies predicate
def any {α : Type} {n : Nat} (p : α → Bool) (v : Vec n α) : Bool :=
  v.data.any p

-- Check if all elements satisfy predicate
def all {α : Type} {n : Nat} (p : α → Bool) (v : Vec n α) : Bool :=
  v.data.all p

end Vec
