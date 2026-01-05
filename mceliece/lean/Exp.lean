/-
  Exponentiation for commutative multiplicative monoids.
  Simplified implementation for lean2go.
-/

class CommMulMonoid (α : Type _) extends Mul α, OfNat α 1 where
  mul_assoc : ∀ (x y z : α), (x * y) * z = x * (y * z)
  mul_comm : ∀ (x y : α), x * y = y * x
  mul_one : ∀ (x : α), x * 1 = x
  sq : α → α := fun x => x * x
  sq_is_self_mul : ∀ (x : α), sq x = x * x := by intro; rfl

-- Exponentiation using square-and-multiply
def exp {α : Type _} [h : CommMulMonoid α] (x : α) (n : Nat) : α :=
  if n = 0 then 1
  else if n = 1 then x
  else
    let half := exp x (n / 2)
    let sq := half * half
    if n % 2 = 0 then sq else sq * x

-- Alternative iterative exponentiation
def expIter {α : Type _} [h : CommMulMonoid α] (x : α) (n : Nat) : α := Id.run do
  if n = 0 then return 1
  let mut result : α := 1
  let mut base := x
  let mut exp := n
  while exp > 0 do
    if exp % 2 = 1 then
      result := result * base
    base := base * base
    exp := exp / 2
  result
