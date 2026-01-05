/-
  Hadamard product type class and notation.
  The Hadamard product is an "elementwise" product for structures.
-/

-- A Hadamard product is an "elementwise" product for a structure.
class HadamardProduct (α : Type _) (β : Type _) (γ : outParam (Type _)) where
  hadProd : α → β → γ

-- The Hadamard product notation can be typed with "\odot".
infixl:70 " ⊙ "   => HadamardProduct.hadProd
