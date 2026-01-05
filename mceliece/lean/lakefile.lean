import Lake
open Lake DSL

package mceliece where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Core utility modules
lean_lib Range
lean_lib Hadamard
lean_lib UInt8Ext
lean_lib Exp
lean_lib Vec
lean_lib Mat
lean_lib ByteVec
lean_lib BVec

-- Crypto primitives (our pure Lean implementations)
lean_lib Keccak
lean_lib Shake256
lean_lib Drbg

-- GF (Galois Field) arithmetic
lean_lib GF

-- Polynomial operations over GF
lean_lib Poly

-- Permutation and control bits
lean_lib Perm

-- McEliece implementation
lean_lib Mceliece

@[default_target]
lean_exe mceliece where
  root := `Main
