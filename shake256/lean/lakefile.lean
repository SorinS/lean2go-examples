import Lake
open Lake DSL

package shake256 where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Keccak
lean_lib Shake256
lean_lib Drbg

@[default_target]
lean_exe shake256 where
  root := `Main
