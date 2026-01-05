import Lake
open Lake DSL

package rc4 where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_exe rc4 where root := `RC4
