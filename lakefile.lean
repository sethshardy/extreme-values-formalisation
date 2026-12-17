import Lake
open Lake DSL

package hardyNearZeros where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0"

@[default_target]
lean_lib HardyNearZeros where
  globs := #[.one `HardyNearZeros, .submodules `HardyNearZeros]

@[default_target]
lean_lib HardySupport where
  globs := #[.submodules `HardySupport]
