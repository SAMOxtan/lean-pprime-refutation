import Lake
open Lake DSL

package «pprime» where
  version := "0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.20.0"

lean_lib PPrime where
  roots := #[`PPrime]
