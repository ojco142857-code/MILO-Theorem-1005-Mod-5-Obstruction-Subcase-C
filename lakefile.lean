import Lake
open Lake DSL

package «Teorema1005ObstruccionMod5SubcasoC» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1005ObstruccionMod5SubcasoC» where
  roots := #[`Teorema1005ObstruccionMod5SubcasoC, `Teorema1005ObstruccionMod5SubcasoCVerificado]
