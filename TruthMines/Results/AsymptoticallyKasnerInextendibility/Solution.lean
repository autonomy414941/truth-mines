module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement
import TruthMines.Results.AsymptoticallyKasnerInextendibility.SliceLengthObstruction
import TruthMines.Results.AsymptoticallyKasnerInextendibility.InhomogeneousKasnerVacuum

/-!
# Solution — Local and Global `C⁰`-Inextendibility of Inhomogeneous Asymptotically Kasner-Like and Fournodavlos–Luk Spacetimes

Assembles all five conjuncts of `Claim.asymptotically_kasner_c0_inextendibility`:
1. Local `C⁰` crushing-boundary emptiness (`kasnerCrushingFutureBoundary4_eq_empty`).
2. Global future `C⁰`-inextendibility (`not_isFutureC0Extendible4_of_globalAsymptoticallyKasner`).
3. Direct local and global future/past specialization to `FournodavlosLukCollar4`
   (`fournodavlosLuk_c0_inextendibility`).
4. Inhomogeneous-exponent polarized Gowdy 4D pure Einstein vacuum (`Ric(g) = 0`) witness with
   non-special Lorentz holonomy (`exists_inhomogeneous_kasner_vacuum_witness`).
5. Non-diagonal 4D pure Einstein vacuum (`Ric(g) = 0`) witness inhabiting
   `IsGlobalFournodavlosLukSpacetime4` (`exists_fournodavlosLuk_vacuum_witness`).
-/

set_option autoImplicit false

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

/-- Headline theorem proving `Claim.asymptotically_kasner_c0_inextendibility`. -/
public theorem asymptotically_kasner_c0_inextendibility :
    Claim.asymptotically_kasner_c0_inextendibility :=
  ⟨fun _ _ _ _ _ g T C _ _ _ _ _ _ g_ext ι h_ext =>
     kasnerCrushingFutureBoundary4_eq_empty g T C g_ext ι h_ext,
   fun _ _ _ _ _ g T C hglob =>
     not_isFutureC0Extendible4_of_globalAsymptoticallyKasner g T C hglob,
   fun _ _ _ _ _ g F =>
     fournodavlosLuk_c0_inextendibility g F,
   exists_inhomogeneous_kasner_vacuum_witness,
   exists_fournodavlosLuk_vacuum_witness⟩

end TruthMines.Results.AsymptoticallyKasnerInextendibility
