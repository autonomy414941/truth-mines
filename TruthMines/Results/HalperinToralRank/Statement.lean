module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TruthMines.Results.HalperinToralRank.Statement.CDGA

/-!
# Euler-Polynomial and Minimal-Sullivan Multigrading Obstructions for Halperin's Toral Rank Conjecture

Formal statements of:
1. `Claim.amesCaglieroCruzMultigradingDeficit`: negative resolution of the Ames–Cagliero–Cruz
   multigrading question (`arXiv:1208.6588v3`, Section 1) at `HalperinLie 5 15`.
2. `Claim.halperinLieInfiniteFamilyExponentialDeficit`: uniform infinite-family exponential deficit
   across all internal `ℤ^r`-multigradings along `(h ^ 2, 4 * h ^ 3 - h ^ 2)` (`h ≥ 3`).
3. `Claim.halperinSullivanCDGAMultigradingObstruction`: minimal-Sullivan exterior Poincaré CDGA
   properties, graded Euler–Poincaré cohomology Betti lower bound, and all-multigrading deficits
   at `(5, 15)` and along `(h ^ 2, 4 * h ^ 3 - h ^ 2)` (`h ≥ 3`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HalperinToralRank

namespace Claim

/-- Negative resolution of the Ames–Cagliero–Cruz multigrading question (`arXiv:1208.6588v3`,
Section 1): `HalperinLie 5 15` is an indecomposable, positively graded 3-step nilpotent rational
Lie algebra with `dim_ℚ Z(𝔤) = 1085` such that for *every* `r ≥ 0` and *every* internal Lie
`ℤ^r`-multigrading `G` of `HalperinLie 5 15`, the multivariable Laurent Euler polynomial
`eulerPoly G` has `ℓ₁` norm strictly smaller than `2 ^ dim_ℚ Z(𝔤)`. -/
def amesCaglieroCruzMultigradingDeficit : Prop :=
  LieModule.nilpotencyLength (HalperinLie 5 15) (HalperinLie 5 15) = 3 ∧
  (¬ ∃ I₁ I₂ : LieIdeal ℚ (HalperinLie 5 15), I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁ I₂) ∧
  IsLieMultigrading (naturalGrading 5 15) ∧
  (∀ α : Fin 1 → ℤ, naturalGrading 5 15 α ≠ ⊥ → 0 < α 0) ∧
  Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) = 1085 ∧
  ∀ (r : ℕ) (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie 5 15)) (hG : IsLieMultigrading G),
    laurentL1Norm (eulerPoly G hG.1) <
      2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))

/-- Uniform infinite-family exponential deficit for positively graded, indecomposable 3-step
nilpotent rational Lie algebras `HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)` (`h ≥ 3`): across *all*
integral `ℤ^r`-multigradings `G`, `‖eulerPoly G‖₁ ≤ exp(-(1 / 800) * z) * 2 ^ z` where
`z = dim_ℚ Z(𝔤)`. -/
def halperinLieInfiniteFamilyExponentialDeficit : Prop :=
  ∀ h : ℕ, 3 ≤ h →
    let s := h ^ 2
    let m := 4 * h ^ 3 - h ^ 2
    let z := Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m))
    LieModule.nilpotencyLength (HalperinLie s m) (HalperinLie s m) = 3 ∧
    (¬ ∃ I₁ I₂ : LieIdeal ℚ (HalperinLie s m), I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁ I₂) ∧
    IsLieMultigrading (naturalGrading s m) ∧
    (∀ α : Fin 1 → ℤ, naturalGrading s m α ≠ ⊥ → 0 < α 0) ∧
    ∀ (r : ℕ) (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie s m)) (hG : IsLieMultigrading G),
      (laurentL1Norm (eulerPoly G hG.1) : ℝ) ≤
        Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z

/-- Minimal-Sullivan exterior Poincaré CDGA multigrading obstruction: for every `(s, m)`,
`(HalperinCDGA s m, cdgaMul, cdgaDegSubmodule s m, cdgaDiff s m)` is a simply connected minimal
Sullivan rational exterior CDGA satisfying `d ∘ d = 0`, the graded Leibniz rule, Poincaré
coboundary trace vanishing and pairing nondegeneracy, and the graded Euler–Poincaré cohomology
Betti lower bound `‖cdgaEulerPoly G_C‖₁ ≤ dim_ℚ H*(C, d)` across all compatible `ℤ^r`-multigradings;
yet at `(5, 15)` (with `Odd (formalDim - dim_ℚ Z(𝔤))`) every compatible `ℤ^r`-multigrading has
`‖cdgaEulerPoly G_C‖₁ < 2 ^ dim_ℚ Z(𝔤)`, and along `(h ^ 2, 4 * h ^ 3 - h ^ 2)` (`h ≥ 3`, with
`Odd (formalDim - dim_ℚ Z(𝔤))` for all odd `h ≥ 3`) every compatible `ℤ^r`-multigrading satisfies
`‖cdgaEulerPoly G_C‖₁ ≤ exp(-(1 / 800) * z) * 2 ^ z`. -/
def halperinSullivanCDGAMultigradingObstruction : Prop :=
  (∀ s m : ℕ,
    (cdgaDiff s m).comp (cdgaDiff s m) = 0 ∧
    (∀ {p : ℕ} {x : HalperinCDGA s m},
      x ∈ cdgaDegSubmodule s m p → ∀ y : HalperinCDGA s m,
        cdgaDiff s m (cdgaMul x y) =
          cdgaMul (cdgaDiff s m x) y + ((-1 : ℚ) ^ p) • cdgaMul x (cdgaDiff s m y)) ∧
    (cdgaDegSubmodule s m 0 = Submodule.span ℚ {cdgaMonomial s m ∅} ∧
      cdgaDegSubmodule s m 1 = ⊥ ∧ cdgaDegSubmodule s m 2 = ⊥) ∧
    (∀ x ∈ wordFiltration s m 1, cdgaDiff s m x ∈ wordFiltration s m 2) ∧
    (∀ x : HalperinCDGA s m, topTrace s m (cdgaDiff s m x) = 0) ∧
    (∀ {x : HalperinCDGA s m}, x ≠ 0 → ∃ y : HalperinCDGA s m, topTrace s m (cdgaMul x y) ≠ 0) ∧
    IsCDGAMultigrading (naturalCDGAGrading s m) ∧
    ∀ (r : ℕ) (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
      (hG : IsCDGAMultigrading G_C),
      laurentL1Norm (cdgaEulerPoly G_C hG.1) ≤ Module.finrank ℚ (HalperinCohomology s m)) ∧
  (Odd (formalDim 5 15 - Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))) ∧
    ∀ (r : ℕ) (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA 5 15))
      (hG : IsCDGAMultigrading G_C),
      laurentL1Norm (cdgaEulerPoly G_C hG.1) <
        2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))) ∧
  (∀ h : ℕ, 3 ≤ h →
    let s := h ^ 2
    let m := 4 * h ^ 3 - h ^ 2
    let z := Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m))
    (Odd h → Odd (formalDim s m - z)) ∧
    ∀ (r : ℕ) (G_C : (Fin r → ℤ) → Submodule ℚ (HalperinCDGA s m))
      (hG : IsCDGAMultigrading G_C),
      (laurentL1Norm (cdgaEulerPoly G_C hG.1) : ℝ) ≤
        Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z)

end Claim

end TruthMines.Results.HalperinToralRank
