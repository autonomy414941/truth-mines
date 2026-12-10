import TruthMines.Frontier
import TruthMines.HalperinToralRank.SullivanMultigrading

/-!
# Euler-Polynomial and Minimal-Sullivan Multigrading Obstructions for Halperin's Toral Rank Conjecture
-/

set_option autoImplicit false

namespace TruthMines.HalperinToralRank

/-- Negative resolution of the Ames–Cagliero–Cruz multigrading question (`arXiv:1208.6588v3`,
Section 1): `HalperinLie 5 15` is an indecomposable, positively graded 3-step nilpotent rational
Lie algebra with `dim_ℚ Z(𝔤) = 1085` such that for *every* `r ≥ 0` and *every* internal Lie
`ℤ^r`-multigrading `G` of `HalperinLie 5 15`, the multivariable Laurent Euler polynomial
`eulerPoly G` has `ℓ₁` norm strictly smaller than `2 ^ dim_ℚ Z(𝔤)`. -/
@[open_question, search_keys "Ames Cagliero Cruz" "Deninger Singhof" "toral rank conjecture" "nilpotent Lie algebra Euler polynomial"]
def AmesCaglieroCruzMultigradingDeficit : Prop :=
  LieModule.nilpotencyLength (HalperinLie 5 15) (HalperinLie 5 15) = 3 ∧
  (¬ ∃ I₁ I₂ : LieIdeal ℚ (HalperinLie 5 15), I₁ ≠ ⊥ ∧ I₂ ≠ ⊥ ∧ IsCompl I₁ I₂) ∧
  IsLieMultigrading (naturalGrading 5 15) ∧
  (∀ α : Fin 1 → ℤ, naturalGrading 5 15 α ≠ ⊥ → 0 < α 0) ∧
  Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) = 1085 ∧
  ∀ (r : ℕ) (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie 5 15)) (hG : IsLieMultigrading G),
    laurentL1Norm (eulerPoly G hG.1) <
      2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))

theorem amesCaglieroCruzMultigradingDeficit_proved :
    AmesCaglieroCruzMultigradingDeficit := by
  refine ⟨HalperinLie.nilpotencyLength_eq_three (by decide) (by decide),
    HalperinLie.indecomposable (by decide) (by decide),
    naturalGrading_isLieMultigrading 5 15,
    fun _ h => naturalGrading_pos h,
    finrank_center_five_fifteen,
    fun _ G hG => lieMultigrading_deficit_five_fifteen G hG⟩

/-- Uniform infinite-family exponential deficit for positively graded, indecomposable 3-step
nilpotent rational Lie algebras `HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)` (`h ≥ 3`): across *all*
integral `ℤ^r`-multigradings `G`, `‖eulerPoly G‖₁ ≤ exp(-(1 / 800) * z) * 2 ^ z` where
`z = dim_ℚ Z(𝔤)`. -/
@[open_question, search_keys "Halperin toral rank conjecture" "Deninger Singhof Euler polynomial" "3-step nilpotent Lie algebra multigrading"]
def HalperinLieInfiniteFamilyExponentialDeficit : Prop :=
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

theorem halperinLieInfiniteFamilyExponentialDeficit_proved :
    HalperinLieInfiniteFamilyExponentialDeficit := by
  intro h hh
  have hhyp := family_hypotheses (show 2 ≤ h by omega)
  refine ⟨HalperinLie.nilpotencyLength_eq_three hhyp.1 hhyp.2,
    HalperinLie.indecomposable hhyp.1 hhyp.2,
    naturalGrading_isLieMultigrading _ _,
    fun _ hne => naturalGrading_pos hne,
    fun _ G hG => infinite_family_lieMultigrading_exponential_deficit hh G hG⟩

/-- Minimal-Sullivan exterior Poincaré CDGA multigrading obstruction: for every `(s, m)`,
`(HalperinCDGA s m, cdgaMul, cdgaDegSubmodule s m, cdgaDiff s m)` is a simply connected minimal
Sullivan rational exterior CDGA satisfying `d ∘ d = 0`, the graded Leibniz rule, Poincaré
coboundary trace vanishing and pairing nondegeneracy, and the graded Euler–Poincaré cohomology
Betti lower bound `‖cdgaEulerPoly G_C‖₁ ≤ dim_ℚ H*(C, d)` across all compatible `ℤ^r`-multigradings;
yet at `(5, 15)` (with `Odd (formalDim - dim_ℚ Z(𝔤))`) every compatible `ℤ^r`-multigrading has
`‖cdgaEulerPoly G_C‖₁ < 2 ^ dim_ℚ Z(𝔤)`, and along `(h ^ 2, 4 * h ^ 3 - h ^ 2)` (`h ≥ 3`, with
`Odd (formalDim - dim_ℚ Z(𝔤))` for all odd `h ≥ 3`) every compatible `ℤ^r`-multigrading satisfies
`‖cdgaEulerPoly G_C‖₁ ≤ exp(-(1 / 800) * z) * 2 ^ z`. -/
@[open_question, search_keys "Halperin toral rank conjecture" "minimal Sullivan algebra multigrading" "Amann Zoller" "graded Euler-Poincare obstruction"]
def HalperinSullivanCDGAMultigradingObstruction : Prop :=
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

theorem halperinSullivanCDGAMultigradingObstruction_proved :
    HalperinSullivanCDGAMultigradingObstruction := by
  refine ⟨fun s m => ⟨cdgaDiff_comp_cdgaDiff s m,
      fun hx y => cdgaDiff_mul hx y,
      cdgaDeg_simply_connected s m,
      fun _ hx => cdgaDiff_mem_wordFiltration hx,
      topTrace_cdgaDiff_eq_zero s m,
      fun hx => poincarePairing_nondegenerate s m hx,
      naturalCDGAGrading_isCDGAMultigrading s m,
      fun _ G_C hG => cdgaEulerPoly_norm_le_finrank_cohomology G_C hG⟩,
    ⟨odd_formalDim_sub_center_five_fifteen.2,
      fun _ G_C hG => cdgaMultigrading_deficit_five_fifteen G_C hG⟩,
    fun h hh => ⟨fun hodd => odd_formalDim_sub_center_infinite_family hh hodd,
      fun _ G_C hG => infinite_family_cdgaMultigrading_exponential_deficit hh G_C hG⟩⟩

end TruthMines.HalperinToralRank
