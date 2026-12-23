import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Integration by parts against a divergence-free field
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup

theorem plane_eq (v : Plane) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

theorem apply_eq_sum (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = ∑ i : Fin 2, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [plane_eq v]
  simp [Fin.sum_univ_two]

/-- `∫ χ (w·∇F) = -∫ F (w·∇χ)` for divergence-free `w` and compactly supported `χ`. -/
theorem integral_cutoff_mul_fderiv {χ F : Plane → ℝ} {w : Plane → Plane}
    (hχ : ContDiff ℝ 1 χ) (hχs : HasCompactSupport χ) (hF : ContDiff ℝ 1 F)
    (hw : ContDiff ℝ 1 w) (hdiv : ∀ x, divergence w x = 0) :
    ∫ x, χ x * fderiv ℝ F x (w x) = -∫ x, F x * fderiv ℝ χ x (w x) := by
  have hwi : ∀ i, ContDiff ℝ 1 (fun x => w x i) := fun i => contDiff_euclidean.mp hw i
  have hprod : ∀ i, ContDiff ℝ 1 (fun x => χ x * w x i) := fun i => hχ.mul (hwi i)
  have hsupp : ∀ i, HasCompactSupport (fun x => χ x * w x i) := fun i => hχs.mul_right
  have hdF : ∀ v : Plane, Continuous (fun x => fderiv ℝ F x v) := fun v =>
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdP : ∀ i, ∀ v : Plane, Continuous (fun x => fderiv ℝ (fun y => χ y * w y i) x v) :=
    fun i v => ((hprod i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdPs : ∀ i, ∀ v : Plane,
      HasCompactSupport (fun x => fderiv ℝ (fun y => χ y * w y i) x v) := fun i v =>
    ((hsupp i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : Plane →L[ℝ] ℝ => L v) (by simp)
  have hI1 : ∀ i, Integrable
      (fun x => (χ x * w x i) * fderiv ℝ F x (EuclideanSpace.single i 1)) := fun i =>
    ((hprod i).continuous.mul (hdF _)).integrable_of_hasCompactSupport (hsupp i).mul_right
  have hI2 : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => χ y * w y i) x (EuclideanSpace.single i 1) * F x) := fun i =>
    ((hdP i _).mul hF.continuous).integrable_of_hasCompactSupport (hdPs i _).mul_right
  have hI3 : ∀ i, Integrable (fun x => (χ x * w x i) * F x) := fun i =>
    ((hprod i).continuous.mul hF.continuous).integrable_of_hasCompactSupport (hsupp i).mul_right
  have key : ∀ i, ∫ x, (χ x * w x i) * fderiv ℝ F x (EuclideanSpace.single i 1) =
      -∫ x, fderiv ℝ (fun y => χ y * w y i) x (EuclideanSpace.single i 1) * F x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI2 i) (hI1 i) (hI3 i)
      (fun x _ => ((hprod i).differentiable one_ne_zero) x)
      (fun x _ => (hF.differentiable one_ne_zero) x)
  have hL : ∫ x, χ x * fderiv ℝ F x (w x) =
      ∑ i : Fin 2, ∫ x, (χ x * w x i) * fderiv ℝ F x (EuclideanSpace.single i 1) := by
    rw [← integral_finsetSum _ fun i _ => hI1 i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [apply_eq_sum (fderiv ℝ F x) (w x), Finset.mul_sum, mul_assoc]
  rw [hL, Finset.sum_congr rfl fun i _ => key i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => hI2 i]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : ∀ i, fderiv ℝ (fun y => χ y * w y i) x (EuclideanSpace.single i 1) =
      χ x * (fderiv ℝ w x (EuclideanSpace.single i 1)) i +
        w x i * fderiv ℝ χ x (EuclideanSpace.single i 1) := by
    intro i
    have h1 := (hχ.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (hw.differentiable one_ne_zero x).hasFDerivAt
    have h3 : HasFDerivAt (fun y => w y i)
        ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ w x)) x :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp x h2
    have h4 : HasFDerivAt (fun y => χ y * w y i) _ x := h1.mul h3
    rw [h4.fderiv]
    simp
  have hdv := hdiv x
  simp only [divergence, Fin.sum_univ_two] at hdv
  simp only [hd, Fin.sum_univ_two, apply_eq_sum (fderiv ℝ χ x) (w x)]
  linear_combination (χ x * F x) * hdv

end TruthMines.BoussinesqPlaneBlowup
