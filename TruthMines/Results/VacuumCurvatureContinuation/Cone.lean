module

public import TruthMines.Results.VacuumCurvatureContinuation.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiation up to the closed faces of the cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

def spatialMap : V →L[ℝ] Space := LinearMap.toContinuousLinearMap {
  toFun := space
  map_add' := fun _ _ => by ext; rfl
  map_smul' := fun _ _ => by ext; rfl }

@[simp] theorem spatialMap_apply (v : V) : spatialMap v = space v := rfl

theorem cone_convex (R : ℝ) : Convex ℝ (cone R) := by
  intro p hp q hq a b ha hb hab
  have h1 : (a • p + b • q) 0 = a * p 0 + b * q 0 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [h1,← one_mul (-R),← hab,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
  · rw [h1]
    by_cases h : a = 0
    · rw [h,zero_mul,zero_add,show b = 1 by linarith,one_mul]
      exact hq.2.1
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne ha (Ne.symm h)) hp.2.1)
      (mul_nonpos_of_nonneg_of_nonpos hb hq.2.1.le)
  rw [← spatialMap_apply,map_add,map_smul,map_smul,h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    spatialMap_apply,spatialMap_apply]
  linarith [mul_le_mul_of_nonneg_left hp.2.2 ha,mul_le_mul_of_nonneg_left hq.2.2 hb]

theorem cone_unique {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (cone R) := by
  refine uniqueDiffOn_convex (cone_convex R) ⟨event (-R/2) 0, mem_interior_iff_mem_nhds.mpr ?_⟩
  have ht : Continuous (fun p : V => p 0) := (EuclideanSpace.proj 0).continuous
  have hs : Continuous (fun p : V => ‖space p‖) := spatialMap.continuous.norm
  have h : ∀ᶠ p in 𝓝 (event (-R/2) 0), -R < p 0 :=
    (ht.continuousAt.eventually (lt_mem_nhds (by simp; linarith : -R < event (-R/2) 0 0)))
  have h' : ∀ᶠ p in 𝓝 (event (-R/2) 0), ‖space p‖ < -p 0 :=
    (isOpen_lt hs ht.neg).mem_nhds (by simp; linarith)
  filter_upwards [h,h'] with p hp hq
  exact ⟨hp.le,by linarith [norm_nonneg (space p)],hq.le⟩

theorem cone_deriv {R : ℝ} (hR : 0 < R) {p : V} (hp : p ∈ cone R)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : V → Y} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (he : EqOn f g (cone R)) : fderiv ℝ f p = fderiv ℝ g p :=
  cone_unique hR p hp |>.eq hf.hasFDerivAt.hasFDerivWithinAt
    (hg.hasFDerivAt.hasFDerivWithinAt.congr he (he hp))

end TruthMines.Results.VacuumCurvatureContinuation
