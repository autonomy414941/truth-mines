module

public import TruthMines.Results.VacuumCurvatureContinuation.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matrix entries controlled by the two frame bounds -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
namespace Frame

def cap (Λ : ℝ) := scale Λ + 4 * Λ^3

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem cap_pos (hl : 0 < Λ) : 0 < cap Λ :=
  add_pos (scale_pos hl) (by positivity)

theorem Data.coord_bound (h : Data g E R Λ) (hp : p ∈ cone R) (a i : Idx) :
    |E p a i| ≤ cap Λ :=
  (h.coord p hp a i).trans (le_add_of_nonneg_left (scale_pos h.positive).le)

theorem Data.dual_bound (h : Data g E R Λ) (hp : p ∈ cone R) (i : Idx) :
    ‖project g E p (e i)‖ ≤ cap Λ := by
  have hs := h.length_coord hp i
  rw [h.length hp] at hs
  have hl := h.positive
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 4*Λ^3))
  apply (pi_norm_le_iff_of_nonneg (scale_pos hl).le).mpr
  intro a
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (scale_pos hl).le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun j => (project g E p (e i) j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans hs

theorem Data.leg_bound (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) (i : Idx) :
    |legs E p x i| ≤ 4 * (‖x‖ * cap Λ) := by
  rw [legs,columns_apply]
  exact sum_abs4 fun a => bound_mul (coordinate_abs x a) (h.coord_bound hp a i)

theorem Data.obtain_bound (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) (i : Idx) :
    |x i| ≤ 4 * (‖project g E p x‖ * cap Λ) := by
  simpa only [h.restore hp] using h.leg_bound hp (project g E p x) i

theorem Data.eta_coord (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) (i : Idx) :
    ((g p).mulVec x) i = eta (project g E p (e i)) (project g E p x) := by
  rw [← inner_legs,h.restore hp]
  simp [inner,dotProduct]

theorem Data.g_bound (h : Data g E R Λ) (hp : p ∈ cone R) (i j : Idx) :
    |g p i j| ≤ 4 * cap Λ ^ 2 := by
  have he := h.eta_coord hp (e j) i
  simp only [Matrix.mulVec,dotProduct,e_at,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at he
  rw [he,sq]
  exact (eta_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (h.dual_bound hp i) (h.dual_bound hp j) (norm_nonneg _) (cap_pos h.positive).le)
    (by norm_num))

theorem Data.inv_bound (h : Data g E R Λ) (hp : p ∈ cone R) (i j : Idx) :
    |(g p)⁻¹ i j| ≤ 6 * cap Λ ^ 2 := by
  have hi := (lorentzOrthonormalFrame_props h.reg.vacuum.lorentzian (h.sub hp)
    (ortho h.frame hp)).2.2.1
  have he : (g p)⁻¹ i j + 2 * E p 0 i * E p 0 j = ∑ a, E p a i * E p a j :=
    congrFun (congrFun hi.symm i) j
  rw [eq_sub_of_add_eq he]
  have hu := sum_abs4 (fun a => bound_mul (h.coord_bound hp a i) (h.coord_bound hp a j))
  have hv := bound_mul (bound_mul (le_of_eq (abs_of_pos (by norm_num : (0:ℝ)<2)))
    (h.coord_bound hp 0 i)) (h.coord_bound hp 0 j)
  exact (abs_sub _ _).trans ((add_le_add hu hv).trans_eq (by ring))

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
