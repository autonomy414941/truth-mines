module

public import TruthMines.Results.VacuumPastContinuation.Speed
public import TruthMines.Results.VacuumCurvatureContinuation.LightMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinate derivatives from diagonal tests on the metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

open TruthMines.Results.VacuumCurvatureContinuation.Radial

theorem basis_pair (m : Mat) (i j : Idx) :
    quad m (Frame.d i+Frame.d j) = m i i + m i j + m j i + m j j := by
  change formAt m (Frame.d i + Frame.d j) (Frame.d i + Frame.d j) = _
  simp only [formAt,map_add,Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  have h := Model.entry m
  unfold formAt at h
  rw [h,h,h,h]
  ring

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.polarize {q : V} (hq : q 0 < 0) (a i j : Idx) :
    let g := form P c.symm
    2 * pderivE4 a (fun y => g y i j) q =
      rate g q (Frame.d a) (Frame.d i + Frame.d j) -
        rate g q (Frame.d a) (Frame.d i) - rate g q (Frame.d a) (Frame.d j) := by
  intro g
  have h (v : V) : DifferentiableAt ℝ (fun y => quad (g y) v) q :=
    (H.quad_smooth contDiffAt_id hq contDiffAt_const).differentiableAt (by simp)
  have he : (fun y => 2 * g y i j) =ᶠ[𝓝 q]
      (fun y => quad (g y) (Frame.d i+Frame.d j) - quad (g y) (Frame.d i) -
        quad (g y) (Frame.d j)) := by
    filter_upwards [c.open_target.mem_nhds (H.target.mpr hq)] with y hy
    have hh (k : Idx) : quad (g y) (Frame.d k) = g y k k := Model.entry _ _ _
    rw [basis_pair,hh,hh,(show (g y).IsSymm from H.einstein.lorentzian.symm y hy).apply i j]
    ring
  have hd : DifferentiableAt ℝ (fun y => g y i j) q :=
    (H.regular hq i j).differentiableAt (by simp)
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_const_mul hd,fderiv_fun_sub ((h _).fun_sub (h _)) (h _),fderiv_fun_sub (h _) (h _)] at hf
  exact DFunLike.congr_fun hf (Frame.d a)

theorem Slice.component {q : V} {K A : ℝ} (hq : q 0 < 0) (hk : 1 ≤ K)
    (hp : Pinch (form P c.symm q) K) (hA : 0 ≤ A) (hv : variationLe (form P c.symm) q A)
    (a i j : Idx) :
    |pderivE4 a (fun y => form P c.symm y i j) q| ≤ 3 * (K^2 * A) := by
  have h (v : V) := raw hk (H.block hq) hp hA hv (Frame.d a) v
  simp only [d_len,mul_one] at h
  have hu : ‖Frame.d i+Frame.d j‖ ≤ 2 := by simpa [one_add_one_eq_two] using norm_add_le (Frame.d i) (Frame.d j)
  have hh := (h (Frame.d i+Frame.d j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity))
  have he := H.polarize hq a i j
  have ha := h (Frame.d i)
  have hb := h (Frame.d j)
  simp only [d_len,one_pow,mul_one] at ha hb
  dsimp only at he
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2])

end Geometry

end TruthMines.Results.VacuumPastContinuation
