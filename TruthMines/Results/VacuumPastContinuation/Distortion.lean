module

public import TruthMines.Results.VacuumPastContinuation.Logarithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform comparison of the positive metric with the fixed coordinate norm -/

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

def Pinch (m : Mat) (K : ℝ) :=
  ∀ v : V, ‖v‖^2 ≤ K * sizeSq m v ∧ sizeSq m v ≤ K * ‖v‖^2

theorem Block.pinch {m : Mat} (h : Block m) {L : ℝ}
    (hb : ∀ v ∈ unit, |height m v| ≤ L) : Pinch m (Real.exp L) := by
  intro x
  by_cases hx : x = 0
  · simp [hx,size_zero]
  obtain ⟨v,hv,r,hr,rfl⟩ := unit_factor hx
  have hg := h.definite (unit_ne hv)
  have hl : (Real.exp L)⁻¹ ≤ sizeSq m v := by
    rw [← Real.exp_neg,← Real.le_log_iff_exp_le hg]
    exact (abs_le.mp (hb v hv)).1
  have hu := (Real.log_le_iff_le_exp hg).mp (abs_le.mp (hb v hv)).2
  rw [size_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp hv,mul_one]
  constructor
  · rw [mul_comm (r^2),← mul_assoc,mul_comm (Real.exp L)]
    exact le_mul_of_one_le_left (sq_nonneg _) ((inv_le_iff_one_le_mul₀ (Real.exp_pos L)).mp hl)
  rw [mul_comm (Real.exp L)]
  exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

theorem Pinch.clock {m : Mat} {K : ℝ} (p : Pinch m K) (h : Block m) :
    1 ≤ K * (-m 0 0) ∧ -m 0 0 ≤ K := by
  simpa [norm_event,h.clock] using p (event 1 0)

theorem Pinch.spatial {m : Mat} {K : ℝ} (p : Pinch m K) (x : Space) :
    ‖x‖^2 ≤ K * lengthSq m x ∧ lengthSq m x ≤ K * ‖x‖^2 := by
  simpa [norm_event,spatial_size] using p (event 0 x)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.heights :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ labels c D t, ∀ v ∈ unit,
      |height (form P c.symm (event (-t) x)) v| ≤ L := by
  let f (p : Space × V) := (event (-1) p.1,p.2)
  have hf : Continuous f := by simp only [f,event_sum]; fun_prop
  let g (p : V × V) := height (form P c.symm p.1) p.2
  have hc : ContinuousOn (g ∘ f) (closure (labels c D 1) ×ˢ unit) := by
    intro p hp
    have h : ContinuousAt g (f p) := B.height_cont
      (q := event (-1) p.1) (by simp) hp.2
    exact (h.comp hf.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := (B.first.prod unit_compact).exists_bound_of_continuousOn hc
  refine ⟨max 0 (M + ∫ t in (0 : ℝ)..1, A t), le_max_left _ _,?_⟩
  intro t ht x hx v hv
  apply le_max_of_le_right
  have hm := hM (x,v) ⟨subset_closure (B.vertical ht.1 ht.2 hx),hv⟩
  simp only [Real.norm_eq_abs,Function.comp_apply,g,f] at hm
  have hl := B.log_bound ht hx hv
  rw [abs_sub_comm] at hl
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hl)).trans
    (add_le_add_left hm _)

end Geometry

end TruthMines.Results.VacuumPastContinuation
