module

public import TruthMines.Results.VacuumPastContinuation.JacobianRange
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Injection and coverage along each spatial ray -/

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
namespace Travel

variable {O : Optics} {S : Stage O} {G : Guard S} {x y v : Space} {s t r u : ℝ}

open Real

variable {p : ℝ × Space}

namespace Margin
variable (W : Margin G)

def length (s : ℝ) (v : Space) (r : ℝ) := r * W.scale (s,r • v)

theorem length_d (hs : 0 < s) (hr : ‖r • v‖ < S.span) :
    HasDerivAt (W.length s v)
      (W.scale (s,r • v) + fderiv ℝ W.scale (s,r • v) (0,r • v)) r := by
  have hp : HasDerivAt (fun u : ℝ => (s,u • v)) (0,v) r :=
    HasDerivAt.prodMk (hasDerivAt_const r s) (show HasDerivAt (fun u : ℝ => u • v) v r by
      simpa using (hasDerivAt_id' r).smul_const v)
  have hd := ((W.scale_smooth (p := (s,r • v)) hs hr).differentiableAt (by simp)).hasFDerivAt
  have hh := (hasDerivAt_id' r).mul (hd.comp_hasDerivAt r hp)
  rw [show ((0:ℝ),r • v) = r • ((0:ℝ),v) from Prod.ext (by simp) rfl,map_smul,smul_eq_mul]
  rw [one_mul] at hh
  exact hh

theorem length_mono (hs : 0 < s) (v : Space) :
    StrictMonoOn (W.length s v) {r | ‖r • v‖ < S.span} := by
  have hv : Convex ℝ {r : ℝ | ‖r • v‖ < S.span} := by
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have he : {r : ℝ | ‖r • v‖ < S.span} = L ⁻¹' Metric.ball 0 S.span := by
      ext r
      rw [mem_preimage,Metric.mem_ball,dist_zero_right]
      rfl
    rw [he]
    exact (convex_ball (0:Space) S.span).linear_preimage L.toLinearMap
  refine strictMonoOn_of_deriv_pos hv (fun r hr => (W.length_d hs hr).continuousAt.continuousWithinAt)
    (fun r hr => ?_)
  have hm : ‖r • v‖ < S.span := interior_subset (s := {r : ℝ | ‖r • v‖ < S.span}) hr
  rw [(W.length_d hs hm).deriv]
  exact S.base_pos.trans_le (W.radial (p := (s,r • v)) hs hm)

theorem unique (hs : 0 < s) (hx : ‖x‖ < S.span) (hv : W.project (s,x) = v) :
    ‖(W.scale (s,x))⁻¹ • v‖ < S.span ∧ W.length s v (W.scale (s,x))⁻¹ = 1 ∧
      (W.scale (s,x))⁻¹ • v = x := by
  have hz := (W.scale_pos (p := (s,x)) hs hx).ne'
  have he : (W.scale (s,x))⁻¹ • v = x := by
    rw [← hv,project,inv_smul_smul₀ hz]
  exact ⟨by rw [he]; exact hx,by rw [length,he,inv_mul_cancel₀ hz],he⟩

theorem project_inj (hs : 0 < s) (hx : ‖x‖ < S.span) (hy : ‖y‖ < S.span)
    (he : W.project (s,x) = W.project (s,y)) : x = y := by
  obtain ⟨h₁,h₂,h₃⟩ := W.unique hs hx he
  obtain ⟨h₄,h₅,h₆⟩ := W.unique hs hy (v := W.project (s,y)) rfl
  have h := (W.length_mono hs _).injOn h₁ h₄ (h₂.trans h₅.symm)
  rw [h] at h₃
  exact h₃.symm.trans h₆

theorem project_cover (hs : 0 < s) (hv : ‖v‖ < S.base*S.span) :
    ∃ x : Space, ‖x‖ < S.span ∧ W.project (s,x) = v := by
  have hp := S.base_pos
  have h₁ (r) (hr : r ∈ Icc (0 : ℝ) S.base⁻¹) : ‖r • v‖ < S.span := by
    rw [norm_smul,Real.norm_of_nonneg hr.1]
    refine (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)).trans_lt ?_
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀' hp).mpr hv
  have h₀ : 0 ≤ S.base⁻¹ := by positivity
  have hf : ContinuousOn (W.length s v) (Icc (0 : ℝ) S.base⁻¹) :=
    fun _ hr => (W.length_d hs (h₁ _ hr)).continuousAt.continuousWithinAt
  have hu : 1 ≤ W.length s v S.base⁻¹ := by
    unfold length
    rw [← div_eq_inv_mul,le_div_iff₀' hp,mul_one]
    exact (W.scale_range (p := (s,S.base⁻¹ • v)) hs (h₁ _ (right_mem_Icc.mpr h₀))).1
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc h₀ hf
    (show (1:ℝ) ∈ Icc (W.length s v 0) (W.length s v S.base⁻¹) from ⟨by simp [length],hu⟩)
  refine ⟨_,h₁ r hr,?_⟩
  unfold length at he
  change W.scale (s,r • v) • (r • v) = v
  rw [smul_smul,mul_comm,he,one_smul]

end Margin

end Travel

end TruthMines.Results.VacuumPastContinuation
