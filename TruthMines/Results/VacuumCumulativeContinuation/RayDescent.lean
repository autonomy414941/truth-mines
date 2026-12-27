module

public import TruthMines.Results.VacuumCumulativeContinuation.RayRegularization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One and two integrations along the same backward segment -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {a b r K B : ℝ} {f g h H : ℝ → ℝ}

namespace RayStep

theorem once (h : RayStep r K H f g) (hb : ∀ s ∈ Icc 0 r, rayFactor K H s ≤ B) :
    f 0 ≤ B * f r + B*K * ∫ s in (0:ℝ)..r, g s := by
  have h₁ := h.damp_limit (left_mem_Icc.mpr h.radius)
  have h₂ := h.damp_limit (right_mem_Icc.mpr h.radius)
  have h₃ : rayFactor K H 0 = 1 := by simp [rayFactor]
  rw [h₃,one_mul] at h₁
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (hb r (right_mem_Icc.mpr h.radius))
    (h.pos r (right_mem_Icc.mpr h.radius)).1) le_rfl)
  rw [← intervalIntegral.integral_const_mul]
  apply le_of_tendsto_of_tendsto h₁ (h₂.add tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine interval_loss h.radius (h.damp_cont ε) (h.next.const_mul _) ?_
  intro s hs
  obtain ⟨d,hd,hl⟩ := h.damp_derivative hs hε
  exact ⟨d,hd,(neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb s (Ioo_subset_Icc_self hs)) h.rate)
    (h.pos s (Ioo_subset_Icc_self hs)).2.1)).trans hl⟩

private theorem paired {v w d e A x s : ℝ} (hs : 0 ≤ s) (hk : 0 ≤ K) (hb : A ≤ B)
    (hh : 0 ≤ x) (hv : -(A*K*v) ≤ d) (hw : -(A*K*x) ≤ e)
    (hd : A*v ≤ w) : -(B*K^2*(s*x)) ≤ d + (K*1*w + K*s*e) := by
  linarith only [hv,mul_le_mul_of_nonneg_left hw (mul_nonneg hk hs),
    mul_le_mul_of_nonneg_left hd hk,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ K^2*(s*x) by positivity)]

theorem twice (h₁ : RayStep r K H f g) (h₂ : RayStep r K H g h)
    (hb : ∀ s ∈ Icc 0 r, rayFactor K H s ≤ B) :
    f 0 ≤ B * (f r + K*r*g r) + B*K^2 * ∫ s in (0:ℝ)..r, s*h s := by
  have hr := h₁.radius
  have h₀ := h₁.damp_limit (left_mem_Icc.mpr hr)
  have he := (h₁.damp_limit (right_mem_Icc.mpr hr)).add
    ((h₂.damp_limit (right_mem_Icc.mpr hr)).const_mul (K*r))
  rw [show rayFactor K H 0 = 1 by simp [rayFactor],one_mul] at h₀
  have hp := h₁.pos r (right_mem_Icc.mpr hr)
  have hk := h₁.rate
  have hle : rayFactor K H r * f r + K*r*(rayFactor K H r * g r) ≤ B*(f r + K*r*g r) := by
    rw [show rayFactor K H r * f r + K*r*(rayFactor K H r * g r) =
      rayFactor K H r * (f r + K*r*g r) by ring]
    exact mul_le_mul_of_nonneg_right (hb _ (right_mem_Icc.mpr hr))
      (add_nonneg hp.1 (mul_nonneg (mul_nonneg hk hr) hp.2.1))
  refine le_trans ?_ (add_le_add hle le_rfl)
  rw [← intervalIntegral.integral_const_mul]
  apply le_of_tendsto_of_tendsto h₀ (he.add tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc : ContinuousOn (fun s => damp K H f ε s + K*s*damp K H g ε s) (Icc 0 r) :=
    (h₁.damp_cont ε).add ((continuousOn_id.const_mul K).mul (h₂.damp_cont ε))
  have hd : ContinuousOn (fun s => B*K^2*(s*h s)) (Icc 0 r) :=
    (continuousOn_id.mul h₂.next).const_mul _
  have hi := interval_loss hr hc hd (fun s hs => by
    obtain ⟨d,hd,hl⟩ := h₁.damp_derivative hs hε
    obtain ⟨e,he,hm⟩ := h₂.damp_derivative hs hε
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨_,hd.add (((hasDerivAt_id' s).const_mul K).mul he),?_⟩
    refine paired hs.1.le hk (hb _ hs') (h₂.pos s hs').2.1 hl hm ?_
    exact mul_le_mul_of_nonneg_left
      ((Real.sqrt_sq (h₂.pos s hs').1).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (le_of_lt hε)))) (Real.exp_pos _).le)
  simpa only [mul_zero,zero_mul,add_zero] using hi

end RayStep

end TruthMines.Results.VacuumCumulativeContinuation
