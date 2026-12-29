module

public import TruthMines.Results.VacuumCumulativeContinuation.TrialOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Absorption of a Volterra estimate with a strictly lower growth exponent -/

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

variable {R α : ℝ} {F : ℝ → ℝ}

theorem Relative.scale (hf : Relative R F α f) (hc : 0 ≤ B) :
    Relative R F α (fun t => B*f t) := by
  obtain ⟨A,_,ha⟩ := hf
  refine relative_bound (C := B*A) fun m hm t ht h => ?_
  exact (mul_le_mul_of_nonneg_left (ha m hm t ht h) hc).trans_eq (by ring)

theorem Relative.integrate (hR : 0 < R) (hf : Relative R F (-229/200) f)
    (hc : ∀ t ∈ times R, ContinuousOn f (Icc (-R) t)) :
    Relative R F (-29/200) (fun t => ∫ u in (-R)..t, f u) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine relative_bound (C := A*100) fun m hm t ht h => ?_
  have hk : ContinuousOn (fun u => m * (A * (-u)^(-229/200:ℝ))) (Icc (-R) t) :=
    ((order_cont ht _).const_mul A).const_mul m
  have he := intervalIntegral.integral_mono_on ht.1
    ((hc t ht).intervalIntegrable_of_Icc ht.1 (μ := volume)) (hk.intervalIntegrable_of_Icc ht.1)
    (fun u hu => ha m hm u (in_past ht hu) (h.earlier hu.2))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  have hi := neg_time_rpow_integral_le hR ht.1 ht.2 (β := -229/200) (by norm_num)
  norm_num at hi
  simp only [← neg_div] at hi
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hm))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (zero_le_one.trans hA)

private theorem unscale {a t m : ℝ} (ht : t < 0) :
    a * (-t)^(1/2:ℝ) ≤ m ↔ a ≤ m * (-t)^(-1/2:ℝ) := by
  have hp := neg_pos.mpr ht
  rw [neg_div,Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]

theorem Relative.contract (hR : 0 < R) (hα : -1/2 < α)
    (hf : Relative R F α F) (hc : ∀ t ∈ times R, ContinuousOn F (Icc (-R) t)) :
    OrderBound R (-1/2) F := by
  obtain ⟨A,hA,ha⟩ := hf
  have h := (order_power R (α+1/2)).scale (zero_le_one.trans hA)
  obtain ⟨b,hb,hb'⟩ := h.late hR (by linarith) (by norm_num : (0:ℝ) < 1/2)
  let Y (t : ℝ) := F t * (-t)^(1/2:ℝ)
  have hy (t : ℝ) (ht : t ∈ times R) : ContinuousOn Y (Icc (-R) t) :=
    (hc t ht).mul (order_cont ht _)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy b hb)
  let m := max 1 (D+1)
  have hm : 1 ≤ m := le_max_left _ _
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hi (s : ℝ) (hs : s ∈ Icc (-R) b) : Y s - m < 0 := by
    have h₁ : Y s ≤ D := (le_abs_self _).trans (hD s hs)
    have h₂ : D+1 ≤ m := le_max_right _ _
    linarith
  refine ⟨m,hm,fun t ht => (unscale ht.2).mp ?_⟩
  rcases le_total t b with htb|hbt
  · exact (sub_neg.mp (hi t ⟨ht.1,htb⟩)).le
  apply le_of_lt
  apply sub_neg.mp
  refine no_contact (F := fun s => Y s - m) hb.1 hbt ((hy t ht).sub continuousOn_const) hi ?_
  intro s hs htrial
  have hs' : s ∈ times R := ⟨hb.1.trans hs.1,hs.2.trans_lt ht.2⟩
  have hh : Trial R F m s :=
    fun u hu => (unscale (in_past hs' hu).2).mp (sub_nonpos.mp (htrial u hu))
  have he := ha m hm s hs' hh
  have h₀ := hb' s ⟨hs.1,hs'.2⟩
  rw [Real.rpow_add (neg_pos.mpr hs'.2)] at h₀
  apply sub_neg.mpr
  have h₁ := mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (neg_nonneg.mpr hs'.2.le) (1/2))
  unfold Y
  linarith only [h₁,mul_le_mul_of_nonneg_left h₀ hp.le,hp]

end TruthMines.Results.VacuumCumulativeContinuation
