module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Central


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Metric

lemma low_control :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      ‖low n k - flatCov (direction k)‖ ≤ C * ‖k‖ := by
  obtain ⟨C,hC,H⟩ := central_bounds
  obtain ⟨D,hD,G⟩ := wave_bounds
  let B := ‖baseWire‖ + D*(2*π) + C
  obtain ⟨K,hK,_,hL⟩ := compact_bounds (f := fun x : Parameters => sandwich x.1 x.2)
    (isCompact_closedBall (0 : Parameters) B) (by intros; fun_prop)
  refine ⟨K*(D+C),by positivity,fun n hn k hk h0 => ?_⟩
  have hb := H n hn k hk h0
  have he := G n hn k hk
  have h₁ : (wave n k 0,centerA n k) ∈ closedBall (0 : Parameters) B := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    have h : ‖wave n k 0‖ ≤ ‖wave n k 0 - baseWire‖ + ‖baseWire‖ :=
      norm_le_norm_sub_add _ _
    refine max_le ?_ (hb.1.trans (le_add_of_nonneg_left (by positivity)))
    unfold B
    linarith [mul_le_mul_of_nonneg_left (norm_zone hk) hD.le]
  have h₂ : (baseWire,flatCov (direction k)) ∈ closedBall (0 : Parameters) B := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    unfold B
    refine max_le (by linarith [show 0 < D*(2*π) by positivity])
      (hb.2.1.trans (le_add_of_nonneg_left (by positivity)))
  have h := hL _ h₁ _ h₂
  rw [sandwich_base, Prod.mk_sub_mk, Prod.norm_def] at h
  rw [mul_assoc, add_mul]
  exact h.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_le_of_nonneg he (by positivity))
      (le_add_of_nonneg_of_le (by positivity) hb.2.2.2.2.1)) hK.le)

lemma part_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖gPart n • eye‖ ≤ C := by
  have h : Tendsto (fun n => gPart n • eye) atTop (𝓝 (gLimit • eye)) :=
    gPart_lim.smul tendsto_const_nhds
  exact limit_bound h

lemma high_control :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone,
      ‖high n k - gPart n • eye‖ ≤ C * ‖k‖ := by
  obtain ⟨C,hC,H⟩ := high_error
  obtain ⟨D,hD,h⟩ := limit_bound cutoff_lim
  refine ⟨C*D,by positivity,fun n hn k hk => (H n hn k hk).trans ?_⟩
  rw [mul_right_comm C D]
  exact mul_le_mul_of_nonneg_left ((le_abs_self (cutMean n)).trans (h n)) (by positivity)

lemma high_limit {k : ℕ → X} (h : ∀ᶠ n in atTop, k n ∈ zone) :
    Tendsto (fun n => high n (k n)) atTop (𝓝 (gLimit • eye)) := by
  obtain ⟨C,hC,H⟩ := high_error
  have hs : Tendsto (fun n => high n (k n) - gPart n • eye) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => C * (2*π) * cutMean n) atTop (𝓝 0) from
        by simpa only [mul_zero,cutMean] using cutoff_lim.const_mul (C*(2*π)))
    filter_upwards [h,eventually_ge_atTop 2] with n hk hn
    exact (H n hn _ hk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_zone hk) hC.le)
        (cutMean_nn n))
  simpa only [sub_add_cancel, zero_add] using
    hs.add (gPart_lim.smul (tendsto_const_nhds (x := eye)))

end

end TruthMines.Results.WilsonThinSlope
