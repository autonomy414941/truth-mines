module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Majorant


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma coefficient_cont {x : Parameters} {δ B : ℝ} (hδ : 0 < δ) (hx : x ∈ good δ B) :
    ContinuousAt coefficient x := by
  exact (show ContDiffAt ℝ 1 coefficient x from
    correction_contDiff (by fun_prop) (by fun_prop) (hx.2.1.regular hδ)
      (longitudinal_ne hδ hx.2.1 (hδ.trans_le hx.2.2))).continuousAt

lemma coeff_limit {k : ℕ → X} (hk : ∀ᶠ n in atTop, k n ∈ zone)
    (h0 : ∀ᶠ n in atTop, k n ≠ 0) {x : Parameters}
    (h : Tendsto (fun n => state n (k n)) atTop (𝓝 x)) :
    Tendsto (fun n => ‖k n‖^4 * constraint n (k n)) atTop (𝓝 (coefficient x)) := by
  obtain ⟨δ,B,hδ,H⟩ := uniform_good
  have hx : x ∈ good δ B := by
    apply (compact_good δ B).isClosed.mem_of_tendsto h
    filter_upwards [hk,h0,eventually_ge_atTop 2] with n hs ha hn
    exact (H n hn _ hs ha).1
  apply Tendsto.congr' _ ((coefficient_cont hδ hx).tendsto.comp h)
  filter_upwards [hk,h0,eventually_ge_atTop 2] with n hs ha hn
  exact (cov_identity hn hs ha).symm

lemma mix_lim : Tendsto mix atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 1+t^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  exact tendsto_inv_atTop_zero.comp h

lemma cov_outer {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    Tendsto (fun n => cov n k) atTop (𝓝 (gLimit • eye)) := by
  obtain ⟨B,hB,H⟩ := envelope
  have ht := mix_lim.comp (width_lim.atTop_mul_const (norm_pos_iff.mpr h0))
  have hs : Tendsto (fun n => mix (width n * ‖k‖) • low n k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => mix (width n * ‖k‖)*B) atTop (𝓝 0) by
        simpa only [Function.comp_def, zero_mul] using ht.mul_const B)
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [norm_smul, Real.norm_of_nonneg (mix_pos _).le]
    exact mul_le_mul_of_nonneg_left (H n hn k hk h0).1 (mix_pos _).le
  have hh := high_limit (k := fun _ => k) (Eventually.of_forall fun _ => hk)
  simpa only [cov, blend, Function.comp_def, sub_zero, one_smul, zero_add] using
    hs.add ((ht.const_sub 1).smul hh)

lemma shrink_ne {n : ℕ} (hn : 2 ≤ n) {k : X} (h0 : k ≠ 0) : shrink n k ≠ 0 :=
  smul_ne_zero (inv_ne_zero (width_pos hn).ne') h0

lemma shrink_direction {n : ℕ} (hn : 2 ≤ n) (k : X) :
    direction (shrink n k) = direction k :=
  direction_smul k (inv_pos.mpr (width_pos hn))

lemma shrink_small (k : X) : ∀ᶠ n in atTop, ‖shrink n k‖ ≤ 1 :=
  (show Tendsto (fun n => ‖shrink n k‖) atTop (𝓝 0) from
    by simpa using (shrink_lim k).norm).eventually (ge_mem_nhds zero_lt_one)

lemma shrink_admissible (k : X) : ∀ᶠ n in atTop, shrink n k ∈ zone := by
  filter_upwards [shrink_small k] with n hn
  exact fun i => (coord_abs _ i).trans (hn.trans (by linarith [Real.two_le_pi]))

lemma smoothed_limit {E : Type*} [NormedAddCommGroup E] {k : X} {u : ℕ → E} {v : E}
    {C : ℝ} (h : ∀ᶠ n in atTop, ‖u n-v‖ ≤ C * ‖shrink n k‖) :
    Tendsto u atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) h
    (by simpa using (shrink_lim k).norm.const_mul C)

end

end TruthMines.Results.WilsonThinSlope
