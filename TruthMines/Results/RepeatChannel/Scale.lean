module

public import TruthMines.Results.RepeatChannel.Tuning

/-!
# Choosing the output window as the alphabet grows
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

open Filter Topology

variable {d δ r t B A : ℝ}

def depth (q : ℕ) := log (log q)

def width (A : ℝ) (q : ℕ) := ⌊A * depth q⌋₊

lemma alphabet_log : Tendsto (fun q : ℕ => log q) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma depth_growth : Tendsto depth atTop atTop := tendsto_log_atTop.comp alphabet_log

lemma depth_pos : ∀ᶠ q : ℕ in atTop, 0 < depth q :=
  depth_growth.eventually (eventually_gt_atTop 0)

lemma exp_depth {q : ℕ} (hq : 2 ≤ q) : exp (depth q) = log q :=
  exp_log (log_pos (by exact_mod_cast (show 1 < q by omega)))

lemma depth_small : Tendsto (fun q : ℕ => depth q / q) atTop (𝓝 0) := by
  have small : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [rpow_one] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (small.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [depth_pos] with q hq
    exact div_nonneg hq.le (Nat.cast_nonneg q)
  filter_upwards [alphabet_log.eventually (eventually_gt_atTop 0)] with q hq
  exact div_le_div_of_nonneg_right
    ((log_le_sub_one_of_pos hq).trans (sub_le_self _ zero_le_one)) (Nat.cast_nonneg q)

lemma width_small (ha : 0 < A) : ∀ᶠ q : ℕ in atTop, width A q ≤ q := by
  have h : Tendsto (fun q : ℕ => A*(depth q / q)) atTop (𝓝 0) := by
    simpa using depth_small.const_mul A
  filter_upwards [depth_pos, eventually_ge_atTop 2, h.eventually (gt_mem_nhds zero_lt_one)]
    with q hp hq he
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [← mul_div_assoc, div_lt_iff₀ hqr, one_mul] at he
  exact_mod_cast ((Nat.floor_le (mul_pos ha hp).le).trans he.le)

lemma scale_bound {a ε : ℝ} (ha : 0 < A) (hr : 0 < r) (hr' : r < 1)
    (hx : A * (-log r) < a) (hε : 0 < ε) (c b : ℝ) (hb : 0 ≤ b) :
    ∀ᶠ q : ℕ in atTop, c + b * (r^(width A q))⁻¹ ≤ ε * exp (a * depth q) := by
  let γ := a - A * (-log r)
  have hγ : 0 < γ := sub_pos.mpr hx
  have hv := (tendsto_exp_atTop.comp (depth_growth.const_mul_atTop hγ)).eventually
    (eventually_ge_atTop ((|c|+b)/ε))
  filter_upwards [depth_pos,hv] with q hp hq
  let z := A*(-log r)*depth q
  have hn := neg_pos.mpr (log_neg hr hr')
  have hz : 1 ≤ exp z := one_le_exp_iff.mpr (mul_nonneg (mul_pos ha hn).le hp.le)
  have hd : (r^(width A q))⁻¹ ≤ exp z := by
    rw [← log_le_iff_le_exp (by positivity), log_inv, log_pow]
    have hw : (width A q:ℝ) ≤ A*depth q := Nat.floor_le (mul_pos ha hp).le
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hw hn.le]
  have hw : c ≤ |c| * exp z :=
    (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) hz)
  apply (add_le_add hw (mul_le_mul_of_nonneg_left hd hb)).trans
  rw [← add_mul]
  change (|c|+b)/ε ≤ exp (γ*depth q) at hq
  apply (mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hq) (exp_pos z).le).trans
  rw [mul_comm _ ε, mul_assoc, ← exp_add, show γ * depth q + z = a * depth q by
    unfold γ z; ring]

theorem prices_eventually (hd : 0 < d) (hd' : d < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hB : 0 ≤ B)
    (ha : 0 < A) (ha' : A < (1-d)/(-log d)) :
    ∃ r t : ℝ, ∀ᶠ q : ℕ in atTop, Prices q (width A q) d δ B r t := by
  obtain ⟨r,t,hr,hr',hrt,ht,hx⟩ := choose_discounts hd hd' ha ha'
  have hr0 : 0 < r := by linarith
  obtain ⟨hu,hv,hv',hu'⟩ := shifted_bounds hd hd' hr0 hrt ht
  have hf := neg_pos.mpr (log_neg hd hd')
  have hl : A * -log r < 1 := by
    apply hx.trans
    rw [div_lt_iff₀ hf]
    linarith only [log_neg (hu.trans hv) hv', log_lt_log hd hu']
  have he := scale_bound ha hr0 hr' hl (half_pos hδ)
    (1+moveCost t) ((B+1)*moveCost r) (mul_nonneg (by positivity) (moveCost_nonneg hr'))
  have hc := scale_bound ha hr0 hr' hx (half_pos hδ) (2*reserve d) (B+1) (by positivity)
  refine ⟨r,t,?_⟩
  filter_upwards [eventually_ge_atTop 2, width_small ha, he, hc, depth_pos]
    with q hq hw he' hc' hp
  rw [one_mul, exp_depth hq] at he'
  refine ⟨hq,hw,hB,hr,hr',hrt.le,ht,?_,?_⟩
  · unfold tax
    linarith only [he']
  intro i
  have hi := interpolate hd hd' hu' hv hv' hp.le (half_pos hδ).le
    (by linarith : δ/2 ≤ 1) hc' i
  rw [exp_depth hq, add_comm (2*reserve d)] at hi
  exact hi

end

end TruthMines.Results.RepeatChannel
