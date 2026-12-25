module

public import TruthMines.Results.KorenblumKernelInequalities.CircleInterpolation

/-!
# Transforming an interpolable weight

A positive coefficient of the innermost radius bounds all approximating
functions by the same geometric sequence. Removing it afterwards uses
the assumed convergence at the intermediate radius.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TruthMines.Results.KorenblumKernelInequalities

variable {c t s r : ℝ} {d x : ℕ → ℝ}

lemma atom_le (hc : 0 < c) (hs : 0 < s) (k : ℕ) :
    1 / (1 + s * grid c k) ≤ (c^2)^k / s := by
  have := grid_pos hc k
  apply (div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < s * grid c k)
    (show s * grid c k ≤ 1 + _ by linarith)).trans
  unfold grid
  exact le_of_eq (by field_simp)

lemma kernel_atom (hc : 0 < c) (hd : KernelTests c d) (hs : 0 < s) :
    0 ≤ ∑' k, d k * (1 / (1 + s * grid c k)) := by
  have h := hd s hs
  simp_rw [hardy_grid hc hs, mul_left_comm (d _) (1+s)] at h
  rw [tsum_mul_left] at h
  exact nonneg_of_mul_nonneg_right h (by positivity : 0 < 1+s)

lemma kernel_mixture (hc : 0 < c) (hd : KernelTests c d)
    (hinner : Summable (fun k => d k * (c^2)^k)) (hx : x ∈ mixtures c) :
    0 ≤ ∑' k, d k * x k := by
  obtain ⟨f, ⟨ι, _, p, v, hp, h⟩, rfl⟩ := hx
  let F := fun i k => d k * (1 / (1 + p i * grid c k))
  have hf (i : ι) : Summable (F i) := by
    have hi := hp i
    apply ((abs_weight (sq_pos_of_pos hc) hinner).div_const (p i)).of_norm_bounded
    intro k
    have := grid_pos hc k
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / (1 + p i * grid c k)), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (atom_le hc hi k) (abs_nonneg _)
  have he (k : ℕ) : d k * (f ∘ grid c) k = ∑ i, (v i)^2 * F i k := by
    rw [Function.comp_apply, h _ (grid_pos hc _), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold F; ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (f := fun i k => (v i)^2 * F i k)
    (fun i _ => (hf i).mul_left _)]
  exact Finset.sum_nonneg fun i _ => by
    rw [tsum_mul_left]
    exact mul_nonneg (sq_nonneg _) (kernel_atom hc hd (hp i))

def transformed (c s r : ℝ) (x : ℕ → ℝ) (k : ℕ) :=
  x k / (r + (1 + s * grid c k) * x k)

lemma transformed_nonneg (hc : 0 < c) (hs : 0 ≤ s) (hr : 0 < r)
    (hx : ∀ k, 0 ≤ x k) (k : ℕ) : 0 ≤ transformed c s r x k := by
  have := grid_pos hc k
  have := hx k
  unfold transformed
  positivity

private lemma transformed_le (hc : 0 < c) (hs : 0 < s) (hr : 0 < r)
    (hx : ∀ k, 0 ≤ x k) (k : ℕ) : transformed c s r x k ≤ (c^2)^k / s := by
  have hg := grid_pos hc k
  have h := hx k
  apply le_trans _ (atom_le hc hs k)
  unfold transformed
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma transform_positive (hc : 0 < c) (hd : KernelTests c d)
    (hinner : Summable (fun k => d k * (c^2)^k))
    (hs : 0 < s) (hr : 0 < r) (hx : x ∈ closure (mixtures c)) (hx0 : ∀ k, 0 ≤ x k) :
    0 ≤ ∑' k, d k * transformed c s r x k := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hx
  have hn (n k : ℕ) : 0 ≤ u n k := by
    obtain ⟨f, hf, he⟩ := hu n
    rw [he]
    exact hf.nonneg (grid_pos hc k)
  have hbound (n k : ℕ) :
      ‖d k * transformed c s r (u n) k‖ ≤ |d k| * (c^2)^k / s := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (transformed_nonneg hc hs.le hr (hn n) k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (transformed_le hc hs hr (hn n) k) (abs_nonneg _)
  have hlim (k : ℕ) : Tendsto (fun n => d k * transformed c s r (u n) k)
      atTop (𝓝 (d k * transformed c s r x k)) := by
    have h := tendsto_pi_nhds.mp ht k
    have := hx0 k
    have := grid_pos hc k
    exact tendsto_const_nhds.mul (h.div (tendsto_const_nhds.add
      (tendsto_const_nhds.mul h)) (by positivity))
  apply ge_of_tendsto (tendsto_tsum_of_dominated_convergence
    ((abs_weight (sq_pos_of_pos hc) hinner).div_const s) hlim (Eventually.of_forall hbound))
  filter_upwards with n
  apply kernel_mixture hc hd hinner
  obtain ⟨f, hf, he⟩ := hu n
  rw [he]
  exact ⟨_, hf.series hr zero_le_one hs.le, rfl⟩

lemma transformed_upper (hc : 0 < c) (hs : 0 ≤ s) (hr : 0 < r)
    (hx : ∀ k, 0 ≤ x k) (hhi : ∀ k, x k ≤ t^k) (k : ℕ) :
    transformed c s r x k ≤ t^k / r := by
  have hg := grid_pos hc k
  have h := hx k
  exact (div_le_div_of_nonneg_left h hr
    (le_add_of_nonneg_right (by positivity : 0 ≤ (1 + s * grid c k) * x k))).trans
    (div_le_div_of_nonneg_right (hhi k) hr.le)

/-- All affine reciprocal transforms of interpolable nonnegative weights
bounded by a summable circle weight preserve the coefficient comparison.
The constant term in the affine part is normalized to one. -/
theorem transform_comparison (hc : 0 < c) (ht : c^2 < t) (hd : KernelTests c d)
    (hsum : Summable (fun k => d k * t^k)) (hs : 0 ≤ s) (hr : 0 < r)
    (hx : x ∈ closure (mixtures c)) (hx0 : ∀ k, 0 ≤ x k) (hhi : ∀ k, x k ≤ t^k) :
    0 ≤ ∑' k, d k * transformed c s r x k := by
  have ht0 : 0 < t := by linarith [sq_nonneg c]
  have hbound : ∀ᶠ a in 𝓝[>] s, ∀ k : ℕ,
      ‖d k * transformed c a r x k‖ ≤ |d k| * t^k / r := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hp := hs.trans (le_of_lt (show s < a from ha))
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (transformed_nonneg hc hp hr hx0 k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (transformed_upper hc hp hr hx0 hhi k) (abs_nonneg _)
  have hlim (k : ℕ) : Tendsto (fun a => d k * transformed c a r x k)
      (𝓝[>] s) (𝓝 (d k * transformed c s r x k)) := by
    have hg := grid_pos hc k
    have h := hx0 k
    unfold transformed
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  apply ge_of_tendsto (tendsto_tsum_of_dominated_convergence
    ((abs_weight ht0 hsum).div_const r) hlim hbound)
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact transform_positive hc hd (inner_summable ht hsum)
    (hs.trans_lt (show s < a from ha)) hr hx hx0

end TruthMines.Results.KorenblumKernelInequalities
