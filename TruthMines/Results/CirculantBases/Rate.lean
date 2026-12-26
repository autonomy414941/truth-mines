module

public import TruthMines.Results.CirculantBases.Circulants
public import Mathlib.Analysis.SpecialFunctions.Stirling


/-!
# Sharp exponential scale

We take the degree (or size budget) to infinity first.
Cyclic bases, circulants of exact degree and diameter,
and the ordinary postage stamp problem attain every constant below e on
the scale (c d / k)^k. Counting rules out every constant above e.
-/

@[expose] public section

open Filter Real Stirling

namespace TruthMines.Results.CirculantBases

private lemma factorial_upper {k : ℕ} (hk : 0 < k) :
    (k.factorial : ℝ) ≤ stirlingSeq 1 * (2*k) * (k / exp 1) ^ k := by
  have hs : stirlingSeq k ≤ stirlingSeq 1 := by
    cases k with
    | zero => omega
    | succ k => exact stirlingSeq'_antitone (Nat.zero_le k)
  rw [stirlingSeq, div_le_iff₀ (by positivity)] at hs
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : √(2 * (k : ℝ)) ≤ 2*k := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  apply hs.trans
  rw [mul_assoc]
  have hpos : 0 < stirlingSeq 1 := stirlingSeq'_pos 0
  gcongr

/-- Absorb any fixed quadratic loss in the difference between c and e. -/
theorem absorb_loss {c : ℝ} (hc : 0 < c) (hce : c < exp 1) (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ d n : ℕ, d^k ≤ A*k^2*k.factorial*n →
      (c * d / k)^k ≤ (n : ℝ) := by
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one 3 (by positivity : 0 ≤ c / exp 1)
    ((div_lt_one (exp_pos _)).mpr hce)
  have he := (hlim.const_mul ((A : ℝ) * stirlingSeq 1 * 2))
  rw [mul_zero] at he
  filter_upwards [he.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with k hk hkp
  intro d n h
  have h' : (d : ℝ)^k ≤ A*(k : ℝ)^2*(k.factorial : ℝ)*n := by exact_mod_cast h
  have hU := factorial_upper hkp
  calc
    _ = (c/k)^k * (d : ℝ)^k := by rw [← mul_pow]; ring_nf
    _ ≤ (c/k)^k * (A*(k : ℝ)^2*(stirlingSeq 1 * (2*k) * (k / exp 1) ^ k)*n) := by
      exact mul_le_mul_of_nonneg_left (h'.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by positivity))
          (by positivity))) (by positivity)
    _ = (A * stirlingSeq 1 * 2 * ((k : ℝ)^3 * (c/exp 1)^k)) * n := by
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have heq : (c/k)^k * ((k : ℝ)/exp 1)^k = (c/exp 1)^k := by
        rw [← mul_pow, div_mul_div_cancel₀ hk0]
      rw [← heq]
      ring
    _ ≤ n := by simpa using mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) n)

/-- Counting bound, allowing a zero step in addition to the d generators. -/
theorem counting_rate :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ n : ℕ,
      n ≤ (d+k).choose k → (n : ℝ) ≤ (exp 1 * d / k)^k := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2 / Real.pi)
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with k hk hk'
  have hpi : 2 ≤ Real.pi * k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ Real.pi_pos).mp (hK.trans_le (by exact_mod_cast hk))).le
  have hs : (2 : ℝ) ≤ √(2 * Real.pi * k) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * k),
      Real.sqrt_nonneg (2 * Real.pi * k)]
  have hf : 2 * ((k : ℝ) / exp 1)^k ≤ k.factorial :=
    (mul_le_mul_of_nonneg_right hs (by positivity)).trans (le_factorial_stirling _)
  filter_upwards [eventually_ge_atTop (2*k*k)] with d hd
  intro n hn
  have h : k.factorial * n ≤ 2 * d ^ k := by
    apply (Nat.mul_le_mul_left _ hn).trans
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (power_slack d k k (by omega))
  have hr : (k.factorial : ℝ) * n ≤ 2 * (d : ℝ) ^ k := by exact_mod_cast h
  have hq : (n : ℝ) * ((k : ℝ) / exp 1)^k ≤ (d : ℝ)^k := by
    nlinarith [mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg (α := ℝ) n)]
  have hdiv := (le_div_iff₀ (by positivity)).mpr hq
  rwa [← div_pow, div_div_eq_mul_div, mul_comm (d : ℝ)] at hdiv

/-- Both the directed and symmetric versions have sharp constant e.
The threshold in d can depend on k. -/
theorem cyclic_rate_proof {c : ℝ} (hc : 0 < c) (hce : c < exp 1)
    {b : ℕ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, 0 < n ∧ HasBasis k b d n ∧ (c * d / k)^k ≤ (n : ℝ)) ∧
      (∀ n : ℕ, 0 < n → HasBasis k b d n → (n : ℝ) ≤ (exp 1 * d / k)^k) := by
  filter_upwards [absorb_loss hc hce (128*b), counting_rate, eventually_gt_atTop 0]
    with k h h' hk
  filter_upwards [eventually_atTop.mpr (factorial_bound_proof hk hb hb'), h'] with d hd hU
  obtain ⟨n,hn,hS,he⟩ := hd
  exact ⟨⟨n,hn,hS,h _ _ he⟩, fun m hm hB =>
    hU _ ((hB.counting hm).trans (Nat.choose_le_choose _ (Nat.sub_le _ _)))⟩

/-- The same sharp constant for covering an initial interval of integers.
The construction charges one denomination for zero. The upper bound
allows zero for free, so also applies to sums of at most k stamps. -/
theorem postage_rate_proof {c : ℝ} (hc : 0 < c) (hce : c < exp 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ N : ℕ, Stamps k d N ∧ (c * d / k)^k ≤ (N : ℝ)) ∧
      (∀ N : ℕ, Stamps k (d+1) N → (N : ℝ) ≤ (exp 1 * d / k)^k) := by
  filter_upwards [absorb_loss hc hce 2048, counting_rate, eventually_ge_atTop 2]
    with k h h' hk
  cases k with
  | zero => omega
  | succ k =>
    filter_upwards [eventually_atTop.mpr (postage_bound_proof (by omega : 0 < k)), h'] with d hd hU
    obtain ⟨n,hn,hS,he⟩ := hd
    refine ⟨⟨n,hS,h _ _ (he.trans ?_)⟩, fun N hB => hU _ ?_⟩
    · gcongr
      omega
    · have hcount := hB.cyclic.counting (by omega)
      rw [show d+1+(k+1)-1 = d+(k+1) by omega] at hcount
      exact (Nat.le_succ N).trans hcount

/-- For undirected (b = 2) and directed (b = 1) circulants, the
normalized exponential rate for exact diameter and degree is e. -/
theorem circulant_rate_proof {c : ℝ} (hc : 0 < c) (hce : c < exp 1) (b : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, 0 < n ∧ Circulant k b d n ∧ (c * d / k)^k ≤ (n : ℝ)) ∧
      (∀ n : ℕ, 0 < n → Circulant k b d n → (n : ℝ) ≤ (exp 1 * d / k)^k) := by
  filter_upwards [absorb_loss hc hce 4096, counting_rate, eventually_ge_atTop 2]
    with k h h' hk
  cases k with
  | zero => omega
  | succ k =>
    filter_upwards [eventually_atTop.mpr (circulant_bound_proof (by omega : 0 < k) b), h']
      with d hd hU
    obtain ⟨n,hn,hS,he⟩ := hd
    refine ⟨⟨n,hn,hS,h _ _ (he.trans ?_)⟩, fun m hm hB => hU _ (hB.counting hm)⟩
    gcongr
    omega

end TruthMines.Results.CirculantBases
