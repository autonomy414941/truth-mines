module

public import TruthMines.Results.AbcDensity.Weight
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting
public import Mathlib.NumberTheory.AbelSummation

/-!
# A lower estimate for the reciprocal logarithmic prime sum

Partial summation of the prime number theorem between two moving
endpoints suffices. We discard the upper endpoint and a positive
part of the integrated derivative.
-/

@[expose] public section

open Filter MeasureTheory Real Finset
  TruthMines.Core.NumberTheory.Arith.Prime
open scoped Topology

noncomputable section

namespace TruthMines.Results.AbcDensity

def primes (a b : ℝ) : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

private def indic (k : ℕ) : ℝ := if k.Prime then 1 else 0

private lemma sum_indic (n : ℕ) :
    (∑ k ∈ Icc 0 n, indic k) = Nat.primeCounting n := by
  simp [indic,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range,
    Nat.range_succ_eq_Icc_zero]

private def kernel (x : ℝ) := 1/(x*log x)

private lemma derivative {x : ℝ} (hx : 1 < x) :
    HasDerivAt kernel (-(log x + 1)/(x*log x)^2) x := by
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  unfold kernel
  simp only [one_div]
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_log hp.ne')).inv (by dsimp; positivity)
  simpa only [one_mul,mul_inv_cancel₀ hp.ne',Pi.mul_apply,Pi.inv_def] using! h

private lemma int_kernel {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (deriv kernel) (Set.Icc a b) := by
  apply ContinuousOn.integrableOn_Icc
  intro x hx
  have hh := ha.trans_le hx.1
  have hp := (zero_lt_one.trans hh).ne'
  have hl := (log_pos hh).ne'
  refine ContinuousWithinAt.congr (f := fun t => -(log t + 1)/(t*log t)^2) ?_
    (fun t ht => (derivative (ha.trans_le ht.1)).deriv) (derivative hh).deriv
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

private def piR (t : ℝ) := (Nat.primeCounting ⌊t⌋₊:ℝ)

private lemma abel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    supply (primes a b) = kernel b * piR b - kernel a * piR a -
      ∫ t in a..b, deriv kernel t * piR t := by
  have h := sum_mul_eq_sub_sub_integral_mul indic (zero_le_one.trans ha.le) hab
    (fun t ht => (derivative (ha.trans_le ht.1)).differentiableAt) (int_kernel ha)
  simp_rw [sum_indic,← intervalIntegral.integral_of_le hab] at h
  refine Eq.trans ?_ h
  rw [supply,primes,sum_filter]
  apply sum_congr rfl
  intro p _
  simp [indic,kernel]

private lemma comparison {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (d : ℝ) :
    IntervalIntegrable (fun t => deriv kernel t * piR t) volume a b ∧
    IntervalIntegrable (fun t => -d/(t*(log t)^2)) volume a b ∧
    (∫ t in a..b, -d/(t*(log t)^2)) = d/log b - d/log a := by
  have hi : IntervalIntegrable (fun t => deriv kernel t * piR t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h := integrableOn_mul_sum_Icc indic (m := 0) (zero_le_one.trans ha.le)
      (int_kernel (b := b) ha)
    simp_rw [sum_indic] at h
    exact h
  have hj : IntervalIntegrable (fun t => -d/(t*(log t)^2)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hh := ha.trans_le ht.1
    have hp := zero_lt_one.trans hh
    have hℓ := log_pos hh
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hk : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => d/log t) (-d/(t*(log t)^2)) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hh := ha.trans_le ht.1
    have hp := zero_lt_one.trans hh
    have hℓ := log_pos hh
    convert (hasDerivAt_const t d).div (hasDerivAt_log hp.ne') hℓ.ne' using 1
    field_simp
    ring
  exact ⟨hi,hj,intervalIntegral.integral_eq_sub_of_hasDerivAt hk hj⟩

private lemma partial_integral {d a b : ℝ} (hd : 0 < d) (ha : 1 < a) (hab : a ≤ b)
    (hl : ∀ t ≥ a, d*(t/log t) ≤ piR t) :
    (∫ t in a..b, deriv kernel t * piR t) ≤ d/log b - d/log a := by
  obtain ⟨hi,hj,hk⟩ := comparison ha hab d
  refine le_trans ?_ hk.le
  apply intervalIntegral.integral_mono_on hab hi hj
  intro t ht
  have hh := ha.trans_le ht.1
  have hp := zero_lt_one.trans hh
  have hℓ := log_pos hh
  rw [(derivative hh).deriv]
  refine (mul_le_mul_of_nonpos_left (hl t ht.1) (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (sq_nonneg _))).trans ?_
  field_simp
  nlinarith

theorem supply_lower {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, d/log a - d/log b - 2/(log a)^2 ≤ supply (primes a b) := by
  have hh : ∀ᶠ t : ℝ in atTop, d*(t/log t) ≤ piR t ∧ piR t ≤ 2*(t/log t) := by
    filter_upwards [primes_ratio.eventually (eventually_gt_nhds hd'),
      primes_ratio.eventually (eventually_lt_nhds (by norm_num : (1:ℝ) < 2)),
      eventually_gt_atTop (1:ℝ)] with t ht hu hp
    have h := div_pos (zero_lt_one.trans hp) (log_pos hp)
    exact ⟨((lt_div_iff₀ h).mp ht).le,((div_lt_iff₀ h).mp hu).le⟩
  obtain ⟨u,hu⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop (1:ℝ)] with a h₁ ha
  intro b hb
  have hp := zero_lt_one.trans ha
  have hℓ := log_pos ha
  have h₂ : kernel a * piR a ≤ 2/(log a)^2 := by
    unfold kernel
    refine (mul_le_mul_of_nonneg_left (hu a h₁).2 (by positivity)).trans_eq ?_
    field_simp
  have h₃ : 0 ≤ kernel b * piR b := by
    have := hp.trans_le hb
    have := log_pos (ha.trans_le hb)
    unfold kernel piR
    positivity
  rw [abel ha hb]
  linarith only [h₂,h₃,partial_integral hd ha hb (fun t ht => (hu t (h₁.trans ht)).1)]

private lemma reverse_integral {d D a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hu : ∀ t ≥ a, piR t ≤ d*(t/log t)) (hv : ∀ t ≥ a, d*(log t+1) ≤ D*log t) :
    D/log b - D/log a ≤ ∫ t in a..b, deriv kernel t * piR t := by
  obtain ⟨hi,hj,hk⟩ := comparison ha hab D
  refine le_trans hk.ge ?_
  apply intervalIntegral.integral_mono_on hab hj hi
  intro t ht
  have hh := ha.trans_le ht.1
  have hp := zero_lt_one.trans hh
  have hℓ := log_pos hh
  rw [(derivative hh).deriv]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left (hu t ht.1) (div_nonpos_of_nonpos_of_nonneg
    (by linarith) (sq_nonneg _)))
  field_simp
  linarith only [hv t ht.1]

theorem supply_upper {D : ℝ} (hD : 1 < D) :
    ∀ᶠ a : ℝ in atTop, ∀ b ≥ a, supply (primes a b) ≤ D/log a := by
  obtain ⟨d,hd,hd'⟩ := exists_between hD
  have hd₀ := zero_lt_one.trans hd
  have hz : ∀ᶠ t : ℝ in atTop, piR t ≤ d*(t/log t) ∧ d*(log t + 1) ≤ D*log t := by
    filter_upwards [primes_ratio.eventually (eventually_lt_nhds hd),
      eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop (d/(D-d))]
      with t ht hp hl
    have h := div_pos (zero_lt_one.trans hp) (log_pos hp)
    exact ⟨((div_lt_iff₀ h).mp ht).le,by linarith only [(div_le_iff₀ (sub_pos.mpr hd')).mp hl]⟩
  obtain ⟨u,hu⟩ := eventually_atTop.mp hz
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop (1:ℝ)] with a h₁ ha
  intro b hb
  have hp := zero_lt_one.trans ha
  have hℓ := log_pos ha
  have hp' := hp.trans_le hb
  have hℓ' := log_pos (ha.trans_le hb)
  have h₂ : kernel b * piR b ≤ D/log b := by
    unfold kernel
    refine (mul_le_mul_of_nonneg_left (hu b (h₁.trans hb)).1 (by positivity)).trans ?_
    have he := (hu b (h₁.trans hb)).2
    field_simp
    linarith only [he,mul_pos hd₀ hℓ']
  have h₃ : 0 ≤ kernel a * piR a := by unfold kernel piR; positivity
  rw [abel ha hb]
  linarith only [h₂,h₃,reverse_integral (d := d) ha hb
    (fun t ht => (hu t (h₁.trans ht)).1) (fun t ht => (hu t (h₁.trans ht)).2)]

end TruthMines.Results.AbcDensity
