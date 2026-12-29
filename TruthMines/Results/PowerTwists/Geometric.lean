module

public import TruthMines.Results.PowerTwists.Weights

/-!
# From geometric progressions to every large real bound

The two progressions can have different ratios and initial terms.
Bracketing the cutoff between consecutive terms controls both the
power of the height and the power of its logarithm.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {a b α : ℝ} {k : ℕ}

private lemma bracket (ha : 0 < a) (hb : 1 < b) (hα : 0 < α) (k : ℕ) :
    ∃ U V : ℝ, 0 < U ∧ 0 < V ∧ ∀ᶠ D : ℝ in atTop, ∃ n : ℕ,
      a*b^n ≤ D ∧ D ≤ a*b^(n+1) ∧
      D^α * (log D)^k ≤ U * (b^n)^α * ((n:ℝ)+1)^k ∧
      (b^(n+1))^α * (((n+1:ℕ):ℝ)+1)^k ≤ V * D^α * (log D)^k := by
  have hp := zero_lt_one.trans hb
  have hl := log_pos hb
  refine ⟨(a*b)^α * (|log a|+log b)^k,(b/a)^α * (2/log b+2)^k,
    by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop a,tendsto_log_atTop.eventually
    (eventually_ge_atTop (1+|log a|))] with D hd hlog
  have hd' := ha.trans_le hd
  have ht : 1 ≤ log D := by linarith [abs_nonneg (log a)]
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div ha).mpr hd) hb
  have hv := (le_div_iff₀' ha).mp h₁
  have hu := ((div_lt_iff₀' ha).mp h₂).le
  refine ⟨n,hv,hu,?_,?_⟩
  · have hh : D ≤ a*b*b^n := by rwa [pow_succ',← mul_assoc] at hu
    have hu' := log_le_log hd' hu
    rw [log_mul ha.ne' (by positivity),log_pow,Nat.cast_succ] at hu'
    have hm : log D ≤ (|log a|+log b)*((n:ℝ)+1) := by
      linarith [le_abs_self (log a),mul_nonneg (abs_nonneg (log a)) (Nat.cast_nonneg (α := ℝ) n)]
    apply (mul_le_mul (rpow_le_rpow hd'.le hh hα.le) (pow_le_pow_left₀ ht'.le hm _)
      (by positivity) (by positivity)).trans_eq
    rw [mul_rpow (by positivity) (by positivity),mul_pow]
    ring
  have hh : b^(n+1) ≤ b/a * D := by
    rw [pow_succ',div_mul_eq_mul_div,le_div_iff₀ ha]
    exact (show b*b^n*a = b*(a*b^n) by ring).trans_le (mul_le_mul_of_nonneg_left hv hp.le)
  have hv' := log_le_log (by positivity) hv
  rw [log_mul ha.ne' (by positivity),log_pow] at hv'
  have hm : (((n+1:ℕ):ℝ)+1) ≤ (2/log b+2)*log D := by
    have hn : (n:ℝ) ≤ 2/log b * log D := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]
      linarith [neg_le_abs (log a)]
    rw [Nat.cast_succ,add_mul]
    linarith
  apply (mul_le_mul (rpow_le_rpow (by positivity) hh hα.le) (pow_le_pow_left₀ (by positivity) hm _)
    (by positivity) (by positivity)).trans_eq
  rw [mul_rpow (by positivity) hd'.le,mul_pow]
  ring

private lemma dominates (hα : 0 < α) (k : ℕ) (Z : ℝ) :
    ∀ᶠ D : ℝ in atTop, Z ≤ D^α * (log D)^k := by
  filter_upwards [(tendsto_rpow_atTop hα).eventually (eventually_ge_atTop Z),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 0] with D hd he hp
  exact hd.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))

variable {N : ℝ → ℝ} {c M Z : ℝ}

theorem extend_lower (hN : Monotone N) (ha : 0 < a) (hb : 1 < b) (hα : 0 < α)
    (hc : 0 < c) (hM : 0 < M)
    (h : ∀ n : ℕ, c * (b^n)^α * ((n:ℝ)+1)^k ≤ N (a*b^n) * M + Z) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ D : ℝ in atTop, L * D^α * (log D)^k ≤ N D := by
  obtain ⟨U,_,hu,_,he⟩ := bracket ha hb hα k
  refine ⟨c/(2*U*M),by positivity,?_⟩
  filter_upwards [he,dominates hα k (2*U*Z/c)] with D hd hz
  obtain ⟨n,hn,_,ht,_⟩ := hd
  have h₁ := (h n).trans (add_le_add_left (mul_le_mul_of_nonneg_right (hN hn) hM.le) Z)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hc] at hz
  linarith only [mul_le_mul_of_nonneg_left h₁ hu.le,mul_le_mul_of_nonneg_left ht hc.le,hz]

theorem extend_upper (hN : Monotone N) (ha : 0 < a) (hb : 1 < b) (hα : 0 < α)
    (hc : 0 < c) (h : ∀ n : ℕ, N (a*b^n) ≤ c * (b^n)^α * ((n:ℝ)+1)^k + Z) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ D : ℝ in atTop, N D ≤ L * D^α * (log D)^k := by
  obtain ⟨_,V,_,hv,he⟩ := bracket ha hb hα k
  refine ⟨c*V+1,by positivity,?_⟩
  filter_upwards [he,dominates hα k Z] with D hd hz
  obtain ⟨n,_,hn,_,ht⟩ := hd
  apply ((hN hn).trans (h (n+1))).trans
  linarith only [mul_le_mul_of_nonneg_left ht hc.le,hz]

end PowerTwists
