module

public import TruthMines.Results.IndependentBases.Periods
public import TruthMines.Results.BetaExpansions.Coincidence

/-!
# Rational returns from repeated blocks

We work at the logarithmic denominator of the approximant. Two equal
blocks are long enough to make two rational shadows closer than the
reciprocal of their common denominator, hence equal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.IndependentBases

open Core.NumberTheory Arith MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open Core.Combinatorics.Words BetaExpansions

variable {a i j K L n : ℕ} {x : ℝ} {y : ℚ}

private theorem clear_shadow (a : ℕ) (x : ℝ) (y : ℚ) (i : ℕ) :
    ∃ z : ℤ, (y.den : ℚ) * shadow a x y i = z := by
  refine ⟨(a:ℤ)^i * y.num - y.den * pref a x i,?_⟩
  rw [shadow,mul_sub,mul_left_comm,Rat.den_mul_eq_num]
  push_cast
  ring

private theorem coincide (h : (y.den : ℝ) *
    |(shadow a x y j : ℝ) - (shadow a x y i : ℝ)| < 1) :
    shadow a x y i = shadow a x y j := by
  obtain ⟨s,hs⟩ := clear_shadow a x y j
  obtain ⟨t,ht⟩ := clear_shadow a x y i
  have he : (y.den : ℚ) * (shadow a x y j - shadow a x y i) = ((s-t : ℤ) : ℚ) := by
    rw [mul_sub,hs,ht,Int.cast_sub]
  have he' := congrArg (Rat.cast (K := ℝ)) he
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_sub,Rat.cast_intCast] at he'
  have hz : s - t = 0 := by
    by_contra hn
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y.den),← abs_mul,he'] at h
    exact h.not_ge (by exact_mod_cast Int.one_le_abs hn)
  rw [hz,Int.cast_zero] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (by exact_mod_cast y.den_ne_zero))).symm

private theorem shadow_close (ha : 1 < a) (hj : j ≤ K*n)
    (hy : |(y:ℝ)-x| ≤ exp (-((K*log a + 5) * n))) :
    |(shadow a x y j : ℝ) - tail a x j| ≤ exp (-5*n) := by
  rw [shadow,tail_eq,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_intCast,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
  rw [← exp_log (by positivity : 0 < (a:ℝ)^j),← exp_add,log_pow,exp_le_exp]
  have : (j:ℝ) ≤ K * (n:ℝ) := by exact_mod_cast hj
  linarith only [mul_le_mul_of_nonneg_right this (log_base ha).le]

private theorem repeated_return (ha : 1 < a) (hn : 0 < n) (hl : 5 ≤ L * log a)
    (hij : i < j) (hj : j ≤ K*n)
    (hy : |(y:ℝ)-x| ≤ exp (-((K*log a + 5) * n))) (hq : log y.den ≤ 2*n)
    (he : block (digit a x) (L*n) i = block (digit a x) (L*n) j) :
    ∃ k t, k+t ≤ K*n ∧ Returns a x y k t := by
  have h₁ := shadow_close ha (hij.le.trans hj) hy
  have h₂ := shadow_close ha hj hy
  have h₃ : |tail a x j - tail a x i| ≤ exp (-5*n) := by
    refine (tail_close ha he).trans ?_
    rw [← exp_log (by positivity : 0 < (a:ℝ)^(L*n)),← exp_neg,log_pow,
      Nat.cast_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]
  have he' : shadow a x y i = shadow a x y j := by
    have hu : |(shadow a x y j : ℝ) - (shadow a x y i : ℝ)| ≤ 3 * exp (-5*n) := by
      rw [abs_sub_comm] at h₁
      linarith only [h₁,h₂,h₃,
        abs_sub_le (shadow a x y j : ℝ) (tail a x j) (shadow a x y i),
        abs_sub_le (tail a x j) (tail a x i) (shadow a x y i)]
    apply coincide
    have hq' := (log_le_iff_le_exp (by exact_mod_cast y.den_pos)).mp hq
    refine (mul_le_mul hq' hu (abs_nonneg _) (exp_pos _).le).trans_lt ?_
    rw [mul_left_comm,← exp_add,show 2*(n:ℝ) + -5*n = -(3*n) by ring,exp_neg,
      ← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [hn',add_one_le_exp (3*n)]
  obtain ⟨k,t,hk,hr⟩ := first_return ha hij he'
  exact ⟨k,t,hk.trans hj,hr⟩

theorem return_bound (ha : 1 < a) (h : LinearBound a x K) :
    ∃ (M : ℕ) (W : ℝ), 0 < W ∧ ∀ (n : ℕ) (y : ℚ), 0 < n → log y.den ≤ 2*n →
      |(y:ℝ)-x| ≤ exp (-(W*n)) → ∃ k t, k+t ≤ M*n ∧ Returns a x y k t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (5 / log a)
  have hl := (div_lt_iff₀ (log_base ha)).mp hL
  have hl' : 0 < L := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',Nat.cast_zero,zero_mul] at hl
    norm_num at hl
  refine ⟨K*L,(↑(K*L):ℝ)*log a + 5,by have := log_base ha; positivity,?_⟩
  intro n y hn hq hy
  have hh := h (L*n) (by positivity)
  rw [← mul_assoc] at hh
  obtain ⟨i,j,hij,hj,he⟩ := repeated_block (finite_digits ha x) hh
  exact repeated_return ha hn hl.le hij hj hy hq he

end TruthMines.IndependentBases
