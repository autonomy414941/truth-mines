module

public import TruthMines.Results.RamseyMultiplicity.QuadraticOptimum

/-!
# An isolated optimum and the necessary number of labels

For t ≥ 64 every other bias costs more than 0.823589 of random, whereas
the minimum is below 0.760439. The bias also determines the size of the
quotient by the polar radical. Thus near-optimality forces exactly
4^(t−1) labels after quotienting, independently of any rank assumption.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V] [Fintype V]

theorem red_off_diagonal (n m : ℕ) (hn : 63 ≤ n) (hm : n ≤ m+2) (hne : m ≠ n) :
    647179/1000000 ≤ red n (-d m) := by
  by_cases hh : n+2 ≤ m
  · linarith [red_far n m hh]
  apply red_near n m 22 _ (by norm_num) (by omega) (by omega) (by omega)
  intro k hk
  rcases (show k = 21 ∨ k = 23 ∨ k = 24 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem quadratic_gap (Q : Quadratic V) (n : ℕ) (hn : 63 ≤ n)
    (hne : bias Q ≠ -d n) : 823589/1000000 < quadraticRatio Q (n+1) := by
  have H := uniform_law Q
  rcases lt_or_ge (bias Q) 0 with hg|hg
  · obtain ⟨m, hm, he⟩ := H.negative_dyadic hg
    rw [quadratic_elliptic Q n m (by omega) he, ellipticSum]
    by_cases hl : m+3 ≤ n
    · have hb : 0 ≤ blue n (-1) (-d m) := by
        rw [he] at H
        rw [← H.blue_count n (.inr rfl) (neg_ne_zero.mpr (d_pos m).ne')]
        exact negative_count_nonneg _ (marked_nonneg H.weight_nonneg (.inr rfl))
      linarith [red_low n m (by omega) hm hl]
    have hr := red_off_diagonal n m hn (by omega) (by rintro rfl; contradiction)
    have hc : cost n * d m < 1/1000000 :=
      (cost_near n m 32 (by omega) (by omega)).trans (by norm_num [d])
    linarith [blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) (d_pos m).le (by linarith)]
  · rw [quadraticRatio_eq Q _ (by omega)]
    linarith [H.nonnegative_bias n (by omega) hg]

/-- At large orders there are no intermediate values below the gap. -/
theorem quadratic_isolation_proof (Q : Quadratic V) (n : ℕ) (hn : 63 ≤ n) :
    quadraticRatio Q (n+1) ≤ 823589/1000000 ↔ quadraticRatio Q (n+1) = optimum n := by
  constructor
  · intro h
    apply (quadratic_equality_iff_proof Q n (by omega)).mpr
    rw [bestExponent, ite_eq_right (by omega)]
    exact of_not_not fun hne => (quadratic_gap Q n hn hne).not_ge h
  · intro he
    rw [he]
    linarith [(optimum_large n hn).2]

/-- The polar radical, whose cosets have identical polar characters. -/
noncomputable def polarRadical (Q : Quadratic V) : Finset V := by
  classical
  exact univ.filter (Q.rad (uniform V))

theorem card_eq_radical_mul (Q : Quadratic V) (m : ℕ) (hg : bias Q = -d m) :
    Fintype.card V = (polarRadical Q).card * 4^m := by
  classical
  have H := uniform_law Q
  rw [hg] at H
  have he : ((polarRadical Q).card : ℚ) = Fintype.card V * (d m * d m) := by
    have hc : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [← neg_mul_neg (d m) (d m),
      ← H.radical_mass (neg_ne_zero.mpr (d_pos m).ne'), mul_sum]
    unfold polarRadical
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    by_cases hr : Q.rad (uniform V) x
    · rw [ite_eq_left hr, H.coeff_rad hr, mul_one]
      exact (mul_inv_cancel₀ hc).symm
    · rw [ite_eq_right hr, H.coeff_zero hr, mul_zero, mul_zero]
  have hx : d m * d m * (4:ℚ)^m = 1 := by
    unfold d
    rw [← mul_pow, ← mul_pow]
    norm_num
  have h : (Fintype.card V : ℚ) = (polarRadical Q).card * (4:ℚ)^m := by
    rw [he, mul_assoc, hx, mul_one]
  exact_mod_cast h

theorem near_optimal_size (Q : Quadratic V) (n : ℕ) (hn : 63 ≤ n)
    (h : quadraticRatio Q (n+1) ≤ 823589/1000000) :
    Fintype.card V = (polarRadical Q).card * 4^n := by
  have he := (quadratic_equality_iff_proof Q n (by omega)).mp ((quadratic_isolation_proof Q n hn).mp h)
  rw [bestExponent, ite_eq_right (by omega)] at he
  exact card_eq_radical_mul Q n he

/-- The lower bound on the alphabet is attained, even at the exact minimum. -/
theorem least_alphabet_proof (n : ℕ) (hn : 63 ≤ n) :
    IsLeast {k | ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (Q : Quadratic W),
      Fintype.card W = k ∧ quadraticRatio Q (n+1) ≤ 823589/1000000} (4^n) := by
  constructor
  · obtain ⟨W, A, F, Q, hc, H⟩ := exists_quad n (by omega)
    refine ⟨W, A, F, Q, hc, (quadratic_isolation_proof Q n hn).mpr ?_⟩
    rw [quadratic_equality_iff_proof Q n (by omega), bestExponent, ite_eq_right (by omega)]
    exact H.bias
  · rintro _ ⟨W, A, F, Q, rfl, h⟩
    exact Nat.le_of_dvd Fintype.card_pos
      ⟨(polarRadical Q).card, by rw [near_optimal_size Q n hn h, mul_comm]⟩

end TruthMines.Results.RamseyMultiplicity
