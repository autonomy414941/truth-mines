module

public import TruthMines.Results.OddSums.Gaussian

/-!
# Balancing prefix counts against the shorter suffix sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {a b s : ℕ} {t R p : ℝ}

theorem split_length (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (budget s t) ≤ (s-1:ℝ) * R) (n : ℕ) :
    ∃ a b : ℕ, n = a+b ∧ base s ^ a ≤ exp (n*R) ^ s ∧
      budget s t ^ b ≤ budget s t * exp (n*R) ^ (s-1) := by
  let a := ⌊(n:ℝ)*p⌋₊
  have ha : (a:ℝ) ≤ n*p := Nat.floor_le (by positivity)
  have han : a ≤ n := by
    exact_mod_cast ha.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hp')
  let b := n-a
  have he : n = a+b := (Nat.add_sub_of_le han).symm
  have hb : (b:ℝ) ≤ n*(1-p)+1 := by
    have hh : (n:ℝ) = a+b := by exact_mod_cast he
    linarith [show (n:ℝ)*p < a+1 from Nat.lt_floor_add_one _]
  have hma : 0 < budget s t := lt_of_lt_of_le zero_lt_one (budget_ge hs ht)
  refine ⟨a,b,he,?_,?_⟩
  · rw [← exp_nat_mul, ← log_le_iff_le_exp (pow_pos (base_pos _) _), log_pow]
    linarith [mul_le_mul_of_nonneg_right ha (log_pos (base_gt hs)).le,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
  · rw [← exp_nat_mul]
    apply (log_le_log_iff (pow_pos hma _) (mul_pos hma (exp_pos _))).mp
    rw [log_mul hma.ne' (exp_pos _).ne', log_pow, log_exp, Nat.cast_sub (by omega : 1 ≤ s),
      Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right hb (log_nonneg (budget_ge hs ht)),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

theorem above (hs : 2 ≤ s) (ht : 0 ≤ t) {f : A → Word (a+b)}
    (hc : Tests (2*s-1) f) {x : ℝ} (hx : 0 < x) (hm : x < Fintype.card A)
    (h1 : base s ^ a ≤ x ^ s) (h2 : budget s t ^ b ≤ budget s t * x ^ (s-1)) :
    (Fintype.card A : ℝ)^s ≤ (2 * labels s * budget s t + coeff s b t ^ s) * x^s := by
  let M := (Fintype.card A : ℝ)
  have hp : 0 < M := hx.trans hm
  have hb : 0 < budget s t := lt_of_lt_of_le zero_lt_one (budget_ge hs ht)
  have hh : M * budget s t ^ b ≤ budget s t * M ^ s := by
    calc
      _ ≤ M * (budget s t * M ^ (s-1)) := by
        exact mul_le_mul_of_nonneg_left (h2.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hm.le _) hb.le)) hp.le
      _ = _ := by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
  have he := (lower s _).trans (mul_le_mul_of_nonneg_left (odd_energy hs ht hc.shared)
    (pow_nonneg (base_pos s).le _))
  apply le_of_mul_le_mul_right _ (pow_pos hp s)
  rw [← pow_add, ← two_mul]
  have hl := labels_nonneg s
  refine he.trans ?_
  have hi := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 2 * labels s by positivity)
  have hg : 0 ≤ coeff s b t := by unfold coeff loss; positivity
  change base s ^ a * (2 * labels s * M * budget s t ^ b + (coeff s b t * M)^s) ≤ _
  rw [mul_assoc (2 * labels s), mul_pow (coeff s b t)]
  refine (mul_le_mul h1 (add_le_add_left hi _) (by positivity) (pow_nonneg hx.le _)).trans_eq ?_
  ring

end TruthMines.Results.OddSums
