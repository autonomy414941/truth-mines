module

public import TruthMines.Results.DeletionCrossover.Statistics

/-!
# A reference law charging repeats across the whole trace

The quadratic term absorbs the growing number of already encountered
letters. A geometric penalty makes the normalization independent of the
input length, including for arbitrarily small retention probabilities.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {s : ℝ}

def tariff (q : ℕ) (s : ℝ) : ℝ := log q + 2 * log s

def potential (s : ℝ) (y : Word q) : ℝ :=
  tariff q s * duplicates y - ((log q + s)*y.length + s^2 * (y.length:ℝ)^2)

lemma tariff_sum (hq : 0 < q) (hs : 0 < s) (y : Word q) :
    ∑ a, exp (tariff q s * present a y) ≤
      exp (log q + s^2 * (2*y.length+1)) := by
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hex : exp (tariff q s) = (q:ℝ)*s^2 := by
    rw [tariff, exp_add, two_mul, exp_add, exp_log hs, exp_log hqr, sq]
  have point (a : Fin q) :
      exp (tariff q s * present a y) ≤ 1 + ((q:ℝ)*s^2)*y.count a := by
    unfold present
    split
    · rename_i h
      rw [mul_one, hex]
      have h₁ : (1:ℝ) ≤ y.count a := by exact_mod_cast List.count_pos_iff.mpr h
      exact (le_mul_of_one_le_right (by positivity) h₁).trans (le_add_of_nonneg_left zero_le_one)
    rw [mul_zero, exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  apply (sum_le_sum (s := univ) (fun a _ => point a)).trans
  rw [sum_add_distrib, ← mul_sum, count_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, exp_add, exp_log hqr]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hqr.le)
  nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)*s^2 by positivity)
    (show 0 ≤ (y.length:ℝ) by positivity), show 0 ≤ (q:ℝ)*s^2 by positivity]

lemma potential_step (hq : 0 < q) (hs : 0 < s) (y : Word q) :
    (1+s) * ∑ a : Fin q, exp (potential s (a :: y)) ≤ exp (potential s y) := by
  let c := log q + s^2 * (2*y.length+1)
  have step (a : Fin q) :
      potential s (a :: y) = tariff q s * present a y + (potential s y - (s + c)) := by
    rw [potential, duplicates_cons, List.length_cons, Nat.cast_add, Nat.cast_one, potential]
    dsimp [c]
    ring
  simp_rw [step, exp_add]
  rw [← sum_mul, ← mul_assoc]
  have h := mul_le_mul (show 1+s ≤ exp s by rw [add_comm]; exact add_one_le_exp _)
    (tariff_sum hq hs y) (sum_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  change exp s * exp c * exp (potential s y - (s + c)) ≤ _
  rw [← exp_add, ← exp_add, add_sub_cancel]

lemma potential_sum (hq : 0 < q) (hs : 0 < s) (n : ℕ) :
    s * ∑ y ∈ traces q n, exp (potential s y) ≤ 1 + s := by
  have e : exp (potential s ([] : Word q)) = 1 := by
    simp [potential, duplicates, present]
  induction n with
  | zero => simp [traces, e]
  | succ n ih =>
    rw [traces_sum, e, sum_comm]
    have h := sum_le_sum (s := traces q n) (fun y _ => potential_step hq hs y)
    rw [← mul_sum] at h
    have r := (mul_le_mul_of_nonneg_left h hs.le).trans ih
    rw [mul_left_comm] at r
    have r' := le_of_mul_le_mul_left (r.trans_eq (mul_one _).symm)
      (show 0 < 1+s by positivity)
    linarith only [r']

def reference (s : ℝ) (y : Word q) : ℝ := potential s y - log ((1+s)/s)

lemma reference_sum (hq : 0 < q) (hs : 0 < s) (n : ℕ) :
    ∑ y ∈ traces q n, exp (reference s y) ≤ 1 := by
  have h : 0 < (1+s)/s := by positivity
  simp only [reference, exp_sub, exp_log h]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_one h, le_div_iff₀ hs, mul_comm]
  exact potential_sum hq hs n

lemma reference_avg (s : ℝ) (x : Word q) :
    avg d x (reference s) = tariff q s *
      (∑ a, ((1-d)*x.count a - (1 - d ^ x.count a))) -
      ((log q + s)*((1-d)*x.length) +
        s^2 * (((1-d)*x.length)^2 + d*((1-d)*x.length))) - log ((1+s)/s) := by
  unfold reference potential
  rw [avg_sub, avg_const, avg_sub, avg_add, avg_mul, avg_mul, avg_mul, avg_length,
    secondMoment, duplicates_avg]

end

end TruthMines.Results.DeletionCrossover
