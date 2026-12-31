module

public import TruthMines.Results.DeletionCrossover.Statistics

/-!
# A multiplicity bound on compatible alignments

For each emitted symbol we allow all positions of that symbol in the input.
This even counts assignments that are unordered or use a position twice.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

/-- The deletion-mask likelihood with the common factor d^n removed,
summed over the enlarged set of assignments. -/
def assignments (d : ℝ) (x : Word q) : Word q → ℝ
  | [] => 1
  | a :: y => ((1-d) / d * x.count a) * assignments d x y

lemma assignments_nonneg (hd : 0 < d) (hd' : d < 1) (x y : Word q) :
    0 ≤ assignments d x y := by
  have hp := sub_pos.mpr hd'
  induction y with
  | nil => simp [assignments]
  | cons a y ih => rw [assignments]; positivity

lemma assignments_mono (hd : 0 < d) (hd' : d < 1) (b : Fin q) (x y : Word q) :
    assignments d x y ≤ assignments d (b :: x) y := by
  have hp := sub_pos.mpr hd'
  cases y with
  | nil => simp [assignments]
  | cons a y =>
    rw [assignments, assignments]
    refine mul_le_mul ?_ (assignments_mono hd hd' b x y)
      (assignments_nonneg hd hd' x y) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show x.count a ≤ (b::x).count a by simp [List.count_cons])

lemma channel_le_assignments (hd : 0 < d) (hd' : d < 1) (x y : Word q) :
    channel d x y ≤ d ^ x.length * assignments d x y := by
  have hp := sub_pos.mpr hd'
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [channel, assignments]
    | cons a y => simpa [channel] using assignments_nonneg hd hd' ([] : Word q) (a::y)
  | cons b x ih =>
    rw [List.length_cons, pow_succ]
    have step (z : Word q) :
        d * channel d x z ≤ d ^ x.length * d * assignments d (b::x) z := by
      rw [mul_comm (d ^ x.length), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ih z).trans (mul_le_mul_of_nonneg_left
        (assignments_mono hd hd' b x z) (by positivity))) hd.le
    cases y with
    | nil => exact step []
    | cons a y =>
      rw [channel]
      split
      · rename_i h
        subst a
        apply (add_le_add (mul_le_mul_of_nonneg_left (ih (b::y)) hd.le)
          (mul_le_mul_of_nonneg_left (ih y) hp.le)).trans
        rw [assignments, assignments, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (assignments_mono hd hd' b x y) (by positivity))
          (by positivity))
        field_simp
        exact le_of_eq (by ring)
      · rw [add_zero]
        exact step _

def logChoices (x y : Word q) : ℝ :=
  ∑ a, log (x.count a) * y.count a

lemma logChoices_cons (x : Word q) (b : Fin q) (y : Word q) :
    logChoices x (b::y) = log (x.count b) + logChoices x y := by
  simp [logChoices, List.count_cons, apply_ite Nat.cast, mul_add, mul_ite, sum_add_distrib,
    add_comm]

lemma log_assignments (hd : 0 < d) (hd' : d < 1) (x y : Word q)
    (hy : 0 < assignments d x y) :
    log (assignments d x y) = (log (1-d) - log d)*y.length + logChoices x y := by
  have hp := sub_pos.mpr hd'
  induction y with
  | nil => simp [logChoices, assignments]
  | cons a y ih =>
    rw [assignments] at hy ⊢
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hy.ne'
    have hcount := (mul_ne_zero_iff.mp hl).2
    rw [log_mul hl hr, log_mul (div_pos hp hd).ne' hcount, log_div hp.ne' hd.ne',
      ih (lt_of_le_of_ne (assignments_nonneg hd hd' x y) (Ne.symm hr)), logChoices_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma row_multiplicities (hd : 0 < d) (hd' : d < 1) (x : Word q) :
    row d x ≤ x.length * noise d +
      ∑ a, log (x.count a) * ((1-d)*x.count a) := by
  have point (y : Word q) (hy : 0 < channel d x y) :
      log (channel d x y) ≤ (x.length*log d +
        (log (1-d) - log d)*y.length) + logChoices x y := by
    have h := channel_le_assignments hd hd' x y
    have ht := pos_of_mul_pos_right (hy.trans_le h) (by positivity)
    apply (log_le_log hy h).trans
    rw [log_mul (by positivity) ht.ne', log_pow, log_assignments hd hd' x y ht, add_assoc]
  apply (avg_le hd hd' x point).trans
  rw [avg_add, avg_add, avg_const, avg_mul, avg_length]
  unfold logChoices
  rw [avg_sum]
  simp only [avg_mul, count_avg, noise, phi]
  exact le_of_eq (by ring)

end

end TruthMines.Results.DeletionCrossover
