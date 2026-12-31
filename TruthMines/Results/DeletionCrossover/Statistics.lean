module

public import TruthMines.Results.LargeAlphabetDeletion.Main

/-!
# The multiplicities and length of a random trace
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

lemma avg_sub (x : Word q) (f g : Word q → ℝ) :
    avg d x (fun y => f y - g y) = avg d x f - avg d x g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_sum (x : Word q) (f : Fin q → Word q → ℝ) :
    avg d x (fun y => ∑ a, f a y) = ∑ a, avg d x (f a) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

lemma avg_le (hd : 0 < d) (hd' : d < 1) (x : Word q) {f g : Word q → ℝ}
    (h : ∀ y, 0 < channel d x y → f y ≤ g y) : avg d x f ≤ avg d x g := by
  apply sum_le_sum
  intro y _
  rcases (channel_nonneg hd hd' x y).eq_or_lt with he|hp
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h y hp) hp.le

lemma secondMoment (x : Word q) :
    avg d x (fun y => (y.length : ℝ)^2) =
      ((1-d)*x.length)^2 + d*((1-d)*x.length) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [avg_cons]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_sq, one_pow, mul_one]
    rw [avg_add, avg_add, avg_mul, avg_const, avg_length, ih]
    ring

lemma count_sum (x : Word q) : ∑ a, (x.count a : ℝ) = x.length := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp [List.count_cons, apply_ite Nat.cast, sum_add_distrib, ih]

lemma count_avg (x : Word q) (a : Fin q) :
    avg d x (fun y => (y.count a : ℝ)) = (1-d)*x.count a := by
  induction x with
  | nil => simp
  | cons b x ih =>
    rw [avg_cons]
    by_cases h : b = a
    · subst b
      simp only [List.count_cons_self, Nat.cast_add, Nat.cast_one, avg_add, avg_const, ih]
      ring
    simp [h, ih]
    ring

def present (a : Fin q) (x : Word q) : ℝ := if a ∈ x then 1 else 0

lemma present_avg (x : Word q) (a : Fin q) :
    avg d x (present a) = 1 - d ^ x.count a := by
  induction x with
  | nil => simp [present]
  | cons b x ih =>
    rw [avg_cons, ih]
    by_cases h : b = a
    · subst b
      simp only [List.count_cons_self, pow_succ, present, List.mem_cons,
        true_or, ite_true, avg_const]
      ring
    simp only [present, List.mem_cons, Ne.symm h, false_or, List.count_cons_of_ne h]
    unfold present at ih
    rw [ih]
    ring

/-- All repeated output letters, whatever the distance to their next copy. -/
def duplicates (y : Word q) : ℝ := ∑ a, ((y.count a : ℝ) - present a y)

lemma duplicates_cons (a : Fin q) (y : Word q) :
    duplicates (a :: y) = present a y + duplicates y := by
  have point (b : Fin q) : (((a::y).count b : ℝ) - present b (a::y)) =
      (if a = b then present a y else 0) + (y.count b - present b y) := by
    by_cases h : a = b
    · subst b
      simp [present]
    simp [present, h, Ne.symm h]
  simp only [duplicates, point, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]

lemma duplicates_avg (x : Word q) :
    avg d x duplicates =
      ∑ a, ((1-d)*x.count a - (1 - d ^ x.count a)) := by
  unfold duplicates
  rw [avg_sum]
  simp only [avg_sub, count_avg, present_avg]

end

end TruthMines.Results.DeletionCrossover
