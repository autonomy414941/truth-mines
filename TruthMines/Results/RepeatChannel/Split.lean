module

public import TruthMines.Results.RepeatChannel.FlagCost

/-!
# Splitting an exponential test across the first deletion decision
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q n : ℕ} {d u : ℝ}

def totalWeight (n : ℕ) (f : Word q → ℝ) : ℝ := ∑ y ∈ traces q n, exp (f y)

lemma weight_step (n : ℕ) (f : Word q → ℝ) : totalWeight n f ≤ totalWeight (n+1) f := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [mem_traces] at *
    omega
  · exact fun _ _ _ => (exp_pos _).le

def deleted (a : Fin q) (d u : ℝ) (f : Word q → ℝ) (y : Word q) :=
  f y + (if y.head? = some a then log u else 0) - log d

def retained (a : Fin q) (d u : ℝ) (f : Word q → ℝ) (y : Word q) :=
  f (a::y) + log (1-u) - log (1-d)

lemma split_weight (hd : 0 < d) (hd' : d < 1) (hu : 0 < u) (hu' : u < 1)
    (a : Fin q) (f : Word q → ℝ) (n : ℕ) :
    d * totalWeight n (deleted a d u f) + (1-d)*totalWeight n (retained a d u f) ≤
      totalWeight (n+1) f := by
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (weight_step n _) hd.le) le_rfl)
  let gap (y : Word q) := if y.head? = some a then (1-u)*exp (f y) else 0
  have he (y : Word q) : d*exp (deleted a d u f y) = exp (f y) - gap y := by
    unfold gap deleted
    rw [exp_sub, exp_add, exp_log hd, mul_div_cancel₀ _ hd.ne']
    split
    · rw [exp_log hu]
      ring
    simp
  have ht (y : Word q) : (1-d)*exp (retained a d u f y) = (1-u)*exp (f (a::y)) := by
    unfold retained
    rw [exp_sub, exp_add, exp_log (sub_pos.mpr hd'), exp_log (sub_pos.mpr hu'),
      mul_div_cancel₀ _ (sub_pos.mpr hd').ne', mul_comm]
  have hg : ∑ y ∈ traces q (n+1), gap y =
      ∑ y ∈ traces q n, (1-u)*exp (f (a::y)) := by
    rw [traces_sum]
    simp only [gap, List.head?_nil, reduceCtorEq, ite_false, List.head?_cons,
      Option.some.injEq, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
      ite_true, zero_add]
  unfold totalWeight
  rw [mul_sum, mul_sum]
  simp_rw [he, ht]
  rw [sum_sub_distrib, hg, sub_add_cancel]

lemma deletion_surcharge (hd : 0 < d) (hd' : d < 1) (hu : 0 < u) (hu' : u < 1)
    (a : Fin q) (b : Option (Fin q)) (x : Word q) (f : Word q → ℝ) :
    avg d x (fun y => f (collapse b y)) + log u * (first d (some a) x + first d b x)
      - log d ≤ avg d x (fun y => deleted a d u f (collapse b y)) := by
  have hl := log_nonpos hu.le hu'.le
  unfold first
  rw [← avg_add, ← avg_mul, ← avg_add, ← avg_const (d := d) x (log d), ← avg_sub]
  apply avg_le hd hd' x
  intro y _
  unfold deleted
  apply sub_le_sub <;> [skip; exact le_rfl]
  cases y with
  | nil => simp [collapse, near]
  | cons c y =>
    rw [collapse, near, near]
    by_cases h : b = some c
    · simp only [h, ite_true, zero_mul, add_zero]
      split <;> split <;> linarith
    simp only [h, ite_false, zero_mul, add_zero, List.head?_cons,
      Option.some.injEq]
    by_cases he : a = c
    · subst c
      simp
    simp [he, Ne.symm he]

end

end TruthMines.Results.RepeatChannel
