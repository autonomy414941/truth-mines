module

public import TruthMines.Results.LargeAlphabetDeletion.Potential

/-!
# Converse for the first correction

The potential appears once at the front of a whole word. It is
nonnegative, so discarding it in the wordwise entropy estimate costs
nothing. Its increments normalize the score when an extension is made.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

open Filter

def totalTariff (d ε K : ℝ) : Word q → ℝ
  | [] => 0
  | a::y => tariff d ε K a y + totalTariff d ε K y

def logWeight (d ε K : ℝ) (y : Word q) : ℝ :=
  totalTariff d ε K y + ε*flag y - y.length*log (q+slack d ε)

variable {ε K : ℝ}

lemma logWeight_step (hd : 0 < d) (hd' : d < 1) (he : 0 < ε) (hk : 0 < K)
    (hl : large q d ε K) (y : Word q) :
    ∑ a : Fin q, exp (logWeight d ε K (a::y)) ≤ exp (logWeight d ε K y) := by
  have ht := slack_pos hd hd' he
  have hz : 0 < (q:ℝ)+slack d ε := by positivity
  have step (a : Fin q) : logWeight d ε K (a::y) =
      increment d ε K a y + (logWeight d ε K y - ε*flag y - log (q+slack d ε)) := by
    rw [logWeight, logWeight, totalTariff, increment, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [step, exp_add]
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (partition hd hd' he hk hl y) (exp_pos _).le).trans
  rw [exp_sub, exp_sub, exp_log hz]
  apply le_of_eq
  field_simp

lemma row_tariff (h : ∀ (a : Fin q) (x : Word q),
    loss d a x ≤ (1-d)*avg d x (tariff d ε K a)) (x : Word q) :
    row d x ≤ x.length * noise d + avg d x (totalTariff d ε K) := by
  induction x with
  | nil => simp [row, channel, totalTariff]
  | cons a x ih =>
    rw [row_cons, avg_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp only [totalTariff, avg_add]
    linarith only [ih, h a x]

lemma information_sharp (hd : 0 < d) (hd' : d < 1) (he : 0 < ε) (hk : 0 < K)
    (hl : large q d ε K) (h : ∀ (a : Fin q) (x : Word q),
      loss d a x ≤ (1-d)*avg d x (tariff d ε K a)) (P : Law q n) :
    information d P ≤ n*(noise d + (1-d)*log (q+slack d ε)) + log ((n:ℝ)+1) := by
  have bound := kraft_of_step (logWeight (q := q) d ε K) (by simp [logWeight, totalTariff, flag])
    (logWeight_step hd hd' he hk hl) n
  apply information_of_gibbs P _ (gibbs_of_kraft hd hd' P _ bound)
  intro x hx
  have e : avg d x (logWeight d ε K) =
      avg d x (totalTariff d ε K) + ε * avg d x flag -
        ((1-d)*x.length)*log (q+slack d ε) := by
    rw [← avg_length x, ← avg_mul]
    simp only [logWeight, avg, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, sum_mul, mul_assoc]
  have hp : 0 ≤ avg d x flag :=
    sum_nonneg fun y _ => mul_nonneg (channel_nonneg hd hd' x y) (flag_nonneg y)
  rw [e, ← (mem_words x n).mp hx]
  linarith only [row_tariff h x, mul_nonneg he.le hp]

theorem capacity_sharp (hd : 0 < d) (hd' : d < 1) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, capacity q d ≤ noise d + (1-d)*log (q+slack d ε) := by
  obtain ⟨K,hk,h⟩ := sharp_price hd hd' he
  filter_upwards [eventually_ge_atTop 2, eventually_large d K he] with q hq hl
  exact capacity_le_of_information hq hd hd' fun _ P => information_sharp hd hd' he hk hl h P

end

end TruthMines.Results.LargeAlphabetDeletion
