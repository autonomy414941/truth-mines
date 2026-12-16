module

public import TruthMines.LargeAlphabetDeletion.Price

/-!
# A single output law for all inputs

Assign a weight to a trace by rewarding equal letters at distance one and
two. The partition function per symbol is bounded by the alphabet size plus
a constant. The reward offsets the full ambiguity bound, word by word.
-/

@[expose] public section

namespace TruthMines.LargeAlphabetDeletion

noncomputable section

open Finset Real

variable {q n : ℕ} {d : ℝ}

def reward (d : ℝ) (a : Fin q) (y : Word q) : ℝ :=
  priceOne d * hit a 0 y + priceTwo d * hit a 1 y

def energy (d : ℝ) : Word q → ℝ
  | [] => 0
  | a :: y => reward d a y + energy d y

lemma energy_cons (a : Fin q) (x : Word q) :
    avg d (a::x) (energy d) = avg d x (energy d) +
      (1-d)*(priceOne d * prob d a 0 x + priceTwo d * prob d a 1 x) := by
  rw [avg_cons]
  simp only [energy, reward, avg_add, avg_mul, prob]
  ring

lemma row_le (hd : 0 < d) (hd' : d < 1) (x : Word q) :
    row d x ≤ x.length * noise d + avg d x (energy d) := by
  induction x with
  | nil => simp [row, channel, energy]
  | cons a x ih =>
    rw [row_cons, energy_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, loss_price hd hd' a x]

lemma hit_sum (i : ℕ) (y : Word q) : ∑ a : Fin q, hit a i y ≤ 1 := by
  unfold hit
  cases y[i]? <;> simp

/-- An upper bound for the excess one-letter partition sum. -/
def excess (d : ℝ) : ℝ := exp (priceOne d + priceTwo d) - 1

lemma excess_nonneg (hd : 0 < d) (hd' : d < 1) : 0 ≤ excess d :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (add_nonneg (priceOne_nonneg hd hd')
    (priceTwo_nonneg hd hd')))

lemma reward_sum (hd : 0 < d) (hd' : d < 1) (y : Word q) :
    ∑ a : Fin q, exp (reward d a y) ≤ q + excess d := by
  let A := exp (priceOne d)
  let B := exp (priceTwo d)
  have ha : 1 ≤ A := one_le_exp_iff.mpr (priceOne_nonneg hd hd')
  have hb : 1 ≤ B := one_le_exp_iff.mpr (priceTwo_nonneg hd hd')
  have point (a : Fin q) :
      exp (reward d a y) ≤ 1 + (A-1)*B*hit a 0 y + (B-1)*hit a 1 y := by
    unfold reward hit
    split <;> split <;> simp only [mul_zero, mul_one, add_zero, zero_add, exp_add, exp_zero]
    · change A*B ≤ _
      exact le_of_eq (by ring)
    · change A ≤ _
      nlinarith
    · change B ≤ _
      linarith
    · exact le_rfl
  apply (sum_le_sum (s := univ) (fun a _ => point a)).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 := mul_le_mul_of_nonneg_left (hit_sum 0 y)
    (mul_nonneg (sub_nonneg.mpr ha) (zero_le_one.trans hb))
  have h2 := mul_le_mul_of_nonneg_left (hit_sum 1 y) (sub_nonneg.mpr hb)
  rw [excess, exp_add]
  change _ ≤ (q : ℝ) + (A*B-1)
  linarith

def logZ (q : ℕ) (d : ℝ) : ℝ := log (q + excess d)

def score (d : ℝ) (y : Word q) : ℝ := energy d y - y.length * logZ q d

lemma score_sum (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (y : Word q) :
    ∑ a : Fin q, exp (score d (a::y)) ≤ exp (score d y) := by
  have pos : 0 < (q : ℝ) + excess d := add_pos_of_pos_of_nonneg
    (by exact_mod_cast hq) (excess_nonneg hd hd')
  have step (a : Fin q) : score d (a::y) = reward d a y + (score d y - logZ q d) := by
    simp only [score, energy, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [step, exp_add]
  rw [← sum_mul, exp_sub, logZ, exp_log pos]
  apply (mul_le_mul_of_nonneg_right (reward_sum hd hd' y)
    (div_nonneg (exp_pos _).le pos.le)).trans
  rw [mul_div_cancel₀ _ pos.ne']

lemma kraft_of_step (f : Word q → ℝ) (h0 : f [] = 0)
    (step : ∀ y, ∑ a : Fin q, exp (f (a::y)) ≤ exp (f y)) (n : ℕ) :
    ∑ y ∈ traces q n, exp (f y) ≤ (n : ℝ) + 1 := by
  induction n with
  | zero => simp [traces, h0]
  | succ n ih =>
    rw [traces_sum, sum_comm]
    have h := (sum_le_sum (s := traces q n) (fun y _ => step y)).trans ih
    simpa [h0, add_comm, add_assoc, add_left_comm] using add_le_add_right h 1

lemma kraft (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    ∑ y ∈ traces q n, exp (score d y) ≤ (n : ℝ) + 1 :=
  kraft_of_step (score d) (by simp [score, energy]) (score_sum hq hd hd') n

lemma marginal_avg (P : Law q n) (f : Word q → ℝ) :
    ∑ x ∈ words q n, P.p x * avg d x f =
      ∑ y ∈ traces q n, marginal d P y * f y := by
  calc
    _ = ∑ x ∈ words q n, P.p x * ∑ y ∈ traces q n, channel d x y * f y := by
      apply sum_congr rfl
      intro x hx
      rw [avg_extend ((mem_words x n).mp hx).le]
    _ = _ := by
      simp only [marginal, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm]

lemma marginal_sum (P : Law q n) : ∑ y ∈ traces q n, marginal d P y = 1 := by
  simpa only [avg_const, mul_one, P.total] using
    (marginal_avg (d := d) P (fun _ => 1)).symm

lemma gibbs_of_kraft (hd : 0 < d) (hd' : d < 1) (P : Law q n) (f : Word q → ℝ)
    (bound : ∑ y ∈ traces q n, exp (f y) ≤ (n : ℝ) + 1) :
    ∑ y ∈ traces q n, marginal d P y * f y -
      ∑ y ∈ traces q n, marginal d P y * log (marginal d P y) ≤ log ((n : ℝ)+1) := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have point (y : Word q) :
      marginal d P y * f y - marginal d P y * log (marginal d P y) -
        marginal d P y * log ((n : ℝ)+1) ≤ exp (f y)/((n : ℝ)+1) - marginal d P y := by
    have nonneg : 0 ≤ marginal d P y := sum_nonneg fun x hx =>
      mul_nonneg (P.nonneg x hx) (channel_nonneg hd hd' x y)
    have h := log_loss nonneg (div_pos (exp_pos (f y)) hn)
    rw [log_div (exp_pos _).ne' hn.ne', log_exp] at h
    linarith only [h]
  have h := sum_le_sum (s := traces q n) (fun y _ => point y)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib,
    marginal_sum, one_mul] at h
  simp only [div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  linarith only [h, (div_le_one hn).mpr bound]

lemma gibbs (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (P : Law q n) :
    ∑ y ∈ traces q n, marginal d P y * score d y -
      ∑ y ∈ traces q n, marginal d P y * log (marginal d P y) ≤ log ((n : ℝ)+1) :=
  gibbs_of_kraft hd hd' P (score d) (kraft hq hd hd' n)

lemma information_of_gibbs (P : Law q n) (f : Word q → ℝ) {U : ℝ}
    (entropy : ∑ y ∈ traces q n, marginal d P y * f y -
      ∑ y ∈ traces q n, marginal d P y * log (marginal d P y) ≤ log ((n : ℝ)+1))
    (part : ∀ x ∈ words q n, row d x ≤ n * U + avg d x f) :
    information d P ≤ n * U + log ((n : ℝ)+1) := by
  have h := sum_le_sum (s := words q n)
    (fun x hx => mul_le_mul_of_nonneg_left (part x hx) (P.nonneg x hx))
  simp only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul] at h
  rw [marginal_avg] at h
  change (∑ x ∈ words q n, P.p x * (row d x -
    avg d x (fun y => log (marginal d P y)))) ≤ _
  simp only [mul_sub, sum_sub_distrib]
  rw [marginal_avg]
  linarith only [h, entropy]

theorem information_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (P : Law q n) :
    information d P ≤ n * (noise d + (1-d) * logZ q d) + log ((n : ℝ)+1) := by
  have part (x : Word q) (hx : x ∈ words q n) :
      row d x ≤ n * (noise d + (1-d)*logZ q d) + avg d x (score d) := by
    have e : avg d x (score d) = avg d x (energy d) -
        ((1-d)*x.length)*logZ q d := by
      rw [← avg_length x]
      simp only [score, avg, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
    rw [e, ← (mem_words x n).mp hx]
    linarith only [row_le hd hd' x]
  exact information_of_gibbs P (score d) (gibbs hq hd hd' P) part

end

end TruthMines.LargeAlphabetDeletion
