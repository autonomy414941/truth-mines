module

public import TruthMines.Results.LargeAlphabetDeletion.Converse

/-!
# A uniform input lower bound

A trace beginning at either member of a repeated pair has the same suffix
law. In the first-flag chain rule every adjacent pair can contribute.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

/-- Ambiguity guaranteed by two identical input letters. -/
def bonus (d : ℝ) : ℝ := 2 * (d*(1-d)) * log 2

lemma bonus_pos (hd : 0 < d) (hd' : d < 1) : 0 < bonus d := by
  have hs := sub_pos.mpr hd'
  have := log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold bonus
  positivity

lemma loss_nonneg (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    0 ≤ loss d a x :=
  sum_nonneg fun _ _ => mix_nonneg (mul_nonneg hd.le (channel_nonneg hd hd' _ _))
    (mul_nonneg (sub_nonneg.mpr hd'.le) (channel_nonneg hd hd' _ _))

lemma loss_repeat (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    bonus d ≤ loss d a (a::x) := by
  have hs := sub_pos.mpr hd'
  have t (y : Word q) : d*channel d x y ≤ channel d (a::x) y := by
    cases y with
    | nil => simp [channel]
    | cons b y =>
      rw [channel]
      exact le_add_of_nonneg_right
        (ite_nonneg (mul_nonneg hs.le (channel_nonneg hd hd' x y)) le_rfl)
  have step (y : Word q) :
      channel d x y * bonus d ≤
        mix (d*channel d (a::x) (a::y)) ((1-d)*channel d (a::x) y) := by
    have nonneg := channel_nonneg hd hd' x y
    have h1 := mul_nonneg hd.le (channel_nonneg hd hd' x (a::y))
    have h2 := mul_le_mul_of_nonneg_left (t y) hs.le
    rw [bonus, show channel d x y * (2 * (d*(1-d)) * log 2) =
      2 * (d * ((1-d) * channel d x y)) * log 2 by ring]
    apply mix_lower (by positivity)
    · apply mul_le_mul_of_nonneg_left _ hd.le
      rw [channel, ite_eq_left rfl]
      linarith
    linarith
  have h := sum_le_sum (s := traces q (a::x).length) (fun y _ => step y)
  rw [← avg_extend (by simp : x.length ≤ (a::x).length) (fun _ => bonus d), avg_const] at h
  exact h

lemma loss_sum (hd : 0 < d) (hd' : d < 1) (x : Word q) (hx : x ≠ []) :
    bonus d ≤ ∑ a : Fin q, loss d a x := by
  cases x with
  | nil => contradiction
  | cons a x =>
    exact (loss_repeat hd hd' a x).trans
      (single_le_sum (f := fun b => loss d b (a::x))
        (fun b _ => loss_nonneg hd hd' b (a::x)) (mem_univ a))

def uniformLaw (hq : 0 < q) (n : ℕ) : Law q n where
  p _ := ((q : ℝ)^n)⁻¹
  nonneg _ _ := by positivity
  total := by
    simp only [sum_const, card_words, nsmul_eq_mul, Nat.cast_pow]
    exact mul_inv_cancel₀ (by positivity)

lemma uniform_rows (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    ((n:ℝ)+1) * noise d + n * (bonus d / q) ≤
      ∑ x ∈ words q (n+1), (uniformLaw hq (n+1)).p x * row d x := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero]
    conv_lhs => rw [← one_mul (noise d), ← (uniformLaw hq 1).total, sum_mul]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ ((uniformLaw hq 1).nonneg x hx)
    cases x with
    | nil => simp at hx
    | cons a x =>
      have : x = [] := by simpa using hx
      subst x
      rw [row_cons]
      have h := loss_nonneg hd hd' a ([] : Word q)
      simpa [row, channel] using h
  | succ n ih =>
    have step (x : Word q) (hx : x ∈ words q (n+1)) :
        (uniformLaw hq (n+1)).p x * (row d x + (noise d + bonus d/q)) ≤
          ∑ a : Fin q, (uniformLaw hq (n+2)).p (a::x) * row d (a::x) := by
      have h := loss_sum hd hd' x (by intro h; simp [h] at hx)
      simp only [uniformLaw, row_cons, ← mul_sum, sum_add_distrib, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show (q:ℝ)^(n+2) = (q:ℝ)^(n+1)*q from pow_succ _ _]
      field_simp
      linarith
    have h := sum_le_sum (s := words q (n+1)) step
    rw [words_sum (n+1), sum_comm]
    apply le_trans _ h
    simp only [mul_add, sum_add_distrib, ← sum_mul, Law.total, one_mul, Nat.cast_add, Nat.cast_one]
    linarith only [ih]

/-- Probability of the trace times q raised to its length. -/
def scaled (hq : 0 < q) (d : ℝ) (n : ℕ) (y : Word q) : ℝ :=
  marginal d (uniformLaw hq n) y * q ^ y.length

lemma scaled_nil (hq : 0 < q) (n : ℕ) :
    scaled hq d (n+1) [] = d * scaled hq d n [] := by
  unfold scaled marginal
  rw [words_sum]
  simp only [uniformLaw, channel, List.length_nil, pow_zero, mul_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  field_simp

lemma scaled_cons (hq : 0 < q) (n : ℕ) (a : Fin q) (y : Word q) :
    scaled hq d (n+1) (a::y) = d * scaled hq d n (a::y) + (1-d)*scaled hq d n y := by
  unfold scaled marginal
  rw [words_sum, sum_comm]
  simp only [uniformLaw, channel, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [List.length_cons, pow_succ]
  field_simp

lemma scaled_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) (y : Word q) :
    scaled hq d (n+1) y ≤ 1 - d*(1-d) := by
  have hs := sub_pos.mpr hd'
  induction n generalizing y with
  | zero =>
    cases y with
    | nil =>
      rw [scaled_nil]
      have h : scaled hq d 0 [] = 1 := by simp [scaled, marginal, uniformLaw, words, channel]
      rw [h]
      nlinarith [sq_nonneg (1-d)]
    | cons a y =>
      rw [scaled_cons]
      have e : scaled hq d 0 (a::y) = 0 := by simp [scaled, marginal, uniformLaw, words, channel]
      have l : scaled hq d 0 y ≤ 1 := by cases y <;> simp [scaled, marginal, uniformLaw, words, channel]
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left l hs.le, sq_nonneg d]
  | succ n ih =>
    cases y with
    | nil =>
      rw [scaled_nil]
      have h : 0 ≤ 1 - d*(1-d) := by nlinarith [sq_nonneg d]
      exact (mul_le_mul_of_nonneg_left (ih []) hd.le).trans (mul_le_of_le_one_left h hd'.le)
    | cons a y =>
      rw [scaled_cons]
      linarith only [mul_le_mul_of_nonneg_left (ih (a::y)) hd.le,
        mul_le_mul_of_nonneg_left (ih y) hs.le]

lemma marginal_pos_of_pos (hd : 0 < d) (hd' : d < 1) (P : Law q n)
    {x y : Word q} (hx : x ∈ words q n) (hp : 0 < P.p x) (hy : 0 < channel d x y) :
    0 < marginal d P y :=
  (mul_pos hp hy).trans_le (single_le_sum (f := fun z => P.p z * channel d z y)
    (fun z hz => mul_nonneg (P.nonneg z hz) (channel_nonneg hd hd' z y)) hx)

lemma uniform_log (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    {x : Word q} (hx : x ∈ words q (n+1)) :
    avg d x (fun y => log (marginal d (uniformLaw hq (n+1)) y)) ≤
      -(d*(1-d)) - (1-d)*x.length*log q := by
  have point (y : Word q) :
      channel d x y * log (marginal d (uniformLaw hq (n+1)) y) ≤
        channel d x y * (-(d*(1-d)) - y.length*log q) := by
    rcases (channel_nonneg hd hd' x y).eq_or_lt with h | h
    · simp [← h]
    apply mul_le_mul_of_nonneg_left _ h.le
    have pos := marginal_pos_of_pos hd hd' (uniformLaw hq (n+1)) hx
      (by simp only [uniformLaw]; positivity) h
    have hp : 0 < (q:ℝ)^y.length := by positivity
    have t := log_le_sub_one_of_pos (mul_pos pos hp)
    rw [log_mul pos.ne' hp.ne', log_pow] at t
    have u := scaled_le hq hd hd' n y
    unfold scaled at u
    linarith
  apply (sum_le_sum (s := traces q x.length) (fun y _ => point y)).trans
  conv_rhs => rw [← avg_length x, ← avg_const (d := d) x (-(d*(1-d)))]
  simp only [avg, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  exact le_refl _

lemma bonus_le (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) :
    bonus d / q ≤ d*(1-d) := by
  have ht : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp := mul_pos hd (sub_pos.mpr hd')
  have hl := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  rw [bonus, div_le_iff₀ (by linarith : 0 < (q:ℝ))]
  nlinarith only [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_left ht hp.le]

theorem information_uniform (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    ((n:ℝ)+1) * (benchmark q d + bonus d/q) ≤
      information d (uniformLaw (by omega : 0 < q) (n+1)) := by
  have hq' : 0 < q := by omega
  let P := uniformLaw hq' (n+1)
  have part (x : Word q) (hx : x ∈ words q (n+1)) :
      P.p x * avg d x (fun y => log (marginal d P y)) ≤
        P.p x * (-(d*(1-d)) - (1-d)*((n:ℝ)+1)*log q) := by
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x hx)
    have h := uniform_log hq' hd hd' hx
    simpa only [(mem_words x _).mp hx, Nat.cast_add, Nat.cast_one] using h
  have h := sum_le_sum (s := words q (n+1)) part
  rw [← sum_mul, P.total, one_mul] at h
  change _ ≤ ∑ x ∈ words q (n+1), P.p x * (row d x - avg d x (fun y => log (marginal d P y)))
  rw [show benchmark q d = (1-d)*log q + noise d by unfold benchmark noise phi; ring]
  simp only [mul_sub, sum_sub_distrib]
  linarith only [uniform_rows hq' hd hd' n, h, bonus_le hq hd hd']

end

end TruthMines.Results.LargeAlphabetDeletion
