module

public import TruthMines.Results.DeletionCrossover.Statistics

/-!
# A finite-block lower bound from a randomized decoder

The score is the guessing weight of a source word divided by its uniform
prior. Its expected logarithm lower-bounds mutual information. The encoder
may map distinct source words to the same input word.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {m : ℕ} {R : ℝ}

/-- The bound is required for every source word. -/
structure Decoder (q n : ℕ) (d R : ℝ) where
  m : ℕ
  encode : Word q → Word q
  score : Word q → Word q → ℝ
  length : ∀ z ∈ words q m, (encode z).length = n
  nonneg : ∀ z ∈ words q m, ∀ y, 0 ≤ score z y
  budget : ∀ y, ∑ z ∈ words q m, score z y ≤ (q:ℝ)^m
  pos : ∀ z ∈ words q m, ∀ y, 0 < channel d (encode z) y → 0 < score z y
  rate : ∀ z ∈ words q m, R ≤ avg d (encode z) (fun y => log (score z y))

namespace Decoder

variable (T : Decoder q n d R)

def weight (x : Word q) : ℝ :=
  ∑ z ∈ words q T.m, if T.encode z = x then ((q:ℝ)^T.m)⁻¹ else 0

lemma integrate (f : Word q → ℝ) :
    ∑ x ∈ words q n, T.weight x * f x =
      ((q:ℝ)^T.m)⁻¹ * ∑ z ∈ words q T.m, f (T.encode z) := by
  simp only [weight, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [sum_ite_eq, ite_eq_left ((mem_words ..).mpr (T.length z hz))]

def input (hq : 0 < q) : Law q n where
  p := T.weight
  nonneg _ _ := sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl
  total := by
    have h := T.integrate (fun _ => 1)
    simp only [mul_one, sum_const, card_words, nsmul_eq_mul, Nat.cast_pow] at h
    exact h.trans (inv_mul_cancel₀ (by positivity))

lemma weight_pos (hq : 0 < q) {z : Word q} (hz : z ∈ words q T.m) :
    0 < T.weight (T.encode z) := by
  unfold weight
  apply lt_of_lt_of_le _ (single_le_sum (f := fun z' =>
    if T.encode z' = T.encode z then ((q:ℝ)^T.m)⁻¹ else 0)
    (fun _ _ => ite_nonneg (by positivity) le_rfl) hz)
  rw [ite_eq_left rfl]
  positivity

lemma decoding_row (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (z : Word q) (hz : z ∈ words q T.m) :
    R ≤ (row d (T.encode z) - avg d (T.encode z)
        (fun y => log (marginal d (T.input hq) y))) +
      ((∑ y ∈ traces q n, marginal d (T.input hq) y * T.score z y) - 1) := by
  let P := T.input hq
  have hlen := T.length z hz
  have point (y : Word q) :
      channel d (T.encode z) y * log (T.score z y) ≤
        (channel d (T.encode z) y * log (channel d (T.encode z) y) -
          channel d (T.encode z) y * log (marginal d P y)) +
        (marginal d P y * T.score z y - channel d (T.encode z) y) := by
    rcases (channel_nonneg hd hd' (T.encode z) y).eq_or_lt with he|hp
    · have h : 0 ≤ marginal d P y := sum_nonneg fun x hx =>
        mul_nonneg (P.nonneg x hx) (channel_nonneg hd hd' x y)
      simpa only [← he, zero_mul, sub_zero, zero_add] using
        mul_nonneg h (T.nonneg z hz y)
    have hm := marginal_pos_of_pos hd hd' P ((mem_words ..).mpr hlen) (T.weight_pos hq hz) hp
    have hs := T.pos z hz y hp
    have h := log_loss hp.le (mul_pos hm hs)
    rw [log_mul hm.ne' hs.ne'] at h
    linarith only [h]
  apply (T.rate z hz).trans
  unfold row avg
  rw [hlen]
  have h := sum_le_sum (s := traces q n) (fun y _ => point y)
  have he := channel_sum (d := d) (T.encode z)
  rw [hlen] at he
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, he] at h
  exact h

theorem information (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) :
    R ≤ LargeAlphabetDeletion.information d (T.input hq) := by
  let P := T.input hq
  have cost : (∑ z ∈ words q T.m, ∑ y ∈ traces q n, marginal d P y * T.score z y) ≤
      (q:ℝ)^T.m := by
    rw [sum_comm]
    have h := sum_le_sum (s := traces q n) (fun y _ =>
      mul_le_mul_of_nonneg_left (T.budget y) (show 0 ≤ marginal d P y from
        sum_nonneg fun x hx => mul_nonneg (P.nonneg x hx) (channel_nonneg hd hd' x y)))
    simp only [← mul_sum]
    rw [← sum_mul, marginal_sum, one_mul] at h
    exact h
  have h := sum_le_sum (s := words q T.m) (T.decoding_row hq hd hd')
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_words, nsmul_eq_mul,
    Nat.cast_pow, mul_one] at h
  unfold LargeAlphabetDeletion.information
  change _ ≤ ∑ x ∈ words q n, T.weight x * (row d x -
    avg d x (fun y => log (marginal d P y)))
  rw [T.integrate, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm, sum_sub_distrib]
  unfold P at *
  linarith only [cost,h]

include T in
lemma block_bound (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (hn : 0 < n) : R / n ≤ block q d n := by
  have b : BddAbove (Set.range fun P : Law q n =>
      LargeAlphabetDeletion.information d P / n) := by
    cases n with
    | zero => omega
    | succ n => exact rate_bddAbove hq hd hd' n
  apply le_trans _ (le_csSup b (Set.mem_range_self
    (f := fun P : Law q n => LargeAlphabetDeletion.information d P / n) (T.input hq)))
  exact div_le_div_of_nonneg_right (T.information hq hd hd') (by positivity)

end Decoder

end

end TruthMines.Results.DeletionCrossover
