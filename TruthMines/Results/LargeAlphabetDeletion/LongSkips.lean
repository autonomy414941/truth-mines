module

public import TruthMines.Results.LargeAlphabetDeletion.Collisions

/-!
# Long skips cost arbitrarily little per match at lags two and three

When the first possible match is far away, retaining one or two of the
intervening letters is much more likely than deleting them all. The
first three trace probabilities obey a triangular recursion.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma prob_third (a b : Fin q) (x : Word q) :
    prob d a 2 (b::x) = d * prob d a 2 x + (1-d)*prob d a 1 x := by
  unfold prob
  rw [avg_cons]
  rfl

lemma skip_ratios (hd : 0 < d) (hd' : d < 1) (a : Fin q) (m : ℕ) (x : Word q)
    (h : prob d a 0 x < (1-d)*d^m) :
    ((m:ℝ)+1)*(1-d)*prob d a 0 x ≤ d*prob d a 1 x ∧
    m*(1-d)*prob d a 1 x ≤ 2*d*prob d a 2 x := by
  have hs := sub_pos.mpr hd'
  have step (k : ℕ) (b : Fin q) (y : Word q)
      (e : prob d a 0 (b::y) < (1-d)*d^k) : prob d a 0 (b::y) = d*prob d a 0 y := by
    rw [prob_first] at e ⊢
    split at e
    · have hp := mul_nonneg hd.le (prob_nonneg hd hd' a 0 y)
      have hk := mul_le_of_le_one_right hs.le (pow_le_one₀ hd.le hd'.le (n := k))
      linarith
    simp_all only [ite_false, add_zero]
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul]
    refine ⟨?_, mul_nonneg (by positivity) (prob_nonneg hd hd' a 2 x)⟩
    cases x with
    | nil => simp [prob, hit]
    | cons b x =>
      rw [step 0 b x h, prob_second]
      linarith only [mul_nonneg hd.le (mul_nonneg hd.le (prob_nonneg hd hd' a 1 x))]
  | succ m ih =>
    cases x with
    | nil => simp [prob, hit]
    | cons b x =>
      have e := step (m+1) b x h
      rw [e, pow_succ, ← mul_assoc, mul_comm _ d] at h
      obtain ⟨h0,h1⟩ := ih x ((mul_lt_mul_iff_right₀ hd).mp h)
      rw [e, prob_second, prob_third, Nat.cast_add, Nat.cast_one]
      constructor
      · linarith only [mul_le_mul_of_nonneg_left h0 hd.le]
      · linarith only [mul_le_mul_of_nonneg_left h1 hd.le, mul_le_mul_of_nonneg_left h0 hs.le]

theorem long_skips (hd : 0 < d) (hd' : d < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℕ} (a : Fin q) (x : Word q), prob d a 0 x < δ →
      loss d a x ≤ (1-d) * (ε*prob d a 1 x + ε*prob d a 2 x) := by
  have hs := sub_pos.mpr hd'
  obtain ⟨m, hm⟩ := exists_nat_gt
    (max (priceOne d*d) (priceTwo d*(2*d)) / (ε*(1-d)))
  obtain ⟨hA,hB⟩ := max_lt_iff.mp ((div_lt_iff₀ (mul_pos he hs)).mp hm)
  refine ⟨(1-d)*d^m, by positivity, ?_⟩
  intro q a x hx
  obtain ⟨h0,h1⟩ := skip_ratios hd hd' a m x hx
  apply (loss_price hd hd' a x).trans
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply add_le_add
  · apply (mul_le_mul_iff_right₀ hd).mp
    have hc : priceOne d*d ≤ ((m:ℝ)+1)*(ε*(1-d)) := by
      linarith only [hA, mul_pos he hs]
    linarith only [mul_le_mul_of_nonneg_left h0 he.le,
      mul_le_mul_of_nonneg_right hc (prob_nonneg hd hd' a 0 x)]
  · apply (mul_le_mul_iff_right₀ (show 0 < 2*d by positivity)).mp
    linarith only [mul_le_mul_of_nonneg_left h1 he.le,
      mul_le_mul_of_nonneg_right hB.le (prob_nonneg hd hd' a 1 x)]

end

end TruthMines.Results.LargeAlphabetDeletion
