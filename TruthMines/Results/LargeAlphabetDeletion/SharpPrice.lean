module

public import TruthMines.Results.LargeAlphabetDeletion.LongSkips

/-!
# A sharp first-order price for first-flag ambiguity

A balanced entropy tangent charges the leading price when dropping has
the greater mass. In the other direction use an asymmetric tangent and
the injection into traces with two visible repeats. A third lag controls
the cost of this asymmetry when matches are very far away.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

/-- The extra cost on double matches may grow as the error tolerance falls. -/
def surcharge (d t : ℝ) : ℝ := (log (t+1) - log t) / (1-d)^2

lemma surcharge_pos (hd' : d < 1) {t : ℝ} (ht : 0 < t) : 0 < surcharge d t :=
  div_pos (sub_pos.mpr (log_lt_log ht (by linarith))) (pow_pos (sub_pos.mpr hd') _)

lemma local_mix (hd : 0 < d) (hd' : d < 1) {t : ℝ} (ht : 0 < t)
    (a : Fin q) (x y : Word q) :
    mix (d*channel d x (a::y)) ((1-d)*channel d x y) ≤
      ((1-d)*swapPrice d)*channel d x (a::y) + ((1-d)*t)*channel d x y +
        ((1-d)*surcharge d t)*
          (channel d x (witnessTrace a y) * doubleHit a (witnessTrace a y)) := by
  have hs := sub_pos.mpr hd'
  have ha := mul_nonneg hd.le (channel_nonneg hd hd' x (a::y))
  have hb := mul_nonneg hs.le (channel_nonneg hd hd' x y)
  have hc := mul_nonneg (channel_nonneg hd hd' x (witnessTrace a y))
    (doubleHit_nonneg a (witnessTrace a y))
  have K := surcharge_pos hd' ht
  rcases le_or_gt ((1-d)*channel d x y) (d*channel d x (a::y)) with h|h
  · have l := mix_plane ha hb one_pos one_pos
    rw [one_add_one_eq_two, log_one, sub_zero] at l
    rw [swapPrice_mul hd']
    linarith only [l, mul_le_mul_of_nonneg_right h (log_pos (show (1:ℝ) < 2 by norm_num)).le,
      mul_nonneg ht.le hb, mul_nonneg (mul_nonneg hs.le K.le) hc]
  · have l := mix_plane ha hb ht one_pos
    rw [log_one, sub_zero] at l
    have e : (1-d)*surcharge d t*(1-d) = log (t+1) - log t := by
      unfold surcharge
      field_simp
    have u := mul_le_mul_of_nonneg_left (charge hd hd' a x y h) (mul_nonneg hs.le K.le)
    rw [← mul_assoc, e] at u
    have v : log (t+1) ≤ t := by linarith only [log_le_sub_one_of_pos (by positivity : 0 < t+1)]
    linarith only [l, u, mul_le_mul_of_nonneg_left v hb,
      mul_nonneg (mul_nonneg hs.le (swapPrice_pos hd hd').le) (channel_nonneg hd hd' x (a::y))]

lemma loss_local (hd : 0 < d) (hd' : d < 1) {t : ℝ} (ht : 0 < t) (a : Fin q) (x : Word q) :
    loss d a x ≤ (1-d)*(swapPrice d * prob d a 0 x + t + surcharge d t * avg d x (doubleHit a)) := by
  have h := sum_le_sum (s := traces q x.length) (fun y _ => local_mix hd hd' ht a x y)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, channel_sum, mul_one,
    ← prob_first_sum] at h
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_left (witness_sum hd hd' a x)
    (mul_nonneg (sub_nonneg.mpr hd'.le) (surcharge_pos hd' ht).le)]

def tariff (d ε K : ℝ) (a : Fin q) (y : Word q) : ℝ :=
  swapPrice d * hit a 0 y + ε * (nearHits a y + hit a 2 y) + K * doubleHit a y

/-- The same prices apply to every alphabet, input word and position. -/
theorem sharp_price (hd : 0 < d) (hd' : d < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} (a : Fin q) (x : Word q),
      loss d a x ≤ (1-d)*avg d x (tariff d ε K a) := by
  obtain ⟨δ, hδ, far⟩ := long_skips hd hd' he
  let K := surcharge d (ε*δ)
  have hk : 0 < K := surcharge_pos hd' (mul_pos he hδ)
  refine ⟨K, hk, ?_⟩
  intro q a x
  have h0 := prob_nonneg hd hd' a 0 x
  have h1 := prob_nonneg hd hd' a 1 x
  have h2 := prob_nonneg hd hd' a 2 x
  have h3 : 0 ≤ avg d x (doubleHit a) :=
    sum_nonneg fun y _ => mul_nonneg (channel_nonneg hd hd' _ _) (doubleHit_nonneg _ _)
  have hs := sub_pos.mpr hd'
  unfold tariff nearHits
  simp only [avg_add, avg_mul]
  change loss d a x ≤ (1-d)*(swapPrice d * prob d a 0 x +
    ε*(prob d a 0 x + prob d a 1 x + prob d a 2 x) + K*avg d x (doubleHit a))
  rcases lt_or_ge (prob d a 0 x) δ with h|h
  · apply (far a x h).trans
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith only [mul_nonneg (swapPrice_pos hd hd').le h0, mul_nonneg he.le h0, mul_nonneg hk.le h3]
  apply (loss_local hd hd' (mul_pos he hδ) a x).trans
  apply mul_le_mul_of_nonneg_left _ hs.le
  change swapPrice d * prob d a 0 x + ε*δ + K * avg d x (doubleHit a) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h he.le, mul_nonneg he.le h1, mul_nonneg he.le h2]

end

end TruthMines.Results.LargeAlphabetDeletion
