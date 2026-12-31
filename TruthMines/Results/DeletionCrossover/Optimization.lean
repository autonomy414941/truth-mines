module

public import TruthMines.Results.DeletionCrossover.Envelope
public import TruthMines.Results.DeletionCrossover.Collisions

/-!
# The scalar converse uniformly in the survival probability

Small groups lose almost the linear price per extra copy. For a large
group the exact penalty need not be nearly linear, but already dominates
the entire log benefit above a well-chosen comparison group.
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

variable {p L : ℝ}

/-- The optimizing integer at the lower price gives a bound for the
change in the envelope when the price is reduced. -/
lemma reduce_price (hp : 0 < p) (hL : 0 < L) (hl : 1 ≤ log L)
    (ht : 132*log L ≤ L) (hk : 0 < k) :
    gain (p*(L-66*log L)) k ≤ envelope (p*L) + 132*log L/L := by
  let A := p*(L - 66*log L)
  have hA : 0 < A := mul_pos hp (by linarith)
  have hlog : 0 ≤ log L := by linarith
  apply (gain_le_envelope hA hk).trans
  have hc : 0 ≤ (copies A:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast copies_pos hA)
  have b : ((copies A:ℝ)-1)*p*L ≤ 4 := by
    have h := copies_size hA
    unfold A at h
    linarith only [h, mul_le_mul_of_nonneg_left ht (mul_nonneg hc hp.le)]
  have he := gain_le_envelope (mul_pos hp hL) (copies_pos hA)
  apply le_trans _ (add_le_add_left he _)
  rw [envelope, gain, gain, ← sub_le_iff_le_add', le_div_iff₀ hL]
  unfold A
  linarith only [mul_le_mul_of_nonneg_right b hlog]

lemma large_comparison (hp : 0 < p) (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (hk : 0 < k) (hm : p*k ≤ L+1) :
    log k ≤ envelope (p*L) + 4*log L := by
  have hL' : 0 < L := by linarith
  let j := ⌈1/(p*L)⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have h₁ : 1 ≤ j*(p*L) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have h₂ : (j-1)*(p*L) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact (sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le)
  have h₃ : (k : ℝ) ≤ j*L^3 := by
    have hL2 : L+1 ≤ L^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (k:ℝ)),
      mul_le_mul_of_nonneg_left (hm.trans hL2) (by positivity : 0 ≤ (j:ℝ)*L)]
  have h := log_le_log (by positivity) h₃
  rw [log_mul (by positivity) (by positivity), log_pow] at h
  norm_num at h
  have b := gain_le_envelope (mul_pos hp hL') hj
  rw [gain] at b
  linarith only [h, b, h₂, hl]

lemma effective_price (hp : 0 < p) (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (ht : 132*log L ≤ L) (hk : 2 ≤ k) (hm : p*k ≤ L+1) :
    log k - ((L-2*log L) * ((k-1)*p) / 2) / (1+p*k) ≤
      envelope (p*L) + 132*log L/L := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl' : 0 ≤ log L := by linarith
  have hL' : 0 < L := by linarith
  have h₁ : p*k ≤ 2*((k-1)*p) := by nlinarith
  by_cases h : (k-1)*p*L ≤ 32*log L
  · have h₂ : (L-66*log L)*(1+p*k) ≤ L-2*log L := by
      linarith only [h, mul_le_mul_of_nonneg_right h₁ hL'.le,
        show 0 ≤ log L * (p*k) by positivity]
    apply le_trans _ (reduce_price hp hL' hl ht (show 0 < k by omega))
    rw [gain, sub_le_sub_iff_left, le_div_iff₀ (by positivity)]
    have h₃ : 0 ≤ (k-1)*p := mul_nonneg (by linarith) hp.le
    linarith only [mul_le_mul_of_nonneg_right h₂ h₃]
  have h₂ : 4*log L ≤ ((L-2*log L)*((k-1)*p)/2)/(1+p*k) := by
    rw [le_div_iff₀ (by positivity)]
    have h₃ : 0 ≤ (k-1)*p := mul_nonneg (by linarith) hp.le
    linarith only [h, mul_le_mul_of_nonneg_right ht h₃,
      mul_le_mul_of_nonneg_right h₁ hl', mul_nonneg h₃ hl']
  apply le_add_of_le_of_nonneg _ (by positivity)
  linarith only [h₂, large_comparison hp hL hl (show 0 < k by omega) hm]

lemma multiplicity_bound (hd : 0 < d) (hd' : d < 1) (hL : 2 ≤ L) (hl : 1 ≤ log L)
    (ht : 132*log L ≤ L) (k : ℕ) (hm : (1-d)*k ≤ L+1) :
    log k * ((1-d)*k) - (L-2*log L) * waste d k ≤
      (envelope ((1-d)*L) + 132*log L/L) * ((1-d)*k) := by
  have hL' : 0 < L := by linarith
  have hl' : 0 ≤ log L := by linarith
  have hp := sub_pos.mpr hd'
  by_cases hk : 2 ≤ k
  · have hprice := mul_le_mul_of_nonneg_right (effective_price hp hL hl ht hk hm)
      (by positivity : 0 ≤ (1-d)*k)
    apply le_trans _ hprice
    rw [sub_mul (log k), sub_le_sub_iff_left, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (waste_lower hd hd' k)
      (show 0 ≤ L-2*log L by linarith)]
  have he := envelope_nonneg (mul_pos hp hL')
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · simp [waste]
  simp [waste]
  positivity

end

end TruthMines.Results.DeletionCrossover
