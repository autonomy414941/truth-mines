module

public import TruthMines.Results.OddTensorRank.Focus
public import TruthMines.Results.OddTensorRank.Balance

/-!
# Weighted estimate on a long diameter

Clamp the weighted median to `[w, D-w]`, where `w = √(1-D)`.
The left and right charges add to `D + 2 w³`. For a median tied at a
clamped endpoint, use the smaller charge directly.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.OddTensorRank

private def charge (D w t : ℝ) : ℝ := t + 2 * w^3 * (D-t) / D

private def middle (w : ℝ) : ℝ := (√5 / 2 + w/10) * w

variable {D w : ℝ}

private lemma charge_order (hd : 0 < D) (hw : w ∈ Icc 0 (1/3))
    (he : w^2 = 1-D) : charge D w w ≤ charge D w (D-w) := by
  have hn := hw.1
  have hD : 2*w ≤ D := by nlinarith [hw.2]
  have h : 2*w^3 ≤ D := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hw.2 (sq_nonneg w),
      pow_le_pow_left₀ hn hw.2 2]
  unfold charge
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr h)]

private lemma charge_middle (hd : 0 < D) (hw : w ∈ Icc 0 (1/3))
    (he : w^2 = 1-D) : charge D w w ≤ middle w := by
  have hn := hw.1
  have e : 2 * w * (1-w) ≤ 4/9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ 2/3 - w by linarith [hw.2])]
  have h1 : 2 * w^3 * (D-w) / D ≤ 2 * w^3 * (1-w) := by
    rw [div_le_iff₀ hd,mul_assoc (2*w^3) (1-w) D]
    have h : D-w ≤ (1-w)*D := by nlinarith
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have s' : 301/270 ≤ √5/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have k : 1 + 2*w^2*(1-w) ≤ √5/2 + w/10 := by
    linarith only [mul_le_mul_of_nonneg_left e hn,s',hw.2]
  unfold charge middle
  linarith only [mul_le_mul_of_nonneg_right k hn,h1]

private lemma charge_sum (hd : 0 < D) (w t : ℝ) :
    charge D w t + charge D w (D-t) = D + 2*w^3 := by
  unfold charge
  field_simp
  ring

theorem weighted_median_bound {S : Type} [Fintype S] [Nonempty S] (a : S → ℝ)
    (hn : ∀ i, 0 ≤ a i) (ha : ∑ i, a i = 1) (hw : w ∈ Icc 0 (1/3))
    (he : w^2 = 1-D) {r : S → ℝ → ℝ} (p : ∀ i, Profile D (r i)) :
    ∃ t ∈ Icc 0 D, ∑ i, a i * r i t ≤
      (1/2 - imbalance a) * (D + 2*w^3) + 2 * imbalance a * ((√5/2 + w/10)*w) := by
  have w0 := hw.1
  have hd : 0 < D := by nlinarith [hw.2]
  have hD : 2*w ≤ D := by nlinarith [hw.2]
  choose c hc hmin using fun i => isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd.le)
    (p i).lip.continuous.continuousOn
  obtain ⟨k,split⟩ := weighted_split a c hn ha
  let t := max w (min (c k) (D-w))
  have hl : w ≤ t := le_max_left _ _
  have hr : t ≤ D-w := max_le (by linarith) (min_le_right _ _)
  have ht : t ∈ Icc 0 D := ⟨by linarith, by linarith⟩
  have left (i : S) (h : c i ≤ t) : r i t ≤ charge D w t :=
    (p i).focus_cost hd w0 he (hc i) (hmin i) h ht.2 hl
  have right (i : S) (h : t ≤ c i) : r i t ≤ charge D w (D-t) := by
    unfold charge
    simpa only [sub_sub_cancel] using (p i).rev.focus_cost hd w0 he (c := D-c i)
      (t := D-t) ⟨by linarith [(hc i).2],by linarith [(hc i).1]⟩
      (Profile.rev_min (hmin i)) (by linarith) (by linarith [ht.1]) (by linarith)
  have low (h : c k < t) : t = w := by
    apply hl.antisymm'
    exact le_of_not_gt fun h' => (max_lt_iff.mpr ⟨h', (min_le_left _ _).trans_lt h⟩ : t < t).false
  have high (h : t < c k) : t = D-w := by
    apply hr.antisymm
    exact (min_le_iff.mp (show min (c k) (D-w) ≤ t from le_max_right _ _)).resolve_left
      (not_le.mpr h)
  refine ⟨t,ht,?_⟩
  rw [← charge_sum hd w t]
  apply split (fun i => r i t)
  · intro i hi
    rcases le_or_gt (c i) t with h|h
    · exact left i h
    refine (right i h.le).trans ?_
    rw [high (h.trans_le hi),sub_sub_cancel]
    exact charge_order hd hw he
  · intro i hi
    rcases le_or_gt t (c i) with h|h
    · exact right i h
    refine (left i h.le).trans ?_
    rw [low (hi.trans_lt h)]
    exact charge_order hd hw he
  · intro i hi
    rcases lt_trichotomy (c i) t with h|h|h
    · refine (left i h.le).trans ?_
      rw [low (hi ▸ h)]
      exact charge_middle hd hw he
    · rw [← h]
      have h' := (p i).closest w0 he (hc i) (hmin i)
      nlinarith only [h',sq_nonneg w]
    · refine (right i h.le).trans ?_
      rw [high (hi ▸ h),sub_sub_cancel]
      exact charge_middle hd hw he

end TruthMines.OddTensorRank
