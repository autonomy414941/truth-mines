module

public import TruthMines.OddTensorRank.Clamp

/-!
# Optimizing the imbalance penalty

The bound has quadratic leading term `(5/2) δ²` as `δ` tends to zero.
We also keep a uniform bound of `9 δ²` and the ordinary half-total bound.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.OddTensorRank

/-- An upper bound for the normalized excess over the best split. -/
def penalty (δ : ℝ) : ℝ :=
  min δ (min (9 * δ^2) ((5/2 + 176 * δ) * δ^2))

/-- The upper rate, in bits per bit of format size. -/
def rate (δ : ℝ) : ℝ := 1/2 - δ + penalty δ

theorem rate_nonneg {δ : ℝ} (hn : 0 ≤ δ) (hu : δ ≤ 1/2) : 0 ≤ rate δ :=
  add_nonneg (sub_nonneg.mpr hu) (by unfold penalty; positivity)

theorem rate_half (δ : ℝ) : rate δ ≤ 1/2 := by
  unfold rate
  linarith only [show penalty δ ≤ δ from min_le_left _ _]

theorem rate_quadratic (δ : ℝ) : rate δ ≤ 1/2 - δ + 9 * δ^2 :=
  add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _

theorem rate_expansion (δ : ℝ) : rate δ ≤ 1/2 - δ + (5/2 + 176 * δ) * δ^2 :=
  add_le_add_right ((min_le_right _ _).trans (min_le_right _ _)) _

variable {D w δ : ℝ}

private lemma coeff (hw : w ∈ Icc 0 (1/3)) :
    √5 + (6/5 * w - 2*w^2) ≤ 15/2 * (1-2*w) ∧
    (√5 + (6/5 * w - 2*w^2))^2 ≤ (5 + 39*w) * (1-2*w) := by
  have hn := hw.1
  have v0 : 0 ≤ 6/5*w - 2*w^2 := by nlinarith [hw.2]
  have v1 : 6/5*w - 2*w^2 ≤ 9/50 := by nlinarith [sq_nonneg (w-3/10)]
  have hs : √5 ≤ 9/4 := Real.sqrt_le_iff.mpr (by norm_num)
  constructor
  · linarith [hw.2]
  have hh : √5 + (6/5 * w - 2*w^2) + √5 ≤ 5 := by linarith
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
    mul_le_mul_of_nonneg_right hh v0, mul_le_mul_of_nonneg_right hw.2 hn, hn]

private lemma tail_bound (hw : w ∈ Icc 0 (1/3)) (hn : 0 ≤ δ)
    {x : ℝ} (hx : x ≤ 15/2 * (1-2*w)) :
    (1-2*w) * (39 * w - 352 * δ) * δ^2 ≤ ((1-2*w)*w - x*δ)^2 := by
  have hp : 1/3 ≤ 1 - 2*w := by linarith [hw.2]
  have hu : 0 < 1 - 2*w := by linarith
  rcases le_total w (9*δ) with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      hu.le (by linarith)) (sq_nonneg δ)).trans (sq_nonneg _)
  have he : 39*δ ≤ 2 := by linarith [hw.2]
  have hz : 0 ≤ w-9*δ := sub_nonneg.mpr h
  calc
    _ ≤ (1-2*w) * (2*(w-9*δ)*δ) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hu.le
      linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hz hn),pow_nonneg hn 3]
    _ ≤ (1-2*w) * ((1-2*w) * (w-15/2*δ)^2) := by
      apply mul_le_mul_of_nonneg_left _ hu.le
      linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (w-15/2*δ)),
        sq_nonneg (w-21/2*δ)]
    _ = ((1-2*w)*(w-15/2*δ))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hu.le (by linarith))
      (by linarith only [mul_le_mul_of_nonneg_right hx hn]) _

theorem long_diameter (hw : w ∈ Icc 0 (1/3)) (hn : 0 ≤ δ)
    (he : w^2 = 1-D) :
    (1/2 - δ) * (D + 2*w^3) + 2 * δ * ((√5/2 + w/10)*w) ≤
      1/2 - δ + min (9 * δ^2) ((5/2 + 176 * δ) * δ^2) := by
  obtain ⟨hx,hs⟩ := coeff hw
  have hp : 0 < 2*(1-2*w) := by linarith [hw.2]
  have hd := mul_le_mul_of_nonneg_right hs (sq_nonneg δ)
  rw [show D = 1-w^2 by linarith,add_min]
  apply le_min
  · have hq : (5+39*w)*(1-2*w) ≤ 18*(1-2*w) :=
      mul_le_mul_of_nonneg_right (by linarith [hw.2]) (by linarith)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hd,mul_le_mul_of_nonneg_right hq (sq_nonneg δ),
      sq_nonneg ((1-2*w)*w - (√5 + (6/5 * w - 2*w^2))*δ)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hd,tail_bound hw hn hx]

theorem short_diameter (hd : D ≤ 1 - 1/9) (hn : 0 ≤ δ) :
    (1+D)/4 ≤ rate δ := by
  unfold rate penalty
  rw [add_min,add_min]
  refine le_min (by linarith) (le_min ?_ ?_)
  · nlinarith only [hd,sq_nonneg (δ-1/18)]
  · linarith only [hd,hn,mul_nonneg (sq_nonneg (δ - 1/25))
      (show 0 ≤ 176*δ + 5/2 + 352/25 by positivity)]

end TruthMines.OddTensorRank
