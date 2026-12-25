module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Squared distances in the two horizontal layers of the Jung lens -/

public section

namespace TruthMines.Results.BorsukEightDimensionalCover

private lemma mixed_height_bound {a b z w p : ℝ} (ha : 0 ≤ a)
    (hx : a^2 + z^2 ≤ (2/3 : ℝ)^2) (hy : b^2 + w^2 ≤ (2/3 : ℝ)^2)
    (hy' : b^2 + (w-2/3)^2 ≤ 1) (hz : z ≤ 81/200) (hz0 : 0 ≤ z)
    (hp : -(61/1000 : ℝ)*a*b ≤ p) :
    a^2 + z^2 + b^2 + w^2 - 2*z*w - 2*p ≤ 599677/600000 := by
  have hheight : b^2 + w^2 - 2*z*w ≤ 4/9 + z/6 := by
    by_cases hw : -(1/12 : ℝ) ≤ w
    · nlinarith [mul_nonneg hz0 (show 0 ≤ w + 1/12 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ 2/3 - z by linarith) (show 0 ≤ -w - 1/12 by linarith)]
  have hline : 3*z + 4*a ≤ 10/3 := by
    nlinarith only [hx, sq_nonneg (4*z - 3*a), sq_nonneg (3*z + 4*a - 10/3)]
  have hb : b ≤ 2/3 := by nlinarith [sq_nonneg w, sq_nonneg (b - 2/3)]
  have hab := mul_le_mul_of_nonneg_left hb ha
  linarith only [hx, hheight, hline, hz, hab, hp]

/-- The lower layer uses the second enclosing ball when the heights have opposite signs. -/
theorem lower_layer_bound {a b z w p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a^2 + z^2 ≤ (2/3 : ℝ)^2) (hy : b^2 + w^2 ≤ (2/3 : ℝ)^2)
    (hx' : a^2 + (z-2/3)^2 ≤ 1) (hy' : b^2 + (w-2/3)^2 ≤ 1)
    (hz : z ≤ 81/200) (hw : w ≤ 81/200) (hp : -(61/1000 : ℝ)*a*b ≤ p) :
    a^2 + z^2 + b^2 + w^2 - 2*z*w - 2*p ≤ 599677/600000 := by
  by_cases h : 0 ≤ z*w
  · nlinarith only [hx, hy, h, hp, sq_nonneg (a-b), sq_nonneg z, sq_nonneg w]
  · by_cases hpos : 0 ≤ z
    · exact mixed_height_bound ha hx hy hy' hz hpos hp
    · have hwpos : 0 ≤ w := by
        by_contra! hwneg
        exact h (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hpos) hwneg.le)
      have hbound := mixed_height_bound hb hy hx hx' hw hwpos (p := p)
        (by linarith only [hp])
      linarith only [hbound]

/-- The upper layer uses the uniform angle bound of the eight simplex sectors. -/
theorem upper_layer_bound {a b z w p : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hx : a^2 + z^2 ≤ (2/3 : ℝ)^2) (hy : b^2 + w^2 ≤ (2/3 : ℝ)^2)
    (hz : 81/200 ≤ z) (hw : 81/200 ≤ w) (hp : -(7/9 : ℝ)*a*b ≤ p) :
    a^2 + z^2 + b^2 + w^2 - 2*z*w - 2*p ≤ 599677/600000 := by
  have hpz := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hw)
  nlinarith only [hx, hy, hp, hz, hw, hpz, sq_nonneg (a-b),
    sq_nonneg (z-81/200), sq_nonneg (w-81/200)]

end TruthMines.Results.BorsukEightDimensionalCover
