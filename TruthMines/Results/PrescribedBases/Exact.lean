module

public import TruthMines.Results.PrescribedBases.Rounding

/-! # Forcing the desired representative of a congruence -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

def center (R z : ℤ) := if z < 0 then -R else R

lemma abs_center (R z : ℤ) (hr : 0 ≤ R) : |center R z| ≤ R := by
  unfold center
  split <;> simp [abs_of_nonneg hr]

/-- Move a short interval of representatives towards the requested residual.
This leaves room for the error coming from the near equality of the moduli. -/
lemma move_center {M P R z : ℤ} (hm : 0 < M) (hr : 0 ≤ R) (hp : 4 * R ≤ P)
    (hz : 2 * |z| ≤ M * P) :
    2 * |M * center R z - z| ≤ M * P - 2 * (M * R) := by
  have ha := mul_le_mul_of_nonneg_left hp hm.le
  have hb := mul_nonneg hm.le hr
  have h₁ := le_abs_self z
  have h₂ := neg_le_abs z
  unfold center
  rw [← abs_of_pos (show (0 : ℤ) < 2 by decide), ← abs_mul, abs_le,
    abs_of_pos (show (0 : ℤ) < 2 by decide)]
  split <;> constructor <;> linarith

lemma exact_multiple {M P B E R z T e w X : ℤ} (hm : 0 < M) (hp : 0 < P) (hr : 0 ≤ R)
    (hsmall : 4 * R ≤ P) (hlarge : 4 * (E + B + 1) ≤ R) (hb : 0 ≤ B)
    (hz : 2 * |z| ≤ M * P) (ht : 2 * |T - center R z| ≤ P + B)
    (he : |e| ≤ M * E) (hw : 4 * |w| ≤ M * R)
    (hx : P * X = M * T - z + e + w) (hd : M ∣ X) : X = 0 := by
  have hc := move_center hm hr hsmall hz
  have ha : |M * T - z| ≤ M * |T - center R z| + |M * center R z - z| := by
    have h := abs_add_le (M * (T - center R z)) (M * center R z - z)
    rwa [abs_mul, abs_of_pos hm, mul_sub, sub_add_sub_cancel] at h
  have he' : P * |X| ≤ M * |T - center R z| + |M * center R z - z| + |e| + |w| := by
    rw [← abs_of_pos hp, ← abs_mul, hx]
    exact (abs_add_le ..).trans (add_le_add_left
      ((abs_add_le ..).trans (add_le_add_left ha _)) _)
  apply Int.eq_zero_of_abs_lt_dvd hd
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [he', hc, mul_le_mul_of_nonneg_left ht hm.le, he, hw,
    mul_le_mul_of_nonneg_left hlarge hm.le, mul_nonneg hm.le hb, mul_nonneg hm.le hr, hm]

end TruthMines.Results.PrescribedBases
