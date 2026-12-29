module

public import TruthMines.Results.AdderSquare.Symmetric

/-!
# Quadratic control and the two-point hypercontractive inequality
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

variable {q x y z : ℝ}

private theorem concave_avg {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^a + y^a)/2 ≤ ((x+y)/2)^a := by
  have hh := (concaveOn_rpow ha hu).2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1/2*x + 1/2*y = (x+y)/2 by ring] at hh
  linarith

theorem quadratic (hq : 2 ≤ q) (hl : q ≤ 3) (hz : 0 ≤ z) (hu : z ≤ 1) :
    avg q z ≤ 1 + q * (q-1) / 2 * z^2 := by
  have ht (x : ℝ) (hx : 0 ≤ x) (hr : x < 1) : avg (q-2) x ≤ avg q x ^ (1-(1:ℝ)) := by
    have hh := concave_avg (a := q-2) (by linarith) (by linarith)
      (show 0 ≤ 1+x by linarith) (sub_pos.mpr hr).le
    rw [show (1+x+(1-x))/2 = 1 by ring, one_rpow] at hh
    rwa [sub_self, rpow_zero]
  simpa using avg_bound hq zero_lt_one le_rfl ht hz hu

private theorem bonami_unit (hq : 2 ≤ q) (hz : 0 ≤ z) (hu : z ≤ 1) :
    avg q z ^ (2/q) ≤ 1 + (q-1)*z^2 := by
  have hp : 0 < q := by linarith
  have hle : 2/q ≤ 1 := (div_le_one hp).mpr hq
  have hd : 0 < 2/q := by positivity
  have ht (x : ℝ) (hx : 0 ≤ x) (hr : x < 1) : avg (q-2) x ≤ avg q x ^ (1-2/q) := by
    have hr' := sub_pos.mpr hr
    have hh := concave_avg (a := 1-2/q) (by linarith) (by linarith)
      (show 0 ≤ (1+x)^q by positivity) (show 0 ≤ (1-x)^q by positivity)
    rw [← rpow_mul (by positivity), ← rpow_mul hr'.le, show q * (1-2/q) = q-2 by field_simp] at hh
    exact hh
  have hh := avg_bound hq hd hle ht hz hu
  rwa [div_mul_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh

def sym (q x y : ℝ) := (|x+y|^q + |x-y|^q) / 2

theorem sym_nonneg (q x y : ℝ) : 0 ≤ sym q x y := by unfold sym; positivity

theorem sym_swap (q x y : ℝ) : sym q y x = sym q x y := by
  rw [sym, sym, add_comm y, abs_sub_comm y]

theorem sym_abs (q x y : ℝ) : sym q |x| |y| = sym q x y := by
  unfold sym
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, neg_add_eq_sub, abs_sub_comm y,
      show -x-y = -(x+y) by ring, abs_neg, add_comm]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, ← neg_add, abs_neg,
      show -x- -y = -(x-y) by ring, abs_neg]

theorem sym_scale (q : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hle : y ≤ x) :
    sym q x y = x ^ q * avg q (y/x) := by
  have h1 : 0 ≤ 1 + y/x := by positivity
  have h2 := sub_nonneg.mpr ((div_le_one hx).mpr hle)
  rw [sym, avg, abs_of_nonneg (by positivity : 0 ≤ x+y), abs_of_nonneg (sub_nonneg.mpr hle),
    ← mul_div_assoc, mul_add, ← mul_rpow hx.le h1, ← mul_rpow hx.le h2,
    mul_add, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]

private theorem bonami_aux (hq : 2 ≤ q) (hy : 0 ≤ y) (hle : y ≤ x) :
    sym q x y ^ (2/q) ≤ x^2 + (q-1)*y^2 := by
  have hp : 0 < q := by linarith
  rcases (hy.trans hle).eq_or_lt with he|hx
  · have hf := le_antisymm (hle.trans_eq he.symm) hy
    simp [← he, hf, sym, zero_rpow hp.ne', zero_rpow (by positivity : (2:ℝ)/q ≠ 0)]
  have hh := bonami_unit hq (div_nonneg hy hx.le) ((div_le_one hx).mpr hle)
  have he : 0 ≤ avg q (y/x) := by
    have := sub_nonneg.mpr ((div_le_one hx).mpr hle)
    unfold avg
    positivity
  rw [sym_scale q hx hy hle, mul_rpow (by positivity) he, ← rpow_mul hx.le,
    mul_div_cancel₀ _ hp.ne', rpow_two]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by field_simp)

theorem bonami (hq : 2 ≤ q) (x y : ℝ) :
    sym q x y ^ (2/q) ≤ x^2 + (q-1)*y^2 := by
  rw [← sym_abs, ← sq_abs x, ← sq_abs y]
  rcases le_total |y| |x| with he|he
  · exact bonami_aux hq (abs_nonneg _) he
  rw [sym_swap]
  exact (bonami_aux hq (abs_nonneg _) he).trans (by
    linarith only [mul_nonneg (sub_nonneg.mpr hq)
      (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he 2))])

end TruthMines.Results.AdderSquare
