module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Analytic
public import Mathlib.Data.Rat.Cast.Order

/-!
# Rational certification of SU(2) Wilson Bessel ratios

Truncate the antitone adjacent-ratio continued fraction in the interval [0, 1].
Even and odd substitutions exchange the endpoints. Clipping an upper endpoint
at one preserves the bracket and cannot increase its width. The theorem
`normalizedRatio_mem_rationalInterval` is the endpoint API; the point-evaluation
width is bounded by `normalizedRationalBounds_width`.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

open Set

/-- One computable rational continued-fraction substitution. -/
def adjacentRationalStep (n : ℕ) (x t : ℚ) : ℚ :=
  x / (2 * ((n + 1 : ℕ) : ℚ) + x * t)

private noncomputable def realStep (n : ℕ) (x t : ℝ) : ℝ :=
  x / (2 * ((n + 1 : ℕ) : ℝ) + x * t)

private theorem cast_ratStep (n : ℕ) (x t : ℚ) :
    (adjacentRationalStep n x t : ℝ) = realStep n (x : ℝ) (t : ℝ) := by
  simp [adjacentRationalStep, realStep]

private theorem realStep_offset_pos (n : ℕ) :
    0 < 2 * ((n + 1 : ℕ) : ℝ) := by positivity

private theorem realStep_den_pos (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 < 2 * ((n + 1 : ℕ) : ℝ) + x * t :=
  (realStep_offset_pos n).trans_le (le_add_of_nonneg_right (mul_nonneg hx ht))

private theorem realStep_nonneg (n : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ realStep n x t :=
  div_nonneg hx (realStep_den_pos n hx ht).le

private theorem realStep_anti (n : ℕ) {x l u : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l)
    (hlu : l ≤ u) : realStep n x u ≤ realStep n x l := by
  apply div_le_div_of_nonneg_left hx (realStep_den_pos n hx hl)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlu hx)

private theorem realStep_width (n : ℕ) {x l u : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l)
    (hlu : l ≤ u) :
    realStep n x l - realStep n x u ≤
      (x / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 * (u - l) := by
  let a := 2 * ((n + 1 : ℕ) : ℝ)
  have ha : 0 < a := realStep_offset_pos n
  have hu : 0 ≤ u := hl.trans hlu
  have hL : a ≤ a + x * l := le_add_of_nonneg_right (mul_nonneg hx hl)
  have hU : a ≤ a + x * u := le_add_of_nonneg_right (mul_nonneg hx hu)
  have hLp : 0 < a + x * l := ha.trans_le hL
  have hUp : 0 < a + x * u := ha.trans_le hU
  have hP : a * a ≤ (a + x*l) * (a + x*u) :=
    mul_le_mul hL hU ha.le hLp.le
  have hN : 0 ≤ x^2 * (u-l) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlu)
  change x / (a + x*l) - x / (a + x*u) ≤ (x / a)^2 * (u-l)
  calc
    _ = x^2 * (u-l) / ((a+x*l)*(a+x*u)) := by
      field_simp [hLp.ne', hUp.ne']; ring
    _ ≤ x^2 * (u-l) / (a*a) := div_le_div_of_nonneg_left hN (mul_pos ha ha) hP
    _ = _ := by ring

/-- Rational bounds for the order-`n` adjacent ratio, at depth `d`. -/
def adjacentRationalBounds (x : ℚ) (n : ℕ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | d + 1 =>
      let v := adjacentRationalBounds x (n+1) d
      (adjacentRationalStep n x v.2, min 1 (adjacentRationalStep n x v.1))

private theorem adjacentRationalBounds_inv (x : ℚ) (n d : ℕ) (hx : 0 ≤ x) :
    let p := adjacentRationalBounds x n d
    (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ adjacentRatio n (x : ℝ) ∧
      adjacentRatio n (x : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  induction d generalizing n with
  | zero =>
      simpa [adjacentRationalBounds] using
        And.intro (adjacentRatio_nonneg n hxR) (adjacentRatio_lt_one n (x : ℝ)).le
  | succ d ih =>
      obtain ⟨hL, hLs, hsU, hU⟩ := ih (n+1)
      have hS : 0 ≤ adjacentRatio (n+1) (x : ℝ) := hL.trans hLs
      have hUR := hS.trans hsU
      simp only [adjacentRationalBounds, Rat.cast_min, Rat.cast_one, cast_ratStep]
      refine ⟨realStep_nonneg n hxR hUR, ?_, ?_, min_le_left _ _⟩
      · rw [adjacentRatio_eq_cf n]
        exact realStep_anti n hxR hS hsU
      · apply le_min (adjacentRatio_lt_one n (x : ℝ)).le
        rw [adjacentRatio_eq_cf n]
        exact realStep_anti n hxR hL hLs

/-- Product of the worst-case Lipschitz constants from the first `d`
substitutions. At depth zero the starting interval has width one. -/
noncomputable def adjacentWidthBound (x : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => (x / (2 * ((n+1 : ℕ) : ℝ))) ^ 2 * adjacentWidthBound x (n+1) d

theorem adjacentRationalBounds_width {x : ℚ} (hx : 0 ≤ x) (n d : ℕ) :
    let p := adjacentRationalBounds x n d
    (p.2 : ℝ) - (p.1 : ℝ) ≤ adjacentWidthBound (x : ℝ) n d := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  induction d generalizing n with
  | zero => simp [adjacentRationalBounds, adjacentWidthBound]
  | succ d ih =>
      obtain ⟨hL, hLs, hsU, _⟩ := adjacentRationalBounds_inv x (n+1) d hx
      simp only [adjacentRationalBounds, Rat.cast_min, Rat.cast_one, cast_ratStep, adjacentWidthBound]
      exact (sub_le_sub_right (min_le_right _ _) _).trans
        ((realStep_width n hxR hL (hLs.trans hsU)).trans
          (mul_le_mul_of_nonneg_left (ih (n+1)) (sq_nonneg _)))

/-- The interval for the normalized spin `m/2` coefficient, computed using
depth `d` separately at each adjacent-ratio factor. -/
def normalizedRationalBounds (x : ℚ) (d : ℕ) : ℕ → ℚ × ℚ
  | 0 => (1, 1)
  | m + 1 =>
      let p := normalizedRationalBounds x d m
      let q := adjacentRationalBounds x (m+1) d
      (p.1 * q.1, p.2 * q.2)

private theorem normalizedRationalBounds_inv (x : ℚ) (d m : ℕ) (hx : 0 ≤ x) :
    let p := normalizedRationalBounds x d m
    (0 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ normalizedRatio m (x : ℝ) ∧
      normalizedRatio m (x : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 := by
  induction m with
  | zero => simp [normalizedRationalBounds]
  | succ m ih =>
      obtain ⟨hL, hLr, hrU, hU⟩ := ih
      obtain ⟨hL', hLr', hrU', hU'⟩ := adjacentRationalBounds_inv x (m+1) d hx
      simp only [normalizedRationalBounds, Rat.cast_mul]
      rw [show normalizedRatio (m+1) (x : ℝ) =
        normalizedRatio m (x : ℝ) * adjacentRatio (m+1) (x : ℝ) from Finset.prod_range_succ _ _]
      exact ⟨mul_nonneg hL hL', mul_le_mul hLr hLr' hL' (hL.trans hLr),
        mul_le_mul hrU hrU' (hL'.trans hLr') (hL.trans (hLr.trans hrU)),
        (mul_le_of_le_one_right (hL.trans (hLr.trans hrU)) hU').trans hU⟩

/-- The exact result is inside the computed bracket at every nonnegative
argument, including zero under the continuous spin-coefficient convention. -/
theorem normalizedRatio_mem_rationalBounds {x : ℚ} (hx : 0 ≤ x) (d m : ℕ) :
    let p := normalizedRationalBounds x d m
    normalizedRatio m (x : ℝ) ∈ Icc (p.1 : ℝ) (p.2 : ℝ) :=
  ⟨(normalizedRationalBounds_inv x d m hx).2.1, (normalizedRationalBounds_inv x d m hx).2.2.1⟩

/-- Certified coefficient interval for a coupling specified by rational endpoints. -/
theorem normalizedRatio_mem_rationalInterval {x y : ℚ} (hx : 0 ≤ x) (d m : ℕ)
    {β : ℝ} (hβ : β ∈ Icc (x : ℝ) (y : ℝ)) :
    normalizedRatio m β ∈ Icc
      ((normalizedRationalBounds x d m).1 : ℝ) ((normalizedRationalBounds y d m).2 : ℝ) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hβ0 := hxR.trans hβ.1
  have hyR := hβ0.trans hβ.2
  have hy : 0 ≤ y := by exact_mod_cast hyR
  refine ⟨(normalizedRatio_mem_rationalBounds hx d m).1.trans ?_,
    le_trans ?_ (normalizedRatio_mem_rationalBounds hy d m).2⟩
  · exact normalizedRatio_monoOn_nonneg m hxR hβ0 hβ.1
  · exact normalizedRatio_monoOn_nonneg m hβ0 hyR hβ.2

/-- The width of a point-evaluation bracket is at most the sum of the
individual depth errors. All the factors lie in the unit interval. -/
theorem normalizedRationalBounds_width {x : ℚ} (hx : 0 ≤ x) (d m : ℕ) :
    let p := normalizedRationalBounds x d m
    (p.2 : ℝ) - (p.1 : ℝ) ≤
      ∑ k ∈ Finset.range m, adjacentWidthBound (x : ℝ) (k+1) d := by
  induction m with
  | zero => simp [normalizedRationalBounds]
  | succ m ih =>
      obtain ⟨hL, hLr, hrU, hU⟩ := normalizedRationalBounds_inv x d m hx
      obtain ⟨hL', hLr', hrU', hU'⟩ := adjacentRationalBounds_inv x (m+1) d hx
      let L := ((normalizedRationalBounds x d m).1 : ℝ)
      let U := ((normalizedRationalBounds x d m).2 : ℝ)
      let l := ((adjacentRationalBounds x (m+1) d).1 : ℝ)
      let u := ((adjacentRationalBounds x (m+1) d).2 : ℝ)
      have hD : 0 ≤ U - L := sub_nonneg.mpr (hLr.trans hrU)
      have hd : 0 ≤ u - l := sub_nonneg.mpr (hLr'.trans hrU')
      simp only [normalizedRationalBounds, Rat.cast_mul, Finset.sum_range_succ]
      change U*u-L*l ≤ _
      calc
        _ = l*(U-L) + U*(u-l) := by ring
        _ ≤ (U-L) + (u-l) :=
          add_le_add (mul_le_of_le_one_left hD (hLr'.trans (hrU'.trans hU')))
            (mul_le_of_le_one_left hd hU)
        _ ≤ _ := add_le_add ih (adjacentRationalBounds_width hx (m+1) d)


private theorem adjacentWidthBound_nonneg (x : ℝ) (n d : ℕ) :
    0 ≤ adjacentWidthBound x n d := by
  induction d generalizing n with
  | zero => simp [adjacentWidthBound]
  | succ d ih => exact mul_nonneg (sq_nonneg _) (ih (n+1))

private theorem adjacentWidthBound_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {r n : ℕ} (hrn : r ≤ n) (d : ℕ) :
    adjacentWidthBound x n d ≤ adjacentWidthBound y r d := by
  induction d generalizing n r with
  | zero => simp [adjacentWidthBound]
  | succ d ih =>
      have hp := realStep_offset_pos r
      have hn := realStep_offset_pos n
      have hd : 2 * ((r+1 : ℕ) : ℝ) ≤ 2 * ((n+1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hrn) (by norm_num)
      have hquot : x / (2 * ((n+1 : ℕ) : ℝ)) ≤ y / (2 * ((r+1 : ℕ) : ℝ)) :=
        (div_le_div_of_nonneg_right hxy hn.le).trans
          (div_le_div_of_nonneg_left (hx.trans hxy) hp hd)
      exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hx hn.le) hquot 2)
        (ih (Nat.succ_le_succ hrn)) (adjacentWidthBound_nonneg x (n+1) d) (sq_nonneg _)

private theorem normalizedWidthBudget_midcoupling {x : ℚ} (hx : 0 ≤ x) (hx4 : x ≤ 4) (m : ℕ) :
    (∑ k ∈ Finset.range m, adjacentWidthBound (x : ℝ) (k+1) 10) ≤
      (m : ℝ) * (16 / 24312605625) := by
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hx4R : (x : ℝ) ≤ 4 := by exact_mod_cast hx4
  have hunit : adjacentWidthBound 4 1 10 = (16 / 24312605625 : ℝ) := by
    norm_num [adjacentWidthBound]
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (16 / 24312605625 : ℝ) :=
      Finset.sum_le_sum fun k _ => (adjacentWidthBound_mono hxR hx4R (by omega) 10).trans_eq hunit
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform depth-ten width certificate over the interval [0, 4]. In
particular, the normalized spin-half coefficient has pointwise enclosure width
less than `7 / 10^10` throughout this interval. -/
theorem normalizedRationalBounds_midcoupling_width {x : ℚ} (hx : 0 ≤ x) (hx4 : x ≤ 4) (m : ℕ) :
    let p := normalizedRationalBounds x 10 m
    (p.2 : ℝ) - (p.1 : ℝ) ≤ (m : ℝ) * (16 / 24312605625) :=
  (normalizedRationalBounds_width hx 10 m).trans (normalizedWidthBudget_midcoupling hx hx4 m)

/-- Total width for an uncertain coupling: the point enclosure errors at the
two endpoints plus the explicit input-variation term `m * (y-x) / 4`. -/
theorem normalizedRationalInterval_width {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (d m : ℕ) :
    (((normalizedRationalBounds y d m).2 : ℚ) : ℝ) -
        (((normalizedRationalBounds x d m).1 : ℚ) : ℝ) ≤
      (∑ k ∈ Finset.range m, adjacentWidthBound (x : ℝ) (k+1) d) +
      (∑ k ∈ Finset.range m, adjacentWidthBound (y : ℝ) (k+1) d) +
      (m : ℝ) * ((y : ℝ)-(x : ℝ)) / 4 := by
  have hy := hx.trans hxy
  have hxR : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hxyR : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have hRx := normalizedRatio_mem_rationalBounds hx d m
  have hRy := normalizedRatio_mem_rationalBounds hy d m
  have hxW := normalizedRationalBounds_width hx d m
  have hyW := normalizedRationalBounds_width hy d m
  have hvar := normalizedRatio_increment_le m hxR hxyR
  have ex : normalizedRatio m (x : ℝ) - ((normalizedRationalBounds x d m).1 : ℝ) ≤
      ∑ k ∈ Finset.range m, adjacentWidthBound (x : ℝ) (k+1) d :=
    (sub_le_sub_right hRx.2 _).trans hxW
  have ey : ((normalizedRationalBounds y d m).2 : ℝ) - normalizedRatio m (y : ℝ) ≤
      ∑ k ∈ Finset.range m, adjacentWidthBound (y : ℝ) (k+1) d :=
    (sub_le_sub_left hRy.1 _).trans hyW
  linarith only [ex, ey, hvar]


/-- At depth ten in [0,4], the total width consists of two explicit point
error bounds plus the input-variation term. -/
theorem normalizedRationalInterval_midcoupling_width {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy4 : y ≤ 4) (m : ℕ) :
    ((normalizedRationalBounds y 10 m).2 : ℝ) -
      ((normalizedRationalBounds x 10 m).1 : ℝ) ≤
      (m : ℝ) * (((y : ℝ)-(x : ℝ)) / 4 + 32 / 24312605625) := by
  have h := normalizedRationalInterval_width hx hxy 10 m
  have hxW := normalizedWidthBudget_midcoupling hx (hxy.trans hy4) m
  have hyW := normalizedWidthBudget_midcoupling (hx.trans hxy) hy4 m
  linarith only [h, hxW, hyW]

end TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
