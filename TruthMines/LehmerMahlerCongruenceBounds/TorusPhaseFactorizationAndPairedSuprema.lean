import TruthMines.LehmerMahlerCongruenceBounds.SingleClassTwoAndEvenModuli

/-!
# Half-Angle Torus Phase Factorization and Paired-Lift Upper Bounds (`12(s - 1)`, `25 / 2`, and `9`)

This module establishes two-variable unit-torus upper bounds (and attainment for `12(s - 1)`) for
paired auxiliary resultant lifts via pure-algebraic half-angle complex phase factorization and
four-variable sum-of-squares (SOS) certificates:

* `paired_lift_three_torus_sup_bound` & `paired_lift_three_torus_sup_attained`: for every `s ≥ 3`
  (`m = 2s + 1 ≥ 7`) and all `z, w ∈ ℂ` with `‖z‖ = ‖w‖ = 1`,
  `‖((1 + 2z) - w(2 + z))((s - z) + w(1 - sz))‖ ≤ 12(s - 1)`, with equality at `(z, w) = (1, -1)`.
* `paired_lift_minus_one_torus_sup_bound`: mirror upper bound `≤ 12(s - 1)` for `r = m - 1`
  (`s ≥ 3`, attained at `(z, w) = (-1, 1)`).
* `paired_lift_mod_five_torus_sup_bound`: two-line four-variable SOS proof of the torus upper bound
  `≤ 25 / 2` at `s = 2` (`m = 5`).
* `mod_three_six_phase_cancel_sup_bound`: multi-modulus phase-cancellation torus upper bound
  `‖(1 + z)(1 - w)((1 - 2z) + w(2 - z))‖ ≤ 9` on `‖z‖ = ‖w‖ = 1` for `(r, m) = (5, 6)`, combining
  the mod-`3` lift `(1 + X)(1 - X^d)` and mod-`6` lift `(1 - 2X) + X^d (2 - X)` to give the
  resultant quotient `(3 · 6) / 9 = 2`.
-/

set_option autoImplicit false

namespace TruthMines.LehmerMahlerCongruenceBounds

/-! ## Half-angle complex phase factorizations on `𝕋²` -/

private lemma unit_phase_norm_eq_one {a b p q : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I) * ((p : ℂ) + (q : ℂ) * Complex.I)‖ = 1 := by
  rw [norm_mul, norm_mul, Complex.norm_I, norm_unit_complex_eq_one hab,
    norm_unit_complex_eq_one hpq]
  norm_num

lemma norm_first_lift_three_half_angle {a b p q : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖(1 + 2 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) -
        ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 *
          (2 + ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ =
      2 * |3 * a * q - b * p| := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hpqC : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq
  set ζ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set η : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hfac :
      (1 + 2 * ζ ^ 2) - η ^ 2 * (2 + ζ ^ 2) =
        ((-2 * (3 * a * q - b * p) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
    calc
      (1 + 2 * ζ ^ 2) - η ^ 2 * (2 + ζ ^ 2)
          = (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) + 2 * ζ ^ 2) * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) -
              η ^ 2 * (2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) + ζ ^ 2) := by
            rw [habC, hpqC]; ring
      _ = ((-2 * (3 * a * q - b * p) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
            dsimp [ζ, η]
            rw [Complex.ext_iff]
            simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
            constructor <;> ring
  rw [hfac, norm_mul, unit_phase_norm_eq_one hab hpq, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
  ring

lemma norm_second_lift_three_half_angle (s : ℝ) {a b p q : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖((s : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) +
        ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 *
          (1 - (s : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ =
      2 * |(s - 1) * a * q + (s + 1) * b * p| := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hpqC : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq
  set ζ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set η : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hfac :
      ((s : ℂ) - ζ ^ 2) + η ^ 2 * (1 - (s : ℂ) * ζ ^ 2) =
        ((-2 * ((s - 1) * a * q + (s + 1) * b * p) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
    calc
      ((s : ℂ) - ζ ^ 2) + η ^ 2 * (1 - (s : ℂ) * ζ ^ 2)
          = ((s : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - ζ ^ 2) * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) +
              η ^ 2 * (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - (s : ℂ) * ζ ^ 2) := by
            rw [habC, hpqC]; ring
      _ = ((-2 * ((s - 1) * a * q + (s + 1) * b * p) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
            dsimp [ζ, η]
            rw [Complex.ext_iff]
            simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
            constructor <;> ring
  rw [hfac, norm_mul, unit_phase_norm_eq_one hab hpq, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
  ring

lemma norm_first_lift_minus_one_half_angle {a b p q : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (hpq : p ^ 2 + q ^ 2 = 1) :
    ‖(1 - 2 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) +
        ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 *
          (2 - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ =
      2 * |3 * b * p - a * q| := by
  have habC : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hpqC : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq
  set ζ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  set η : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  have hfac :
      (1 - 2 * ζ ^ 2) + η ^ 2 * (2 - ζ ^ 2) =
        ((-2 * (3 * b * p - a * q) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
    calc
      (1 - 2 * ζ ^ 2) + η ^ 2 * (2 - ζ ^ 2)
          = (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - 2 * ζ ^ 2) * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) +
              η ^ 2 * (2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) - ζ ^ 2) := by
            rw [habC, hpqC]; ring
      _ = ((-2 * (3 * b * p - a * q) : ℝ) : ℂ) * (Complex.I * ζ * η) := by
            dsimp [ζ, η]
            rw [Complex.ext_iff]
            simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
            constructor <;> ring
  rw [hfac, norm_mul, unit_phase_norm_eq_one hab hpq, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
  ring

/-! ## Four-variable sum-of-squares suprema on `𝕋²` -/

/-- **Exact Odd-Modulus Paired-Lift Torus Supremum (`s ≥ 3`, `m = 2s + 1 ≥ 7`)**:
On `‖z‖ = ‖w‖ = 1`, `‖((1 + 2z) - w(2 + z))((s - z) + w(1 - sz))‖ ≤ 12(s - 1)`. -/
theorem paired_lift_three_torus_sup_bound {s : ℝ} (hs : 3 ≤ s) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 + 2 * z) - w * (2 + z)) * (((s : ℂ) - z) + w * (1 - (s : ℂ) * z))‖ ≤
      12 * (s - 1) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_unit_sq_of_norm_eq_one hz
  obtain ⟨p, q, hpq, rfl⟩ := exists_unit_sq_of_norm_eq_one hw
  rw [norm_mul, norm_first_lift_three_half_angle hab hpq,
    norm_second_lift_three_half_angle s hab hpq]
  have hprod :
      (2 * |3 * a * q - b * p|) * (2 * |(s - 1) * a * q + (s + 1) * b * p|) =
        |4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hprod, abs_le]
  set k : ℝ := s - 3
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hs_eq : s = k + 3 := by dsimp [k]; ring
  have h1 : (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) = 1 := by rw [hab, hpq, mul_one]
  constructor
  · have hsos :
        12 * (s - 1) + 4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p) =
          (4 * k + 20) * (a * p + b * q) ^ 2 +
            (8 * k + 4) * ((a * p) ^ 2 + (b * q) ^ 2) +
            (24 * k + 48) * (a * q) ^ 2 + (8 * k + 8) * (b * p) ^ 2 := by
      calc
        12 * (s - 1) + 4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p)
            = 12 * (k + 2) * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) +
                4 * (3 * a * q - b * p) * ((k + 2) * a * q + (k + 4) * b * p) := by
              rw [h1, hs_eq]; ring
        _ = (4 * k + 20) * (a * p + b * q) ^ 2 +
              (8 * k + 4) * ((a * p) ^ 2 + (b * q) ^ 2) +
              (24 * k + 48) * (a * q) ^ 2 + (8 * k + 8) * (b * p) ^ 2 := by
              ring
    have hnonneg : 0 ≤ 12 * (s - 1) +
        4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p) := by
      rw [hsos]; positivity
    linarith
  · have hsos :
        12 * (s - 1) - 4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p) =
          (4 * k + 20) * (a * p - b * q) ^ 2 +
            (8 * k + 4) * ((a * p) ^ 2 + (b * q) ^ 2) +
            (16 * k + 40) * (b * p) ^ 2 := by
      calc
        12 * (s - 1) - 4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p)
            = 12 * (k + 2) * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) -
                4 * (3 * a * q - b * p) * ((k + 2) * a * q + (k + 4) * b * p) := by
              rw [h1, hs_eq]; ring
        _ = (4 * k + 20) * (a * p - b * q) ^ 2 +
              (8 * k + 4) * ((a * p) ^ 2 + (b * q) ^ 2) +
              (16 * k + 40) * (b * p) ^ 2 := by
              ring
    have hnonneg : 0 ≤ 12 * (s - 1) -
        4 * (3 * a * q - b * p) * ((s - 1) * a * q + (s + 1) * b * p) := by
      rw [hsos]; positivity
    linarith

/-- Attainment of the exact paired-lift supremum `12(s - 1)` on `𝕋²` at `(z, w) = (1, -1)`. -/
theorem paired_lift_three_torus_sup_attained {s : ℝ} (hs : 1 ≤ s) :
    ‖((1 + 2 * (1 : ℂ)) - (-1 : ℂ) * (2 + (1 : ℂ))) *
        (((s : ℂ) - (1 : ℂ)) + (-1 : ℂ) * (1 - (s : ℂ) * (1 : ℂ)))‖ =
      12 * (s - 1) := by
  have heq :
      ((1 + 2 * (1 : ℂ)) - (-1 : ℂ) * (2 + (1 : ℂ))) *
        (((s : ℂ) - (1 : ℂ)) + (-1 : ℂ) * (1 - (s : ℂ) * (1 : ℂ))) =
      ((12 * (s - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- Mirror paired-lift torus upper bound for `r = m - 1` (`s ≥ 3`):
`‖((1 - 2z) + w(2 - z))((s + z) - w(1 + sz))‖ ≤ 12(s - 1)` on `‖z‖ = ‖w‖ = 1`. -/
theorem paired_lift_minus_one_torus_sup_bound {s : ℝ} (hs : 3 ≤ s) {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 - 2 * z) + w * (2 - z)) * (((s : ℂ) + z) - w * (1 + (s : ℂ) * z))‖ ≤
      12 * (s - 1) := by
  have hnegz : ‖-z‖ = 1 := by simp [hz]
  have hnegw : ‖-w‖ = 1 := by simp [hw]
  have hbound := paired_lift_three_torus_sup_bound hs hnegz hnegw
  have hid :
      ((1 + 2 * (-z)) - (-w) * (2 + (-z))) *
        (((s : ℂ) - (-z)) + (-w) * (1 - (s : ℂ) * (-z))) =
      ((1 - 2 * z) + w * (2 - z)) * (((s : ℂ) + z) - w * (1 + (s : ℂ) * z)) := by
    ring
  rwa [hid] at hbound

/-- Two-line SOS proof of the `m = 5` (`s = 2`) paired-lift torus upper bound `≤ 25 / 2` on `𝕋²`
(sufficient for the Mahler measure lower estimate without requiring an attainment proof). -/
theorem paired_lift_mod_five_torus_sup_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 + 2 * z) - w * (2 + z)) * ((2 - z) + w * (1 - 2 * z))‖ ≤ (25 : ℝ) / 2 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_unit_sq_of_norm_eq_one hz
  obtain ⟨p, q, hpq, rfl⟩ := exists_unit_sq_of_norm_eq_one hw
  have hb2 : ‖(2 : ℂ) - ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 +
      ((p : ℂ) + (q : ℂ) * Complex.I) ^ 2 *
        (1 - (2 : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2)‖ =
      2 * |a * q + 3 * b * p| := by
    have htmp := norm_second_lift_three_half_angle 2 hab hpq
    have hlin : (2 - 1 : ℝ) * a * q + (2 + 1) * b * p = a * q + 3 * b * p := by ring
    rw [hlin] at htmp
    simpa using htmp
  rw [norm_mul, norm_first_lift_three_half_angle hab hpq, hb2]
  have hprod :
      (2 * |3 * a * q - b * p|) * (2 * |a * q + 3 * b * p|) =
        |4 * (3 * a * q - b * p) * (a * q + 3 * b * p)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [hprod, abs_le]
  have h1 : (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) = 1 := by rw [hab, hpq, mul_one]
  constructor
  · have hsos :
        25 + 8 * (3 * a * q - b * p) * (a * q + 3 * b * p) =
          25 * (a * p + b * q) ^ 2 + (7 * a * q + b * p) ^ 2 := by
      calc
        25 + 8 * (3 * a * q - b * p) * (a * q + 3 * b * p)
            = 25 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) +
                8 * (3 * a * q - b * p) * (a * q + 3 * b * p) := by rw [h1, mul_one]
        _ = 25 * (a * p + b * q) ^ 2 + (7 * a * q + b * p) ^ 2 := by ring
    have hpos : 0 ≤ 25 + 8 * (3 * a * q - b * p) * (a * q + 3 * b * p) := by
      rw [hsos]; positivity
    linarith
  · have hsos :
        25 - 8 * (3 * a * q - b * p) * (a * q + 3 * b * p) =
          25 * (a * p - b * q) ^ 2 + (a * q - 7 * b * p) ^ 2 := by
      calc
        25 - 8 * (3 * a * q - b * p) * (a * q + 3 * b * p)
            = 25 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) -
                8 * (3 * a * q - b * p) * (a * q + 3 * b * p) := by rw [h1, mul_one]
        _ = 25 * (a * p - b * q) ^ 2 + (a * q - 7 * b * p) ^ 2 := by ring
    have hpos : 0 ≤ 25 - 8 * (3 * a * q - b * p) * (a * q + 3 * b * p) := by
      rw [hsos]; positivity
    linarith

/-- **Multi-Modulus Phase-Cancellation Torus Upper Bound at `m = 6, r = 5`**:
For all `‖z‖ = ‖w‖ = 1`, `‖(1 + z)(1 - w)((1 - 2z) + w(2 - z))‖ ≤ 9`, yielding the resultant-product
ratio `(3 · 6) / 9 = 2` used in `single_class_five_mod_six_mahler_bound`. -/
theorem mod_three_six_phase_cancel_sup_bound {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖((1 + z) * (1 - w)) * ((1 - 2 * z) + w * (2 - z))‖ ≤ 9 := by
  obtain ⟨a, b, hab, rfl⟩ := exists_unit_sq_of_norm_eq_one hz
  obtain ⟨p, q, hpq, rfl⟩ := exists_unit_sq_of_norm_eq_one hw
  rw [norm_mul, norm_mul, norm_one_add_unit_sq hab, norm_one_sub_unit_sq hpq,
    norm_first_lift_minus_one_half_angle hab hpq]
  have hprod :
      (2 * |a| * (2 * |q|)) * (2 * |3 * b * p - a * q|) =
        |8 * a * q * (3 * b * p - a * q)| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    ring
  rw [hprod, abs_le]
  have h1 : (a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2) = 1 := by rw [hab, hpq, mul_one]
  constructor
  · have hsos :
        9 + 8 * a * q * (3 * b * p - a * q) =
          9 * (a * p + b * q) ^ 2 + (a * q + 3 * b * p) ^ 2 := by
      calc
        9 + 8 * a * q * (3 * b * p - a * q)
            = 9 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) + 8 * a * q * (3 * b * p - a * q) := by
              rw [h1, mul_one]
        _ = 9 * (a * p + b * q) ^ 2 + (a * q + 3 * b * p) ^ 2 := by ring
    have hpos : 0 ≤ 9 + 8 * a * q * (3 * b * p - a * q) := by rw [hsos]; positivity
    linarith
  · have hsos :
        9 - 8 * a * q * (3 * b * p - a * q) =
          9 * (a * p) ^ 2 + 9 * (b * q) ^ 2 + (3 * b * p - 4 * a * q) ^ 2 + (a * q) ^ 2 := by
      calc
        9 - 8 * a * q * (3 * b * p - a * q)
            = 9 * ((a ^ 2 + b ^ 2) * (p ^ 2 + q ^ 2)) - 8 * a * q * (3 * b * p - a * q) := by
              rw [h1, mul_one]
        _ = 9 * (a * p) ^ 2 + 9 * (b * q) ^ 2 + (3 * b * p - 4 * a * q) ^ 2 + (a * q) ^ 2 := by
              ring
    have hpos : 0 ≤ 9 - 8 * a * q * (3 * b * p - a * q) := by rw [hsos]; positivity
    linarith

end TruthMines.LehmerMahlerCongruenceBounds
