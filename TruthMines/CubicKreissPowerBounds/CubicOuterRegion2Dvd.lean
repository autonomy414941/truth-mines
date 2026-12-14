import TruthMines.CubicKreissPowerBounds.CubicOuterRegion3

/-!
# Analytic Outer Region 2 Reduction (`x₁ > 48`, `d₁₂ ≤ 40`, `d₁₃ ≥ 300`)

Discharges the close-pair-plus-distant-singleton outer region
(`48 < (k : ℝ) * (1 - r₁)`, `(k : ℝ) * ‖(r₁ : ℂ) - b₂‖ ≤ 40`, `300 ≤ (k : ℝ) * ‖(r₁ : ℂ) - b₃‖`)
unconditionally on any complex Banach space (including coincident close roots `b₂ = (r₁ : ℂ)`) via
polynomial divided-difference divisibility and `norm_pow_le_newton_blaschke_of_dvd_banach` on
`|z| = 1 + 1 / k`.
-/

set_option autoImplicit false

open TruthMines.QuadraticKreissPowerBounds

namespace TruthMines.CubicKreissPowerBounds

section PolyDividedDiffAndBlaschkeHelpers

/-- Polynomial divided difference `(X ^ n - C (c ^ n)) / (X - C c)` in `Polynomial ℂ`. -/
noncomputable def polyDividedDiff (c : ℂ) : ℕ → Polynomial ℂ
  | 0 => 0
  | n + 1 => Polynomial.X * polyDividedDiff c n + Polynomial.C (c ^ n)

lemma mul_polyDividedDiff (c : ℂ) :
    ∀ n : ℕ, (Polynomial.X - Polynomial.C c) * polyDividedDiff c n =
      Polynomial.X ^ n - Polynomial.C (c ^ n)
  | 0 => by simp [polyDividedDiff]
  | n + 1 => by
      simp only [polyDividedDiff]
      calc (Polynomial.X - Polynomial.C c) *
              (Polynomial.X * polyDividedDiff c n + Polynomial.C (c ^ n))
          = Polynomial.X * ((Polynomial.X - Polynomial.C c) * polyDividedDiff c n) +
              (Polynomial.X - Polynomial.C c) * Polynomial.C (c ^ n) := by ring
        _ = Polynomial.X * (Polynomial.X ^ n - Polynomial.C (c ^ n)) +
              (Polynomial.X - Polynomial.C c) * Polynomial.C (c ^ n) := by
            rw [mul_polyDividedDiff c n]
        _ = Polynomial.X ^ (n + 1) - Polynomial.C (c ^ (n + 1)) := by
            rw [pow_succ', pow_succ', map_mul]
            ring

lemma eval_polyDividedDiff_eq (a c : ℂ) :
    ∀ n : ℕ, (polyDividedDiff c n).eval a = dividedDiff a c n
  | 0 => by simp [polyDividedDiff]
  | n + 1 => by
      simp only [polyDividedDiff, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, eval_polyDividedDiff_eq a c n, dividedDiff_succ]

/-- Exact Blaschke denominator norm-squared identity on `ℂ`:
`‖(R : ℂ) ^ 2 - conj z * w‖ ^ 2 = R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2)`. -/
lemma blaschke_den_sq_identity (R : ℝ) (z w : ℂ) :
    ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ ^ 2 =
      R ^ 2 * ‖w - z‖ ^ 2 + (R ^ 2 - ‖z‖ ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by
  have hR2_re : ((R : ℂ) ^ 2).re = R ^ 2 := by
    rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hR2_im : ((R : ℂ) ^ 2).im = 0 := by
    rw [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hR2_re, hR2_im]
  ring

/-- Conjugation symmetry of the Blaschke denominator norm:
`‖(R : ℂ) ^ 2 - conj z * w‖ = ‖(R : ℂ) ^ 2 - conj w * z‖`. -/
lemma norm_blaschke_den_comm (R : ℝ) (z w : ℂ) :
    ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ w * z‖ := by
  have hconj : starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ z * w) =
      (R : ℂ) ^ 2 - starRingEnd ℂ w * z := by
    simp only [map_sub, map_pow, Complex.conj_ofReal, map_mul, Complex.conj_conj]
    ring
  rw [← hconj, Complex.norm_conj]

/-- Uniform disk-gap control: for `R > 1` and `‖z‖ ≤ 1`, `‖w‖ ≤ 1`,
`R ^ 2 - ‖w‖ ^ 2 ≤ 4 * ‖(R : ℂ) ^ 2 - conj z * w‖`. -/
lemma gap_le_four_mul_blaschke_den {R : ℝ} (hR : 1 < R) {z w : ℂ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    R ^ 2 - ‖w‖ ^ 2 ≤ 4 * ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖ := by
  set sw : ℝ := R ^ 2 - ‖w‖ ^ 2
  set sz : ℝ := R ^ 2 - ‖z‖ ^ 2
  set D : ℝ := ‖(R : ℂ) ^ 2 - starRingEnd ℂ z * w‖
  have hsw_nn : 0 ≤ sw := by dsimp [sw]; nlinarith [norm_nonneg w]
  have hsz_nn : 0 ≤ sz := by dsimp [sz]; nlinarith [norm_nonneg z]
  have hD_nn : 0 ≤ D := norm_nonneg _
  have hid : D ^ 2 = R ^ 2 * ‖w - z‖ ^ 2 + sz * sw := blaschke_den_sq_identity R z w
  have hdiff : sw - sz ≤ 2 * ‖w - z‖ := by
    have heq : sw - sz = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) := by dsimp [sw, sz]; ring
    rw [heq]
    have hzw : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le z w
    by_cases hle : 0 ≤ ‖z‖ - ‖w‖
    · calc (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖)
          ≤ 2 * (‖z‖ - ‖w‖) := mul_le_mul_of_nonneg_right (by linarith) hle
        _ ≤ 2 * ‖w - z‖ := by linarith
    · have hneg : (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith [norm_nonneg (w - z)]
  by_cases hcase : sw ≤ 4 * ‖w - z‖
  · have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
    have hD2_ge : ‖w - z‖ ^ 2 ≤ D ^ 2 := by
      rw [hid]
      have : 1 * ‖w - z‖ ^ 2 ≤ R ^ 2 * ‖w - z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hR2_ge1 (sq_nonneg _)
      nlinarith
    have hD_ge : ‖w - z‖ ≤ D := by nlinarith [norm_nonneg (w - z)]
    linarith
  · have hsz_ge : sw / 2 ≤ sz := by linarith
    have h16 : sw ^ 2 ≤ (4 * D) ^ 2 := by
      have : (4 * D) ^ 2 = 16 * D ^ 2 := by ring
      rw [this, hid]
      nlinarith [sq_nonneg ‖w - z‖]
    nlinarith

/-- Polynomial divisibility for `norm_pow_le_newton_blaschke_of_dvd_banach` requiring only
`a₃ ≠ a₁` and `a₃ ≠ a₂` (allowing `a₁ = a₂`). -/
lemma newton_blaschke_dvd_of_last_distinct {a₁ a₂ a₃ : ℂ} {R : ℝ}
    (hR : 1 < R) (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1)
    (h31 : a₃ ≠ a₁) (h32 : a₃ ≠ a₂) (k : ℕ) :
    let d₁ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁) * Polynomial.X
    let d₂ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₂) * Polynomial.X
    let d₃ : Polynomial ℂ :=
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₃) * Polynomial.X
    let s₁ : ℂ := ((R ^ 2 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
    let s₂ : ℂ := ((R ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
    let s₃ : ℂ := ((R ^ 2 - ‖a₃‖ ^ 2 : ℝ) : ℂ)
    let c₀ : ℂ := a₁ ^ k
    let c₁ : ℂ :=
      (dividedDiff a₂ a₁ k * d₁.eval a₂ -
        a₁ ^ k * starRingEnd ℂ a₁ * (1 + s₁ / d₁.eval a₂)) / (R : ℂ)
    let c₂ : ℂ :=
      (a₃ ^ k * d₁.eval a₃ * d₂.eval a₃ -
        c₀ * s₁ ^ 2 * (d₂.eval a₃ / d₁.eval a₃) -
        c₁ * (R : ℂ) * s₂ ^ 2 * (a₃ - a₁) / d₂.eval a₃) /
      ((R : ℂ) ^ 2 * (a₃ - a₁) * (a₃ - a₂))
    let N : Polynomial ℂ :=
      Polynomial.C (c₀ * s₁ ^ 2) * d₂ ^ 2 * d₃ ^ 2 +
        Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * (Polynomial.X - Polynomial.C a₁) * d₁ * d₃ ^ 2 +
        Polynomial.C (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) *
          (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * d₁ * d₂
    ((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃)) ∣
      (Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N) := by
  intro d₁ d₂ d₃ s₁ s₂ s₃ c₀ c₁ c₂ N
  have hR0 : 0 < R := by linarith
  have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0.ne'
  have hb1 : ‖a₁‖ < R := lt_of_le_of_lt ha₁ hR
  have hb2 : ‖a₂‖ < R := lt_of_le_of_lt ha₂ hR
  have hd1_a2_ne : d₁.eval a₂ ≠ 0 := by
    simpa [d₁] using sq_sub_conj_mul_ne_zero hR0 hb1 (ha₂.trans hR.le)
  have hd1_a3_ne : d₁.eval a₃ ≠ 0 := by
    simpa [d₁] using sq_sub_conj_mul_ne_zero hR0 hb1 (ha₃.trans hR.le)
  have hd2_a3_ne : d₂.eval a₃ ≠ 0 := by
    simpa [d₂] using sq_sub_conj_mul_ne_zero hR0 hb2 (ha₃.trans hR.le)
  have hs_eval : ∀ b : ℂ,
      (Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ b) * Polynomial.X).eval b =
        ((R ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    intro b
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm (starRingEnd ℂ b) b, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hd2_a2 : d₂.eval a₂ = s₂ := hs_eval a₂
  have hd3_a3 : d₃.eval a₃ = s₃ := hs_eval a₃
  have hs1_poly : Polynomial.C s₁ =
      Polynomial.C ((R : ℂ) ^ 2) - Polynomial.C (starRingEnd ℂ a₁ * a₁) := by
    have hc : s₁ = (R : ℂ) ^ 2 - starRingEnd ℂ a₁ * a₁ := by
      dsimp [s₁]
      rw [mul_comm (starRingEnd ℂ a₁) a₁, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hc, map_sub]
  have hd1_sub : d₁ - Polynomial.C s₁ =
      -Polynomial.C (starRingEnd ℂ a₁) * (Polynomial.X - Polynomial.C a₁) := by
    dsimp [d₁]
    rw [hs1_poly]
    rw [Polynomial.C_mul]
    ring
  have hd1_sq_sub : d₁ ^ 2 - Polynomial.C (s₁ ^ 2) =
      -(Polynomial.X - Polynomial.C a₁) *
        (Polynomial.C (starRingEnd ℂ a₁) * (d₁ + Polynomial.C s₁)) := by
    have hfac_sq : d₁ ^ 2 - Polynomial.C (s₁ ^ 2) =
        (d₁ - Polynomial.C s₁) * (d₁ + Polynomial.C s₁) := by
      rw [map_pow]; ring
    rw [hfac_sq, hd1_sub]; ring
  let M₁ : Polynomial ℂ :=
    polyDividedDiff a₁ k * d₁ ^ 2 -
      Polynomial.C (a₁ ^ k * starRingEnd ℂ a₁) * (d₁ + Polynomial.C s₁)
  have hstep1 : Polynomial.X ^ k * d₁ ^ 2 - Polynomial.C (c₀ * s₁ ^ 2) =
      (Polynomial.X - Polynomial.C a₁) * M₁ := by
    dsimp [M₁, c₀]
    have h1 : Polynomial.X ^ k * d₁ ^ 2 - Polynomial.C (a₁ ^ k * s₁ ^ 2) =
        (Polynomial.X ^ k - Polynomial.C (a₁ ^ k)) * d₁ ^ 2 +
          Polynomial.C (a₁ ^ k) * (d₁ ^ 2 - Polynomial.C (s₁ ^ 2)) := by
      simp only [map_mul]; ring
    rw [h1, ← mul_polyDividedDiff a₁ k, hd1_sq_sub, Polynomial.C_mul]
    ring
  let R₂ : Polynomial ℂ :=
    M₁ * d₂ ^ 2 * d₃ ^ 2 - Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * d₁ * d₃ ^ 2
  have hR2_root : R₂.eval a₂ = 0 := by
    simp only [R₂, M₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_C, eval_polyDividedDiff_eq, hd2_a2]
    dsimp [c₁]
    field_simp [hRc_ne, hd1_a2_ne]
    ring
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hR2_root
  let Q₁₂ : Polynomial ℂ :=
    Q₂ - Polynomial.C (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) * d₁ * d₂
  have hmod12 : Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N =
      (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * Q₁₂ := by
    have hsplit : Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N =
        (Polynomial.X ^ k * d₁ ^ 2 - Polynomial.C (c₀ * s₁ ^ 2)) * d₂ ^ 2 * d₃ ^ 2 -
          Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * (Polynomial.X - Polynomial.C a₁) * d₁ * d₃ ^ 2 -
          Polynomial.C (c₂ * (R : ℂ) ^ 2 * s₃ ^ 2) *
            (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) * d₁ * d₂ := by
      dsimp [N]; ring
    rw [hsplit, hstep1]
    have hfactor1 :
        (Polynomial.X - Polynomial.C a₁) * M₁ * d₂ ^ 2 * d₃ ^ 2 -
          Polynomial.C (c₁ * (R : ℂ) * s₂ ^ 2) * (Polynomial.X - Polynomial.C a₁) * d₁ * d₃ ^ 2 =
        (Polynomial.X - Polynomial.C a₁) * R₂ := by
      dsimp [R₂]; ring
    rw [hfactor1, hQ₂]
    dsimp [Q₁₂]; ring
  have hroot3 : (Polynomial.X ^ k * (d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2) - N).eval a₃ = 0 := by
    simp only [N, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hd3_a3]
    dsimp [c₂]
    field_simp [hRc_ne, sub_ne_zero.mpr h31, sub_ne_zero.mpr h32, hd1_a3_ne, hd2_a3_ne]
    ring
  have hQ12_root : Q₁₂.eval a₃ = 0 := by
    rw [hmod12, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hroot3
    rcases mul_eq_zero.mp hroot3 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · exact False.elim ((sub_ne_zero.mpr h31) h1)
      · exact False.elim ((sub_ne_zero.mpr h32) h2)
    · exact h0
  obtain ⟨Q₃, hQ₃⟩ := Polynomial.dvd_iff_isRoot.mpr hQ12_root
  refine ⟨Q₃, ?_⟩
  rw [hmod12, hQ₃]
  ring

end PolyDividedDiffAndBlaschkeHelpers

end TruthMines.CubicKreissPowerBounds
