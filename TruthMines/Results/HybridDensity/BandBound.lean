module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.BandShift

/-! # Uniform two-term estimate for the Riesz band of a character -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intBound norm_vertical_le)

open Complex MeasureTheory Filter Set Topology DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

theorem norm_residue_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s.re ≤ 1 - δ) :
    ‖correlationNumerator χ k X Y s (1 - s)‖ ≤
      2 / δ * rieszBound k * (if χ = 1 then Y ^ (1 - s.re) / (1 + |s.im|) ^ 2 else 0) := by
  have hr : δ ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
  have hX0 : 0 < X := by linarith
  have hY0 := hX0.trans_le hXY
  have hn := norm_diffPower_le hX0 hY0 hδ (hr.trans (re_le_norm _)) le_rfl
    (Real.rpow_le_rpow hX0.le hXY (hδ.le.trans hr))
  have hk' := riesz_decay hk (show -7 / 8 ≤ (1 - s).re by linarith)
  rw [sub_re, one_re] at hn
  rw [sub_im, one_im, zero_sub, abs_neg] at hk'
  rw [correlationNumerator, add_sub_cancel, norm_mul, norm_mul]
  refine (mul_le_mul
    (mul_le_mul hn (regularL_residue χ) (norm_nonneg _) (by positivity))
    hk' (norm_nonneg _) (by split <;> positivity)).trans ?_
  split <;> exact le_of_eq (by ring)

theorem norm_shifted_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k : ℕ} (hk : 3 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {s : ℂ} (hs : s.re ≤ 1 - δ)
    {M : ℝ} (hM : 0 ≤ M) (hL : ∀ t : ℝ, ‖LFunction χ (s + line (-δ) t)‖ ≤ M * (1 + |t|)) :
    ‖verticalIntegral (correlationIntegrand χ k X Y s) (-δ)‖ ≤
      intBound * (2 / δ * rieszBound k * (X ^ (-δ) * M)) := by
  have hX0 : 0 < X := by linarith
  apply norm_vertical_le
  intro t
  let z := line (-δ) t
  have hz : z.re = -δ := line_re _ _
  have hm : δ ≤ ‖z‖ := by simpa [hz, abs_of_pos hδ] using abs_re_le_norm z
  have hne : s + z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [add_re, one_re, hz] at hh
    linarith
  have hdp := norm_diffPower_le hX0 (hX0.trans_le hXY) hδ hm
    (Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith : z.re ≤ 0)) le_rfl
  rw [hz] at hdp
  have hn := riesz_decay hk (show -7 / 8 ≤ z.re by linarith)
  rw [show z.im = t from line_im _ _] at hn
  rw [correlation_eq χ k X Y s hne, norm_mul, norm_mul]
  refine (mul_le_mul (mul_le_mul hdp (hL t) (norm_nonneg _) (by positivity)) hn
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have ht : 0 < 1 + |t| := by positivity
  field_simp

/-- The constants are independent of the common modulus (which may include
the two separate sets of bad primes), of both cutoffs and of the sample. -/
theorem character_band_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℕ} (hk : 5 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (N : ℕ) (T X Y : ℝ), 2 ≤ T → (q : ℝ) ≤ T ^ 2 → 1 ≤ X → X ≤ Y → Y ≤ N →
      ∀ s : ℂ, 1 / 2 + 2 * δ ≤ s.re → s.re ≤ 1 - δ → |s.im| ≤ 2 * T →
        ‖poly (fun n => χ n) N (band k X Y) s‖ ≤ D *
          (X ^ (-δ) * T ^ ε + if χ = 1 then Y ^ (1 - s.re) / (1 + |s.im|) ^ 2 else 0) := by
  obtain ⟨K, hK, hL⟩ := smallPower_from_zeroFree hδ hδ' hε hε'
  let A := 2 / δ * rieszBound k
  have hA : 0 < A := mul_pos (by positivity) (rieszBound_pos _)
  refine ⟨max (intBound * A * K) A, lt_max_of_lt_right hA, ?_⟩
  intro q _ χ hne N T X Y hT hq hX hXY hY s hs hs' ht
  have hY0 : 0 < Y := by linarith
  have hv (t : ℝ) : ‖LFunction χ (s + line (-δ) t)‖ ≤ K * T ^ ε * (1 + |t|) := by
    apply hL _ χ hne T (1 + |t|) hT (by simp) hq
    · rw [add_re, line_re]; linarith
    · rw [add_re, line_re]; linarith
    · rw [add_im, line_im]
      nlinarith [abs_add_le s.im t, abs_nonneg t]
  rw [band_formula χ hk hX hXY hY hδ hδ' (by linarith : 1 / 2 + δ ≤ s.re)
    (by linarith : s.re < 1), mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_shifted_le χ (by omega : 3 ≤ k) hX hXY hδ hδ' hs' (by positivity) hv).trans ?_
    change intBound * (A * _) ≤ _
    rw [show intBound * (A * (X ^ (-δ) * (K * T ^ ε))) =
      intBound * A * K * (X ^ (-δ) * T ^ ε) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · exact (norm_residue_le χ (by omega : 2 ≤ k) hX hXY hδ hs').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by split <;> positivity))

end TruthMines.Results.HybridDensity
