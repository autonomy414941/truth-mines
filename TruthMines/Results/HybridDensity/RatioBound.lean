module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.RatioShift

/-! # A power saving after subtraction of the complex residue -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intBound norm_vertical_le)

open HybridDensity Complex DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

private theorem norm_ratioInt_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (h : ℝ)
    {k : ℕ} (hk : 4 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {s : ℂ} (hs : s.re < 1) {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ t : ℝ, ‖LFunction χ (s + line (-(1/8)) t) *
      invChar χ (s + line (-(1/8)) t + h)‖ ≤ M * (1 + |t|)^2) :
    ‖verticalIntegral (ratioInt χ h k X Y s) (-(1/8))‖ ≤
      intBound * (16 * rieszBound k * (X ^ (-(1/8):ℝ) * M)) := by
  have hX0 : 0 < X := by linarith
  apply norm_vertical_le
  intro t
  let z := line (-(1/8)) t
  have hz : z.re = -(1/8) := line_re _ _
  have hm : 1/8 ≤ ‖z‖ := by simpa [hz] using abs_re_le_norm z
  have hne : s + z ≠ 1 := by
    intro he
    have h' := congrArg Complex.re he
    rw [add_re,one_re,hz] at h'
    linarith
  have hdp := norm_diffPower_le hX0 (hX0.trans_le hXY) (by norm_num : (0:ℝ) < 1/8) hm
    (Real.rpow_le_rpow_of_nonpos hX0 hXY (by linarith : z.re ≤ 0)) le_rfl
  rw [hz] at hdp
  have hn := riesz_decay hk (show -7/8 ≤ z.re by linarith)
  rw [show z.im = t from line_im _ _] at hn
  rw [ratioInt_eq χ h k X Y s hne,norm_mul,norm_mul]
  refine (mul_le_mul (mul_le_mul hdp (hL t) (norm_nonneg _) (by positivity)) hn
    (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have ht : 0 < 1 + |t| := by positivity
  field_simp
  ring

theorem ratio_error {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℕ} (hk : 6 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) →
      ∀ (h : ℝ) (N : ℕ) (T X Y : ℝ), 0 < h → 2 ≤ T → (q:ℝ) ≤ T^2 →
        1 ≤ X → X ≤ Y → Y ≤ N →
      ∀ s : ℂ, 7/8 ≤ s.re → s.re < 1 → |s.im| ≤ 2*T →
        ‖poly (rows χ h) N (band k X Y) s - ratioNum χ h k X Y s (1-s)‖ ≤
          C * (X ^ (-(1/8):ℝ) * T^ε) := by
  have hx := half_pos hε
  have hx' : ε/2 ≤ 1 := by linarith
  obtain ⟨A,hA,hL⟩ := smallPower_from_zeroFree (δ := 1/8) (by norm_num) (by norm_num) hx hx'
  obtain ⟨B,hB,hi⟩ := invChar_bound hx hx'
  refine ⟨max 1 (intBound * (16 * rieszBound k) * (A*B)),le_max_left _ _,?_⟩
  intro q _ χ hne h N T X Y hh hT hq hX hXY hY s hs hs' ht
  have hT0 : 0 < T := by linarith
  have hX0 : 0 < X := by linarith
  have hv (t : ℝ) : ‖LFunction χ (s + line (-(1/8)) t) *
      invChar χ (s + line (-(1/8)) t + h)‖ ≤ A * B * T ^ ε * (1 + |t|)^2 := by
    have him : |(s + line (-(1/8)) t).im| ≤ 3 * T * (1 + |t|) := by
      rw [add_im,line_im]
      nlinarith [abs_add_le s.im t,abs_nonneg t]
    have h1 := hL _ χ hne T (1 + |t|) hT (by simp) hq (s + line (-(1/8)) t)
      (by rw [add_re,line_re]; linarith) (by rw [add_re,line_re]; linarith) him
    have h2 := hi _ χ hne T (1 + |t|) hT (by simp) hq (s + line (-(1/8)) t + h)
      (by rw [add_re,add_re,line_re,ofReal_re]; linarith)
      (by rwa [add_im,ofReal_im,add_zero])
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [show T^ε = T^(ε/2) * T^(ε/2) by rw [← Real.rpow_add hT0]; ring_nf]
    ring
  rw [ratio_formula χ hne hh hk hX hXY hY hs hs' hT hq ht, add_sub_cancel_right]
  refine (norm_ratioInt_le χ h (by omega : 4 ≤ k) hX hXY hs' (by positivity) hv).trans ?_
  rw [show intBound * (16 * rieszBound k * (X ^ (-(1/8):ℝ) * (A*B*T^ε))) =
      intBound * (16 * rieszBound k) * (A*B) * (X ^ (-(1/8):ℝ) * T^ε) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TruthMines.Results.HybridDensity.LogFree
