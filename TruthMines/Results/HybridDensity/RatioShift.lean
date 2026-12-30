module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.ZetaScale
public import TruthMines.Results.HybridDensity.WeightSeries

/-!
# A ratio on a Riesz band

The inverse factor is holomorphic at a pole of its denominator. The
only residue left in the band is at the pole of the numerator.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band poly poly_band smoothIntegrand smooth_right)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (vertical_pole)

open HybridDensity Complex MeasureTheory Filter Set Topology DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {h : ℝ}

def ratioNum (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  diffPower X Y z * (regularL χ (s + z) * invChar χ (s + z + h)) * rieszNumerator k z

def ratioInt (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  ratioNum χ h k X Y s z / (z - (1 - s))

theorem ratioInt_eq (h : ℝ) (k : ℕ) (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    ratioInt χ h k X Y s z =
    diffPower X Y z * (LFunction χ (s + z) * invChar χ (s + z + h)) * rieszNumerator k z := by
  unfold ratioInt ratioNum
  rw [regularL_eq χ hs, show z - (1 - s) = s + z - 1 by ring]
  field_simp [sub_ne_zero.mpr hs]

theorem ratio_right (hh : 0 < h) {k N : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    verticalIntegral (ratioInt χ h k X Y s) 2 = poly (rows χ h) N (band k X Y) s := by
  let F := fun w : ℂ => LFunction χ w / LFunction χ (w+h)
  have hf (w : ℂ) (hw : 1 < w.re) : LSeriesHasSum (rows χ h) w (F w) :=
    rows_series χ hh hw
  obtain ⟨iX,eX⟩ := smooth_right (rows_zero χ h) hf hk hX (hXY.trans hN) hs
  obtain ⟨iY,eY⟩ := smooth_right (rows_zero χ h) hf hk (hX.trans_le hXY) hN hs
  have he (t : ℝ) : ratioInt χ h k X Y s (2 + (t : ℂ) * I) =
      smoothIntegrand F k s Y (2 + (t : ℂ) * I) - smoothIntegrand F k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro he; have := congrArg Complex.re he; norm_num at this
    have ht' : s + (2 + (t : ℂ) * I) ≠ 1 := by
      intro he; have := congrArg Complex.re he; simp at this; linarith
    have ht'' : s + (2 + (t : ℂ) * I) + h ≠ 1 := by
      intro he; have := congrArg Complex.re he; simp at this; linarith
    rw [ratioInt_eq χ h k X Y s ht', invChar_eq _ ht'',diffPower_eq _ _ ht, smoothIntegrand,
      smoothIntegrand, rieszMellinKernel_eq]
    unfold F
    ring
  rw [poly_band, ← eX, ← eY]
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

variable (hne : ∀ w : ℂ, 1 / 2 < w.re → poleFreeLFunction χ w ≠ 0)

include hne in
private theorem ratio_holomorphic (hh : 0 < h) (k : ℕ) {X Y : ℝ} (hX : 0 < X)
    (hY : 0 < Y) {s : ℂ} (hs : 7 / 8 ≤ s.re) :
    DifferentiableOn ℂ (ratioNum χ h k X Y s) {z : ℂ | -(1/8) ≤ z.re ∧ z.re ≤ 2} := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => invChar χ (s + z + h))
      {z : ℂ | -(1/8) ≤ z.re ∧ z.re ≤ 2} := by
    intro z hz
    have hn : poleFreeLFunction χ (s + z + h) ≠ 0 := hne _ (by
      rw [add_re,add_re,ofReal_re]; linarith [hz.1])
    exact ((invChar_diff χ hn).comp z
      (show DifferentiableAt ℂ (fun z : ℂ => s + z + h) z by fun_prop)).differentiableWithinAt
  exact ((differentiable_diffPower hX hY).differentiableOn.mul
    (((differentiable_regularL χ).comp (differentiable_const s |>.add differentiable_id)).differentiableOn.mul
      hd)).mul ((differentiableOn_rieszNumerator _).mono fun z hz =>
        show -1 < z.re by linarith [hz.1])

include hne in
private theorem ratio_decay (hh : 0 < h) {k : ℕ} (hk : 6 ≤ k) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : X ≤ Y) {s : ℂ} (hs : 7 / 8 ≤ s.re) {T : ℝ} (hT : 2 ≤ T) (hq : (q:ℝ) ≤ T ^ 2)
    (ht : |s.im| ≤ 2*T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, -(1/8) ≤ z.re → z.re ≤ 2 →
      ‖ratioNum χ h k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  have hT0 : 0 < T := by linarith
  obtain ⟨K,hK,hi⟩ := invChar_bound (ε := 1) zero_lt_one le_rfl
  let B := 2 * Y ^ 2 * (((4 * (q : ℝ) + 2) * (‖s‖ + 3) ^ 3) * (K * T))
  have hB : 0 ≤ B := by unfold B; positivity
  refine strip_decay_of_tail (T := 1) (mul_nonneg hB (rieszBound_pos k).le)
    (ratio_holomorphic χ hne hh k hX0 (hX0.trans_le hXY) hs).continuousOn ?_
  intro z hz hz' ht'
  have hdp : ‖diffPower X Y z‖ ≤ 2 * Y ^ 2 := by
    have hb {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hU hz'
      rw [Real.rpow_ofNat] at h
      exact h.trans (by gcongr)
    simpa using norm_diffPower_le hX0 (hX0.trans_le hXY) one_pos
      (ht'.trans (abs_im_le_norm z)) (hb hY le_rfl) (hb hX hXY)
  have hr : ‖s + z‖ + 1 ≤ (‖s‖ + 3) * (1 + |z.im|) := by
    have ha : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz'⟩
    nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z, abs_nonneg z.im,
      mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]
  have hinv := hi _ χ hne T (1 + |z.im|) hT (by simp) hq (s+z+h)
    (by rw [add_re,add_re,ofReal_re]; linarith) (by
      simp only [add_im,ofReal_im, add_zero]
      nlinarith [abs_add_le s.im z.im, abs_nonneg z.im])
  rw [Real.rpow_one] at hinv
  apply norm_kernel_product (m := 4) hk (by linarith) hB
  rw [norm_mul,norm_mul]
  have hreg := regularL_coarse χ (w := s + z) (by rw [add_re]; linarith)
  refine (mul_le_mul hdp (mul_le_mul hreg hinv (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  unfold B
  calc
    _ ≤ 2 * Y ^ 2 * (((4 * (q : ℝ) + 2) * ((‖s‖ + 3) * (1 + |z.im|)) ^ 3) *
        (K * T * (1 + |z.im|))) := by gcongr
    _ = _ := by ring

include hne in
theorem ratio_formula (hh : 0 < h) {N k : ℕ} (hk : 6 ≤ k) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 7 / 8 ≤ s.re) (hs' : s.re < 1)
    {T : ℝ} (hT : 2 ≤ T) (hq : (q:ℝ) ≤ T ^ 2) (ht : |s.im| ≤ 2*T) :
    poly (rows χ h) N (band k X Y) s =
      verticalIntegral (ratioInt χ h k X Y s) (-(1/8)) + ratioNum χ h k X Y s (1-s) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨D,hD,hb⟩ := ratio_decay χ hne hh hk hX hXY hs hT hq ht
  rw [← ratio_right χ hh (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  exact vertical_pole (p := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (ratio_holomorphic χ hne hh k hX0 (hX0.trans_le hXY) hs) hD hb

end TruthMines.Results.HybridDensity.LogFree
