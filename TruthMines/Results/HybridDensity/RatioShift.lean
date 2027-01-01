module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszBand
public import TruthMines.Results.HybridDensity.ZetaScale
public import TruthMines.Results.HybridDensity.WeightSeries

/-!
# A ratio on a Riesz band

The inverse factor is holomorphic at a pole of its denominator. The
only residue left in the band is at the pole of the numerator.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open HybridDensity Complex MeasureTheory Filter Set Topology DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {h : ℝ}

def ratioNum (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  bandNumerator (fun w => regularL χ w * invChar χ (w + h)) k X Y s z

def ratioInt (h : ℝ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  bandPoleIntegrand (fun w => regularL χ w * invChar χ (w + h)) k X Y s z

theorem ratioInt_eq (h : ℝ) (k : ℕ) (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    ratioInt χ h k X Y s z =
    diffPower X Y z * (LFunction χ (s + z) * invChar χ (s + z + h)) * rieszNumerator k z := by
  rw [ratioInt, bandPoleIntegrand_eq, regularL_eq χ hs]
  field_simp [sub_ne_zero.mpr hs]

theorem ratio_right (hh : 0 < h) {k N : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    verticalIntegral (ratioInt χ h k X Y s) 2 = poly (rows χ h) N (band k X Y) s := by
  let F := fun w : ℂ => LFunction χ w / LFunction χ (w+h)
  have hf (w : ℂ) (hw : 1 < w.re) : LSeriesHasSum (rows χ h) w (F w) :=
    rows_series χ hh hw
  refine band_right (rows_zero χ h) hf hk hX hXY hN hs ?_
  intro t
  have ht' : s + (2 + (t : ℂ) * I) ≠ 1 := by
    intro he; have := congrArg Complex.re he; simp at this; linarith
  have ht'' : s + (2 + (t : ℂ) * I) + h ≠ 1 := by
    intro he; have := congrArg Complex.re he; simp at this; linarith
  rw [ratioInt_eq χ h k X Y s ht', invChar_eq _ ht'', bandNumerator]
  simp only [F, div_eq_mul_inv]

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
  exact bandNumerator_differentiableOn (G := fun w => regularL χ w * invChar χ (w + h))
    (S := {z : ℂ | -(1/8) ≤ z.re ∧ z.re ≤ 2}) (s := s) hX hY
    (((differentiable_regularL χ).comp
      (differentiable_const s |>.add differentiable_id)).differentiableOn.mul hd)
    (fun z hz => by linarith [hz.1])

include hne in
theorem ratio_formula (hh : 0 < h) {N k : ℕ} (hk : 6 ≤ k) {X Y : ℝ} (hX : 1 ≤ X)
    (hXY : X ≤ Y) (hN : Y ≤ N) {s : ℂ} (hs : 7 / 8 ≤ s.re) (hs' : s.re < 1)
    {T : ℝ} (hT : 2 ≤ T) (hq : (q:ℝ) ≤ T ^ 2) (ht : |s.im| ≤ 2*T) :
    poly (rows χ h) N (band k X Y) s =
      verticalIntegral (ratioInt χ h k X Y s) (-(1/8)) + ratioNum χ h k X Y s (1-s) := by
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨K,hK,hi⟩ := invChar_bound (ε := 1) zero_lt_one le_rfl
  rw [← ratio_right χ hh (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  refine band_shift (G := fun w => regularL χ w * invChar χ (w + h)) hX hXY (K := 16) (m := 4) (by norm_num)
    (by norm_num) hk (A := ((4 * (q : ℝ) + 2) * (‖s‖ + 3) ^ 3) * (K * T)) (by positivity)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (ratio_holomorphic χ hne hh k hX0 (hX0.trans_le hXY) hs) ?_
  intro z hz hz' _
  have hr := norm_band_argument s z (abs_le.mpr ⟨by linarith, hz'⟩)
  have hinv := hi _ χ hne T (1 + |z.im|) hT (by simp) hq (s+z+h)
    (by rw [add_re,add_re,ofReal_re]; linarith) (by
      simp only [add_im,ofReal_im, add_zero]
      nlinarith [abs_add_le s.im z.im, abs_nonneg z.im])
  rw [Real.rpow_one] at hinv
  rw [norm_mul]
  have hreg := regularL_coarse χ (w := s + z) (by rw [add_re]; linarith)
  refine (mul_le_mul hreg hinv (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ ((4 * (q : ℝ) + 2) * ((‖s‖ + 3) * (1 + |z.im|)) ^ 3) *
        (K * T * (1 + |z.im|)) := by gcongr
    _ = _ := by ring

end TruthMines.Results.HybridDensity.LogFree
