module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Series
public import TruthMines.Results.CuspidalDensity.Kernel

/-! # A common band detects every zero -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band smoothIntegrand)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im line_translate)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {ι : Type} {B : Family ι} {p e T X Y H δ σ : ℝ} {M k : ℕ}

theorem cutoff_main (hX : 1 ≤ X) (hk : 4 * (k : ℝ) ≤ X) :
    3 / 4 ≤ cutoff k X 1 := by
  have h : 0 < X := by linarith
  have hl := one_div_le_one_div_of_le one_pos hX
  have hm : (k : ℝ) * (1 / X) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ h (by norm_num)]
    linarith
  rw [cutoff, Nat.cast_one, max_eq_left (by linarith), sub_eq_add_neg]
  exact le_trans (by linarith) (one_add_mul_le_pow (by linarith : -2 ≤ -(1 / X)) k)

def Family.detect (B : Family ι) (X Y : ℝ) (k : ℕ) (i : ι) (s : ℂ) : ℂ :=
  mpoly B.q (coeff (B.u i) B.v (mask (cut B.q X))) Y (band k X Y) s

def smoothRow (B : Family ι) (X Y : ℝ) (k : ℕ) (z : ι × ℂ) : ℂ → ℂ :=
  smoothIntegrand (fun w => short B.q (B.u z.1) B.v X w * B.f z.1 w) k z.2 Y

theorem detect_shift (h : B.Valid T p e δ H M) (hT : 1 ≤ T)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hX : 1 ≤ X) (hXY : X ≤ Y) (hk : M + 2 ≤ k)
    {s : ℂ} {i : ι} (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re ≤ 1)
    (hi : |s.im| ≤ H) (hz : B.f i s = 0) :
    Integrable (fun t : ℝ => smoothRow B X Y k (i,s) (line (1 / 2 - s.re) t)) ∧
    verticalIntegral (smoothRow B X Y k (i,s)) (1 / 2 - s.re) =
      B.detect X Y k i s + (cutoff k X 1 : ℂ) := by
  have hT0 : 0 < T := by linarith
  have hY := hX.trans hXY
  let F := fun w => short B.q (B.u i) B.v X w * B.f i w
  have hd : Differentiable ℂ F := (short_differentiable _ _ _ _).mul (h.entire i)
  have hf0 : F s = 0 := by simp [F,hz]
  have hg (z : ℂ) (hl : 1 / 2 - s.re ≤ z.re) (hr : z.re ≤ 2) :
      ‖F (s + z)‖ ≤ (2 * X * T ^ δ * T ^ (e / 2 + δ)) * (1 + |z.im|) ^ M := by
    have h1 := short_norm (h.rows i) h.column hX (s := s + z) (by rw [add_re]; linarith)
    have h2 := h.strip i (s+z) s.im (by rw [add_re]; linarith) (by rw [add_re]; linarith) hi
    rw [add_im, add_sub_cancel_left] at h2
    unfold F
    rw [norm_mul, mul_assoc (2*X*T^δ)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hp := (mpoly_right (q := B.q) (F := F) (short_series (h.target i) X)
    (by omega : 2 ≤ k) (by linarith : 0 < Y) le_rfl (by linarith : 0 ≤ s.re)).2
  obtain ⟨hi',he⟩ := smooth_zero_shift hδ hδ' hk hs hs' hd hf0 (by positivity) hg hY
  refine ⟨hi',?_⟩
  rw [Family.detect, mpoly_band, mpoly_inverse_short hX hXY (by omega), sub_add_cancel, ← hp, he]
  rfl

theorem smoothRow_bound (B : Family ι)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (X : ℝ) (hY : 1 ≤ Y) (hk : M + 2 ≤ k)
    {s : ℂ} {i : ι} (hs : 1 / 2 + δ ≤ σ) (hσ : σ ≤ s.re) (hs' : s.re ≤ 1)
    (t : ℝ) :
    ‖smoothRow B X Y k (i,s) (line (1/2 - s.re) t)‖ ≤
      Y ^ (1/2 - σ) * (decay δ k / δ) / (1 + |t|)^(M+2) *
        ‖short B.q (B.u i) B.v X (line (1/2) (s.im + t)) *
          B.f i (line (1/2) (s.im + t))‖ := by
  let z := line (1/2 - s.re) t
  have hr : z.re = 1/2 - s.re := line_re _ _
  have hi : z.im = t := line_im _ _
  have hn : δ ≤ ‖z‖ := by linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have he : s + z = line (1/2) (s.im + t) := by
    unfold z
    rw [add_comm, line_translate, add_comm t]
  have hdec := kernel_decay hδ (by linarith) hk (by linarith : δ - 1 ≤ z.re)
  rw [hi] at hdec
  let I := short B.q (B.u i) B.v X (s+z) * B.f i (s+z)
  have hpow : ‖(Y:ℂ)^z‖ ≤ Y ^ (1/2 - σ) := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
    exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  change ‖(Y:ℂ)^z * I * rieszMellinKernel k z‖ ≤ _
  rw [← he, rieszMellinKernel_eq, ← mul_div_assoc, mul_right_comm,
    norm_div, norm_mul, norm_mul]
  refine (div_le_div_of_nonneg_left (by positivity) hδ hn).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hpow hdec (norm_nonneg _) (by positivity)) (norm_nonneg I))
    hδ.le).trans (le_of_eq (by unfold I; ring))

end TruthMines.Results.CuspidalDensity
