module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszBand
public import TruthMines.Results.HybridDensity.Average
public import TruthMines.Results.HybridDensity.RatioBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Averaging before taking the norm of the residue

A simultaneous dilation gives a second factor of the inverse distance
to the pole. This permits summation in the scaled ordinate.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (diffPower_eq norm_diffPower_le bandNumerator)
open HybridDensity Complex MeasureTheory DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
variable {X Y b : ℝ} {s z : ℂ}

private theorem cpow_dilate (hX : 0 < X) (b v : ℝ) (z : ℂ) :
    (dilate X b v : ℂ)^z = (X:ℂ)^z * Complex.exp ((b * z) * v) := by
  rw [dilate,ofReal_mul,mul_cpow_ofReal_nonneg hX.le (Real.exp_pos _).le,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp,ofReal_mul]
  ring_nf

theorem residue_dilate (hX : 0 < X) (hY : 0 < Y) (b v h : ℝ) (k : ℕ)
    (s : ℂ) (hz : z ≠ 0) :
    ratioNum χ h k (dilate X b v) (dilate Y b v) s z =
      ratioNum χ h k X Y s z * Complex.exp ((b * z) * v) := by
  rw [ratioNum,ratioNum,bandNumerator,bandNumerator,diffPower_eq _ _ hz, diffPower_eq _ _ hz,
    cpow_dilate hX,cpow_dilate hY]
  ring

theorem continuous_residue (hX : 0 < X) (hY : 0 < Y) (b h : ℝ) (k : ℕ)
    (s : ℂ) (hz : z ≠ 0) :
    Continuous (fun v : ℝ => ratioNum χ h k (dilate X b v) (dilate Y b v) s z) := by
  simp_rw [residue_dilate χ hX hY b _ h k s hz]
  fun_prop

private theorem integral_exp_bound (hb : 0 < b) (hz : 0 < z.re) :
    ‖∫ v in (0:ℝ)..1, Complex.exp ((b * z) * v)‖ ≤
      2 * Real.exp (b*z.re) / (b * ‖z‖) := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have hne : (b:ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hb.ne') hn
  rw [integral_exp_mul_complex hne,ofReal_one,ofReal_zero,mul_one,mul_zero,
    Complex.exp_zero,norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hb]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,norm_one]
  linarith [Real.one_le_exp (mul_pos hb hz).le]

theorem residue_average (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q)
      (X Y b h : ℝ), 0 < X → X ≤ Y → 0 < b → 0 < h →
      ∀ s : ℂ, s.re < 1 →
        ‖∫ v in (0:ℝ)..1, ratioNum ψ h k (dilate X b v) (dilate Y b v) s (1-s)‖ ≤
          if ψ = 1 then C * (h * (Y * Real.exp b)^(1-s.re) / (b * ‖1-s‖^2)) else 0 := by
  obtain ⟨A,hA,hr⟩ := residue_bound
  have ha : 0 < A := by linarith
  have hk := rieszBound_pos k
  refine ⟨max 1 (4 * A * rieszBound k),le_max_left _ _,?_⟩
  intro Q _ ψ X Y b h hX hXY hb hh s hs
  have hY := hX.trans_le hXY
  have hz : 0 < (1-s).re := by rw [sub_re,one_re]; linarith
  have hn : 0 < ‖1-s‖ := hz.trans_le (re_le_norm _)
  simp_rw [residue_dilate ψ hX hY b _ h k s (norm_pos_iff.mp hn)]
  rw [intervalIntegral.integral_const_mul,norm_mul]
  have hdp := norm_diffPower_le hX hY hn le_rfl le_rfl
    (Real.rpow_le_rpow hX.le hXY hz.le)
  have hR := riesz_decay (k := k) (Nat.zero_le k) (show -7/8 ≤ (1-s).re by linarith)
  rw [pow_zero,div_one] at hR
  have hres : ‖ratioNum ψ h k X Y s (1-s)‖ ≤
      2 * Y^(1-s).re / ‖1-s‖ * (if ψ = 1 then A*h else 0) * rieszBound k := by
    rw [ratioNum,bandNumerator,add_sub_cancel,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hdp (hr Q ψ h hh) (norm_nonneg _) (by positivity))
      hR (norm_nonneg _) (by split <;> positivity)
  refine (mul_le_mul hres (integral_exp_bound hb hz) (norm_nonneg _)
    (by split <;> positivity)).trans ?_
  split
  · rw [sub_re,one_re,Real.mul_rpow hY.le (Real.exp_pos b).le,← Real.exp_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    field_simp
    ring
  · simp

end TruthMines.Results.HybridDensity.LogFree
