module

public import TruthMines.Results.TwistPatterns.Reflection.Young
public import TruthMines.Results.TwistPatterns.Characters
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DigammaStrip
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # A digamma lower bound uniform in the large weight -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Arch

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic

/-- The loss in the logarithmic derivative is independent of the real part.
Use the first floor of the modulus many terms of the partial fraction expansion. -/
lemma digamma_lower {z : ℂ} (hz : 1 ≤ z.re) :
    Real.log ‖z‖ - 1 - Real.eulerMascheroniConstant ≤ (digamma z).re := by
  have hsum := Complex.hasSum_re (hasSum_digamma_of_re_pos (by linarith : 0 < z.re))
  have hn (n : ℕ) : (((n : ℂ) + 1)⁻¹).re = ((n : ℝ) + 1)⁻¹ := by
    rw [show (n : ℂ) + 1 = (↑((n : ℝ) + 1) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_inv, ofReal_re]
  simp only [sub_re, add_re, ofReal_re, hn] at hsum
  have hb (n : ℕ) : ((z + n)⁻¹).re ≤ ((n : ℝ) + 1)⁻¹ := by
    refine (re_le_norm _).trans ?_
    rw [norm_inv]
    apply inv_anti₀ (by positivity)
    refine le_trans ?_ (re_le_norm _)
    simp only [add_re, natCast_re]; linarith
  have hz0 : 0 < ‖z‖ := by linarith [re_le_norm z]
  have hb' (n : ℕ) : ((z + n)⁻¹).re ≤ ‖z‖⁻¹ := by
    refine (re_le_norm _).trans ?_
    rw [norm_inv]
    apply inv_anti₀ hz0
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply, add_re, add_im,
      natCast_re, natCast_im]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := (hsum.summable.sum_le_tsum (Finset.range ⌊‖z‖⌋₊) (fun n _ => sub_nonneg.mpr (hb n))).trans_eq hsum.tsum_eq
  rw [Finset.sum_sub_distrib] at h
  have hl := log_le_harmonic_floor ‖z‖ hz0.le
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hl
  simp only [Nat.cast_add, Nat.cast_one] at hl
  have hu : (∑ n ∈ Finset.range ⌊‖z‖⌋₊, ((z + n)⁻¹).re) ≤ 1 := by
    refine (Finset.sum_le_sum (s := Finset.range ⌊‖z‖⌋₊) (fun n _ => hb' n)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← div_eq_mul_inv,
      div_le_one hz0]
    exact Nat.floor_le hz0.le
  linarith

end TruthMines.Results.TwistPatterns.Arch
