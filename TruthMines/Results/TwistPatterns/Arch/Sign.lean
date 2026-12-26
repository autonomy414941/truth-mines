module

public import TruthMines.Results.TwistPatterns.Weights
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Multiplicative
public import Mathlib.NumberTheory.GaussSum

/-! # Gauss phases and the two central signs -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Arch

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic.LargeSieve

lemma gauss_unit (i : Twist) : ‖gauss i‖ = 1 := by
  let : NeZero i.q := ⟨i.pos.ne'⟩
  rw [gauss, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_sq (norm_nonneg _), norm_gaussSum_sq i.primitive, div_self]
  exact (Real.sqrt_pos.mpr (q_pos i)).ne'

lemma gauss_dual_sq (i : Twist) : gauss (dual i) ^ 2 = conj (gauss i ^ 2) := by
  let : NeZero i.q := ⟨i.pos.ne'⟩
  let ψ := ZMod.stdAddChar (N := i.q)
  have hχ : i.χ⁻¹ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one]
  have h : gaussSum i.χ⁻¹ ψ ^ 2 = conj (gaussSum i.χ ψ ^ 2) := by
    rw [map_pow, ← RCLike.star_def, star_gaussSum_eq, ψ.inv_mulShift]
    have hg := gaussSum_mulShift i.χ⁻¹ ψ (-1)
    rw [← hg, mul_pow]
    simp only [Units.val_neg, Units.val_one, hχ, one_mul]
  change (gaussSum i.χ⁻¹ ψ / (Real.sqrt i.q : ℂ)) ^ 2 = _
  rw [gauss, div_pow, div_pow, map_div₀, h, map_pow (starRingEnd ℂ) (Real.sqrt _ : ℂ),
    conj_ofReal]

/-- The auxiliary phases have a minus sign in both blocks. -/
def sign (n : ℕ) (i : Twist) : ℂ := -(gauss i ^ (2 * n))

lemma sign_norm (n : ℕ) (i : Twist) : ‖sign n i‖ = 1 := by
  rw [sign, norm_neg, norm_pow, gauss_unit, one_pow]

lemma sign_dual (n : ℕ) (i : Twist) : sign n (dual i) = conj (sign n i) := by
  rw [sign, sign, pow_mul, pow_mul, gauss_dual_sq, map_neg, map_pow (starRingEnd ℂ) (gauss i ^ 2)]

lemma sign_real {n : ℕ} (hn : Even n) {i : Twist} (hi : dual i = i) : sign n i = -1 := by
  have h := gauss_dual_sq i
  rw [hi] at h
  have h4 : (gauss i ^ 2) ^ 2 = 1 := by
    rw [sq (gauss i ^ 2), show (gauss i ^ 2) * gauss i ^ 2 =
        (gauss i ^ 2) * conj (gauss i ^ 2) from congrArg ((gauss i ^ 2) * ·) h,
      Complex.mul_conj', norm_pow, gauss_unit]
    norm_num
  obtain ⟨m, rfl⟩ := hn
  rw [sign, pow_mul, ← two_mul, pow_mul, h4, one_pow]

lemma sign_product (i : Twist) : sign 8 i * sign 12 i = gauss i ^ 40 := by
  rw [sign, sign, neg_mul_neg, ← pow_add]

end TruthMines.Results.TwistPatterns.Arch
