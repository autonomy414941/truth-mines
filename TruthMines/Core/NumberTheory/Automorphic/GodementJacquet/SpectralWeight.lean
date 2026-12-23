/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.MatrixKernel
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.TrailingBlock

/-! Exact spectral weights for the trailing-block recursion. -/

@[expose] public noncomputable section

open Matrix NumberField
open scoped ENNReal
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

private theorem residueCard_ne_zero : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'

/-- The nonzero spectral variable of the actual Tate module. -/
def spectralUnit (s : ℂ) : ℂˣ :=
  Units.mk0 ((v.asIdeal.absNorm : ℂ) ^ (-s)) (by
    have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
    rw [Complex.cpow_def_of_ne_zero hq]
    exact Complex.exp_ne_zero _)

@[simp] theorem spectralUnit_val (s : ℂ) :
    ((spectralUnit v s : ℂˣ) : ℂ) = (v.asIdeal.absNorm : ℂ) ^ (-s) := rfl

/-- The unramified spectral weight after applying the matrix Haar density.
This uses integer powers of units so the rank recursion is algebraic. -/
def rankWeight (n : ℕ) (d : ℤ) (s : ℂ) : ℂˣ :=
  spectralUnit v s ^ d * residueCardSqrt v ^ (((n : ℤ) + 1) * d)

/-- The last-row contribution before multiplying by its shell mass. -/
def shellWeight (n : ℕ) (α : ℂˣ) (s : ℂ) (e : ℤ) : ℂˣ :=
  (α * spectralUnit v s) ^ e * residueCardSqrt v ^ (2 * (n : ℤ) * e)

private theorem residueCardSqrt_eq_cpow :
    (residueCardSqrt v : ℂ) = (v.asIdeal.absNorm : ℂ) ^ (1 / (2 : ℂ)) := by
  change ((Real.sqrt (v.asIdeal.absNorm : ℝ)) : ℂ) = _
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]

private theorem determinantDensity_toReal (g : FinitePlaceGL n v) :
    (determinantDensity v g).toReal =
      (v.asIdeal.absNorm : ℝ) ^ ((n : ℤ) * v.ord g.det) := by
  change (ENNReal.ofReal (((Place.fin v).moduleCharacter ((g.det : Fvˣ) : Fv))⁻¹) ^ n).toReal = _
  rw [finitePlace_moduleCharacter_eq_zpow, _root_.zpow_neg, inv_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (zpow_nonneg (Nat.cast_nonneg _) _), ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  ring

/-- The algebraic spectral weight is not an alternative normalization:
it is exactly the real density times the original complex determinant weight. -/
theorem rankWeight_eq_density_mul_weight (g : FinitePlaceGL n v) (s : ℂ) :
    (rankWeight v n (v.ord g.det) s : ℂ) =
      ((determinantDensity v g).toReal : ℂ) * determinantWeight v s g := by
  let d : ℤ := v.ord g.det
  let q : ℂ := (v.asIdeal.absNorm : ℂ)
  have hq : q ≠ 0 := residueCard_ne_zero v
  change (rankWeight v n d s : ℂ) = _
  calc
    _ = q ^ ((d : ℂ) * (-s)) * q ^ (((((n : ℤ) + 1) * d : ℤ) : ℂ) * (1 / 2)) := by
      simp only [rankWeight, Units.val_mul, Units.val_zpow_eq_zpow_val, spectralUnit_val,
        residueCardSqrt_eq_cpow, Complex.cpow_int_mul, q]
    _ = q ^ ((((n : ℤ) * d : ℤ) : ℂ)) *
          q ^ (-(d : ℂ) * (s + ((n : ℂ) - 1) / 2)) := by
      simp_rw [← Complex.cpow_add _ _ hq]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [determinantDensity_toReal v g, determinantWeight, Complex.cpow_intCast,
        Complex.ofReal_zpow, Complex.ofReal_natCast]

theorem matrixVectorKernel_val_rankWeight (α : Fin n → ℂˣ) (s : ℂ) (g : FinitePlaceGL n v) :
    matrixVectorKernel v α s g.val =
      (normalizedSphericalVector v α).valueAt v α g *
        (rankWeight v n (v.ord g.det) s : ℂ) := by
  rw [matrixVectorKernel_val, rankWeight_eq_density_mul_weight, Complex.real_smul]
  ring

private theorem rankWeight_recursion (n : ℕ) (d e : ℤ) (s : ℂ) :
    rankWeight v (n + 1) (d + e) s * residueCardSqrt v ^ ((n : ℤ) * e - d) =
      rankWeight v n d s *
        (spectralUnit v s ^ e * residueCardSqrt v ^ (2 * ((n + 1 : ℕ) : ℤ) * e)) := by
  have he : (((n + 1 : ℕ) : ℤ) + 1) * (d + e) + ((n : ℤ) * e - d) =
      (((n : ℤ) + 1) * d) + 2 * ((n + 1 : ℕ) : ℤ) * e := by push_cast; ring
  unfold rankWeight
  rw [mul_assoc, ← _root_.zpow_add, he, _root_.zpow_add (spectralUnit v s), _root_.zpow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem determinant_order_trailingBlock (A : FinitePlaceGL n v)
    (b : Fin n → Fv) (a : Fvˣ) :
    v.ord (trailingBlockGL v A b a).det = v.ord A.det + v.ord a := by
  have hD : (trailingBlockGL v A b a).det = A.det * a := by
    apply Units.ext
    exact trailingBlock_det A.val b a
  rw [hD]
  exact map_mul v.ordHom _ _

/-- With a genuine last-row pivot of order (e), the upper-right column
drops out of the kernel; the remaining kernel has the true lower rank. -/
theorem matrixVectorKernel_trailingBlock (α : Fin (n + 1) → ℂˣ) (s : ℂ)
    (A : FinitePlaceGL n v) (b : Fin n → Fv) (a : Fvˣ) :
    matrixVectorKernel v α s (trailingBlock A.val b a) =
      matrixVectorKernel v (fun i => α i.castSucc) s A.val *
        (shellWeight v (n + 1) (α (Fin.last n)) s (v.ord a) : ℂ) := by
  change matrixVectorKernel v α s (trailingBlockGL v A b a).val = _
  rw [matrixVectorKernel_val_rankWeight, matrixVectorKernel_val_rankWeight,
    determinant_order_trailingBlock, normalizedSphericalVector_trailingBlock]
  have h := congrArg (fun a : ℂˣ => (a : ℂ)) (rankWeight_recursion v n (v.ord A.det) (v.ord a) s)
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val] at h
  simp only [shellWeight, mul_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val]
  linear_combination
    ((normalizedSphericalVector v (fun i => α i.castSucc)).valueAt v
      (fun i => α i.castSucc) A * (α (Fin.last n) : ℂ) ^ v.ord a) * h

/-- At an integral shell, the residual factor carries exactly (q^{ne});
the corresponding shell mass cancels this term. -/
theorem shellWeight_nat (n : ℕ) (α : ℂˣ) (s : ℂ) (e : ℕ) :
    (shellWeight v n α s (e : ℤ) : ℂ) =
      ((α : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)) ^ e * (v.asIdeal.absNorm : ℂ) ^ (n * e) := by
  unfold shellWeight
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, spectralUnit_val]
  have he : 2 * (n : ℤ) * (e : ℤ) = 2 * ((n * e : ℕ) : ℤ) := by push_cast; ring
  have hr : (residueCardSqrt v : ℂ) ^ (2 : ℤ) = (v.asIdeal.absNorm : ℂ) := by
    change (residueCardSqrt v : ℂ) ^ ((2 : ℕ) : ℤ) = _
    rw [zpow_natCast, residueCardSqrt_sq]
  rw [zpow_natCast, he, _root_.zpow_mul, hr, zpow_natCast]

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
