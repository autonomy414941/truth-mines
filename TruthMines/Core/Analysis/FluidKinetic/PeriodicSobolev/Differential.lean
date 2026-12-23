module

public import Mathlib.Analysis.Fourier.AddCircle
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Space

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Derivatives, Laplacian, Poincaré Inequality, and Mean-Zero Isomorphism

This module develops differential operators on the periodic Sobolev scale `H^s(𝕋^d)`:

* `partialDerivCLM i s : H^{s+1}(𝕋^d) →L[ℂ] H^s(𝕋^d)` with Fourier symbol `i * torusFreq k i`,
  norm bound `‖∂_i f‖_{H^s} ≤ ‖f‖_{H^{s+1}}`, commutation `∂_i ∂_j = ∂_j ∂_i`, and exact
  `H^{s+1}` norm identity `‖f‖_{H^{s+1}}² = ‖f‖_{H^s}² + ∑ i, ‖∂_i f‖_{H^s}²`.
* `negLaplacianCLM s : H^{s+2}(𝕋^d) →L[ℂ] H^s(𝕋^d)` with Fourier symbol `‖torusFreq k‖²`,
  exact factorization `-Δ = -∑ i, ∂_i²`, and integration-by-parts identity
  `⟪f, -Δ g⟫_{H^s} = ∑ i, ⟪∂_i f, ∂_i g⟫_{H^s}`.
* `besselPotentialEquiv s : H^{s+2}(𝕋^d) ≃ₗᵢ[ℂ] H^s(𝕋^d)`: the surjective linear isometry
  `f ↦ (1 - Δ) f`.
* `meanZeroSubmodule d s`: the closed subspace `{f ∈ H^s(𝕋^d) | f.coeff 0 = 0}`, the sharp
  periodic **Poincaré inequality** `2π * ‖f‖_{H^s} ≤ √(∑ i, ‖∂_i f‖_{H^s}²)`, and the continuous
  linear isomorphism `negLaplacianMeanZeroEquiv s : Ḣ^{s+2}(𝕋^d) ≃L[ℂ] Ḣ^s(𝕋^d)` realizing
  `(-Δ)⁻¹` with explicit norm bound.
* `mFourierCoeff_partialDeriv_of_hasDerivAt`: integration-by-parts bridge connecting the
  spectral symbol `i * torusFreq k i` directly to the classical coordinate partial derivative of a
  periodic `C¹` function on `UnitAddTorus (Fin d)`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory Set

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
local instance instUnitAddCircleMeasureSpaceDifferential : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instUnitAddCircleAddHaarDifferential : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instUnitAddCircleIsProbDifferential : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {s : ℝ}

/-! ## Spectral Partial Derivatives `∂_i` -/

/-- Spectral coordinate partial derivative `∂_i : H^{s+1}(𝕋^d) →L[ℂ] H^s(𝕋^d)` with Fourier
symbol `i * (2π k_i)`. -/
def partialDerivCLM (i : Fin d) (s : ℝ) :
    PeriodicSobolev d (s + 1) →L[ℂ] PeriodicSobolev d s :=
  PeriodicSobolev.multiplierCLM (s + 1) s (fun k => Complex.I * (torusFreq k i : ℂ))
    zero_le_one fun k => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        show s - (s + 1) = -1 by ring, sobolevWeight_neg_order]
      rw [← div_eq_mul_inv, div_le_one (sobolevWeight_pos 1 k)]
      exact abs_torusFreq_apply_le_sobolevWeight_one k i

@[simp]
theorem coeff_partialDerivCLM (i : Fin d) (s : ℝ) (f : PeriodicSobolev d (s + 1))
    (k : Fin d → ℤ) :
    (partialDerivCLM i s f).coeff k = Complex.I * (torusFreq k i : ℂ) * f.coeff k := by
  simp [partialDerivCLM]

theorem norm_partialDerivCLM_le (i : Fin d) (s : ℝ) (f : PeriodicSobolev d (s + 1)) :
    ‖partialDerivCLM i s f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (partialDerivCLM i s).le_of_opNorm_le (PeriodicSobolev.opNorm_multiplierCLM_le _ _ _ _ _) f

theorem partialDerivCLM_comm (i j : Fin d) (s : ℝ) (f : PeriodicSobolev d (s + 2)) :
    partialDerivCLM i s (partialDerivCLM j (s + 1)
        (PeriodicSobolev.inclusionCLM (by linarith : s + 1 + 1 ≤ s + 2) f)) =
      partialDerivCLM j s (partialDerivCLM i (s + 1)
        (PeriodicSobolev.inclusionCLM (by linarith : s + 1 + 1 ≤ s + 2) f)) := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [coeff_partialDerivCLM, PeriodicSobolev.coeff_inclusionCLM]
  ring

theorem partialDerivCLM_inclusionCLM (i : Fin d) {s t : ℝ} (hst : t ≤ s)
    (f : PeriodicSobolev d (s + 1)) :
    PeriodicSobolev.inclusionCLM hst (partialDerivCLM i s f) =
      partialDerivCLM i t (PeriodicSobolev.inclusionCLM (by linarith : t + 1 ≤ s + 1) f) := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp

theorem isRealValued_partialDerivCLM (i : Fin d) (s : ℝ) {f : PeriodicSobolev d (s + 1)}
    (hf : PeriodicSobolev.IsRealValued f) :
    PeriodicSobolev.IsRealValued (partialDerivCLM i s f) := by
  intro k
  simp only [coeff_partialDerivCLM, torusFreq_neg, PiLp.neg_apply, Complex.ofReal_neg, map_mul,
    Complex.conj_I, Complex.conj_ofReal, hf k]
  ring

/-- Exact `H^{s+1}` norm identity:
`‖f‖_{H^{s+1}}² = ‖f‖_{H^s}² + ∑ i : Fin d, ‖∂_i f‖_{H^s}²`. -/
theorem norm_sq_succ_eq (s : ℝ) (f : PeriodicSobolev d (s + 1)) :
    ‖f‖ ^ 2 =
      ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f‖ ^ 2 +
        ∑ i : Fin d, ‖partialDerivCLM i s f‖ ^ 2 := by
  have h0 := PeriodicSobolev.hasSum_norm_sq_eq
    (PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f)
  have hi : ∀ i : Fin d, HasSum
      (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(partialDerivCLM i s f).coeff k‖ ^ 2)
      (‖partialDerivCLM i s f‖ ^ 2) :=
    fun i => PeriodicSobolev.hasSum_norm_sq_eq (partialDerivCLM i s f)
  have hsum := h0.add (hasSum_sum (s := Finset.univ) fun i _ => hi i)
  have h1 := PeriodicSobolev.hasSum_norm_sq_eq f
  have hcongr : ∀ k : Fin d → ℤ,
      (1 + ‖torusFreq k‖ ^ 2) ^ (s + 1) * ‖f.coeff k‖ ^ 2 =
        (1 + ‖torusFreq k‖ ^ 2) ^ s *
            ‖(PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f).coeff k‖ ^ 2 +
          ∑ i : Fin d, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(partialDerivCLM i s f).coeff k‖ ^ 2 := by
    intro k
    rw [Real.rpow_add_one (one_add_norm_torusFreq_sq_pos k).ne',
      PeriodicSobolev.coeff_inclusionCLM]
    simp only [coeff_partialDerivCLM, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    have hfreq : ∑ i : Fin d, (torusFreq k i) ^ 2 = ‖torusFreq k‖ ^ 2 := by
      rw [norm_torusFreq_sq]
      refine Finset.sum_congr rfl fun i _ => by rw [torusFreq_apply]
    calc (1 + ‖torusFreq k‖ ^ 2) ^ s * (1 + ‖torusFreq k‖ ^ 2) * ‖f.coeff k‖ ^ 2
        = (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 +
            (1 + ‖torusFreq k‖ ^ 2) ^ s * (‖torusFreq k‖ ^ 2 * ‖f.coeff k‖ ^ 2) := by ring
      _ = (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 +
            (1 + ‖torusFreq k‖ ^ 2) ^ s * ∑ i : Fin d, (torusFreq k i) ^ 2 * ‖f.coeff k‖ ^ 2 := by
          rw [← Finset.sum_mul, hfreq]
  exact h1.unique (hsum.congr_fun hcongr)

/-! ## Spectral Negative Laplacian `-Δ` and Bessel Potential `1 - Δ` -/

/-- Spectral negative Laplacian `-Δ : H^{s+2}(𝕋^d) →L[ℂ] H^s(𝕋^d)` with Fourier symbol
`‖torusFreq k‖² = ∑ i, (2π k_i)²`. -/
def negLaplacianCLM (s : ℝ) :
    PeriodicSobolev d (s + 2) →L[ℂ] PeriodicSobolev d s :=
  PeriodicSobolev.multiplierCLM (s + 2) s (fun k => ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ))
    zero_le_one fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show s - (s + 2) = -2 by ring, sobolevWeight_neg_order, sobolevWeight_two]
      rw [← div_eq_mul_inv, div_le_one (one_add_norm_torusFreq_sq_pos k)]
      linarith

@[simp]
theorem coeff_negLaplacianCLM (s : ℝ) (f : PeriodicSobolev d (s + 2)) (k : Fin d → ℤ) :
    (negLaplacianCLM s f).coeff k = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * f.coeff k := by
  simp [negLaplacianCLM]

theorem norm_negLaplacianCLM_le (s : ℝ) (f : PeriodicSobolev d (s + 2)) :
    ‖negLaplacianCLM s f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (negLaplacianCLM s).le_of_opNorm_le (PeriodicSobolev.opNorm_multiplierCLM_le _ _ _ _ _) f

theorem negLaplacianCLM_eq_neg_sum_sq (s : ℝ) (f : PeriodicSobolev d (s + 2)) :
    negLaplacianCLM s f =
      -∑ i : Fin d, partialDerivCLM i s (partialDerivCLM i (s + 1)
        (PeriodicSobolev.inclusionCLM (by linarith : s + 1 + 1 ≤ s + 2) f)) := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [coeff_negLaplacianCLM, PeriodicSobolev.coeff_neg, PeriodicSobolev.coeff_sum,
    coeff_partialDerivCLM, PeriodicSobolev.coeff_inclusionCLM]
  have hterm : ∀ i : Fin d,
      Complex.I * (torusFreq k i : ℂ) * (Complex.I * (torusFreq k i : ℂ) * f.coeff k) =
        -(((torusFreq k i) ^ 2 : ℝ) : ℂ) * f.coeff k := fun i => by
    calc Complex.I * (torusFreq k i : ℂ) * (Complex.I * (torusFreq k i : ℂ) * f.coeff k)
        = (Complex.I * Complex.I) * ((torusFreq k i : ℂ) ^ 2) * f.coeff k := by ring
      _ = -(((torusFreq k i) ^ 2 : ℝ) : ℂ) * f.coeff k := by
          rw [Complex.I_mul_I]; push_cast; ring
  simp_rw [hterm, neg_mul, Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul]
  congr 1
  rw [norm_torusFreq_sq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => by rw [torusFreq_apply]; push_cast; rfl

/-- Integration by parts in `H^s(𝕋^d)`:
`⟪f, (-Δ) g⟫_{H^s} = ∑ i, ⟪∂_i f, ∂_i g⟫_{H^s}` for `f ∈ H^{s+1}` and `g ∈ H^{s+2}`. -/
theorem inner_negLaplacianCLM_eq (s : ℝ) (f : PeriodicSobolev d (s + 1))
    (g : PeriodicSobolev d (s + 2)) :
    ⟪PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f, negLaplacianCLM s g⟫_ℂ =
      ∑ i : Fin d, ⟪partialDerivCLM i s f,
        partialDerivCLM i s (PeriodicSobolev.inclusionCLM (by linarith : s + 1 ≤ s + 2) g)⟫_ℂ := by
  have hl := PeriodicSobolev.hasSum_inner_eq
    (PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f) (negLaplacianCLM s g)
  have hr := hasSum_sum (s := Finset.univ) fun i _ =>
    PeriodicSobolev.hasSum_inner_eq (partialDerivCLM i s f)
      (partialDerivCLM i s (PeriodicSobolev.inclusionCLM (by linarith : s + 1 ≤ s + 2) g))
  refine hl.unique (hr.congr_fun fun k => ?_)
  simp only [PeriodicSobolev.coeff_inclusionCLM, coeff_negLaplacianCLM, coeff_partialDerivCLM,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hfreq : ∑ i : Fin d, ((torusFreq k i : ℝ) : ℂ) ^ 2 = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_torusFreq_sq]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by rw [torusFreq_apply]; push_cast; ring
  have hterm : ∀ i : Fin d,
      (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
          (-Complex.I * (torusFreq k i : ℂ) * conj (f.coeff k)) *
          (Complex.I * (torusFreq k i : ℂ) * g.coeff k) =
        (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj (f.coeff k) *
          (((torusFreq k i : ℝ) : ℂ) ^ 2) * g.coeff k := fun i => by
    calc (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
            (-Complex.I * (torusFreq k i : ℂ) * conj (f.coeff k)) *
            (Complex.I * (torusFreq k i : ℂ) * g.coeff k)
        = (-Complex.I * Complex.I) * (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
            conj (f.coeff k) * (((torusFreq k i : ℝ) : ℂ) ^ 2) * g.coeff k := by ring
      _ = _ := by rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hfreq]
  ring

/-- The Bessel potential isomorphism `(1 - Δ) : H^{s+2}(𝕋^d) ≃ₗᵢ[ℂ] H^s(𝕋^d)`, which is an exact
surjective linear isometry. -/
def besselPotentialEquiv (s : ℝ) : PeriodicSobolev d (s + 2) ≃ₗᵢ[ℂ] PeriodicSobolev d s where
  toFun f := ⟨f.toWeighted⟩
  invFun g := ⟨g.toWeighted⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem coeff_besselPotentialEquiv (s : ℝ) (f : PeriodicSobolev d (s + 2)) (k : Fin d → ℤ) :
    (besselPotentialEquiv s f).coeff k = ((1 + ‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * f.coeff k := by
  change (sobolevWeight (-s) k : ℂ) * f.toWeighted k =
    ((1 + ‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * ((sobolevWeight (-(s + 2)) k : ℂ) * f.toWeighted k)
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← sobolevWeight_two, ← sobolevWeight_add]
  congr 1
  ring

theorem besselPotentialEquiv_eq_sub_laplacian (s : ℝ) (f : PeriodicSobolev d (s + 2)) :
    besselPotentialEquiv s f =
      PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 2) f + negLaplacianCLM s f := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp [coeff_besselPotentialEquiv, add_mul]

/-! ## Mean-Zero Subspace, Poincaré Inequality, and `(-Δ)⁻¹` Isomorphism -/

/-- Closed subspace `Ḣ^s(𝕋^d) = {f ∈ H^s(𝕋^d) | f.coeff 0 = 0}` of mean-zero periodic functions. -/
def meanZeroSubmodule (d : ℕ) (s : ℝ) : Submodule ℂ (PeriodicSobolev d s) where
  carrier := {f | f.coeff 0 = 0}
  zero_mem' := PeriodicSobolev.coeff_zero 0
  add_mem' ha hb := by simp [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  smul_mem' c f hf := by simp [Set.mem_ofPred_eq] at hf ⊢; simp [hf]

theorem isClosed_meanZeroSubmodule (d : ℕ) (s : ℝ) :
    IsClosed (meanZeroSubmodule d s : Set (PeriodicSobolev d s)) := by
  have hcont : Continuous (fun f : PeriodicSobolev d s => f.toWeighted 0) :=
    (lp.evalCLM (𝕜 := ℂ) (E := fun _ : Fin d → ℤ => ℂ) 2 0).continuous.comp
      (PeriodicSobolev.toWeightedEquiv d s).continuous
  have heq : (meanZeroSubmodule d s : Set (PeriodicSobolev d s)) =
      (fun f : PeriodicSobolev d s => f.toWeighted 0) ⁻¹' {0} := by
    ext f
    simp [meanZeroSubmodule, PeriodicSobolev.coeff]
  rw [heq]
  exact isClosed_singleton.preimage hcont

instance instCompleteSpaceMeanZero (d : ℕ) (s : ℝ) :
    CompleteSpace (meanZeroSubmodule d s) :=
  (isClosed_meanZeroSubmodule d s).completeSpace_coe

/-- **Periodic Poincaré Inequality**: for every mean-zero `f ∈ Ḣ^{s+1}(𝕋^d)`,
`(2π)² * ‖f‖_{H^s}² ≤ ∑ i : Fin d, ‖∂_i f‖_{H^s}²`. -/
theorem poincare_sq_le (s : ℝ) (f : PeriodicSobolev d (s + 1)) (hf0 : f.coeff 0 = 0) :
    (2 * Real.pi) ^ 2 * ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f‖ ^ 2 ≤
      ∑ i : Fin d, ‖partialDerivCLM i s f‖ ^ 2 := by
  have hl := (PeriodicSobolev.hasSum_norm_sq_eq
    (PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f)).mul_left ((2 * Real.pi) ^ 2)
  have hr := hasSum_sum (s := Finset.univ) fun i _ =>
    PeriodicSobolev.hasSum_norm_sq_eq (partialDerivCLM i s f)
  refine hasSum_le (fun k => ?_) hl hr
  simp only [PeriodicSobolev.coeff_inclusionCLM, coeff_partialDerivCLM, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  by_cases hk : k = 0
  · subst hk; simp [hf0]
  · have hfreq : ∑ i : Fin d, (torusFreq k i) ^ 2 = ‖torusFreq k‖ ^ 2 := by
      rw [norm_torusFreq_sq]
      refine Finset.sum_congr rfl fun i _ => by rw [torusFreq_apply]
    rw [← Finset.sum_mul, hfreq]
    have hlow := four_pi_sq_le_norm_torusFreq_sq hk
    have hstep : (2 * Real.pi) ^ 2 * ‖f.coeff k‖ ^ 2 ≤ ‖torusFreq k‖ ^ 2 * ‖f.coeff k‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
    have hstep' := mul_le_mul_of_nonneg_left hstep
      (Real.rpow_nonneg (one_add_norm_torusFreq_sq_pos k).le s)
    linarith

/-- **Spectral Inverse Laplacian** `(-Δ)⁻¹ : H^s(𝕋^d) →L[ℂ] H^{s+2}(𝕋^d)` (annihilating the zero
mode and multiplying `k ≠ 0` by `‖2π k‖⁻²`), with explicit operator norm bound
`‖(-Δ)⁻¹‖ ≤ 1 + (2π)⁻²`. -/
def invNegLaplacianCLM (s : ℝ) :
    PeriodicSobolev d s →L[ℂ] PeriodicSobolev d (s + 2) :=
  PeriodicSobolev.multiplierCLM s (s + 2)
    (fun k => if k = 0 then 0 else ((‖torusFreq k‖ ^ 2 : ℝ)⁻¹ : ℂ))
    (by positivity : 0 ≤ 1 + ((2 * Real.pi) ^ 2)⁻¹) fun k => by
      split_ifs with hk
      · rw [norm_zero, zero_mul]; positivity
      · have hpos := norm_torusFreq_sq_pos hk
        have hlow := four_pi_sq_le_norm_torusFreq_sq hk
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          show s + 2 - s = 2 by ring, sobolevWeight_two]
        calc (‖torusFreq k‖ ^ 2)⁻¹ * (1 + ‖torusFreq k‖ ^ 2)
            = (‖torusFreq k‖ ^ 2)⁻¹ + 1 := by
              rw [mul_add, mul_one, inv_mul_cancel₀ hpos.ne', add_comm]
          _ ≤ ((2 * Real.pi) ^ 2)⁻¹ + 1 := by
              gcongr
          _ = 1 + ((2 * Real.pi) ^ 2)⁻¹ := by ring

@[simp]
theorem coeff_invNegLaplacianCLM (s : ℝ) (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (invNegLaplacianCLM s f).coeff k =
      if k = 0 then 0 else ((‖torusFreq k‖ ^ 2 : ℝ)⁻¹ : ℂ) * f.coeff k := by
  simp [invNegLaplacianCLM]

theorem opNorm_invNegLaplacianCLM_le (s : ℝ) :
    ‖invNegLaplacianCLM (d := d) s‖ ≤ 1 + ((2 * Real.pi) ^ 2)⁻¹ :=
  PeriodicSobolev.opNorm_multiplierCLM_le _ _ _ _ _

/-- **Spectral Isomorphism of `(-Δ)` on Mean-Zero Periodic Sobolev Spaces**:
`(-Δ) : Ḣ^{s+2}(𝕋^d) ≃L[ℂ] Ḣ^s(𝕋^d)` for every `d : ℕ` and `s : ℝ`. -/
def negLaplacianMeanZeroEquiv (s : ℝ) :
    meanZeroSubmodule d (s + 2) ≃L[ℂ] meanZeroSubmodule d s :=
  ContinuousLinearEquiv.equivOfInverse
    ((negLaplacianCLM (d := d) s).comp (meanZeroSubmodule d (s + 2)).subtypeL |>.codRestrict
      (meanZeroSubmodule d s) fun f => by
        show (negLaplacianCLM s f.1).coeff 0 = 0
        simp)
    ((invNegLaplacianCLM (d := d) s).comp (meanZeroSubmodule d s).subtypeL |>.codRestrict
      (meanZeroSubmodule d (s + 2)) fun g => by
        show (invNegLaplacianCLM s g.1).coeff 0 = 0
        simp)
    (fun f => Subtype.ext <| PeriodicSobolev.ext_coeff fun k => by
      change (invNegLaplacianCLM s (negLaplacianCLM s f.1)).coeff k = f.1.coeff k
      rw [coeff_invNegLaplacianCLM, coeff_negLaplacianCLM]
      by_cases hk : k = 0
      · subst hk; simp [show f.1.coeff 0 = 0 from f.2]
      · simp only [hk, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (norm_torusFreq_sq_pos hk).ne', Complex.ofReal_one, one_mul])
    (fun g => Subtype.ext <| PeriodicSobolev.ext_coeff fun k => by
      change (negLaplacianCLM s (invNegLaplacianCLM s g.1)).coeff k = g.1.coeff k
      rw [coeff_negLaplacianCLM, coeff_invNegLaplacianCLM]
      by_cases hk : k = 0
      · subst hk; simp [show g.1.coeff 0 = 0 from g.2]
      · simp only [hk, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_torusFreq_sq_pos hk).ne', Complex.ofReal_one, one_mul])

/-! ## Classical Partial Derivative Bridge on `UnitAddTorus (Fin d)` -/

/-- **Classical-to-Spectral Derivative Identity**: for any continuous function
`f : UnitAddTorus (Fin d) → ℂ` and continuous candidate `df : UnitAddTorus (Fin d) → ℂ` such that
`t ↦ f (Function.update x i (t : UnitAddCircle))` has derivative `df (Function.update x i t)` for
all `x` and `t ∈ [0, 1]`, the Fourier coefficients satisfy
`mFourierCoeff df k = i * (2π k_i) * mFourierCoeff f k`. -/
theorem mFourierCoeff_partialDeriv_of_hasDerivAt {f df : UnitAddTorus (Fin d) → ℂ}
    (i : Fin d) (hf_cont : Continuous f) (hdf_cont : Continuous df)
    (hderiv : ∀ (x : Fin d → ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun u : ℝ => f (fun j => (Function.update x i u j : UnitAddCircle)))
        (df (fun j => (Function.update x i t j : UnitAddCircle))) t)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff df k =
      Complex.I * (torusFreq k i : ℂ) * UnitAddTorus.mFourierCoeff f k := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    let Q : Set (Fin (n + 1) → ℝ) := {x | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1}
    let Qrest : Set (Fin n → ℝ) := {y | ∀ j, y j ∈ Set.Ioc (0 : ℝ) 1}
    have hpre : e.symm ⁻¹' Q = Set.Ioc (0 : ℝ) 1 ×ˢ Qrest := by
      ext ⟨t, y⟩
      simp only [e, Q, Qrest, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      constructor
      · intro h
        exact ⟨by simpa using h i, fun j => by simpa using h (i.succAbove j)⟩
      · rintro ⟨ht, hy⟩ j
        exact i.succAboveCases (by simpa using ht) (fun r => by simpa using hy r) j
    have hfactor : ∀ (g : UnitAddTorus (Fin (n + 1)) → ℂ) (t : ℝ) (y : Fin n → ℝ),
        UnitAddTorus.mFourier (-k) (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle)) •
            g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle)) =
          (∏ r : Fin n, fourier (-k (i.succAbove r)) (y r : UnitAddCircle)) *
            (fourier (-k i) (t : UnitAddCircle) *
              g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle))) := by
      intro g t y
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, smul_eq_mul]
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    have hrewrite : ∀ (g : UnitAddTorus (Fin (n + 1)) → ℂ), Continuous g →
        UnitAddTorus.mFourierCoeff g k =
          ∫ y in Qrest,
            (∏ r : Fin n, fourier (-k (i.succAbove r)) (y r : UnitAddCircle)) *
              ∫ t in (0 : ℝ)..1,
                fourier (-k i) (t : UnitAddCircle) *
                  g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle)) := by
      intro g hg
      rw [UnitAddTorus.mFourierCoeff_eq_integral g k (fun _ => 0)]
      simp only [zero_add]
      have hmp : MeasurePreserving e.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      have hmeas_prod :
          ∫ x in Q, UnitAddTorus.mFourier (-k) (fun j => (x j : UnitAddCircle)) •
              g (fun j => (x j : UnitAddCircle)) =
            ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Qrest,
              UnitAddTorus.mFourier (-k) (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle)) •
                g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle)) := by
        rw [← hpre]
        exact (hmp.setIntegral_preimage_emb e.symm.measurableEmbedding _ Q).symm
      change (∫ x in Q, _) = _
      rw [hmeas_prod]
      have hcont_p : Continuous (fun p : ℝ × (Fin n → ℝ) =>
          UnitAddTorus.mFourier (-k) (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle)) •
            g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle))) := by
        have hinj : Continuous (fun p : ℝ × (Fin n → ℝ) =>
            (fun j : Fin (n + 1) => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle))) := by
          refine continuous_pi fun j => ?_
          refine i.succAboveCases ?_ ?_ j
          · simp only [Fin.insertNth_apply_same]
            exact continuous_quotient_mk'.comp continuous_fst
          · intro r
            simp only [Fin.insertNth_apply_succAbove]
            exact continuous_quotient_mk'.comp ((continuous_apply r).comp continuous_snd)
        exact ((UnitAddTorus.mFourier (-k)).continuous.comp hinj).smul (hg.comp hinj)
      have hQrest_eq : Qrest = Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1 := by
        ext y; simp [Qrest]
      have hcomp_eq : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) =>
          UnitAddTorus.mFourier (-k) (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle)) •
            g (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : ℝ) : UnitAddCircle)))
          (Set.Ioc (0 : ℝ) 1 ×ˢ Qrest) volume := by
        refine (hcont_p.continuousOn.integrableOn_compact hcomp_eq).mono_set ?_
        rw [hQrest_eq]
        exact Set.prod_mono Set.Ioc_subset_Icc_self
          (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
      rw [show ∫ p in Set.Ioc (0 : ℝ) 1 ×ˢ Qrest,
            UnitAddTorus.mFourier (-k) (fun j => (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : UnitAddCircle)) •
              g (fun j => (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : UnitAddCircle)) =
          ∫ p, UnitAddTorus.mFourier (-k) (fun j => (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : UnitAddCircle)) •
              g (fun j => (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i p.1 p.2 j : UnitAddCircle))
            ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict Qrest)) by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
      rw [MeasureTheory.integral_prod_symm _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
      refine setIntegral_congr_fun ?_ fun y _ => ?_
      · rw [hQrest_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      · simp_rw [hfactor g _ y]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hrewrite df hdf_cont, hrewrite f hf_cont, ← integral_const_mul]
    refine setIntegral_congr_fun ?_ fun y _ => ?_
    · have : Qrest = Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1 := by ext y; simp [Qrest]
      rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    · have h1d :
          (∫ t in (0 : ℝ)..1,
            fourier (-k i) (t : UnitAddCircle) *
              df (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle))) =
          Complex.I * (torusFreq k i : ℂ) *
            ∫ t in (0 : ℝ)..1,
              fourier (-k i) (t : UnitAddCircle) *
                f (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle)) := by
        let g1 : ℝ → ℂ := fun u => f (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i u y j : ℝ) : UnitAddCircle))
        let dg1 : ℝ → ℂ := fun u => df (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i u y j : ℝ) : UnitAddCircle))
        have hg1_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g1 (dg1 u) u := by
          intro u hu
          have hd := hderiv (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i 0 y) u hu
          have hfun_eq : (fun v : ℝ => f (fun j => ((Function.update (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i 0 y) i v j : ℝ) : UnitAddCircle))) = g1 := by
            ext v
            congr 1; funext j
            refine i.succAboveCases ?_ ?_ j <;> simp
          have hval_eq : df (fun j => ((Function.update (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i 0 y) i u j : ℝ) : UnitAddCircle)) = dg1 u := by
            congr 1; funext j
            refine i.succAboveCases ?_ ?_ j <;> simp
          rwa [hfun_eq, hval_eq] at hd
        have hg1_per : g1 1 = g1 0 := by
          dsimp only [g1]
          congr 1; funext j
          refine i.succAboveCases ?_ ?_ j
          · simp only [Fin.insertNth_apply_same]
            have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
              rw [QuotientAddGroup.eq]; simp
            exact h10
          · intro r; simp
        have hdg1_cont : Continuous dg1 := by
          refine hdf_cont.comp (continuous_pi fun j => ?_)
          refine i.succAboveCases ?_ ?_ j
          · simp only [Fin.insertNth_apply_same]; exact continuous_quotient_mk'
          · intro r; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
        by_cases hki : k i = 0
        · simp only [hki, neg_zero, fourier_zero, one_mul, torusFreq_apply, Int.cast_zero,
            mul_zero, Complex.ofReal_zero, zero_mul]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun u hu => hg1_deriv u (by simpa [Set.uIcc_of_le zero_le_one] using hu))
            (hdg1_cont.intervalIntegrable 0 1)
          rw [hftc, hg1_per, sub_self]
        · have hcoeff := fourierCoeffOn_of_hasDerivAt (a := (0 : ℝ)) (b := 1) zero_lt_one hki
            (fun u hu => hg1_deriv u (by simpa [Set.uIcc_of_le zero_le_one] using hu))
            (hdg1_cont.intervalIntegrable 0 1)
          simp only [sub_zero, hg1_per, sub_self, mul_zero, zero_sub,
            fourierCoeffOn_eq_integral, div_one, one_div, one_smul, Complex.ofReal_one,
            Complex.ofReal_zero, one_mul, smul_eq_mul] at hcoeff
          have hnz : (-2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero) (Int.cast_ne_zero.mpr hki)
          have hmul := congr_arg (fun z : ℂ => (-2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * z) hcoeff
          simp only [← mul_assoc, mul_inv_cancel₀ hnz, one_mul] at hmul
          have hneg := congr_arg Neg.neg hmul
          simp only [neg_neg] at hneg
          have hdg_eq : (∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * dg1 x) =
              2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) *
                ∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * g1 x := by
            have hconv : ∀ (h : ℝ → ℂ),
                (∫ x in (0 : ℝ)..1, @fourier (1 - 0) (-k i) (x : AddCircle ((1 : ℝ) - 0)) * h x) =
                (∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * h x) := by
              intro h
              refine intervalIntegral.integral_congr fun x _ => ?_
              simp only [fourier_coe_apply, sub_zero]
            convert hneg.symm using 1
            · exact (hconv dg1).symm
            · calc 2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) *
                      ∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * g1 x
                  = -(-2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ) *
                      ∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * g1 x) := by ring
                _ = _ := by
                    congr 2
                    exact (hconv g1).symm
          rw [show (∫ t in (0 : ℝ)..1, fourier (-k i) (t : UnitAddCircle) * dg1 t) =
                (∫ x in (0 : ℝ)..1, fourier (-k i) (x : UnitAddCircle) * dg1 x) from rfl,
              hdg_eq, torusFreq_apply]
          push_cast
          ring
      change _ * (∫ t in (0 : ℝ)..1, fourier (-k i) (t : UnitAddCircle) *
            df (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle))) =
          Complex.I * (torusFreq k i : ℂ) *
            (_ * ∫ t in (0 : ℝ)..1, fourier (-k i) (t : UnitAddCircle) *
              f (fun j => ((Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t y j : ℝ) : UnitAddCircle)))
      rw [h1d]
      ring

end

end TruthMines.Core.Analysis.FluidKinetic
