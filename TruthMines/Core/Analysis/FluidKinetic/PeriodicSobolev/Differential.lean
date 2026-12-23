module

public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Space

import TruthMines.Core.Geometry.Hodge.ComplexTori.FourierAnalysis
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
  periodic **Poincaré inequality** `(2π)² * ‖f‖_{H^s}² ≤ ∑ i, ‖∂_i f‖_{H^s}²` (`poincare_sq_le`,
  with equality attained on unit modes by `poincare_sq_attained`), and the continuous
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

/-- Equality in `poincare_sq_le` is attained on every unit coordinate Fourier mode
`PeriodicSobolev.mode (s + 1) (Pi.single i 1)` (`d ≥ 1`), proving sharpness of `(2π)²`. -/
theorem poincare_sq_attained (s : ℝ) (i : Fin d) :
    let f : PeriodicSobolev d (s + 1) := PeriodicSobolev.mode (s + 1) (Pi.single i 1)
    f.coeff 0 = 0 ∧
      (2 * Real.pi) ^ 2 * ‖PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f‖ ^ 2 =
        ∑ j : Fin d, ‖partialDerivCLM j s f‖ ^ 2 := by
  intro f
  have hk0 : (0 : Fin d → ℤ) ≠ Pi.single i 1 := by
    intro h
    have hi := congr_fun h i
    simp at hi
  refine ⟨by simp [f, hk0], ?_⟩
  have hinc : PeriodicSobolev.inclusionCLM (by linarith : s ≤ s + 1) f =
      PeriodicSobolev.mode s (Pi.single i 1) := by
    apply PeriodicSobolev.ext_coeff
    intro k
    simp [f]
  have hpd : ∀ j : Fin d, partialDerivCLM j s f =
      (Complex.I * (torusFreq (Pi.single i 1) j : ℂ)) •
        PeriodicSobolev.mode s (Pi.single i 1) := by
    intro j
    apply PeriodicSobolev.ext_coeff
    intro k
    simp only [coeff_partialDerivCLM, f, PeriodicSobolev.coeff_mode, PeriodicSobolev.coeff_smul,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [hinc, PeriodicSobolev.norm_mode]
  simp_rw [hpd, norm_smul, PeriodicSobolev.norm_mode, mul_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [torusFreq_apply]; ring
  · intro j _ hj
    simp [torusFreq_apply, Pi.single_eq_of_ne hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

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
  let γ : ℝ → UnitAddTorus (Fin d) := fun t => Pi.single i (t : UnitAddCircle)
  have hγ₀ : γ 0 = 0 := by
    ext j
    by_cases hj : j = i <;> simp [γ, hj]
  have hmF : (fun t : ℝ => UnitAddTorus.mFourier k (γ t)) =
      fun t : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * (t : ℂ)) := by
    funext t
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, γ]
    rw [Finset.prod_eq_single i]
    · simp only [Pi.single_eq_same, fourier_coe_apply]
      congr 1; push_cast; ring
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj, fourier_apply]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hγ : HasDerivAt (fun t : ℝ => UnitAddTorus.mFourier k (γ t))
      (Complex.I * (torusFreq k i : ℂ)) 0 := by
    rw [hmF]
    have hlin : HasDerivAt
        (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) * (t : ℂ))
        (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ))
    simpa [torusFreq_apply, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  have hdir : ∀ (x : UnitAddTorus (Fin d)) (t : ℝ),
      HasDerivAt (fun r => f (x + γ r)) (df (x + γ t)) t := by
    intro x t
    have hx_lift : ∀ j : Fin d, ∃ r : ℝ, (r : UnitAddCircle) = x j :=
      fun j => QuotientAddGroup.mk_surjective (x j)
    choose x₀ hx₀ using hx_lift
    let s₀ : ℝ := x₀ i + t
    let n : ℤ := ⌊s₀⌋
    let t₀ : ℝ := Int.fract s₀
    have ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s₀, (Int.fract_lt_one s₀).le⟩
    have hd := hderiv x₀ t₀ ht₀
    have haff : HasDerivAt (fun r : ℝ => x₀ i + r - (n : ℝ)) 1 t := by
      simpa using ((hasDerivAt_id t).const_add (x₀ i)).sub_const (n : ℝ)
    have ht_eq : x₀ i + t - (n : ℝ) = t₀ := rfl
    have hcomp : HasDerivAt
        (fun r : ℝ => f (fun j => (Function.update x₀ i (x₀ i + r - (n : ℝ)) j : UnitAddCircle)))
        (df (fun j => (Function.update x₀ i t₀ j : UnitAddCircle))) t := by
      have hd' : HasDerivAt
          (fun u : ℝ => f (fun j => (Function.update x₀ i u j : UnitAddCircle)))
          (df (fun j => (Function.update x₀ i t₀ j : UnitAddCircle)))
          (x₀ i + t - (n : ℝ)) := by rwa [ht_eq]
      simpa only [Function.comp_def, one_smul] using hd'.scomp t haff
    have hpt : ∀ r : ℝ,
        (fun j : Fin d => (Function.update x₀ i (x₀ i + r - (n : ℝ)) j : UnitAddCircle)) =
          x + γ r := by
      intro r
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Pi.add_apply, γ, Pi.single_eq_same]
        have hper : ((x₀ j + r - (n : ℝ) : ℝ) : UnitAddCircle) =
            ((x₀ j + r : ℝ) : UnitAddCircle) := by
          rw [QuotientAddGroup.eq]
          refine ⟨n, ?_⟩
          simp [zsmul_eq_mul]
        rw [hper, QuotientAddGroup.mk_add, hx₀ j]
      · simp [Function.update_of_ne hj, γ, Pi.single_eq_of_ne hj, hx₀ j]
    have hval :
        df (fun j => (Function.update x₀ i t₀ j : UnitAddCircle)) = df (x + γ t) := by
      rw [← ht_eq, hpt t]
    rw [hval] at hcomp
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by dsimp only; rw [hpt r])
  simpa only [smul_eq_mul] using
    TruthMines.Core.Geometry.Hodge.TorusFourierCharacters.coefficient_derivative_of_translate
      k hf_cont hdf_cont hγ₀ hγ hdir

end

end TruthMines.Core.Analysis.FluidKinetic
