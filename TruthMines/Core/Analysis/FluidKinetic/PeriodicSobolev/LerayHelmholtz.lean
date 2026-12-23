module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Differential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leray–Helmholtz Orthogonal Projection on `𝕋^d`

This module defines periodic vector-valued Sobolev spaces
`PeriodicSobolevVec d s = PiLp 2 (fun _ : Fin d => PeriodicSobolev d s)` and the Leray–Helmholtz
projection `ℙ` via the exact Fourier multiplier `I - (k ⊗ k) / |k|²` for `k ≠ 0` and `I` at
`k = 0` (preserving the spatial mean so that the Helmholtz decomposition holds unconditionally
without a zero-mean hypothesis).

Main definitions and unconditional theorems (for all `d : ℕ` and all `s : ℝ`):
* `leraySymbol k : (Fin d → ℂ) → (Fin d → ℂ)` with idempotence, Hermitian self-adjointness,
  Pythagorean norm inequality, exact orthogonality to `k`, and reality symmetry.
* `lerayProjCLM d s : PeriodicSobolevVec d s →L[ℂ] PeriodicSobolevVec d s`.
* `divCLM d s : PeriodicSobolevVec d (s + 1) →L[ℂ] PeriodicSobolev d s`,
  `gradCLM d s : PeriodicSobolev d (s + 1) →L[ℂ] PeriodicSobolevVec d s`, and
  `helmholtzPotentialCLM d s : PeriodicSobolevVec d s →L[ℂ] PeriodicSobolev d (s + 1)`.
* `lerayProjCLM_idem`: `ℙ (ℙ u) = ℙ u`.
* `inner_lerayProjCLM_left`: `⟪ℙ u, v⟫_ℂ = ⟪u, ℙ v⟫_ℂ` in every `H^s` (including `L²`).
* `norm_lerayProjCLM_le` and `opNorm_lerayProjCLM_le`: `‖ℙ u‖_{H^s} ≤ ‖u‖_{H^s}`.
* `divCLM_lerayProjCLM`: `div (ℙ u) = 0`.
* `lerayProjCLM_eq_self_iff_divCLM_eq_zero`: `ℙ u = u ↔ div u = 0`.
* `helmholtz_decomposition`: `u = ℙ u + ∇ p` with mean-zero potential `p = helmholtzPotentialCLM d s u`.
* `helmholtz_orthogonality`: `⟪ℙ u, ∇ q⟫_ℂ = 0` for all `q ∈ H^{s+1}(𝕋^d)`.
* `norm_sq_helmholtz_decomposition`: `‖u‖² = ‖ℙ u‖² + ‖∇ p‖²`.
* `helmholtz_decomposition_unique`: uniqueness of `(ℙ u, ∇ p)` (and of `p` when `p.coeff 0 = 0`).
* Commutation with `inclusionCLM`, `partialDerivCLM`, and `negLaplacianCLM`, plus preservation of
  real-valued vector fields (`isRealValued_lerayProjCLM`).
* `lerayProjL2CLM d`: induced `L²(𝕋^d)^d` Leray–Helmholtz projection via `toL2Equiv`, preserving
  idempotence, self-adjointness, contraction, and exact `mFourierCoeff` formula.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
local instance instUnitAddCircleMeasureSpaceLerayHelmholtz : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instUnitAddCircleAddHaarLerayHelmholtz : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instUnitAddCircleIsProbLerayHelmholtz : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Vector-valued periodic Sobolev Hilbert space `H^s(𝕋^d)^d` with `ℓ²` component norm
`‖u‖² = ∑ i : Fin d, ‖u i‖_{H^s}²`. -/
abbrev PeriodicSobolevVec (d : ℕ) (s : ℝ) : Type :=
  PiLp 2 (fun _ : Fin d => PeriodicSobolev d s)

/-- Vector-valued `L²(𝕋^d)^d` Hilbert space with `ℓ²` component norm. -/
abbrev TorusL2Vec (d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin d => TorusL2 d)

variable {d : ℕ} {s : ℝ}

/-! ## Pointwise Fourier Leray–Helmholtz Symbol -/

/-- The Leray–Helmholtz Fourier symbol `P(k) w = w - ((ξ_k · w) / ‖ξ_k‖²) ξ_k` for `k ≠ 0`, and
`P(0) w = w` (mean-preserving). Since `ξ_k = 2π k`, the factor `(2π)²` cancels identically. -/
def leraySymbol (k : Fin d → ℤ) (w : Fin d → ℂ) : Fin d → ℂ :=
  if k = 0 then w
  else
    let c : ℂ := (∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)
    fun i => w i - c * (torusFreq k i : ℂ)

/-- The scalar Helmholtz potential symbol `p̂(k) = -i (ξ_k · w) / ‖ξ_k‖²` for `k ≠ 0`, `0` at
`k = 0`. -/
def helmholtzPotentialSymbol (k : Fin d → ℤ) (w : Fin d → ℂ) : ℂ :=
  if k = 0 then 0
  else -Complex.I * ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ))

private theorem sum_torusFreq_sq_complex (k : Fin d → ℤ) :
    ∑ i : Fin d, (torusFreq k i : ℂ) * (torusFreq k i : ℂ) = ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_torusFreq_sq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => by simp [torusFreq_apply, sq]

theorem leraySymbol_zero_mode (w : Fin d → ℂ) : leraySymbol (0 : Fin d → ℤ) w = w := by
  simp [leraySymbol]

theorem leraySymbol_add (k : Fin d → ℤ) (v w : Fin d → ℂ) :
    leraySymbol k (v + w) = leraySymbol k v + leraySymbol k w := by
  unfold leraySymbol
  split_ifs with hk
  · rfl
  · funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
    ring

theorem leraySymbol_smul (k : Fin d → ℤ) (a : ℂ) (w : Fin d → ℂ) :
    leraySymbol k (a • w) = a • leraySymbol k w := by
  unfold leraySymbol
  split_ifs with hk
  · rfl
  · funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin d, (torusFreq k j : ℂ) * (a * w j) =
        a * ∑ j : Fin d, (torusFreq k j : ℂ) * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring

/-- Exact Fourier-side divergence-free property: `∑ i, ξ_{k,i} * (P(k) w)_i = 0` for all `k`. -/
theorem sum_torusFreq_mul_leraySymbol (k : Fin d → ℤ) (w : Fin d → ℂ) :
    ∑ i : Fin d, (torusFreq k i : ℂ) * leraySymbol k w i = 0 := by
  unfold leraySymbol
  split_ifs with hk
  · subst hk; simp
  · have hpos : ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_torusFreq_sq_pos hk).ne'
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin d, (torusFreq k i : ℂ) *
        (((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
          (torusFreq k i : ℂ)) =
        ∑ j : Fin d, (torusFreq k j : ℂ) * w j := by
      calc ∑ i : Fin d, (torusFreq k i : ℂ) *
              (((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
                (torusFreq k i : ℂ))
          = ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
              ∑ i : Fin d, (torusFreq k i : ℂ) * (torusFreq k i : ℂ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
              ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by rw [sum_torusFreq_sq_complex]
        _ = ∑ j : Fin d, (torusFreq k j : ℂ) * w j := div_mul_cancel₀ _ hpos
    rw [h2, sub_self]

theorem leraySymbol_idem (k : Fin d → ℤ) (w : Fin d → ℂ) :
    leraySymbol k (leraySymbol k w) = leraySymbol k w := by
  by_cases hk : k = 0
  · subst hk; simp [leraySymbol]
  · have hdiv := sum_torusFreq_mul_leraySymbol k w
    funext i
    change (if k = 0 then leraySymbol k w else fun j => leraySymbol k w j -
        ((∑ r : Fin d, (torusFreq k r : ℂ) * leraySymbol k w r) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
          (torusFreq k j : ℂ)) i = leraySymbol k w i
    simp only [hk, ↓reduceIte]
    rw [hdiv, zero_div, zero_mul, sub_zero]

theorem leraySymbol_decomp (k : Fin d → ℤ) (w : Fin d → ℂ) (i : Fin d) :
    w i = leraySymbol k w i + Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w := by
  unfold leraySymbol helmholtzPotentialSymbol
  split_ifs with hk
  · simp
  · calc w i
        = (w i - ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
            (torusFreq k i : ℂ)) +
            ((Complex.I * -Complex.I) *
              ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)) *
              (torusFreq k i : ℂ)) := by
              rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]; ring
      _ = _ := by ring

theorem leraySymbol_inner_eq (k : Fin d → ℤ) (v w : Fin d → ℂ) :
    ∑ i : Fin d, conj (leraySymbol k v i) * w i =
      ∑ i : Fin d, conj (v i) * leraySymbol k w i := by
  unfold leraySymbol
  split_ifs with hk
  · rfl
  · simp only [map_sub, map_mul, map_div₀, map_sum, Complex.conj_ofReal,
      sub_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    have h1 :
        ∑ i : Fin d,
          (∑ j : Fin d, (torusFreq k j : ℂ) * conj (v j)) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
            (torusFreq k i : ℂ) * w i =
          (∑ j : Fin d, (torusFreq k j : ℂ) * conj (v j)) *
            (∑ i : Fin d, (torusFreq k i : ℂ) * w i) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
      calc ∑ i : Fin d,
              (∑ j : Fin d, (torusFreq k j : ℂ) * conj (v j)) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
                (torusFreq k i : ℂ) * w i
          = (∑ j : Fin d, (torusFreq k j : ℂ) * conj (v j)) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
              ∑ i : Fin d, (torusFreq k i : ℂ) * w i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := div_mul_eq_mul_div _ _ _
    have h2 :
        ∑ i : Fin d,
          conj (v i) *
            ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
              (torusFreq k i : ℂ)) =
          (∑ i : Fin d, (torusFreq k i : ℂ) * conj (v i)) *
            (∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) := by
      calc ∑ i : Fin d,
              conj (v i) *
                ((∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
                  (torusFreq k i : ℂ))
          = (∑ j : Fin d, (torusFreq k j : ℂ) * w j) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) *
              ∑ i : Fin d, (torusFreq k i : ℂ) * conj (v i) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [div_mul_eq_mul_div, mul_comm]
    rw [h1, h2]

theorem sum_norm_sq_leraySymbol_le (k : Fin d → ℤ) (w : Fin d → ℂ) :
    ∑ i : Fin d, ‖leraySymbol k w i‖ ^ 2 ≤ ∑ i : Fin d, ‖w i‖ ^ 2 := by
  have hpyth :
      ∑ i : Fin d, ‖w i‖ ^ 2 =
        ∑ i : Fin d, ‖leraySymbol k w i‖ ^ 2 +
          ∑ i : Fin d, ‖Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w‖ ^ 2 := by
    have hinner :
        ∑ i : Fin d, conj (w i) * w i =
          ∑ i : Fin d, conj (leraySymbol k w i) * leraySymbol k w i +
            ∑ i : Fin d,
              conj (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) *
                (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) := by
      have horth :
          ∑ i : Fin d, conj (leraySymbol k w i) *
            (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) = 0 := by
        calc ∑ i : Fin d, conj (leraySymbol k w i) *
                (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w)
            = (Complex.I * helmholtzPotentialSymbol k w) *
                conj (∑ i : Fin d, (torusFreq k i : ℂ) * leraySymbol k w i) := by
                  rw [map_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by
                    rw [map_mul, Complex.conj_ofReal]; ring
          _ = 0 := by rw [sum_torusFreq_mul_leraySymbol, map_zero, mul_zero]
      have horth' :
          ∑ i : Fin d, conj (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) *
            leraySymbol k w i = 0 := by
        have hconj := congr_arg conj horth
        simp only [map_sum, map_mul, starRingEnd_self_apply, map_zero] at hconj
        rw [← hconj]
        exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring
      calc ∑ i : Fin d, conj (w i) * w i
          = ∑ i : Fin d,
              conj (leraySymbol k w i + Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) *
                (leraySymbol k w i + Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) := by
                  refine Finset.sum_congr rfl fun i _ => by rw [← leraySymbol_decomp k w i]
        _ = (∑ i : Fin d, conj (leraySymbol k w i) * leraySymbol k w i +
              ∑ i : Fin d, conj (leraySymbol k w i) *
                (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w)) +
            (∑ i : Fin d, conj (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) *
                leraySymbol k w i +
              ∑ i : Fin d,
                conj (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w) *
                  (Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w)) := by
              simp_rw [map_add, add_mul, mul_add, Finset.sum_add_distrib]
        _ = _ := by rw [horth, horth', add_zero, zero_add]
    have hre := congr_arg Complex.re hinner
    have hnorm : ∀ z : ℂ, (conj z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [Complex.re_sum, Complex.add_re, hnorm] using hre
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    sq_nonneg ‖Complex.I * (torusFreq k i : ℂ) * helmholtzPotentialSymbol k w‖]

theorem leraySymbol_neg_conj (k : Fin d → ℤ) (w : Fin d → ℂ) (i : Fin d) :
    leraySymbol (-k) (fun j => conj (w j)) i = conj (leraySymbol k w i) := by
  unfold leraySymbol
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [hnk, hk, ↓reduceIte, torusFreq_neg, PiLp.neg_apply, norm_neg,
      Complex.ofReal_neg, map_sub, map_mul, map_div₀, map_sum, Complex.conj_ofReal]
    have hsum : ∑ j : Fin d, -(torusFreq k j : ℂ) * conj (w j) =
        -∑ j : Fin d, (torusFreq k j : ℂ) * conj (w j) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
    rw [hsum]
    ring

/-! ## Differential Operators `div`, `grad`, and Helmholtz Potential on `H^s(𝕋^d)^d` -/

/-- Spectral divergence `div : H^{s+1}(𝕋^d)^d →L[ℂ] H^s(𝕋^d)`. -/
def divCLM (d : ℕ) (s : ℝ) : PeriodicSobolevVec d (s + 1) →L[ℂ] PeriodicSobolev d s :=
  ∑ i : Fin d,
    (partialDerivCLM i s).comp (PiLp.proj 2 (fun _ : Fin d => PeriodicSobolev d (s + 1)) i)

@[simp]
theorem coeff_divCLM (s : ℝ) (u : PeriodicSobolevVec d (s + 1)) (k : Fin d → ℤ) :
    (divCLM d s u).coeff k = ∑ i : Fin d, Complex.I * (torusFreq k i : ℂ) * (u i).coeff k := by
  simp [divCLM]

/-- Spectral gradient `grad : H^{s+1}(𝕋^d) →L[ℂ] H^s(𝕋^d)^d`. -/
def gradCLM (d : ℕ) (s : ℝ) : PeriodicSobolev d (s + 1) →L[ℂ] PeriodicSobolevVec d s :=
  LinearMap.mkContinuous
    { toFun := fun q => WithLp.toLp 2 fun i : Fin d => partialDerivCLM i s q
      map_add' := fun p q => by
        apply PiLp.ext; intro i; simp
      map_smul' := fun c q => by
        apply PiLp.ext; intro i; simp }
    (√(d : ℝ))
    (fun q => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin d => partialDerivCLM i s q)‖ ^ 2 ≤ (√(d : ℝ) * ‖q‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ i : Fin d, ‖partialDerivCLM i s q‖ ^ 2
            ≤ ∑ _i : Fin d, ‖q‖ ^ 2 := Finset.sum_le_sum fun i _ =>
                pow_le_pow_left₀ (norm_nonneg _) (norm_partialDerivCLM_le i s q) 2
          _ = (d : ℝ) * ‖q‖ ^ 2 := by simp
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg d) (norm_nonneg q))).mp hsq)

@[simp]
theorem gradCLM_apply (s : ℝ) (q : PeriodicSobolev d (s + 1)) (i : Fin d) :
    gradCLM d s q i = partialDerivCLM i s q := rfl

@[simp]
theorem coeff_gradCLM (s : ℝ) (q : PeriodicSobolev d (s + 1)) (i : Fin d) (k : Fin d → ℤ) :
    (gradCLM d s q i).coeff k = Complex.I * (torusFreq k i : ℂ) * q.coeff k := by
  simp [gradCLM]

/-- **Helmholtz Scalar Potential Operator** `p : H^s(𝕋^d)^d →L[ℂ] H^{s+1}(𝕋^d)` with
Fourier symbol `helmholtzPotentialSymbol`, yielding `p = (-Δ)⁻¹ (-div u)` and `p.coeff 0 = 0`. -/
def helmholtzPotentialCLM (d : ℕ) (s : ℝ) :
    PeriodicSobolevVec d s →L[ℂ] PeriodicSobolev d (s + 1) :=
  -∑ i : Fin d,
    ((PeriodicSobolev.multiplierCLM s (s + 1)
      (fun k => if k = 0 then 0 else
        Complex.I * ((torusFreq k i : ℂ) / ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ)))
      (by positivity : 0 ≤ √(1 + ((2 * Real.pi) ^ 2)⁻¹)) fun k => by
        split_ifs with hk
        · rw [norm_zero, zero_mul]; positivity
        · have hpos := norm_torusFreq_sq_pos hk
          have hlow := four_pi_sq_le_norm_torusFreq_sq hk
          rw [show s + 1 - s = 1 by ring, sobolevWeight_one, norm_mul, Complex.norm_I, one_mul,
            norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg hpos.le]
          have hcoord : |torusFreq k i| ≤ ‖torusFreq k‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (torusFreq k) i
          have hsq_le :
              (|torusFreq k i| / ‖torusFreq k‖ ^ 2 * √(1 + ‖torusFreq k‖ ^ 2)) ^ 2 ≤
                1 + ((2 * Real.pi) ^ 2)⁻¹ := by
            rw [mul_pow, div_pow, Real.sq_sqrt (one_add_norm_torusFreq_sq_pos k).le]
            have h1 : |torusFreq k i| ^ 2 ≤ ‖torusFreq k‖ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcoord 2
            calc |torusFreq k i| ^ 2 / (‖torusFreq k‖ ^ 2) ^ 2 * (1 + ‖torusFreq k‖ ^ 2)
                ≤ ‖torusFreq k‖ ^ 2 / (‖torusFreq k‖ ^ 2) ^ 2 * (1 + ‖torusFreq k‖ ^ 2) := by
                  gcongr
              _ = 1 + (‖torusFreq k‖ ^ 2)⁻¹ := by
                  have hne : ‖torusFreq k‖ ^ 2 ≠ 0 := hpos.ne'
                  have h1' : ‖torusFreq k‖ ^ 2 / (‖torusFreq k‖ ^ 2) ^ 2 = (‖torusFreq k‖ ^ 2)⁻¹ := by
                    rw [sq (‖torusFreq k‖ ^ 2), div_mul_eq_div_div, div_self hne, one_div]
                  rw [h1', mul_add, mul_one, inv_mul_cancel₀ hne, add_comm]
              _ ≤ 1 + ((2 * Real.pi) ^ 2)⁻¹ :=
                  add_le_add le_rfl (inv_anti₀ (by positivity) hlow)
          exact Real.le_sqrt_of_sq_le hsq_le).comp
      (PiLp.proj 2 (fun _ : Fin d => PeriodicSobolev d s) i))

@[simp]
theorem coeff_helmholtzPotentialCLM (s : ℝ) (u : PeriodicSobolevVec d s) (k : Fin d → ℤ) :
    (helmholtzPotentialCLM d s u).coeff k =
      helmholtzPotentialSymbol k (fun j => (u j).coeff k) := by
  simp only [helmholtzPotentialCLM, neg_apply, sum_apply,
    ContinuousLinearMap.comp_apply, PeriodicSobolev.coeff_neg, PeriodicSobolev.coeff_sum,
    PeriodicSobolev.coeff_multiplierCLM, PiLp.proj_apply, helmholtzPotentialSymbol]
  split_ifs with hk
  · simp
  · rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem helmholtzPotentialCLM_mem_meanZero (s : ℝ) (u : PeriodicSobolevVec d s) :
    helmholtzPotentialCLM d s u ∈ meanZeroSubmodule d (s + 1) := by
  show (helmholtzPotentialCLM d s u).coeff 0 = 0
  simp [helmholtzPotentialSymbol]

/-! ## The Leray–Helmholtz Projection `ℙ : H^s(𝕋^d)^d →L[ℂ] H^s(𝕋^d)^d` -/

theorem leray_memℓp (s : ℝ) (u : PeriodicSobolevVec d s) (i : Fin d) :
    Memℓp (fun k : Fin d → ℤ =>
      (sobolevWeight s k : ℂ) * leraySymbol k (fun j => (u j).coeff k) i) 2 := by
  have hsum_all : Summable (fun k : Fin d → ℤ =>
      ∑ j : Fin d, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u j).coeff k‖ ^ 2) :=
    summable_sum fun j _ => (u j).summable_norm_sq
  rw [PeriodicSobolev.memℓp_weighted_iff]
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsum_all
  rw [← Finset.mul_sum]
  have hle : ‖leraySymbol k (fun j => (u j).coeff k) i‖ ^ 2 ≤
      ∑ j : Fin d, ‖leraySymbol k (fun j => (u j).coeff k) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖leraySymbol k (fun r => (u r).coeff k) j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖leraySymbol k (fun j => (u j).coeff k) i‖ ^ 2
      ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s *
          ∑ j : Fin d, ‖leraySymbol k (fun j => (u j).coeff k) j‖ ^ 2 := by gcongr
    _ ≤ (1 + ‖torusFreq k‖ ^ 2) ^ s * ∑ j : Fin d, ‖(u j).coeff k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_norm_sq_leraySymbol_le k _) (by positivity)

def lerayProjFun (d : ℕ) (s : ℝ) (u : PeriodicSobolevVec d s) : PeriodicSobolevVec d s :=
  WithLp.toLp 2 fun i : Fin d =>
    PeriodicSobolev.ofCoeff s (fun k => leraySymbol k (fun j => (u j).coeff k) i)
      (leray_memℓp s u i)

theorem norm_lerayProjFun_le (s : ℝ) (u : PeriodicSobolevVec d s) :
    ‖lerayProjFun d s u‖ ≤ ‖u‖ := by
  have hl : HasSum (fun k : Fin d → ℤ =>
      ∑ i : Fin d, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(lerayProjFun d s u i).coeff k‖ ^ 2)
      (‖lerayProjFun d s u‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      PeriodicSobolev.hasSum_norm_sq_eq (lerayProjFun d s u i)
  have hr : HasSum (fun k : Fin d → ℤ =>
      ∑ i : Fin d, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖(u i).coeff k‖ ^ 2)
      (‖u‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      PeriodicSobolev.hasSum_norm_sq_eq (u i)
  have hsq : ‖lerayProjFun d s u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k => ?_) hl hr
    simp only [lerayProjFun, PiLp.toLp_apply, PeriodicSobolev.coeff_ofCoeff, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_norm_sq_leraySymbol_le k _) (by positivity)
  nlinarith [norm_nonneg (lerayProjFun d s u), norm_nonneg u]

/-- **The Leray–Helmholtz Orthogonal Projection** `ℙ : H^s(𝕋^d)^d →L[ℂ] H^s(𝕋^d)^d`, defined
for every dimension `d : ℕ` and every real order `s : ℝ`. -/
def lerayProjCLM (d : ℕ) (s : ℝ) : PeriodicSobolevVec d s →L[ℂ] PeriodicSobolevVec d s :=
  LinearMap.mkContinuous
    { toFun := lerayProjFun d s
      map_add' := fun u v => by
        apply PiLp.ext; intro i
        apply PeriodicSobolev.ext_coeff; intro k
        simp only [lerayProjFun, PiLp.add_apply, PiLp.toLp_apply, PeriodicSobolev.coeff_ofCoeff,
          PeriodicSobolev.coeff_add]
        change leraySymbol k ((fun j => (u j).coeff k) + (fun j => (v j).coeff k)) i = _
        have := congr_fun (leraySymbol_add k (fun j => (u j).coeff k) (fun j => (v j).coeff k)) i
        simpa only [Pi.add_apply] using this
      map_smul' := fun c u => by
        apply PiLp.ext; intro i
        apply PeriodicSobolev.ext_coeff; intro k
        simp only [lerayProjFun, PiLp.smul_apply, PiLp.toLp_apply, PeriodicSobolev.coeff_ofCoeff,
          PeriodicSobolev.coeff_smul, RingHom.id_apply]
        change leraySymbol k (c • (fun j => (u j).coeff k)) i = _
        have := congr_fun (leraySymbol_smul k c (fun j => (u j).coeff k)) i
        simpa only [Pi.smul_apply, smul_eq_mul] using this }
    1
    (fun u => by
      change ‖lerayProjFun d s u‖ ≤ 1 * ‖u‖
      rw [one_mul]
      exact norm_lerayProjFun_le s u)

@[simp]
theorem coeff_lerayProjCLM (s : ℝ) (u : PeriodicSobolevVec d s) (i : Fin d) (k : Fin d → ℤ) :
    (lerayProjCLM d s u i).coeff k = leraySymbol k (fun j => (u j).coeff k) i :=
  PeriodicSobolev.coeff_ofCoeff _ _ _ k

/-- **Idempotence**: `ℙ (ℙ u) = ℙ u`. -/
theorem lerayProjCLM_idem (s : ℝ) (u : PeriodicSobolevVec d s) :
    lerayProjCLM d s (lerayProjCLM d s u) = lerayProjCLM d s u := by
  apply PiLp.ext; intro i
  apply PeriodicSobolev.ext_coeff; intro k
  simp only [coeff_lerayProjCLM]
  exact congr_fun (leraySymbol_idem k (fun j => (u j).coeff k)) i

/-- **`H^s`-boundedness (contraction)**: `‖ℙ u‖_{H^s} ≤ ‖u‖_{H^s}` for every `s : ℝ`. -/
theorem norm_lerayProjCLM_le (s : ℝ) (u : PeriodicSobolevVec d s) :
    ‖lerayProjCLM d s u‖ ≤ ‖u‖ :=
  norm_lerayProjFun_le s u

theorem opNorm_lerayProjCLM_le (d : ℕ) (s : ℝ) : ‖lerayProjCLM d s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using norm_lerayProjCLM_le s u

/-- **Self-adjointness in `H^s(𝕋^d)^d`** (including `L²` at `s = 0`):
`⟪ℙ u, v⟫_ℂ = ⟪u, ℙ v⟫_ℂ`. -/
theorem inner_lerayProjCLM_left (s : ℝ) (u v : PeriodicSobolevVec d s) :
    ⟪lerayProjCLM d s u, v⟫_ℂ = ⟪u, lerayProjCLM d s v⟫_ℂ := by
  have hl : HasSum (fun k : Fin d → ℤ =>
      ∑ i : Fin d, (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
        conj ((lerayProjCLM d s u i).coeff k) * (v i).coeff k)
      ⟪lerayProjCLM d s u, v⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      PeriodicSobolev.hasSum_inner_eq (lerayProjCLM d s u i) (v i)
  have hr : HasSum (fun k : Fin d → ℤ =>
      ∑ i : Fin d, (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
        conj ((u i).coeff k) * (lerayProjCLM d s v i).coeff k)
      ⟪u, lerayProjCLM d s v⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      PeriodicSobolev.hasSum_inner_eq (u i) (lerayProjCLM d s v i)
  refine hl.unique (hr.congr_fun fun k => ?_)
  simp_rw [mul_assoc, ← Finset.mul_sum, coeff_lerayProjCLM]
  congr 1
  exact leraySymbol_inner_eq k (fun j => (u j).coeff k) (fun j => (v j).coeff k)

/-- **Exact divergence-free property**: `div (ℙ u) = 0`. -/
theorem divCLM_lerayProjCLM (s : ℝ) (u : PeriodicSobolevVec d (s + 1)) :
    divCLM d s (lerayProjCLM d (s + 1) u) = 0 := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [coeff_divCLM, coeff_lerayProjCLM, PeriodicSobolev.coeff_zero]
  calc ∑ i : Fin d, Complex.I * (torusFreq k i : ℂ) * leraySymbol k (fun j => (u j).coeff k) i
      = Complex.I * ∑ i : Fin d, (torusFreq k i : ℂ) * leraySymbol k (fun j => (u j).coeff k) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [sum_torusFreq_mul_leraySymbol, mul_zero]

/-- Fixed-point characterization: `ℙ u = u ↔ div u = 0`. -/
theorem lerayProjCLM_eq_self_iff_divCLM_eq_zero (s : ℝ) (u : PeriodicSobolevVec d (s + 1)) :
    lerayProjCLM d (s + 1) u = u ↔ divCLM d s u = 0 := by
  constructor
  · intro h
    rw [← h]
    exact divCLM_lerayProjCLM s u
  · intro hdiv
    apply PiLp.ext; intro i
    apply PeriodicSobolev.ext_coeff; intro k
    simp only [coeff_lerayProjCLM]
    unfold leraySymbol
    split_ifs with hk
    · rfl
    · have hkdiv : ∑ j : Fin d, (torusFreq k j : ℂ) * (u j).coeff k = 0 := by
        have h0 := congr_arg (fun f : PeriodicSobolev d s => f.coeff k) hdiv
        simp only [coeff_divCLM, PeriodicSobolev.coeff_zero] at h0
        have : Complex.I * ∑ j : Fin d, (torusFreq k j : ℂ) * (u j).coeff k = 0 := by
          rw [Finset.mul_sum]
          simpa only [mul_assoc] using h0
        exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
      dsimp only
      rw [hkdiv, zero_div, zero_mul, sub_zero]

/-! ## Helmholtz Orthogonal Decomposition, Orthogonality, and Uniqueness -/

/-- **Exact Helmholtz Decomposition**: every `u ∈ H^s(𝕋^d)^d` decomposes as
`u = ℙ u + ∇ p` with mean-zero scalar potential `p = helmholtzPotentialCLM d s u ∈ Ḣ^{s+1}(𝕋^d)`. -/
theorem helmholtz_decomposition (s : ℝ) (u : PeriodicSobolevVec d s) :
    u = lerayProjCLM d s u + gradCLM d s (helmholtzPotentialCLM d s u) := by
  apply PiLp.ext; intro i
  apply PeriodicSobolev.ext_coeff; intro k
  simp only [PiLp.add_apply, PeriodicSobolev.coeff_add, coeff_lerayProjCLM, coeff_gradCLM,
    coeff_helmholtzPotentialCLM]
  exact leraySymbol_decomp k (fun j => (u j).coeff k) i

/-- **Exact `H^s`-Orthogonality** (including `L²` at `s = 0`):
`⟪ℙ u, ∇ q⟫_ℂ = 0` for every `u ∈ H^s(𝕋^d)^d` and every scalar potential `q ∈ H^{s+1}(𝕋^d)`. -/
theorem helmholtz_orthogonality (s : ℝ) (u : PeriodicSobolevVec d s)
    (q : PeriodicSobolev d (s + 1)) :
    ⟪lerayProjCLM d s u, gradCLM d s q⟫_ℂ = 0 := by
  have hsum : HasSum (fun k : Fin d → ℤ =>
      ∑ i : Fin d, (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
        conj ((lerayProjCLM d s u i).coeff k) * (gradCLM d s q i).coeff k)
      ⟪lerayProjCLM d s u, gradCLM d s q⟫_ℂ := by
    rw [PiLp.inner_apply]
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      PeriodicSobolev.hasSum_inner_eq (lerayProjCLM d s u i) (gradCLM d s q i)
  refine hsum.unique ((hasSum_zero).congr_fun fun k => ?_)
  simp only [coeff_lerayProjCLM, coeff_gradCLM]
  calc ∑ i : Fin d, (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) *
          conj (leraySymbol k (fun j => (u j).coeff k) i) *
          (Complex.I * (torusFreq k i : ℂ) * q.coeff k)
      = (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * (Complex.I * q.coeff k) *
          conj (∑ i : Fin d, (torusFreq k i : ℂ) * leraySymbol k (fun j => (u j).coeff k) i) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [map_mul, Complex.conj_ofReal]; ring
    _ = 0 := by rw [sum_torusFreq_mul_leraySymbol, map_zero, mul_zero]

/-- **Pythagorean Norm Identity** for the Helmholtz decomposition:
`‖u‖² = ‖ℙ u‖² + ‖∇ p‖²`. -/
theorem norm_sq_helmholtz_decomposition (s : ℝ) (u : PeriodicSobolevVec d s) :
    ‖u‖ ^ 2 =
      ‖lerayProjCLM d s u‖ ^ 2 + ‖gradCLM d s (helmholtzPotentialCLM d s u)‖ ^ 2 := by
  have horth := helmholtz_orthogonality s u (helmholtzPotentialCLM d s u)
  conv_lhs => rw [helmholtz_decomposition s u]
  rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

theorem lerayProjCLM_gradCLM (s : ℝ) (q : PeriodicSobolev d (s + 1)) :
    lerayProjCLM d s (gradCLM d s q) = 0 := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_lerayProjCLM_left, inner_zero_left]
  rw [← inner_conj_symm, helmholtz_orthogonality, map_zero]

/-- **Uniqueness of the Helmholtz Decomposition**: if `u = w + ∇ p` with `ℙ w = w`, then
`w = ℙ u` and `∇ p = ∇ (helmholtzPotentialCLM d s u)` (and `p = helmholtzPotentialCLM d s u`
whenever `p.coeff 0 = 0`). -/
theorem helmholtz_decomposition_unique (s : ℝ) (u w : PeriodicSobolevVec d s)
    (p : PeriodicSobolev d (s + 1))
    (hdecomp : u = w + gradCLM d s p) (hw : lerayProjCLM d s w = w) :
    w = lerayProjCLM d s u ∧
      gradCLM d s p = gradCLM d s (helmholtzPotentialCLM d s u) ∧
      (p.coeff 0 = 0 → p = helmholtzPotentialCLM d s u) := by
  have hw_eq : w = lerayProjCLM d s u := by
    calc w = lerayProjCLM d s w + 0 := by rw [hw, add_zero]
      _ = lerayProjCLM d s w + lerayProjCLM d s (gradCLM d s p) := by rw [lerayProjCLM_gradCLM]
      _ = lerayProjCLM d s u := by rw [← map_add, ← hdecomp]
  have hgrad_eq : gradCLM d s p = gradCLM d s (helmholtzPotentialCLM d s u) := by
    have h1 := helmholtz_decomposition s u
    rw [← hw_eq] at h1
    exact add_left_cancel (hdecomp.symm.trans h1)
  refine ⟨hw_eq, hgrad_eq, fun hp0 => ?_⟩
  apply PeriodicSobolev.ext_coeff
  intro k
  by_cases hk : k = 0
  · subst hk; simp [hp0, helmholtzPotentialSymbol]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    have hcoeff := congr_arg (fun v : PeriodicSobolevVec d s => (v i).coeff k) hgrad_eq
    simp only [coeff_gradCLM, coeff_helmholtzPotentialCLM] at hcoeff
    have hnz : Complex.I * (torusFreq k i : ℂ) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
      rw [torusFreq_apply]
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hi)
    exact mul_left_cancel₀ hnz (by rw [coeff_helmholtzPotentialCLM]; exact hcoeff)

/-! ## Commutation with Inclusion, Derivatives, and Laplacian, and Reality Preservation -/

theorem lerayProjCLM_inclusionCLM {s t : ℝ} (hst : t ≤ s) (u : PeriodicSobolevVec d s) (i : Fin d) :
    PeriodicSobolev.inclusionCLM hst (lerayProjCLM d s u i) =
      lerayProjCLM d t (WithLp.toLp 2 fun j => PeriodicSobolev.inclusionCLM hst (u j)) i := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp

theorem lerayProjCLM_partialDeriv (j : Fin d) (s : ℝ) (u : PeriodicSobolevVec d (s + 1))
    (i : Fin d) :
    partialDerivCLM j s (lerayProjCLM d (s + 1) u i) =
      lerayProjCLM d s (WithLp.toLp 2 fun r => partialDerivCLM j s (u r)) i := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [coeff_partialDerivCLM, coeff_lerayProjCLM]
  change Complex.I * (torusFreq k j : ℂ) * leraySymbol k (fun r => (u r).coeff k) i =
    leraySymbol k ((Complex.I * (torusFreq k j : ℂ)) • fun r => (u r).coeff k) i
  have := congr_fun
    (leraySymbol_smul k (Complex.I * (torusFreq k j : ℂ)) (fun r => (u r).coeff k)) i
  simpa only [Pi.smul_apply, smul_eq_mul] using this.symm

theorem lerayProjCLM_negLaplacian (s : ℝ) (u : PeriodicSobolevVec d (s + 2)) (i : Fin d) :
    negLaplacianCLM s (lerayProjCLM d (s + 2) u i) =
      lerayProjCLM d s (WithLp.toLp 2 fun r => negLaplacianCLM s (u r)) i := by
  apply PeriodicSobolev.ext_coeff
  intro k
  simp only [coeff_negLaplacianCLM, coeff_lerayProjCLM]
  change ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) * leraySymbol k (fun r => (u r).coeff k) i =
    leraySymbol k (((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) • fun r => (u r).coeff k) i
  have := congr_fun
    (leraySymbol_smul k ((‖torusFreq k‖ ^ 2 : ℝ) : ℂ) (fun r => (u r).coeff k)) i
  simpa only [Pi.smul_apply, smul_eq_mul] using this.symm

theorem isRealValued_lerayProjCLM (s : ℝ) {u : PeriodicSobolevVec d s}
    (hu : ∀ j : Fin d, PeriodicSobolev.IsRealValued (u j)) (i : Fin d) :
    PeriodicSobolev.IsRealValued (lerayProjCLM d s u i) := by
  intro k
  simp only [coeff_lerayProjCLM]
  have hrew : (fun j => (u j).coeff (-k)) = fun j => conj ((u j).coeff k) := funext fun j => hu j k
  rw [hrew]
  exact leraySymbol_neg_conj k (fun j => (u j).coeff k) i

/-! ## Induced `L²(𝕋^d)^d` Leray–Helmholtz Projection -/

/-- Exact isometric equivalence `H⁰(𝕋^d)^d ≃ₗᵢ[ℂ] L²(𝕋^d)^d`. -/
def toL2VecEquiv (d : ℕ) : PeriodicSobolevVec d 0 ≃ₗᵢ[ℂ] TorusL2Vec d where
  toFun u := WithLp.toLp 2 fun i => PeriodicSobolev.toL2Equiv d (u i)
  invFun v := WithLp.toLp 2 fun i => (PeriodicSobolev.toL2Equiv d).symm (v i)
  left_inv u := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  norm_map' u := by
    have hsq : ‖WithLp.toLp 2 (fun i => PeriodicSobolev.toL2Equiv d (u i))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [LinearIsometryEquiv.norm_map]
    change ‖WithLp.toLp 2 (fun i => PeriodicSobolev.toL2Equiv d (u i))‖ = ‖u‖
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Leray–Helmholtz orthogonal projection directly on `L²(UnitAddTorus (Fin d))^d`. -/
def lerayProjL2CLM (d : ℕ) : TorusL2Vec d →L[ℂ] TorusL2Vec d :=
  (toL2VecEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lerayProjCLM d 0).comp
      (toL2VecEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem mFourierCoeff_lerayProjL2CLM (u : TorusL2Vec d) (i : Fin d) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(lerayProjL2CLM d u i)) k =
      leraySymbol k (fun j => UnitAddTorus.mFourierCoeff (⇑(u j)) k) i := by
  simp only [lerayProjL2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe]
  change UnitAddTorus.mFourierCoeff
      (⇑(PeriodicSobolev.toL2Equiv d (lerayProjCLM d 0 ((toL2VecEquiv d).symm u) i))) k = _
  rw [PeriodicSobolev.mFourierCoeff_toL2Equiv, coeff_lerayProjCLM]
  congr 1
  funext j
  change ((PeriodicSobolev.toL2Equiv d).symm (u j)).coeff k = _
  exact PeriodicSobolev.coeff_toL2Equiv_symm (u j) k

theorem lerayProjL2CLM_idem (u : TorusL2Vec d) :
    lerayProjL2CLM d (lerayProjL2CLM d u) = lerayProjL2CLM d u := by
  simp [lerayProjL2CLM, lerayProjCLM_idem]

theorem inner_lerayProjL2CLM_left (u v : TorusL2Vec d) :
    ⟪lerayProjL2CLM d u, v⟫_ℂ = ⟪u, lerayProjL2CLM d v⟫_ℂ := by
  calc ⟪lerayProjL2CLM d u, v⟫_ℂ
      = ⟪lerayProjCLM d 0 ((toL2VecEquiv d).symm u), (toL2VecEquiv d).symm v⟫_ℂ := by
          simpa [lerayProjL2CLM] using
            (toL2VecEquiv d).inner_map_map
              (lerayProjCLM d 0 ((toL2VecEquiv d).symm u)) ((toL2VecEquiv d).symm v)
    _ = ⟪(toL2VecEquiv d).symm u, lerayProjCLM d 0 ((toL2VecEquiv d).symm v)⟫_ℂ :=
          inner_lerayProjCLM_left 0 _ _
    _ = ⟪u, lerayProjL2CLM d v⟫_ℂ := by
          simpa [lerayProjL2CLM] using
            ((toL2VecEquiv d).inner_map_map
              ((toL2VecEquiv d).symm u) (lerayProjCLM d 0 ((toL2VecEquiv d).symm v))).symm

theorem norm_lerayProjL2CLM_le (u : TorusL2Vec d) : ‖lerayProjL2CLM d u‖ ≤ ‖u‖ := by
  simp only [lerayProjL2CLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.norm_map]
  exact (norm_lerayProjCLM_le 0 _).trans_eq ((toL2VecEquiv d).symm.norm_map u)

theorem helmholtz_orthogonality_L2 (u : TorusL2Vec d) (q : PeriodicSobolev d (0 + 1)) :
    ⟪lerayProjL2CLM d u, toL2VecEquiv d (gradCLM d 0 q)⟫_ℂ = 0 := by
  calc ⟪lerayProjL2CLM d u, toL2VecEquiv d (gradCLM d 0 q)⟫_ℂ
      = ⟪lerayProjCLM d 0 ((toL2VecEquiv d).symm u), gradCLM d 0 q⟫_ℂ := by
          simp [lerayProjL2CLM]
    _ = 0 := helmholtz_orthogonality 0 ((toL2VecEquiv d).symm u) q

end

end TruthMines.Core.Analysis.FluidKinetic
