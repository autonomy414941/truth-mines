module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Differential

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Sobolev Embedding (`H^s ↪ C^k`) and Banach-Algebra Estimate

For every dimension `d : ℕ`, this module proves:

1. **Supercritical `ℓ¹` Fourier bound** (`(d : ℝ) < 2 * r`):
   * `sobolevEmbedConst d r = √(∑' k, sobolevWeight (-r) k ^ 2)`.
   * `summable_weight_mul_norm_coeff` and `tsum_weight_mul_norm_coeff_le`:
     `∑' k, sobolevWeight (s - r) k * ‖f.coeff k‖ ≤ sobolevEmbedConst d r * ‖f‖`.
2. **Continuous embedding `H^s(𝕋^d) ↪ C^0(𝕋^d)`** (`(d : ℝ) < 2 * s`):
   * `toContinuousMapCLM hs : H^s(𝕋^d) →L[ℂ] C(UnitAddTorus (Fin d), ℂ)`, defined by the uniformly
     convergent Fourier series `∑' k, f.coeff k • UnitAddTorus.mFourier k`.
   * Exact Fourier coefficient recovery (`mFourierCoeff_toContinuousMapCLM`), `L²` compatibility
     (`toLp_toContinuousMapCLM`), injectivity, and explicit `L^∞` control
     `‖toContinuousMapCLM hs f‖ ≤ sobolevEmbedConst d s * ‖f‖`.
3. **Regularity embedding `H^s(𝕋^d) ↪ C^k(𝕋^d)`** (`(d : ℝ) + 2 * k < 2 * s`):
   * `contDiff_liftReal`: the periodic pullback `liftReal hs f (x) = toContinuousMapCLM hs f (torusProj x)`
     is `ContDiff ℝ k` on `Space d = ℝ^d`.
   * `norm_iteratedFDeriv_liftReal_le`: for all `j ≤ k` and `x : Space d`,
     `‖iteratedFDeriv ℝ j (liftReal hs f) x‖ ≤ sobolevEmbedConst d (s - j) * ‖f‖`.
   * `hasDerivAt_liftReal`: exact compatibility between classical directional derivatives and
     `partialDerivCLM`.
4. **Banach-algebra & Wiener-tame product estimate** (`(d : ℝ) < 2 * s`):
   * `mulCLM hs : H^s(𝕋^d) →L[ℂ] H^s(𝕋^d) →L[ℂ] H^s(𝕋^d)` via Fourier convolution.
   * `toContinuousMapCLM_mul`: `toContinuousMapCLM hs (mulCLM hs f g) = toContinuousMapCLM hs f * toContinuousMapCLM hs g`.
   * `norm_mul_le_wiener_tame`:
     `‖mulCLM hs f g‖ ≤ sobolevSubaddConst s * ((∑' k, ‖f.coeff k‖) * ‖g‖ + (∑' k, ‖g.coeff k‖) * ‖f‖)`.
   * `norm_mul_le`:
     `‖mulCLM hs f g‖ ≤ sobolevAlgebraConst d s * ‖f‖ * ‖g‖`.
   * Commutativity, associativity, and unit laws (`mode s 0`).
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace
open Filter Topology MeasureTheory Set
open TruthMines.Core.EuclideanPeriodization

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
local instance instUnitAddCircleMeasureSpaceEmbeddingAlgebra : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instUnitAddCircleAddHaarEmbeddingAlgebra : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instUnitAddCircleIsProbEmbeddingAlgebra : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ} {s r : ℝ}

/-! ## Supercritical `ℓ¹` Fourier Coefficient Control -/

/-- Explicit Sobolev embedding constant `C_{d,r} = (∑' k : ℤ^d, (1 + ‖2π k‖²)^{-r})^{1/2}`
valid for `(d : ℝ) < 2 * r`. -/
def sobolevEmbedConst (d : ℕ) (r : ℝ) : ℝ :=
  √(∑' k : Fin d → ℤ, sobolevWeight (-r) k ^ 2)

theorem sobolevEmbedConst_nonneg (d : ℕ) (r : ℝ) : 0 ≤ sobolevEmbedConst d r :=
  Real.sqrt_nonneg _

theorem sobolevEmbedConst_pos (d : ℕ) (r : ℝ) (hr : (d : ℝ) < 2 * r) :
    0 < sobolevEmbedConst d r := by
  unfold sobolevEmbedConst
  apply Real.sqrt_pos.mpr
  have hsum := summable_sobolevWeight_neg_sq hr
  exact lt_of_lt_of_le (sq_pos_of_pos (sobolevWeight_pos (-r) 0))
    (hsum.le_tsum 0 fun k _ => sq_nonneg _)

/-- Cauchy–Schwarz bound for weighted Fourier coefficients: for `(d : ℝ) < 2 * r`, every finite
sum satisfies `∑ k ∈ S, ⟨2π k⟩^{s - r} |û(k)| ≤ C_{d,r} ‖u‖_{H^s}`. -/
private theorem sum_weight_mul_norm_coeff_le (hr : (d : ℝ) < 2 * r)
    (f : PeriodicSobolev d s) (S : Finset (Fin d → ℤ)) :
    ∑ k ∈ S, sobolevWeight (s - r) k * ‖f.coeff k‖ ≤ sobolevEmbedConst d r * ‖f‖ := by
  have hcs :
      (∑ k ∈ S, sobolevWeight (-r) k * ‖f.toWeighted k‖) ^ 2 ≤
        (∑ k ∈ S, sobolevWeight (-r) k ^ 2) * ∑ k ∈ S, ‖f.toWeighted k‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun k => sobolevWeight (-r) k) (fun k => ‖f.toWeighted k‖)
  have hw_le : ∑ k ∈ S, sobolevWeight (-r) k ^ 2 ≤
      ∑' k : Fin d → ℤ, sobolevWeight (-r) k ^ 2 :=
    (summable_sobolevWeight_neg_sq hr).sum_le_tsum S fun _ _ => sq_nonneg _
  have hf_sum : Summable (fun k : Fin d → ℤ => ‖f.toWeighted k‖ ^ 2) :=
    (f.summable_norm_sq).congr fun k => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
  have hf_le : ∑ k ∈ S, ‖f.toWeighted k‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine (hf_sum.sum_le_tsum S fun _ _ => sq_nonneg _).trans_eq ?_
    rw [PeriodicSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
  have hsq :
      (∑ k ∈ S, sobolevWeight (-r) k * ‖f.toWeighted k‖) ^ 2 ≤
        (sobolevEmbedConst d r * ‖f‖) ^ 2 := by
    calc (∑ k ∈ S, sobolevWeight (-r) k * ‖f.toWeighted k‖) ^ 2
        ≤ (∑ k ∈ S, sobolevWeight (-r) k ^ 2) * ∑ k ∈ S, ‖f.toWeighted k‖ ^ 2 := hcs
      _ ≤ (∑' k : Fin d → ℤ, sobolevWeight (-r) k ^ 2) * ‖f‖ ^ 2 :=
          mul_le_mul hw_le hf_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (tsum_nonneg fun _ => sq_nonneg _)
      _ = (sobolevEmbedConst d r * ‖f‖) ^ 2 := by
          rw [mul_pow, sobolevEmbedConst, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  have hrew : ∑ k ∈ S, sobolevWeight (s - r) k * ‖f.coeff k‖ =
      ∑ k ∈ S, sobolevWeight (-r) k * ‖f.toWeighted k‖ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PeriodicSobolev.norm_toWeighted_eq, ← mul_assoc, ← sobolevWeight_add]
    congr 2; ring
  rw [hrew]
  nlinarith [Finset.sum_nonneg fun k (_ : k ∈ S) =>
    mul_nonneg (sobolevWeight_nonneg (-r) k) (norm_nonneg (f.toWeighted k)),
    mul_nonneg (sobolevEmbedConst_nonneg d r) (norm_nonneg f)]

theorem summable_weight_mul_norm_coeff (hr : (d : ℝ) < 2 * r) (f : PeriodicSobolev d s) :
    Summable (fun k : Fin d → ℤ => sobolevWeight (s - r) k * ‖f.coeff k‖) :=
  summable_of_sum_le
    (fun k => mul_nonneg (sobolevWeight_nonneg (s - r) k) (norm_nonneg (f.coeff k)))
    (sum_weight_mul_norm_coeff_le hr f)

theorem tsum_weight_mul_norm_coeff_le (hr : (d : ℝ) < 2 * r) (f : PeriodicSobolev d s) :
    ∑' k : Fin d → ℤ, sobolevWeight (s - r) k * ‖f.coeff k‖ ≤ sobolevEmbedConst d r * ‖f‖ :=
  (summable_weight_mul_norm_coeff hr f).tsum_le_of_sum_le (sum_weight_mul_norm_coeff_le hr f)

theorem summable_norm_coeff (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    Summable (fun k : Fin d → ℤ => ‖f.coeff k‖) := by
  simpa only [sub_self, sobolevWeight_zero, one_mul] using summable_weight_mul_norm_coeff hs f

theorem tsum_norm_coeff_le (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    ∑' k : Fin d → ℤ, ‖f.coeff k‖ ≤ sobolevEmbedConst d s * ‖f‖ := by
  simpa only [sub_self, sobolevWeight_zero, one_mul] using tsum_weight_mul_norm_coeff_le hs f

/-! ## Continuous Embedding `H^s(𝕋^d) ↪ C(UnitAddTorus (Fin d), ℂ)` -/

/-- Continuous linear map extracting the `k`-th Fourier coefficient of a continuous function on
`UnitAddTorus (Fin d)`. -/
private def mFourierCoeffContCLM (k : Fin d → ℤ) : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => UnitAddTorus.mFourierCoeff f k
      map_add' := fun f g => by
        unfold UnitAddTorus.mFourierCoeff
        have hf : Integrable (fun t => UnitAddTorus.mFourier (-k) t • f t) volume :=
          ((UnitAddTorus.mFourier (-k)).continuous.smul f.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hg : Integrable (fun t => UnitAddTorus.mFourier (-k) t • g t) volume :=
          ((UnitAddTorus.mFourier (-k)).continuous.smul g.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        simp_rw [ContinuousMap.add_apply, smul_add]
        exact integral_add hf hg
      map_smul' := fun c f => by
        unfold UnitAddTorus.mFourierCoeff
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : (fun t => UnitAddTorus.mFourier (-k) t * (c * f t)) =
            fun t => c * (UnitAddTorus.mFourier (-k) t * f t) := by ext t; ring
        rw [this, integral_const_mul] }
    1
    (fun f => by
      change ‖∫ t, UnitAddTorus.mFourier (-k) t • f t‖ ≤ 1 * ‖f‖
      rw [one_mul]
      calc ‖∫ t, UnitAddTorus.mFourier (-k) t • f t‖
          ≤ ∫ t, ‖UnitAddTorus.mFourier (-k) t • f t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t : UnitAddTorus (Fin d), ‖f‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun t => ?_)
            dsimp only
            rw [norm_smul]
            have hm : ‖UnitAddTorus.mFourier (-k) t‖ ≤ 1 :=
              ((UnitAddTorus.mFourier (-k)).norm_coe_le_norm t).trans_eq UnitAddTorus.mFourier_norm
            exact mul_le_of_le_one_left (norm_nonneg _) hm |>.trans (f.norm_coe_le_norm t)
        _ = ‖f‖ := by simp)

private theorem hasSum_mFourier_smul (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    Summable (fun k : Fin d → ℤ => f.coeff k • UnitAddTorus.mFourier k) := by
  refine Summable.of_norm ?_
  refine (summable_norm_coeff hs f).congr fun k => ?_
  rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]

/-- **Continuous Sobolev Embedding `H^s(𝕋^d) ↪ C(𝕋^d)`** for `(d : ℝ) < 2 * s`, sending `f`
to its uniformly convergent Fourier series `∑' k, f.coeff k • UnitAddTorus.mFourier k`. -/
def toContinuousMapCLM (hs : (d : ℝ) < 2 * s) :
    PeriodicSobolev d s →L[ℂ] C(UnitAddTorus (Fin d), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' k : Fin d → ℤ, f.coeff k • UnitAddTorus.mFourier k
      map_add' := fun f g => by
        have h := (hasSum_mFourier_smul hs f).tsum_add (hasSum_mFourier_smul hs g)
        rw [← h]
        refine tsum_congr fun k => ?_
        ext x
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
          PeriodicSobolev.coeff_add, add_mul]
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        have h := (hasSum_mFourier_smul hs f).tsum_const_smul c
        rw [← h]
        refine tsum_congr fun k => ?_
        ext x
        simp only [ContinuousMap.smul_apply, smul_eq_mul, PeriodicSobolev.coeff_smul, mul_assoc] }
    (sobolevEmbedConst d s)
    (fun f => by
      change ‖∑' k : Fin d → ℤ, f.coeff k • UnitAddTorus.mFourier k‖ ≤ sobolevEmbedConst d s * ‖f‖
      have hterm_norm : ∀ k : Fin d → ℤ, ‖f.coeff k • UnitAddTorus.mFourier k‖ = ‖f.coeff k‖ :=
        fun k => by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
      have hnorm_sum : Summable (fun k : Fin d → ℤ => ‖f.coeff k • UnitAddTorus.mFourier k‖) :=
        (summable_norm_coeff hs f).congr fun k => (hterm_norm k).symm
      have hbound : ‖∑' k : Fin d → ℤ, f.coeff k • UnitAddTorus.mFourier k‖ ≤
          ∑' k : Fin d → ℤ, ‖f.coeff k • UnitAddTorus.mFourier k‖ := by
        refine (ContinuousMap.norm_le _ (tsum_nonneg fun _ => norm_nonneg _)).mpr fun x => ?_
        have hsum_x : HasSum (fun k : Fin d → ℤ => f.coeff k * UnitAddTorus.mFourier k x)
            ((∑' k : Fin d → ℤ, f.coeff k • UnitAddTorus.mFourier k) x) := by
          simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
            (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_mFourier_smul hs f).hasSum
        rw [← hsum_x.tsum_eq]
        calc ‖∑' k : Fin d → ℤ, f.coeff k * UnitAddTorus.mFourier k x‖
            ≤ ∑' k : Fin d → ℤ, ‖f.coeff k * UnitAddTorus.mFourier k x‖ :=
              norm_tsum_le_tsum_norm (by
                refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
                  (summable_norm_coeff hs f)
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _)
                  (((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm))
          _ ≤ ∑' k : Fin d → ℤ, ‖f.coeff k‖ :=
              Summable.tsum_le_tsum (fun k => by
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _)
                  (((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm))
                (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
                  rw [norm_mul]
                  exact mul_le_of_le_one_right (norm_nonneg _)
                    (((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm))
                  (summable_norm_coeff hs f))
                (summable_norm_coeff hs f)
          _ = ∑' k : Fin d → ℤ, ‖f.coeff k • UnitAddTorus.mFourier k‖ :=
              tsum_congr fun k => (hterm_norm k).symm
      calc ‖∑' k : Fin d → ℤ, f.coeff k • UnitAddTorus.mFourier k‖
          ≤ ∑' k : Fin d → ℤ, ‖f.coeff k • UnitAddTorus.mFourier k‖ := hbound
        _ = ∑' k : Fin d → ℤ, ‖f.coeff k‖ := tsum_congr hterm_norm
        _ ≤ sobolevEmbedConst d s * ‖f‖ := tsum_norm_coeff_le hs f)

theorem hasSum_toContinuousMapCLM (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    HasSum (fun k : Fin d → ℤ => f.coeff k • UnitAddTorus.mFourier k) (toContinuousMapCLM hs f) :=
  (hasSum_mFourier_smul hs f).hasSum

theorem hasSum_toContinuousMapCLM_apply (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s)
    (x : UnitAddTorus (Fin d)) :
    HasSum (fun k : Fin d → ℤ => f.coeff k * UnitAddTorus.mFourier k x)
      (toContinuousMapCLM hs f x) := by
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
    (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_toContinuousMapCLM hs f)

/-- Explicit `L^∞` Sobolev bound: `‖toContinuousMapCLM hs f‖ ≤ sobolevEmbedConst d s * ‖f‖`. -/
theorem norm_toContinuousMapCLM_le (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    ‖toContinuousMapCLM hs f‖ ≤ sobolevEmbedConst d s * ‖f‖ :=
  (toContinuousMapCLM hs).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (sobolevEmbedConst_nonneg d s) _) f

@[simp]
theorem mFourierCoeff_toContinuousMapCLM (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (toContinuousMapCLM hs f) k = f.coeff k := by
  have hsum := (mFourierCoeffContCLM k).hasSum (hasSum_toContinuousMapCLM hs f)
  have hterm : ∀ m : Fin d → ℤ,
      mFourierCoeffContCLM k (f.coeff m • UnitAddTorus.mFourier m) =
        if m = k then f.coeff k else 0 := by
    intro m
    rw [map_smul, smul_eq_mul]
    change f.coeff m * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k = _
    rw [← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr,
      HilbertBasis.repr_apply_apply]
    have hm : ContinuousMap.toLp 2 volume ℂ (UnitAddTorus.mFourier m) =
        UnitAddTorus.mFourierBasis m := by
      rw [UnitAddTorus.coe_mFourierBasis]
    rw [hm, orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  have hsum' := hsum.congr_fun fun m => (hterm m).symm
  exact hsum'.unique (hasSum_ite_eq k (f.coeff k))

theorem toContinuousMapCLM_injective (hs : (d : ℝ) < 2 * s) :
    Function.Injective (toContinuousMapCLM (d := d) hs) := by
  intro f g hfg
  apply PeriodicSobolev.ext_coeff
  intro k
  rw [← mFourierCoeff_toContinuousMapCLM hs f k, ← mFourierCoeff_toContinuousMapCLM hs g k, hfg]

theorem toLp_toContinuousMapCLM (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    ContinuousMap.toLp 2 volume ℂ (toContinuousMapCLM hs f) =
      PeriodicSobolev.toL2CLM (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s) f := by
  apply (PeriodicSobolev.toL2Equiv d).symm.injective
  apply PeriodicSobolev.ext_coeff
  intro k
  rw [PeriodicSobolev.coeff_toL2Equiv_symm, UnitAddTorus.mFourierCoeff_toLp,
    mFourierCoeff_toContinuousMapCLM, PeriodicSobolev.coeff_toL2Equiv_symm,
    PeriodicSobolev.mFourierCoeff_toL2CLM]

@[simp]
theorem toContinuousMapCLM_mode (hs : (d : ℝ) < 2 * s) (k : Fin d → ℤ) :
    toContinuousMapCLM hs (PeriodicSobolev.mode s k) = UnitAddTorus.mFourier k := by
  have h := hasSum_toContinuousMapCLM hs (PeriodicSobolev.mode s k)
  have h' : HasSum (fun m : Fin d → ℤ => if m = k then UnitAddTorus.mFourier k else 0)
      (UnitAddTorus.mFourier k) := hasSum_ite_eq k _
  refine h.unique (h'.congr_fun fun m => ?_)
  simp only [PeriodicSobolev.coeff_mode]
  by_cases hm : m = k
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    ext x
    simp

/-! ## Regularity Embedding `H^s(𝕋^d) ↪ C^k(𝕋^d)` for `s > d / 2 + k` -/

/-- Periodic pullback of `toContinuousMapCLM hs f` to Euclidean space `Space d = ℝ^d`. -/
def liftReal (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) (x : Space d) : ℂ :=
  toContinuousMapCLM hs f (torusProj x)

private def freqLinear (k : Fin d → ℤ) : Space d →L[ℝ] ℂ :=
  (innerSL ℝ (torusFreq k)).smulRight Complex.I

private theorem freqLinear_apply (k : Fin d → ℤ) (x : Space d) :
    freqLinear k x = (inner ℝ (torusFreq k) x : ℂ) * Complex.I := rfl

private theorem norm_freqLinear_le (k : Fin d → ℤ) :
    ‖freqLinear k‖ ≤ ‖torusFreq k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [freqLinear_apply, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact abs_real_inner_le_norm (torusFreq k) x

private theorem mFourier_torusProj_eq_exp (k : Fin d → ℤ) (x : Space d) :
    UnitAddTorus.mFourier k (torusProj x) = Complex.exp (freqLinear k x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProj_apply,
    fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, freqLinear_apply]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, torusFreq_apply,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem contDiff_mFourier_torusProj (k : Fin d → ℤ) (N : WithTop ℕ∞) :
    ContDiff ℝ N (fun x : Space d => UnitAddTorus.mFourier k (torusProj x)) := by
  have heq : (fun x : Space d => UnitAddTorus.mFourier k (torusProj x)) =
      fun x : Space d => Complex.exp (freqLinear k x) :=
    funext (mFourier_torusProj_eq_exp k)
  rw [heq]
  exact Complex.contDiff_exp.comp (freqLinear k).contDiff

/-- Exact formula for the `j`-th iterated Fréchet derivative of `x ↦ exp (L x)`. -/
private theorem iteratedFDeriv_exp_comp_clm (L : Space d →L[ℝ] ℂ) :
    ∀ (j : ℕ) (x : Space d) (v : Fin j → Space d),
      iteratedFDeriv ℝ j (fun y : Space d => Complex.exp (L y)) x v =
        Complex.exp (L x) * ∏ r : Fin j, L (v r)
  | 0, x, _ => by simp
  | j + 1, x, v => by
      have hcd : ContDiff ℝ (↑(j + 1) : WithTop ℕ∞) (fun y : Space d => Complex.exp (L y)) :=
        Complex.contDiff_exp.comp L.contDiff
      rw [iteratedFDeriv_succ_apply_left]
      have hfun : (fun y : Space d => iteratedFDeriv ℝ j (fun z => Complex.exp (L z)) y) =
          fun y : Space d =>
            Complex.exp (L y) •
              ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ).compContinuousLinearMap
                (fun _ => L)) := by
        ext y w
        simp [iteratedFDeriv_exp_comp_clm L j y w, List.prod_ofFn]
      let M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space d) ℂ :=
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ j ℂ).compContinuousLinearMap (fun _ => L)
      have hfd : HasFDerivAt (fun y : Space d => Complex.exp (L y) • M)
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) M).comp
            ((Complex.exp (L x) • (ContinuousLinearMap.id ℝ ℂ)).comp L)) x := by
        have he : HasFDerivAt (fun y : Space d => Complex.exp (L y))
            ((Complex.exp (L x) • (ContinuousLinearMap.id ℝ ℂ)).comp L) x := by
          have hd := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
          refine hd.comp x L.hasFDerivAt |>.congr_fderiv ?_
          ext w
          simp [smul_eq_mul, mul_comm]
        exact he.smul_const M
      rw [show (iteratedFDeriv ℝ j fun z => Complex.exp (L z)) =
          fun y : Space d => Complex.exp (L y) • M from hfun]
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
        M, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Fin.prod_univ_succ]
      rw [mul_assoc]
      rfl

private theorem norm_iteratedFDeriv_mFourier_torusProj_le (k : Fin d → ℤ) (j : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ j (fun y : Space d => UnitAddTorus.mFourier k (torusProj y)) x‖ ≤
      ‖torusFreq k‖ ^ j := by
  have heq : (fun y : Space d => UnitAddTorus.mFourier k (torusProj y)) =
      fun y : Space d => Complex.exp (freqLinear k y) :=
    funext (mFourier_torusProj_eq_exp k)
  rw [heq]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [iteratedFDeriv_exp_comp_clm, norm_mul, norm_prod]
  have hexp : ‖Complex.exp (freqLinear k x)‖ = 1 := by
    rw [Complex.norm_exp, freqLinear_apply, mul_comm, Complex.I_mul_re, Complex.ofReal_im,
      neg_zero, Real.exp_zero]
  rw [hexp, one_mul]
  calc ∏ r : Fin j, ‖freqLinear k (v r)‖
      ≤ ∏ r : Fin j, ‖freqLinear k‖ * ‖v r‖ := by
        gcongr with r _
        exact (freqLinear k).le_opNorm (v r)
    _ = ‖freqLinear k‖ ^ j * ∏ r : Fin j, ‖v r‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    _ ≤ ‖torusFreq k‖ ^ j * ∏ r : Fin j, ‖v r‖ := by
        gcongr
        exact norm_freqLinear_le k

/-- **Sobolev `C^k` Embedding Theorem**: if `(d : ℝ) + 2 * (k : ℝ) < 2 * s`, the periodic
function `liftReal hs f : ℝ^d → ℂ` is `ContDiff ℝ k`. -/
theorem contDiff_liftReal (hs : (d : ℝ) < 2 * s) {k : ℕ} (hk : (d : ℝ) + 2 * (k : ℝ) < 2 * s)
    (f : PeriodicSobolev d s) :
    ContDiff ℝ (k : ℕ) (liftReal hs f) := by
  have heq : liftReal hs f = fun x : Space d =>
      ∑' m : Fin d → ℤ, f.coeff m • UnitAddTorus.mFourier m (torusProj x) := by
    ext x
    exact (hasSum_toContinuousMapCLM_apply hs f (torusProj x)).tsum_eq.symm
  rw [heq]
  refine contDiff_tsum (v := fun j m => sobolevWeight (j : ℝ) m * ‖f.coeff m‖)
    (fun m => (contDiff_mFourier_torusProj m k).const_smul (f.coeff m))
    (fun j hj => ?_)
    (fun j m x hj => ?_)
  · have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    have hr : (d : ℝ) < 2 * (s - (j : ℝ)) := by linarith
    exact (summable_weight_mul_norm_coeff hr f).congr fun m => by
      congr 2; ring
  · have hj_wt : (j : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
      exact_mod_cast (ENat.natCast_le_natCast.mp hj)
    change ‖iteratedFDeriv ℝ j (f.coeff m • fun y => UnitAddTorus.mFourier m (torusProj y)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((contDiff_mFourier_torusProj m k).of_le hj_wt).contDiffAt,
      norm_smul]
    calc ‖f.coeff m‖ * ‖iteratedFDeriv ℝ j (fun y => UnitAddTorus.mFourier m (torusProj y)) x‖
        ≤ ‖f.coeff m‖ * ‖torusFreq m‖ ^ j := by
          gcongr
          exact norm_iteratedFDeriv_mFourier_torusProj_le m j x
      _ ≤ ‖f.coeff m‖ * sobolevWeight (j : ℝ) m := by
          gcongr
          exact norm_torusFreq_pow_le_sobolevWeight j m
      _ = sobolevWeight (j : ℝ) m * ‖f.coeff m‖ := mul_comm _ _

/-- Explicit `C^j` derivative bound for `j ≤ k` under `(d : ℝ) + 2 * (k : ℝ) < 2 * s`. -/
theorem norm_iteratedFDeriv_liftReal_le (hs : (d : ℝ) < 2 * s) {k j : ℕ}
    (hk : (d : ℝ) + 2 * (k : ℝ) < 2 * s) (hj : j ≤ k)
    (f : PeriodicSobolev d s) (x : Space d) :
    ‖iteratedFDeriv ℝ j (liftReal hs f) x‖ ≤ sobolevEmbedConst d (s - (j : ℝ)) * ‖f‖ := by
  have heq : liftReal hs f = fun y : Space d =>
      ∑' m : Fin d → ℤ, f.coeff m • UnitAddTorus.mFourier m (torusProj y) := by
    ext y
    exact (hasSum_toContinuousMapCLM_apply hs f (torusProj y)).tsum_eq.symm
  have hj_real : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  have hr : (d : ℝ) < 2 * (s - (j : ℝ)) := by linarith
  have hbound : ∀ (q : ℕ) (m : Fin d → ℤ) (y : Space d), (q : ℕ∞) ≤ (k : ℕ∞) →
      ‖iteratedFDeriv ℝ q (fun z => f.coeff m • UnitAddTorus.mFourier m (torusProj z)) y‖ ≤
        sobolevWeight (q : ℝ) m * ‖f.coeff m‖ := by
    intro q m y hq
    have hq_wt : (q : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
      exact_mod_cast (ENat.natCast_le_natCast.mp hq)
    change ‖iteratedFDeriv ℝ q (f.coeff m • fun z => UnitAddTorus.mFourier m (torusProj z)) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((contDiff_mFourier_torusProj m k).of_le hq_wt).contDiffAt,
      norm_smul]
    calc ‖f.coeff m‖ * ‖iteratedFDeriv ℝ q (fun z => UnitAddTorus.mFourier m (torusProj z)) y‖
        ≤ ‖f.coeff m‖ * ‖torusFreq m‖ ^ q := by
          gcongr; exact norm_iteratedFDeriv_mFourier_torusProj_le m q y
      _ ≤ ‖f.coeff m‖ * sobolevWeight (q : ℝ) m := by
          gcongr; exact norm_torusFreq_pow_le_sobolevWeight q m
      _ = sobolevWeight (q : ℝ) m * ‖f.coeff m‖ := mul_comm _ _
  have hv_sum : ∀ q : ℕ, (q : ℕ∞) ≤ (k : ℕ∞) →
      Summable (fun m : Fin d → ℤ => sobolevWeight (q : ℝ) m * ‖f.coeff m‖) := fun q hq => by
    have hq_real : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hq
    exact (summable_weight_mul_norm_coeff (by linarith : (d : ℝ) < 2 * (s - (q : ℝ))) f).congr
      fun m => by congr 2; ring
  have htsum := congr_fun (iteratedFDeriv_tsum
    (f := fun m y => f.coeff m • UnitAddTorus.mFourier m (torusProj y))
    (N := (k : ℕ∞)) (v := fun q m => sobolevWeight (q : ℝ) m * ‖f.coeff m‖)
    (fun m => (contDiff_mFourier_torusProj m k).const_smul (f.coeff m))
    hv_sum hbound (by exact_mod_cast hj)) x
  rw [heq, htsum]
  calc ‖∑' m : Fin d → ℤ, iteratedFDeriv ℝ j (fun z => f.coeff m • UnitAddTorus.mFourier m (torusProj z)) x‖
      ≤ ∑' m : Fin d → ℤ,
          ‖iteratedFDeriv ℝ j (fun z => f.coeff m • UnitAddTorus.mFourier m (torusProj z)) x‖ :=
        norm_tsum_le_tsum_norm <|
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun m => hbound j m x (by exact_mod_cast hj)) (hv_sum j (by exact_mod_cast hj))
    _ ≤ ∑' m : Fin d → ℤ, sobolevWeight (j : ℝ) m * ‖f.coeff m‖ :=
        Summable.tsum_le_tsum (fun m => hbound j m x (by exact_mod_cast hj))
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun m => hbound j m x (by exact_mod_cast hj)) (hv_sum j (by exact_mod_cast hj)))
          (hv_sum j (by exact_mod_cast hj))
    _ ≤ sobolevEmbedConst d (s - (j : ℝ)) * ‖f‖ := by
        simpa only [show s - (s - (j : ℝ)) = (j : ℝ) by ring] using
          tsum_weight_mul_norm_coeff_le hr f

/-- Exact compatibility between classical directional derivative of `liftReal` and the spectral
operator `partialDerivCLM` when `(d : ℝ) + 2 < 2 * s`. -/
theorem hasDerivAt_liftReal (hs : (d : ℝ) < 2 * s) (hs1 : (d : ℝ) + 2 < 2 * s)
    (i : Fin d) (f : PeriodicSobolev d s) (x : Space d) :
    HasDerivAt (fun t : ℝ => liftReal hs f (x + t • EuclideanSpace.single i 1))
      (liftReal (by linarith : (d : ℝ) < 2 * (s - 1))
        (partialDerivCLM i (s - 1) (by rwa [sub_add_cancel])) x) 0 := by
  let f' : PeriodicSobolev d s := f
  let g : PeriodicSobolev d (s - 1) := partialDerivCLM i (s - 1) (by simpa [sub_add_cancel] using f)
  have heq : ∀ y : Space d, liftReal hs f y =
      ∑' m : Fin d → ℤ, f.coeff m • UnitAddTorus.mFourier m (torusProj y) := fun y =>
    (hasSum_toContinuousMapCLM_apply hs f (torusProj y)).tsum_eq.symm
  have hfd_term : ∀ (m : Fin d → ℤ) (y : Space d),
      HasFDerivAt (fun z : Space d => f.coeff m • UnitAddTorus.mFourier m (torusProj z))
        (f.coeff m • ((Complex.exp (freqLinear m y) • ContinuousLinearMap.id ℝ ℂ).comp
          (freqLinear m))) y := by
    intro m y
    simp_rw [mFourier_torusProj_eq_exp m]
    have hd := (Complex.hasDerivAt_exp (freqLinear m y)).hasFDerivAt.restrictScalars ℝ
    refine ((hd.comp y (freqLinear m).hasFDerivAt).congr_fderiv ?_).const_smul (f.coeff m)
    apply ContinuousLinearMap.ext; intro w
    simp [smul_eq_mul, mul_comm]
  have hsum_u : Summable (fun m : Fin d → ℤ => sobolevWeight 1 m * ‖f.coeff m‖) := by
    exact (summable_weight_mul_norm_coeff (by linarith : (d : ℝ) < 2 * (s - 1)) f).congr
      fun m => by congr 2; ring
  have hbound : ∀ (m : Fin d → ℤ) (y : Space d),
      ‖f.coeff m • ((Complex.exp (freqLinear m y) • ContinuousLinearMap.id ℝ ℂ).comp
        (freqLinear m))‖ ≤ sobolevWeight 1 m * ‖f.coeff m‖ := by
    intro m y
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (sobolevWeight_nonneg 1 m) (norm_nonneg _)) fun w => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, norm_mul]
    have hexp : ‖Complex.exp (freqLinear m y)‖ = 1 := by
      rw [Complex.norm_exp, freqLinear_apply, mul_comm, Complex.I_mul_re, Complex.ofReal_im,
        neg_zero, Real.exp_zero]
    rw [hexp, one_mul]
    calc ‖f.coeff m‖ * ‖freqLinear m w‖
        ≤ ‖f.coeff m‖ * (‖freqLinear m‖ * ‖w‖) := by gcongr; exact (freqLinear m).le_opNorm w
      _ ≤ ‖f.coeff m‖ * (‖torusFreq m‖ * ‖w‖) := by gcongr; exact norm_freqLinear_le m
      _ ≤ ‖f.coeff m‖ * (sobolevWeight 1 m * ‖w‖) := by gcongr; exact norm_torusFreq_le_sobolevWeight_one m
      _ = sobolevWeight 1 m * ‖f.coeff m‖ * ‖w‖ := by ring
  have hfd := hasFDerivAt_tsum hsum_u hfd_term hbound
    (by
      have := (hasSum_toContinuousMapCLM_apply hs f (torusProj 0)).summable
      simpa only [smul_eq_mul] using this) x
  have hpath : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)) |>.const_add x
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hfd) hpath
  have hsum_d : Summable (fun m : Fin d → ℤ =>
      f.coeff m • ((Complex.exp (freqLinear m x) • ContinuousLinearMap.id ℝ ℂ).comp
        (freqLinear m))) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => hbound m x) hsum_u)
  have hval :
      (∑' m : Fin d → ℤ,
        f.coeff m • ((Complex.exp (freqLinear m x) • ContinuousLinearMap.id ℝ ℂ).comp
          (freqLinear m))) (EuclideanSpace.single i 1) =
      liftReal (by linarith : (d : ℝ) < 2 * (s - 1))
        (partialDerivCLM i (s - 1) (by rwa [sub_add_cancel])) x := by
    change (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1))
        (∑' m : Fin d → ℤ, f.coeff m • ((Complex.exp (freqLinear m x) • ContinuousLinearMap.id ℝ ℂ).comp
          (freqLinear m))) = _
    rw [← ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).hasSum hsum_d.hasSum).tsum_eq]
    unfold liftReal
    rw [← (hasSum_toContinuousMapCLM_apply (by linarith : (d : ℝ) < 2 * (s - 1)) _ (torusProj x)).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, freqLinear_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, coeff_partialDerivCLM,
      mFourier_torusProj_eq_exp]
    have hcoeff_eq : ∀ {a b : ℝ} (h : a = b) (u : PeriodicSobolev d b),
        (Eq.mpr (congrArg (PeriodicSobolev d) h) u).coeff m = u.coeff m := by
      intro a b h u; subst h; rfl
    have hcf : (show PeriodicSobolev d (s - 1 + 1) from by rwa [sub_add_cancel]).coeff m = f.coeff m :=
      hcoeff_eq (sub_add_cancel s 1) f
    rw [hcf]
    ring
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => heq (x + t • EuclideanSpace.single i 1))

/-! ## Discrete Young Convolution Inequality, Wiener-Tame Bound, and Banach Algebra -/

/-- Discrete Young convolution inequality `ℓ¹ * ℓ² → ℓ²` on `Fin d → ℤ`, proved via
Cauchy–Schwarz and Tonelli in `ℝ≥0∞`. -/
private theorem young_l1_l2 {a b : (Fin d → ℤ) → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha : Summable a) (hb : Summable (fun k => b k ^ 2)) :
    (∀ k, Summable (fun m => a m * b (k - m))) ∧
      Summable (fun k => (∑' m, a m * b (k - m)) ^ 2) ∧
      ∑' k, (∑' m, a m * b (k - m)) ^ 2 ≤ (∑' m, a m) ^ 2 * ∑' n, b n ^ 2 := by
  have hpoint : ∀ k : Fin d → ℤ,
      Summable (fun m => a m * b (k - m)) ∧
        (∑' m, a m * b (k - m)) ^ 2 ≤ (∑' m, a m) * ∑' m, a m * b (k - m) ^ 2 := by
    intro k
    have hab_sq : Summable (fun m => a m * b (k - m) ^ 2) := by
      have hB : ∀ n, b n ^ 2 ≤ ∑' j, b j ^ 2 := fun n => hb.le_tsum n fun _ _ => sq_nonneg _
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nn m) (sq_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left (hB (k - m)) (ha_nn m)) (ha.mul_right _)
    have hfin : ∀ S : Finset (Fin d → ℤ),
        ∑ m ∈ S, a m * b (k - m) ≤ √((∑' m, a m) * ∑' m, a m * b (k - m) ^ 2) := by
      intro S
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun m => √(a m)) (fun m => √(a m) * b (k - m))
      have hl : ∑ m ∈ S, √(a m) * (√(a m) * b (k - m)) = ∑ m ∈ S, a m * b (k - m) :=
        Finset.sum_congr rfl fun m _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (ha_nn m)]
      have hr1 : ∑ m ∈ S, √(a m) ^ 2 ≤ ∑' m, a m := by
        simpa only [Real.sq_sqrt (ha_nn _)] using ha.sum_le_tsum S fun _ _ => ha_nn _
      have hr2 : ∑ m ∈ S, (√(a m) * b (k - m)) ^ 2 ≤ ∑' m, a m * b (k - m) ^ 2 := by
        have hrew : ∑ m ∈ S, (√(a m) * b (k - m)) ^ 2 = ∑ m ∈ S, a m * b (k - m) ^ 2 :=
          Finset.sum_congr rfl fun m _ => by rw [mul_pow, Real.sq_sqrt (ha_nn m)]
        rw [hrew]
        exact hab_sq.sum_le_tsum S fun m _ => mul_nonneg (ha_nn m) (sq_nonneg _)
      rw [hl] at hcs
      apply Real.le_sqrt_of_sq_le
      exact hcs.trans (mul_le_mul hr1 hr2
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (tsum_nonneg ha_nn))
    have hsum := summable_of_sum_le (fun m => mul_nonneg (ha_nn m) (hb_nn (k - m))) hfin
    refine ⟨hsum, ?_⟩
    have hle := hsum.tsum_le_of_sum_le hfin
    calc (∑' m, a m * b (k - m)) ^ 2
        ≤ (√((∑' m, a m) * ∑' m, a m * b (k - m) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (tsum_nonneg fun m => mul_nonneg (ha_nn m) (hb_nn (k - m))) hle 2
      _ = (∑' m, a m) * ∑' m, a m * b (k - m) ^ 2 :=
          Real.sq_sqrt (mul_nonneg (tsum_nonneg ha_nn)
            (tsum_nonneg fun m => mul_nonneg (ha_nn m) (sq_nonneg _)))
  have htonelli_enn :
      (∑' k : Fin d → ℤ, ∑' m : Fin d → ℤ, ENNReal.ofReal (a m * b (k - m) ^ 2)) =
        ENNReal.ofReal ((∑' m, a m) * ∑' n, b n ^ 2) := by
    rw [ENNReal.tsum_comm]
    have hinner : ∀ m : Fin d → ℤ,
        (∑' k : Fin d → ℤ, ENNReal.ofReal (a m * b (k - m) ^ 2)) =
          ENNReal.ofReal (a m) * ENNReal.ofReal (∑' n, b n ^ 2) := by
      intro m
      simp_rw [ENNReal.ofReal_mul (ha_nn m), ENNReal.tsum_mul_left]
      congr 1
      have hre : (∑' k : Fin d → ℤ, ENNReal.ofReal (b (k - m) ^ 2)) =
          ∑' n : Fin d → ℤ, ENNReal.ofReal (b n ^ 2) :=
        (Equiv.subRight m).tsum_eq (fun n => ENNReal.ofReal (b n ^ 2))
      rw [hre, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hb]
    simp_rw [hinner, ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg ha_nn ha,
      ← ENNReal.ofReal_mul (tsum_nonneg ha_nn)]
  have hdom_sum' :
      Summable (fun k : Fin d → ℤ => ∑' m : Fin d → ℤ, a m * b (k - m) ^ 2) ∧
        (∑' k : Fin d → ℤ, ∑' m : Fin d → ℤ, a m * b (k - m) ^ 2) =
          (∑' m, a m) * ∑' n, b n ^ 2 := by
    have hfin_eq : ∀ k : Fin d → ℤ,
        ENNReal.ofReal (∑' m : Fin d → ℤ, a m * b (k - m) ^ 2) =
          ∑' m : Fin d → ℤ, ENNReal.ofReal (a m * b (k - m) ^ 2) := by
      intro k
      have hab_sq : Summable (fun m => a m * b (k - m) ^ 2) := by
        have hB : ∀ n, b n ^ 2 ≤ ∑' j, b j ^ 2 := fun n => hb.le_tsum n fun _ _ => sq_nonneg _
        refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nn m) (sq_nonneg _))
          (fun m => mul_le_mul_of_nonneg_left (hB (k - m)) (ha_nn m)) (ha.mul_right _)
      exact ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (ha_nn m) (sq_nonneg _)) hab_sq
    have hnn_sum :
        (∑' k : Fin d → ℤ, ENNReal.ofReal (∑' m : Fin d → ℤ, a m * b (k - m) ^ 2)) =
          ENNReal.ofReal ((∑' m, a m) * ∑' n, b n ^ 2) := by
      simp_rw [hfin_eq]; exact htonelli_enn
    have hs : Summable (fun k : Fin d → ℤ => ∑' m : Fin d → ℤ, a m * b (k - m) ^ 2) := by
      refine summable_of_sum_le (c := (∑' m, a m) * ∑' n, b n ^ 2)
        (fun k => tsum_nonneg fun m => mul_nonneg (ha_nn m) (sq_nonneg _))
        (fun S => ?_)
      have h1 : ENNReal.ofReal (∑ k ∈ S, ∑' m, a m * b (k - m) ^ 2) ≤
          ENNReal.ofReal ((∑' m, a m) * ∑' n, b n ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => tsum_nonneg fun m => mul_nonneg (ha_nn m) (sq_nonneg _)]
        exact (ENNReal.sum_le_tsum S).trans_eq hnn_sum
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (tsum_nonneg ha_nn) (tsum_nonneg fun _ => sq_nonneg _))).mp h1
    refine ⟨hs, ?_⟩
    have := ENNReal.ofReal_tsum_of_nonneg (fun k => tsum_nonneg fun m => mul_nonneg (ha_nn m) (sq_nonneg _)) hs
    rw [hnn_sum] at this
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun k => tsum_nonneg fun m => mul_nonneg (ha_nn m) (sq_nonneg _))
      (mul_nonneg (tsum_nonneg ha_nn) (tsum_nonneg fun _ => sq_nonneg _))).mp this
  have hsq_sum : Summable (fun k : Fin d → ℤ => (∑' m, a m * b (k - m)) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => (hpoint k).2)
      (hdom_sum'.1.mul_left (∑' m, a m))
  refine ⟨fun k => (hpoint k).1, hsq_sum, ?_⟩
  calc ∑' k, (∑' m, a m * b (k - m)) ^ 2
      ≤ ∑' k, (∑' m, a m) * ∑' m, a m * b (k - m) ^ 2 :=
        Summable.tsum_le_tsum (fun k => (hpoint k).2) hsq_sum (hdom_sum'.1.mul_left _)
    _ = (∑' m, a m) * ∑' k, ∑' m, a m * b (k - m) ^ 2 := tsum_mul_left
    _ = (∑' m, a m) * ((∑' m, a m) * ∑' n, b n ^ 2) := by rw [hdom_sum'.2]
    _ = (∑' m, a m) ^ 2 * ∑' n, b n ^ 2 := by ring

/-- Explicit Banach-algebra constant `2 * sobolevSubaddConst s * sobolevEmbedConst d s` for
`H^s(𝕋^d)` when `(d : ℝ) < 2 * s`. -/
def sobolevAlgebraConst (d : ℕ) (s : ℝ) : ℝ :=
  2 * sobolevSubaddConst s * sobolevEmbedConst d s

theorem sobolevAlgebraConst_nonneg (d : ℕ) (s : ℝ) : 0 ≤ sobolevAlgebraConst d s := by
  unfold sobolevAlgebraConst
  have := sobolevSubaddConst_pos s
  have := sobolevEmbedConst_nonneg d s
  positivity

theorem conv_mem_and_tame (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    (∀ k, Summable (fun m => f.coeff m * g.coeff (k - m))) ∧
      Memℓp (fun k => (sobolevWeight s k : ℂ) * ∑' m, f.coeff m * g.coeff (k - m)) 2 ∧
      ∑' k, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖∑' m, f.coeff m * g.coeff (k - m)‖ ^ 2 ≤
        (sobolevSubaddConst s *
          ((∑' m, ‖f.coeff m‖) * ‖g‖ + (∑' m, ‖g.coeff m‖) * ‖f‖)) ^ 2 := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hf_l1 := summable_norm_coeff hs f
  have hg_l1 := summable_norm_coeff hs g
  have hf_w : Summable (fun n => ‖f.toWeighted n‖ ^ 2) :=
    f.summable_norm_sq.congr fun n => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
  have hg_w : Summable (fun n => ‖g.toWeighted n‖ ^ 2) :=
    g.summable_norm_sq.congr fun n => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
  have hY1 := young_l1_l2 (fun m => norm_nonneg (f.coeff m)) (fun n => norm_nonneg (g.toWeighted n))
    hf_l1 hg_w
  have hY2 := young_l1_l2 (fun m => norm_nonneg (g.coeff m)) (fun n => norm_nonneg (f.toWeighted n))
    hg_l1 hf_w
  have hconv_sum : ∀ k : Fin d → ℤ, Summable (fun m => f.coeff m * g.coeff (k - m)) := by
    intro k
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hY1.1 k)
    rw [norm_mul, PeriodicSobolev.norm_toWeighted_eq]
    calc ‖f.coeff m‖ * ‖g.coeff (k - m)‖
        = ‖f.coeff m‖ * (1 * ‖g.coeff (k - m)‖) := by ring
      _ ≤ ‖f.coeff m‖ * (sobolevWeight s (k - m) * ‖g.coeff (k - m)‖) := by
          gcongr; exact one_le_sobolevWeight hs0 (k - m)
  let A : (Fin d → ℤ) → ℝ := fun k => ∑' m, ‖f.coeff m‖ * ‖g.toWeighted (k - m)‖
  let B : (Fin d → ℤ) → ℝ := fun k => ∑' m, ‖g.coeff m‖ * ‖f.toWeighted (k - m)‖
  have hpt : ∀ k : Fin d → ℤ,
      sobolevWeight s k * ‖∑' m, f.coeff m * g.coeff (k - m)‖ ≤
        sobolevSubaddConst s * (A k + B k) := by
    intro k
    have hnorm : ‖∑' m, f.coeff m * g.coeff (k - m)‖ ≤
        ∑' m, ‖f.coeff m‖ * ‖g.coeff (k - m)‖ := by
      simpa only [norm_mul] using norm_tsum_le_tsum_norm (hconv_sum k).norm
    calc sobolevWeight s k * ‖∑' m, f.coeff m * g.coeff (k - m)‖
        ≤ sobolevWeight s k * ∑' m, ‖f.coeff m‖ * ‖g.coeff (k - m)‖ :=
          mul_le_mul_of_nonneg_left hnorm (sobolevWeight_nonneg s k)
      _ = ∑' m, sobolevWeight s k * (‖f.coeff m‖ * ‖g.coeff (k - m)‖) := tsum_mul_left.symm
      _ ≤ ∑' m, sobolevSubaddConst s *
            (‖f.coeff m‖ * ‖g.toWeighted (k - m)‖ + ‖g.coeff (k - m)‖ * ‖f.toWeighted m‖) := by
          refine Summable.tsum_le_tsum (fun m => ?_)
            (((hconv_sum k).norm.congr fun m => norm_mul _ _).mul_left _) ?_
          · have hsub := sobolevWeight_le_subadd hs0 k m
            rw [PeriodicSobolev.norm_toWeighted_eq g (k - m),
              PeriodicSobolev.norm_toWeighted_eq f m]
            calc sobolevWeight s k * (‖f.coeff m‖ * ‖g.coeff (k - m)‖)
                ≤ (sobolevSubaddConst s * (sobolevWeight s m + sobolevWeight s (k - m))) *
                    (‖f.coeff m‖ * ‖g.coeff (k - m)‖) := by gcongr
              _ = sobolevSubaddConst s *
                    (‖f.coeff m‖ * (sobolevWeight s (k - m) * ‖g.coeff (k - m)‖) +
                      ‖g.coeff (k - m)‖ * (sobolevWeight s m * ‖f.coeff m‖)) := by ring
          · have h2re : Summable (fun m => ‖g.coeff (k - m)‖ * ‖f.toWeighted m‖) := by
              let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft k
              exact (e.summable_iff.mpr (hY2.1 k)).congr fun m => by simp [e]
            exact ((hY1.1 k).add h2re).mul_left _
      _ = sobolevSubaddConst s * (A k + B k) := by
          rw [tsum_mul_left]
          congr 1
          have h2re : Summable (fun m => ‖g.coeff (k - m)‖ * ‖f.toWeighted m‖) := by
            let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft k
            exact (e.summable_iff.mpr (hY2.1 k)).congr fun m => by simp [e]
          rw [(hY1.1 k).tsum_add h2re]
          congr 1
          let e : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft k
          simpa [e] using e.tsum_eq (fun m => ‖g.coeff m‖ * ‖f.toWeighted (k - m)‖)
  -- Use `ℓ²` triangle inequality on `A + B`.
  let Al2 : FreqL2 d := ⟨fun k => (A k : ℂ), by
    change Memℓp (fun k => (A k : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact hY1.2.1.congr fun k => by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real]
      rw [Real.norm_of_nonneg (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))]⟩
  let Bl2 : FreqL2 d := ⟨fun k => (B k : ℂ), by
    change Memℓp (fun k => (B k : ℂ)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact hY2.2.1.congr fun k => by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real]
      rw [Real.norm_of_nonneg (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))]⟩
  have hAl2_norm : ‖Al2‖ ≤ (∑' m, ‖f.coeff m‖) * ‖g‖ := by
    have h1 : ‖Al2‖ ^ 2 = ∑' k, A k ^ 2 := by
      have h := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Al2
      simpa [Al2, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg
        (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h.tsum_eq.symm
    have hg_norm : ∑' n, ‖g.toWeighted n‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      exact tsum_congr fun n => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
    have hsq : ‖Al2‖ ^ 2 ≤ ((∑' m, ‖f.coeff m‖) * ‖g‖) ^ 2 := by
      rw [h1, mul_pow, ← hg_norm]; exact hY1.2.2
    have hnn : 0 ≤ (∑' m : Fin d → ℤ, ‖f.coeff m‖) * ‖g‖ :=
      mul_nonneg (tsum_nonneg fun m => norm_nonneg (f.coeff m)) (norm_nonneg g)
    exact (sq_le_sq₀ (norm_nonneg Al2) hnn).mp hsq
  have hBl2_norm : ‖Bl2‖ ≤ (∑' m, ‖g.coeff m‖) * ‖f‖ := by
    have h1 : ‖Bl2‖ ^ 2 = ∑' k, B k ^ 2 := by
      have h := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Bl2
      simpa [Bl2, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg
        (tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))] using h.tsum_eq.symm
    have hf_norm : ∑' n, ‖f.toWeighted n‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum]
      exact tsum_congr fun n => by rw [PeriodicSobolev.norm_toWeighted_eq, mul_pow, sobolevWeight_sq]
    have hsq : ‖Bl2‖ ^ 2 ≤ ((∑' m, ‖g.coeff m‖) * ‖f‖) ^ 2 := by
      rw [h1, mul_pow, ← hf_norm]; exact hY2.2.2
    have hnn : 0 ≤ (∑' m : Fin d → ℤ, ‖g.coeff m‖) * ‖f‖ :=
      mul_nonneg (tsum_nonneg fun m => norm_nonneg (g.coeff m)) (norm_nonneg f)
    exact (sq_le_sq₀ (norm_nonneg Bl2) hnn).mp hsq
  have hAB_sum : Summable (fun k => (sobolevSubaddConst s * (A k + B k)) ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (sobolevSubaddConst s • (Al2 + Bl2))
    refine h.summable.congr fun k => ?_
    have hAnn : 0 ≤ A k := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hBnn : 0 ≤ B k := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply,
      Pi.add_apply, Al2, Bl2, Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sobolevSubaddConst_pos s).le (add_nonneg hAnn hBnn))]
  have hmem_sq : Summable (fun k => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖∑' m, f.coeff m * g.coeff (k - m)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hAB_sum
    rw [← sobolevWeight_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sobolevWeight_nonneg s k) (norm_nonneg _)) (hpt k) 2
  have hAB_tsum_le : ∑' k, (sobolevSubaddConst s * (A k + B k)) ^ 2 ≤
      (sobolevSubaddConst s * ((∑' m, ‖f.coeff m‖) * ‖g‖ + (∑' m, ‖g.coeff m‖) * ‖f‖)) ^ 2 := by
    have h := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (sobolevSubaddConst s • (Al2 + Bl2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    have heq : ∑' k, (sobolevSubaddConst s * (A k + B k)) ^ 2 = ‖sobolevSubaddConst s • (Al2 + Bl2)‖ ^ 2 := by
      rw [← h.tsum_eq]
      refine tsum_congr fun k => ?_
      have hAnn : 0 ≤ A k := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hBnn : 0 ≤ B k := tsum_nonneg fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply,
        Pi.add_apply, Al2, Bl2, Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sobolevSubaddConst_pos s).le (add_nonneg hAnn hBnn))]
    rw [heq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖sobolevSubaddConst s • (Al2 + Bl2)‖
        = sobolevSubaddConst s * ‖Al2 + Bl2‖ := by
          rw [norm_smul, Real.norm_of_nonneg (sobolevSubaddConst_pos s).le]
      _ ≤ sobolevSubaddConst s * (‖Al2‖ + ‖Bl2‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le Al2 Bl2) (sobolevSubaddConst_pos s).le
      _ ≤ sobolevSubaddConst s * ((∑' m, ‖f.coeff m‖) * ‖g‖ + (∑' m, ‖g.coeff m‖) * ‖f‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hAl2_norm hBl2_norm) (sobolevSubaddConst_pos s).le
  refine ⟨hconv_sum, (PeriodicSobolev.memℓp_weighted_iff s _).mpr hmem_sq, ?_⟩
  exact (Summable.tsum_le_tsum (fun k => by
    rw [← sobolevWeight_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sobolevWeight_nonneg s k) (norm_nonneg _)) (hpt k) 2)
    hmem_sq hAB_sum).trans hAB_tsum_le

/-- Pointwise multiplication on `H^s(𝕋^d)` (`(d : ℝ) < 2 * s`), defined via Fourier convolution. -/
def mul (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) : PeriodicSobolev d s :=
  PeriodicSobolev.ofCoeff s (fun k => ∑' m, f.coeff m * g.coeff (k - m)) (conv_mem_and_tame hs f g).2.1

@[simp]
theorem coeff_mul (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (mul hs f g).coeff k = ∑' m : Fin d → ℤ, f.coeff m * g.coeff (k - m) :=
  PeriodicSobolev.coeff_ofCoeff _ _ _ k

/-- **Wiener-Algebra Tame Product Estimate** for `(d : ℝ) < 2 * s`:
`‖f · g‖_{H^s} ≤ C_s (‖f̂‖_{ℓ¹} ‖g‖_{H^s} + ‖ĝ‖_{ℓ¹} ‖f‖_{H^s})`. -/
theorem norm_mul_le_wiener_tame (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    ‖mul hs f g‖ ≤
      sobolevSubaddConst s * ((∑' k, ‖f.coeff k‖) * ‖g‖ + (∑' k, ‖g.coeff k‖) * ‖f‖) := by
  have hsq := (conv_mem_and_tame hs f g).2.2
  have hnorm_eq : ‖mul hs f g‖ ^ 2 =
      ∑' k, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖∑' m, f.coeff m * g.coeff (k - m)‖ ^ 2 := by
    rw [PeriodicSobolev.norm_sq_eq_tsum]; exact tsum_congr fun k => by rw [coeff_mul]
  rw [← hnorm_eq] at hsq
  have hrhs_nn : 0 ≤ sobolevSubaddConst s *
      ((∑' k, ‖f.coeff k‖) * ‖g‖ + (∑' k, ‖g.coeff k‖) * ‖f‖) :=
    mul_nonneg (sobolevSubaddConst_pos s).le
      (add_nonneg (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg g))
        (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg f)))
  nlinarith [norm_nonneg (mul hs f g)]

/-- **Sobolev Banach-Algebra Estimate** for `(d : ℝ) < 2 * s`:
`‖f · g‖_{H^s} ≤ sobolevAlgebraConst d s * ‖f‖_{H^s} * ‖g‖_{H^s}`. -/
theorem norm_mul_le (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    ‖mul hs f g‖ ≤ sobolevAlgebraConst d s * ‖f‖ * ‖g‖ := by
  have hf := tsum_norm_coeff_le hs f
  have hg := tsum_norm_coeff_le hs g
  calc ‖mul hs f g‖
      ≤ sobolevSubaddConst s * ((∑' k, ‖f.coeff k‖) * ‖g‖ + (∑' k, ‖g.coeff k‖) * ‖f‖) :=
        norm_mul_le_wiener_tame hs f g
    _ ≤ sobolevSubaddConst s *
          ((sobolevEmbedConst d s * ‖f‖) * ‖g‖ + (sobolevEmbedConst d s * ‖g‖) * ‖f‖) := by
        gcongr
        exact (sobolevSubaddConst_pos s).le
    _ = sobolevAlgebraConst d s * ‖f‖ * ‖g‖ := by
        unfold sobolevAlgebraConst; ring

/-- **Exact compatibility with pointwise multiplication in `C(UnitAddTorus (Fin d), ℂ)`**. -/
theorem toContinuousMapCLM_mul (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    toContinuousMapCLM hs (mul hs f g) = toContinuousMapCLM hs f * toContinuousMapCLM hs g := by
  ext x
  have hprod_sum : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
      (f.coeff p.1 * UnitAddTorus.mFourier p.1 x) *
        (g.coeff p.2 * UnitAddTorus.mFourier p.2 x)) := by
    have hnorm : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
        ‖f.coeff p.1‖ * ‖g.coeff p.2‖) :=
      Summable.mul_of_nonneg (summable_norm_coeff hs f) (summable_norm_coeff hs g)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine Summable.of_norm ?_
    exact hnorm.congr fun p => by
      simp [UnitAddTorus.mFourier, fourier_apply, norm_prod]
  let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨k, m⟩ => by simp }
  have hprod_re := e.symm.summable_iff.mpr hprod_sum
  calc toContinuousMapCLM hs (mul hs f g) x
      = ∑' k : Fin d → ℤ, (∑' m : Fin d → ℤ, f.coeff m * g.coeff (k - m)) *
          UnitAddTorus.mFourier k x :=
        (hasSum_toContinuousMapCLM_apply hs (mul hs f g) x).tsum_eq.symm.trans
          (tsum_congr fun k => by rw [coeff_mul])
    _ = ∑' k : Fin d → ℤ, ∑' m : Fin d → ℤ,
          (f.coeff m * UnitAddTorus.mFourier m x) *
            (g.coeff (k - m) * UnitAddTorus.mFourier (k - m) x) := by
        refine tsum_congr fun k => ?_
        rw [← tsum_mul_right]
        refine tsum_congr fun m => ?_
        have hadd : UnitAddTorus.mFourier k x =
            UnitAddTorus.mFourier m x * UnitAddTorus.mFourier (k - m) x := by
          rw [← UnitAddTorus.mFourier_add, add_sub_cancel]
        rw [hadd]; ring
    _ = ∑' q : (Fin d → ℤ) × (Fin d → ℤ),
          (f.coeff q.2 * UnitAddTorus.mFourier q.2 x) *
            (g.coeff (q.1 - q.2) * UnitAddTorus.mFourier (q.1 - q.2) x) :=
        (hprod_re.tsum_prod).symm
    _ = ∑' p : (Fin d → ℤ) × (Fin d → ℤ),
          (f.coeff p.1 * UnitAddTorus.mFourier p.1 x) *
            (g.coeff p.2 * UnitAddTorus.mFourier p.2 x) :=
        e.symm.tsum_eq (fun p : (Fin d → ℤ) × (Fin d → ℤ) =>
          (f.coeff p.1 * UnitAddTorus.mFourier p.1 x) *
            (g.coeff p.2 * UnitAddTorus.mFourier p.2 x))
    _ = ∑' m : Fin d → ℤ, ∑' n : Fin d → ℤ,
          (f.coeff m * UnitAddTorus.mFourier m x) *
            (g.coeff n * UnitAddTorus.mFourier n x) :=
        hprod_sum.tsum_prod
    _ = (∑' m : Fin d → ℤ, f.coeff m * UnitAddTorus.mFourier m x) *
          (∑' n : Fin d → ℤ, g.coeff n * UnitAddTorus.mFourier n x) := by
        simp_rw [tsum_mul_left, tsum_mul_right]
    _ = toContinuousMapCLM hs f x * toContinuousMapCLM hs g x := by
        rw [(hasSum_toContinuousMapCLM_apply hs f x).tsum_eq,
          (hasSum_toContinuousMapCLM_apply hs g x).tsum_eq]

/-- Bilinear continuous multiplication operator on the Sobolev Banach algebra `H^s(𝕋^d)`
for `(d : ℝ) < 2 * s`. -/
def mulCLM (hs : (d : ℝ) < 2 * s) :
    PeriodicSobolev d s →L[ℂ] PeriodicSobolev d s →L[ℂ] PeriodicSobolev d s :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun g => mul hs f g
          map_add' := fun g₁ g₂ => by
            apply toContinuousMapCLM_injective hs
            simp [toContinuousMapCLM_mul, map_add, mul_add]
          map_smul' := fun c g => by
            apply toContinuousMapCLM_injective hs
            simp [toContinuousMapCLM_mul, map_smul, mul_smul_comm] }
      map_add' := fun f₁ f₂ => by
        apply LinearMap.ext; intro g
        apply toContinuousMapCLM_injective hs
        simp [toContinuousMapCLM_mul, map_add, add_mul]
      map_smul' := fun c f => by
        apply LinearMap.ext; intro g
        apply toContinuousMapCLM_injective hs
        simp [toContinuousMapCLM_mul, map_smul, smul_mul_assoc] }
    (sobolevAlgebraConst d s)
    (fun f g => norm_mul_le hs f g)

@[simp]
theorem mulCLM_apply (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    mulCLM hs f g = mul hs f g := rfl

theorem mul_comm (hs : (d : ℝ) < 2 * s) (f g : PeriodicSobolev d s) :
    mul hs f g = mul hs g f := by
  apply toContinuousMapCLM_injective hs
  rw [toContinuousMapCLM_mul, toContinuousMapCLM_mul, _root_.mul_comm]

theorem mul_assoc (hs : (d : ℝ) < 2 * s) (f g h : PeriodicSobolev d s) :
    mul hs (mul hs f g) h = mul hs f (mul hs g h) := by
  apply toContinuousMapCLM_injective hs
  simp only [toContinuousMapCLM_mul, _root_.mul_assoc]

theorem one_mul (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    mul hs (PeriodicSobolev.mode s 0) f = f := by
  apply toContinuousMapCLM_injective hs
  simp only [toContinuousMapCLM_mul, toContinuousMapCLM_mode, UnitAddTorus.mFourier_zero,
    _root_.one_mul]

theorem mul_one (hs : (d : ℝ) < 2 * s) (f : PeriodicSobolev d s) :
    mul hs f (PeriodicSobolev.mode s 0) = f := by
  rw [mul_comm, one_mul]

end

end TruthMines.Core.Analysis.FluidKinetic
