module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TruthMines.Core.Analysis.FluidKinetic.PeriodicSobolev.Weights

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Sobolev Spaces `H^s(𝕋^d)`

This module defines the complex periodic Sobolev Hilbert spaces `PeriodicSobolev d s` on the
`d`-dimensional unit torus `UnitAddTorus (Fin d)` for every real order `s : ℝ`, realized via the
Fourier-coefficient weighted `ℓ²(ℤ^d, ℂ)` norm
`‖u‖² = ∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖²) ^ s * ‖u.coeff k‖²`,
and links them directly to `Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))` and
`UnitAddTorus.mFourierCoeff` / `UnitAddTorus.mFourierBasis`.

Main definitions and theorems:
* `PeriodicSobolev d s` with `NormedAddCommGroup`, `InnerProductSpace ℂ`, and `CompleteSpace`.
* `toWeightedEquiv`: defining isometric equivalence `PeriodicSobolev d s ≃ₗᵢ[ℂ] ℓ²(Fin d → ℤ, ℂ)`.
* `hasSum_norm_sq_eq`, `norm_sq_eq_tsum`, and `inner_eq_tsum`: exact spectral norm and inner
  product formulas.
* `toL2Equiv : PeriodicSobolev d 0 ≃ₗᵢ[ℂ] Lp ℂ 2 volume` and, for `0 ≤ s`,
  `toL2CLM hs : PeriodicSobolev d s →L[ℂ] Lp ℂ 2 volume`, together with the exact range
  characterization `mem_range_toL2CLM_iff : f ∈ Set.range (toL2CLM hs) ↔ MemPeriodicSobolev s f`.
* `ofL2CLM hs : Lp ℂ 2 volume →L[ℂ] PeriodicSobolev d s` for `s ≤ 0`.
* `inclusionCLM hst : PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t` for `t ≤ s`, with contractivity,
  injectivity, functoriality, and compatibility with `toL2CLM`.
* `mode s k` and `span_mode_closure_eq_top`: trigonometric polynomial density in `H^s(𝕋^d)`.
* `mulCLM_diag` helper `ofCoeff`: construct elements from weighted `ℓ²` bounds.
* `IsRealValued` predicate matching a.e. real-valued `L²` functions.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace lp
open MeasureTheory Set Filter Topology

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
local instance instUnitAddCircleMeasureSpaceSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instUnitAddCircleAddHaarSpace : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instUnitAddCircleIsProbSpace : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Abbreviation for `L²(𝕋^d, ℂ)` with normalized Haar probability measure. -/
abbrev TorusL2 (d : ℕ) : Type :=
  Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- Abbreviation for `ℓ²(ℤ^d, ℂ)`. -/
abbrev FreqL2 (d : ℕ) : Type :=
  lp (fun _ : Fin d → ℤ => ℂ) 2

/-- The periodic Sobolev space `H^s(𝕋^d)` of real order `s : ℝ`, parameterized by its weighted
Fourier coefficient sequence `k ↦ ⟨2π k⟩^s û(k)` in `ℓ²(ℤ^d, ℂ)`. -/
@[ext]
structure PeriodicSobolev (d : ℕ) (s : ℝ) : Type where
  /-- The weighted Fourier sequence `k ↦ sobolevWeight s k * coeff k` in `ℓ²(ℤ^d, ℂ)`. -/
  toWeighted : FreqL2 d

namespace PeriodicSobolev

variable {d : ℕ} {s t u : ℝ}

/-- The `k`-th Fourier coefficient `û(k)` of an element `f ∈ H^s(𝕋^d)`. -/
def coeff (f : PeriodicSobolev d s) (k : Fin d → ℤ) : ℂ :=
  (sobolevWeight (-s) k : ℂ) * f.toWeighted k

instance instZero : Zero (PeriodicSobolev d s) := ⟨⟨0⟩⟩
instance instAdd : Add (PeriodicSobolev d s) := ⟨fun f g => ⟨f.toWeighted + g.toWeighted⟩⟩
instance instNeg : Neg (PeriodicSobolev d s) := ⟨fun f => ⟨-f.toWeighted⟩⟩
instance instSub : Sub (PeriodicSobolev d s) := ⟨fun f g => ⟨f.toWeighted - g.toWeighted⟩⟩
instance instSMulNat : SMul ℕ (PeriodicSobolev d s) := ⟨fun n f => ⟨n • f.toWeighted⟩⟩
instance instSMulInt : SMul ℤ (PeriodicSobolev d s) := ⟨fun n f => ⟨n • f.toWeighted⟩⟩
instance instSMulComplex : SMul ℂ (PeriodicSobolev d s) := ⟨fun c f => ⟨c • f.toWeighted⟩⟩
instance instSMulReal : SMul ℝ (PeriodicSobolev d s) := ⟨fun r f => ⟨r • f.toWeighted⟩⟩

@[simp] theorem toWeighted_zero : (0 : PeriodicSobolev d s).toWeighted = 0 := rfl
@[simp] theorem toWeighted_add (f g : PeriodicSobolev d s) :
    (f + g).toWeighted = f.toWeighted + g.toWeighted := rfl
@[simp] theorem toWeighted_neg (f : PeriodicSobolev d s) : (-f).toWeighted = -f.toWeighted := rfl
@[simp] theorem toWeighted_sub (f g : PeriodicSobolev d s) :
    (f - g).toWeighted = f.toWeighted - g.toWeighted := rfl
@[simp] theorem toWeighted_smul (c : ℂ) (f : PeriodicSobolev d s) :
    (c • f).toWeighted = c • f.toWeighted := rfl
@[simp] theorem toWeighted_smul_real (r : ℝ) (f : PeriodicSobolev d s) :
    (r • f).toWeighted = r • f.toWeighted := rfl

instance instAddCommGroup : AddCommGroup (PeriodicSobolev d s) :=
  Function.Injective.addCommGroup toWeighted
    (fun _ _ h => PeriodicSobolev.ext h) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleComplex : Module ℂ (PeriodicSobolev d s) :=
  Function.Injective.module ℂ
    { toFun := toWeighted, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => PeriodicSobolev.ext h) (fun _ _ => rfl)

instance instModuleReal : Module ℝ (PeriodicSobolev d s) :=
  Function.Injective.module ℝ
    { toFun := toWeighted, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => PeriodicSobolev.ext h) (fun _ _ => rfl)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (PeriodicSobolev d s) where
  smul_assoc r c f := by ext k; simp [mul_assoc]

instance instNorm : Norm (PeriodicSobolev d s) := ⟨fun f => ‖f.toWeighted‖⟩

instance instDist : Dist (PeriodicSobolev d s) := ⟨fun f g => dist f.toWeighted g.toWeighted⟩

instance instEDist : EDist (PeriodicSobolev d s) := ⟨fun f g => edist f.toWeighted g.toWeighted⟩

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicSobolev d s) where
  dist_self f := dist_self f.toWeighted
  dist_comm f g := dist_comm f.toWeighted g.toWeighted
  dist_triangle f g h := dist_triangle f.toWeighted g.toWeighted h.toWeighted
  edist_dist f g := edist_dist f.toWeighted g.toWeighted
  eq_of_dist_eq_zero h := PeriodicSobolev.ext (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist f.toWeighted g.toWeighted = ‖-f.toWeighted + g.toWeighted‖
    rw [dist_eq_norm, ← norm_neg]
    congr 1; abel

instance instInner : Inner ℂ (PeriodicSobolev d s) := ⟨fun f g => ⟪f.toWeighted, g.toWeighted⟫_ℂ⟩

instance instNormedSpaceComplex : NormedSpace ℂ (PeriodicSobolev d s) where
  norm_smul_le c f := norm_smul_le c f.toWeighted

instance instNormedSpaceReal : NormedSpace ℝ (PeriodicSobolev d s) where
  norm_smul_le r f := norm_smul_le r f.toWeighted

instance instInnerProductSpaceComplex : InnerProductSpace ℂ (PeriodicSobolev d s) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner f.toWeighted
  conj_inner_symm f g := inner_conj_symm f.toWeighted g.toWeighted
  add_left f g h := inner_add_left f.toWeighted g.toWeighted h.toWeighted
  smul_left f g c := inner_smul_left f.toWeighted g.toWeighted c

theorem norm_def (f : PeriodicSobolev d s) : ‖f‖ = ‖f.toWeighted‖ := rfl

theorem inner_def (f g : PeriodicSobolev d s) : ⟪f, g⟫_ℂ = ⟪f.toWeighted, g.toWeighted⟫_ℂ := rfl

/-- Defining linear isometric equivalence `H^s(𝕋^d) ≃ₗᵢ[ℂ] ℓ²(ℤ^d, ℂ)`. -/
def toWeightedEquiv (d : ℕ) (s : ℝ) : PeriodicSobolev d s ≃ₗᵢ[ℂ] FreqL2 d where
  toFun := toWeighted
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace (PeriodicSobolev d s) :=
  (toWeightedEquiv d s).toIsometryEquiv.completeSpace

/-! ## Fourier Coefficient Calculus -/

theorem toWeighted_eq_weight_mul_coeff (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    f.toWeighted k = (sobolevWeight s k : ℂ) * f.coeff k := by
  simp only [coeff, ← mul_assoc, ← Complex.ofReal_mul, sobolevWeight_mul_neg,
    Complex.ofReal_one, one_mul]

theorem norm_toWeighted_eq (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    ‖f.toWeighted k‖ = sobolevWeight s k * ‖f.coeff k‖ := by
  rw [toWeighted_eq_weight_mul_coeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_nonneg s k)]

theorem norm_coeff_eq (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    ‖f.coeff k‖ = sobolevWeight (-s) k * ‖f.toWeighted k‖ := by
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_nonneg (-s) k)]

@[simp] theorem coeff_zero (k : Fin d → ℤ) : (0 : PeriodicSobolev d s).coeff k = 0 := by
  simp [coeff]

@[simp] theorem coeff_add (f g : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  simp [coeff, mul_add]

@[simp] theorem coeff_neg (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (-f).coeff k = -f.coeff k := by
  simp [coeff]

@[simp] theorem coeff_sub (f g : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  simp [coeff, mul_sub]

@[simp] theorem coeff_smul (c : ℂ) (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (c • f).coeff k = c * f.coeff k := by
  simp [coeff]
  ring

@[simp] theorem coeff_sum {ι : Type*} (S : Finset ι) (f : ι → PeriodicSobolev d s)
    (k : Fin d → ℤ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

theorem ext_coeff {f g : PeriodicSobolev d s} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  ext k
  rw [toWeighted_eq_weight_mul_coeff, toWeighted_eq_weight_mul_coeff, h k]

/-- Construct an element of `H^s(𝕋^d)` from a Fourier sequence `c` whose weighted square sum
`∑' k, (1 + ‖torusFreq k‖²) ^ s * ‖c k‖²` is summable. -/
def ofCoeff (s : ℝ) (c : (Fin d → ℤ) → ℂ)
    (hc : Memℓp (fun k => (sobolevWeight s k : ℂ) * c k) 2) : PeriodicSobolev d s :=
  ⟨⟨fun k => (sobolevWeight s k : ℂ) * c k, hc⟩⟩

@[simp] theorem coeff_ofCoeff (s : ℝ) (c : (Fin d → ℤ) → ℂ)
    (hc : Memℓp (fun k => (sobolevWeight s k : ℂ) * c k) 2) (k : Fin d → ℤ) :
    (ofCoeff s c hc).coeff k = c k := by
  change (sobolevWeight (-s) k : ℂ) * ((sobolevWeight s k : ℂ) * c k) = c k
  rw [← mul_assoc, ← Complex.ofReal_mul, show sobolevWeight (-s) k * sobolevWeight s k = 1 by
    rw [mul_comm, sobolevWeight_mul_neg], Complex.ofReal_one, one_mul]

/-- Characterization of `Memℓp _ 2` for weighted Fourier coefficients in terms of summability. -/
theorem memℓp_weighted_iff (s : ℝ) (c : (Fin d → ℤ) → ℂ) :
    Memℓp (fun k : Fin d → ℤ => (sobolevWeight s k : ℂ) * c k) 2 ↔
      Summable (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖c k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine summable_congr fun k => ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sobolevWeight_nonneg s k), mul_pow, sobolevWeight_sq]

/-- Exact spectral norm formula:
`∑' k, (1 + ‖torusFreq k‖²) ^ s * ‖f.coeff k‖² = ‖f‖²`. -/
theorem hasSum_norm_sq_eq (f : PeriodicSobolev d s) :
    HasSum (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f.toWeighted
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  refine h.congr_fun fun k => ?_
  rw [norm_toWeighted_eq, mul_pow, sobolevWeight_sq]

theorem summable_norm_sq (f : PeriodicSobolev d s) :
    Summable (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2) :=
  (hasSum_norm_sq_eq f).summable

theorem norm_sq_eq_tsum (f : PeriodicSobolev d s) :
    ‖f‖ ^ 2 = ∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖f.coeff k‖ ^ 2 :=
  (hasSum_norm_sq_eq f).tsum_eq.symm

/-- Exact spectral inner product formula:
`⟪f, g⟫_ℂ = ∑' k, ((1 + ‖torusFreq k‖²) ^ s : ℂ) * conj (f.coeff k) * g.coeff k`. -/
theorem hasSum_inner_eq (f g : PeriodicSobolev d s) :
    HasSum
      (fun k : Fin d → ℤ =>
        (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj (f.coeff k) * g.coeff k)
      ⟪f, g⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) f.toWeighted g.toWeighted
  refine h.congr_fun fun k => ?_
  rw [toWeighted_eq_weight_mul_coeff f k, toWeighted_eq_weight_mul_coeff g k]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hw : ((sobolevWeight s k : ℂ) * (sobolevWeight s k : ℂ)) =
      (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, sobolevWeight_sq]
  calc (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj (f.coeff k) * g.coeff k
      = (sobolevWeight s k : ℂ) * (sobolevWeight s k : ℂ) * conj (f.coeff k) * g.coeff k := by
          rw [hw]
    _ = (sobolevWeight s k : ℂ) * g.coeff k * ((sobolevWeight s k : ℂ) * conj (f.coeff k)) := by
          ring

theorem inner_eq_tsum (f g : PeriodicSobolev d s) :
    ⟪f, g⟫_ℂ =
      ∑' k : Fin d → ℤ,
        (((1 + ‖torusFreq k‖ ^ 2) ^ s : ℝ) : ℂ) * conj (f.coeff k) * g.coeff k :=
  (hasSum_inner_eq f g).tsum_eq.symm

/-! ## Bounded Fourier Multipliers -/

/-- Construct a continuous linear Fourier multiplier on `H^s(𝕋^d) →L[ℂ] H^t(𝕋^d)` from a symbol
`m : (Fin d → ℤ) → ℂ` satisfying `‖m k‖ * sobolevWeight (t - s) k ≤ C`. -/
def multiplierCLM (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * sobolevWeight (t - s) k ≤ C) :
    PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
  let mkFreq (f : PeriodicSobolev d s) : FreqL2 d :=
    ⟨fun k => m k * (sobolevWeight (t - s) k : ℂ) * f.toWeighted k,
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
        have hf_sum : Summable (fun k : Fin d → ℤ => ‖f.toWeighted k‖ ^ 2) := by
          have := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f.toWeighted
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this.summable
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          (hf_sum.mul_left (C ^ 2))
        rw [ENNReal.toReal_ofNat, Real.rpow_two, ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sobolevWeight_nonneg (t - s) k)]
        exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _))⟩
  LinearMap.mkContinuous
    { toFun := fun f => ⟨mkFreq f⟩
      map_add' := fun f g => by ext k; simp [mkFreq, mul_add]; rfl
      map_smul' := fun c f => by ext k; simp [mkFreq]; ring }
    C
    (fun f => by
      change ‖mkFreq f‖ ≤ C * ‖f.toWeighted‖
      have hl := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (mkFreq f)
      have hr := (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        f.toWeighted).mul_left (C ^ 2)
      have hsq : ‖mkFreq f‖ ^ 2 ≤ (C * ‖f.toWeighted‖) ^ 2 := by
        rw [mul_pow]
        have hle := hasSum_le (fun k => by
          simp only [mkFreq, ENNReal.toReal_ofNat, Real.rpow_two, ← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simp only [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (sobolevWeight_nonneg (t - s) k)]
          exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)) hl hr
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hle
      nlinarith [norm_nonneg (mkFreq f), mul_nonneg hC (norm_nonneg f.toWeighted)])

@[simp]
theorem coeff_multiplierCLM (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * sobolevWeight (t - s) k ≤ C)
    (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (multiplierCLM s t m hC hm f).coeff k = m k * f.coeff k := by
  have hw : sobolevWeight (-t) k * sobolevWeight (t - s) k = sobolevWeight (-s) k := by
    rw [← sobolevWeight_add]
    congr 1
    ring
  change (sobolevWeight (-t) k : ℂ) * (m k * (sobolevWeight (t - s) k : ℂ) * f.toWeighted k) =
    m k * ((sobolevWeight (-s) k : ℂ) * f.toWeighted k)
  calc (sobolevWeight (-t) k : ℂ) * (m k * (sobolevWeight (t - s) k : ℂ) * f.toWeighted k)
      = m k * (((sobolevWeight (-t) k * sobolevWeight (t - s) k : ℝ) : ℂ) * f.toWeighted k) := by
          push_cast; ring
    _ = m k * ((sobolevWeight (-s) k : ℂ) * f.toWeighted k) := by rw [hw]

theorem opNorm_multiplierCLM_le (s t : ℝ) (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ k, ‖m k‖ * sobolevWeight (t - s) k ≤ C) :
    ‖multiplierCLM s t m hC hm‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f => by
    have hl := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (multiplierCLM s t m hC hm f).toWeighted
    have hr := (lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      f.toWeighted).mul_left (C ^ 2)
    have hsq : ‖multiplierCLM s t m hC hm f‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
      rw [norm_def, norm_def, mul_pow]
      have hle := hasSum_le (fun k => by
        change ‖m k * (sobolevWeight (t - s) k : ℂ) * f.toWeighted k‖ ^ ((2 : ℝ≥0∞).toReal) ≤
          C ^ 2 * ‖f.toWeighted k‖ ^ ((2 : ℝ≥0∞).toReal)
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, ← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sobolevWeight_nonneg (t - s) k)]
        exact mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)) hl hr
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hle
    nlinarith [norm_nonneg (multiplierCLM s t m hC hm f), mul_nonneg hC (norm_nonneg f)]

/-! ## Continuous Inclusions `H^s(𝕋^d) ↪ H^t(𝕋^d)` -/

/-- Continuous inclusion `H^s(𝕋^d) ↪ H^t(𝕋^d)` for `t ≤ s`. -/
def inclusionCLM (hst : t ≤ s) : PeriodicSobolev d s →L[ℂ] PeriodicSobolev d t :=
  multiplierCLM s t (fun _ => 1) zero_le_one fun k => by
    rw [norm_one, one_mul]
    simpa only [sobolevWeight_zero] using sobolevWeight_mono (by linarith : t - s ≤ 0) k

@[simp]
theorem coeff_inclusionCLM (hst : t ≤ s) (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    (inclusionCLM hst f).coeff k = f.coeff k := by
  simp [inclusionCLM]

theorem norm_inclusionCLM_le (hst : t ≤ s) (f : PeriodicSobolev d s) :
    ‖inclusionCLM hst f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (inclusionCLM hst).le_of_opNorm_le (opNorm_multiplierCLM_le _ _ _ _ _) f

theorem opNorm_inclusionCLM_le (hst : t ≤ s) :
    ‖inclusionCLM (d := d) hst‖ ≤ 1 :=
  opNorm_multiplierCLM_le _ _ _ _ _

theorem inclusionCLM_injective (hst : t ≤ s) :
    Function.Injective (inclusionCLM (d := d) hst) := by
  intro f g hfg
  exact ext_coeff fun k => by
    simpa only [coeff_inclusionCLM] using congr_arg (fun h : PeriodicSobolev d t => h.coeff k) hfg

@[simp]
theorem inclusionCLM_rfl (f : PeriodicSobolev d s) : inclusionCLM le_rfl f = f :=
  ext_coeff fun k => coeff_inclusionCLM le_rfl f k

theorem inclusionCLM_comp (htu : u ≤ t) (hst : t ≤ s) (f : PeriodicSobolev d s) :
    inclusionCLM htu (inclusionCLM hst f) = inclusionCLM (htu.trans hst) f :=
  ext_coeff fun k => by simp

/-! ## Bridge to `L²(UnitAddTorus (Fin d))` and `mFourierCoeff` -/

/-- Exact isometric isomorphism `H⁰(𝕋^d) ≃ₗᵢ[ℂ] L²(𝕋^d)` via `UnitAddTorus.mFourierBasis`. -/
def toL2Equiv (d : ℕ) : PeriodicSobolev d 0 ≃ₗᵢ[ℂ] TorusL2 d :=
  (toWeightedEquiv d 0).trans UnitAddTorus.mFourierBasis.repr.symm

@[simp]
theorem mFourierCoeff_toL2Equiv (f : PeriodicSobolev d 0) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(toL2Equiv d f)) k = f.coeff k := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  simp [toL2Equiv, toWeightedEquiv, coeff]

@[simp]
theorem coeff_toL2Equiv_symm (f : TorusL2 d) (k : Fin d → ℤ) :
    ((toL2Equiv d).symm f).coeff k = UnitAddTorus.mFourierCoeff (⇑f) k := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  simp [coeff, toL2Equiv, toWeightedEquiv]
  rfl

/-- Continuous inclusion `H^s(𝕋^d) ↪ L²(𝕋^d)` for `0 ≤ s`. -/
def toL2CLM (hs : 0 ≤ s) : PeriodicSobolev d s →L[ℂ] TorusL2 d :=
  (toL2Equiv d).toContinuousLinearEquiv.toContinuousLinearMap.comp (inclusionCLM hs)

@[simp]
theorem mFourierCoeff_toL2CLM (hs : 0 ≤ s) (f : PeriodicSobolev d s) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(toL2CLM hs f)) k = f.coeff k := by
  simp [toL2CLM]

theorem norm_toL2CLM_le (hs : 0 ≤ s) (f : PeriodicSobolev d s) :
    ‖toL2CLM hs f‖ ≤ ‖f‖ := by
  simpa [toL2CLM] using norm_inclusionCLM_le hs f

theorem toL2CLM_injective (hs : 0 ≤ s) : Function.Injective (toL2CLM (d := d) hs) :=
  (toL2Equiv d).injective.comp (inclusionCLM_injective hs)

theorem toL2CLM_inclusionCLM {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) (f : PeriodicSobolev d s) :
    toL2CLM ht (inclusionCLM hst f) = toL2CLM (ht.trans hst) f := by
  simp [toL2CLM, inclusionCLM_comp]

/-- Membership predicate characterizing `H^s(𝕋^d)` as a subspace of `L²(𝕋^d)`. -/
def MemPeriodicSobolev (s : ℝ) (f : TorusL2 d) : Prop :=
  Summable (fun k : Fin d → ℤ =>
    (1 + ‖torusFreq k‖ ^ 2) ^ s * ‖UnitAddTorus.mFourierCoeff (⇑f) k‖ ^ 2)

/-- Exact characterization: for `0 ≤ s`, an `L²(𝕋^d)` function lies in the range of
`toL2CLM hs : H^s(𝕋^d) → L²(𝕋^d)` if and only if its Fourier coefficients satisfy
`∑' k, (1 + ‖2π k‖²) ^ s * ‖mFourierCoeff f k‖² < ∞`. -/
theorem mem_range_toL2CLM_iff (hs : 0 ≤ s) (f : TorusL2 d) :
    f ∈ Set.range (toL2CLM hs) ↔ MemPeriodicSobolev s f := by
  constructor
  · rintro ⟨g, rfl⟩
    unfold MemPeriodicSobolev
    simpa only [mFourierCoeff_toL2CLM] using g.summable_norm_sq
  · intro hf
    have hmem : Memℓp (fun k => (sobolevWeight s k : ℂ) * UnitAddTorus.mFourierCoeff (⇑f) k) 2 :=
      (memℓp_weighted_iff s _).mpr hf
    refine ⟨ofCoeff s (fun k => UnitAddTorus.mFourierCoeff (⇑f) k) hmem, ?_⟩
    apply (toL2Equiv d).symm.injective
    apply ext_coeff
    intro k
    rw [coeff_toL2Equiv_symm, mFourierCoeff_toL2CLM, coeff_ofCoeff, coeff_toL2Equiv_symm]

/-- Continuous embedding `L²(𝕋^d) ↪ H^s(𝕋^d)` for `s ≤ 0`. -/
def ofL2CLM (hs : s ≤ 0) : TorusL2 d →L[ℂ] PeriodicSobolev d s :=
  (inclusionCLM hs).comp (toL2Equiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
theorem coeff_ofL2CLM (hs : s ≤ 0) (f : TorusL2 d) (k : Fin d → ℤ) :
    (ofL2CLM hs f).coeff k = UnitAddTorus.mFourierCoeff (⇑f) k := by
  simp [ofL2CLM]

theorem norm_ofL2CLM_le (hs : s ≤ 0) (f : TorusL2 d) :
    ‖ofL2CLM hs f‖ ≤ ‖f‖ := by
  simpa [ofL2CLM] using norm_inclusionCLM_le hs ((toL2Equiv d).symm f)

/-! ## Fourier Modes and Density of Trigonometric Polynomials -/

/-- The pure Fourier mode `e^{2π i k · x}` as an element of `H^s(𝕋^d)`. -/
def mode (s : ℝ) (k : Fin d → ℤ) : PeriodicSobolev d s :=
  ⟨lp.single 2 k (sobolevWeight s k : ℂ)⟩

@[simp]
theorem coeff_mode (s : ℝ) (k m : Fin d → ℤ) :
    (mode s k).coeff m = if m = k then 1 else 0 := by
  simp only [coeff, mode, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h
    rw [← Complex.ofReal_mul, mul_comm, sobolevWeight_mul_neg, Complex.ofReal_one]
  · simp

theorem norm_mode (s : ℝ) (k : Fin d → ℤ) : ‖mode s k‖ = sobolevWeight s k := by
  rw [norm_def, mode, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp [Real.norm_of_nonneg (sobolevWeight_nonneg s k)]

theorem toL2CLM_mode (hs : 0 ≤ s) (k : Fin d → ℤ) :
    toL2CLM hs (mode s k) = UnitAddTorus.mFourierLp 2 k := by
  apply (toL2Equiv d).symm.injective
  apply ext_coeff
  intro m
  rw [coeff_toL2Equiv_symm, mFourierCoeff_toL2CLM, coeff_mode, coeff_toL2Equiv_symm]
  rw [← UnitAddTorus.mFourierBasis_repr, ← UnitAddTorus.coe_mFourierBasis]
  rw [HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal]

/-- Trigonometric polynomials (the `ℂ`-linear span of `mode s`) are dense in `H^s(𝕋^d)`. -/
theorem hasSum_mode_series (f : PeriodicSobolev d s) :
    HasSum (fun k : Fin d → ℤ => f.coeff k • mode s k) f := by
  have h := ((toWeightedEquiv d s).symm.toContinuousLinearEquiv.hasSum).mpr
    (lp.hasSum_single (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) f.toWeighted)
  refine h.congr_fun fun k => ?_
  apply ext_coeff
  intro m
  simp only [coeff_smul, coeff_mode, mul_ite, mul_one, mul_zero]
  change (if m = k then f.coeff k else 0) =
    (sobolevWeight (-s) m : ℂ) * lp.single (E := fun _ : Fin d → ℤ => ℂ) 2 k (f.toWeighted k) m
  rw [lp.single_apply, Pi.single_apply]
  split_ifs with hm
  · subst hm; rfl
  · simp

/-- Trigonometric polynomials (the `ℂ`-linear span of `mode s`) are dense in `H^s(𝕋^d)`. -/
theorem span_mode_closure_eq_top (d : ℕ) (s : ℝ) :
    (Submodule.span ℂ (Set.range (mode (d := d) s))).topologicalClosure = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  change f ∈ closure (Submodule.span ℂ (Set.range (mode (d := d) s)) : Set (PeriodicSobolev d s))
  refine mem_closure_of_tendsto (hasSum_mode_series f) (Eventually.of_forall fun S => ?_)
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ## Real-Valued Periodic Fields -/

/-- Spectral reality condition characterizing real-valued periodic fields:
`û(-k) = conj (û(k))` for every mode `k : Fin d → ℤ`. -/
def IsRealValued (f : PeriodicSobolev d s) : Prop :=
  ∀ k : Fin d → ℤ, f.coeff (-k) = conj (f.coeff k)

theorem isRealValued_iff_toL2_ae_real (hs : 0 ≤ s) (f : PeriodicSobolev d s) :
    IsRealValued f ↔ ∀ᵐ x : UnitAddTorus (Fin d) ∂volume, (toL2CLM hs f x).im = 0 := by
  constructor
  · intro hr
    let g : TorusL2 d := toL2CLM hs f
    let gconj : TorusL2 d :=
      Complex.conjCLE.toContinuousLinearMap.compLp g
    have hcoeff_eq : ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (⇑gconj) k = UnitAddTorus.mFourierCoeff (⇑g) k := by
      intro k
      calc UnitAddTorus.mFourierCoeff (⇑gconj) k
          = ∫ t, UnitAddTorus.mFourier (-k) t * conj (g t) := by
              unfold UnitAddTorus.mFourierCoeff
              refine integral_congr_ae ?_
              filter_upwards [ContinuousLinearMap.coeFn_compLp
                Complex.conjCLE.toContinuousLinearMap g] with t ht
              change UnitAddTorus.mFourier (-k) t * gconj t = _
              have ht' : gconj t = conj (g t) := by
                simpa [gconj] using ht
              rw [ht']
        _ = ∫ t, conj (UnitAddTorus.mFourier k t * g t) := by
              refine integral_congr_ae (ae_of_all _ fun t => ?_)
              dsimp only
              rw [UnitAddTorus.mFourier_neg, map_mul]
        _ = conj (∫ t, UnitAddTorus.mFourier (-(-k)) t * g t) := by
              rw [neg_neg]
              exact integral_conj
        _ = conj (UnitAddTorus.mFourierCoeff (⇑g) (-k)) := rfl
        _ = conj (f.coeff (-k)) := by rw [mFourierCoeff_toL2CLM]
        _ = f.coeff k := by rw [hr k, starRingEnd_self_apply]
        _ = UnitAddTorus.mFourierCoeff (⇑g) k := (mFourierCoeff_toL2CLM hs f k).symm
    have hg_eq : gconj = g := by
      apply (toL2Equiv d).symm.injective
      apply ext_coeff
      intro k
      simp [coeff_toL2Equiv_symm, hcoeff_eq k]
    filter_upwards [ContinuousLinearMap.coeFn_compLp
      Complex.conjCLE.toContinuousLinearMap g,
      show (⇑gconj : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] (⇑g : UnitAddTorus (Fin d) → ℂ) from
        by rw [hg_eq]] with x hx1 hx2
    have hx1' : gconj x = conj (g x) := by simpa [gconj] using hx1
    have hc : conj (g x) = g x := hx1'.symm.trans hx2
    exact Complex.conj_eq_iff_im.mp hc
  · intro hae k
    let g : TorusL2 d := toL2CLM hs f
    calc f.coeff (-k)
        = UnitAddTorus.mFourierCoeff (⇑g) (-k) := (mFourierCoeff_toL2CLM hs f (-k)).symm
      _ = ∫ t, UnitAddTorus.mFourier k t * g t := by
            simp [UnitAddTorus.mFourierCoeff, smul_eq_mul]
      _ = ∫ t, conj (UnitAddTorus.mFourier (-k) t * g t) := by
            refine integral_congr_ae ?_
            filter_upwards [hae] with t ht
            rw [map_mul, UnitAddTorus.mFourier_neg, starRingEnd_self_apply,
              Complex.conj_eq_iff_im.mpr ht]
      _ = conj (∫ t, UnitAddTorus.mFourier (-k) t * g t) := integral_conj
      _ = conj (UnitAddTorus.mFourierCoeff (⇑g) k) := rfl
      _ = conj (f.coeff k) := by rw [mFourierCoeff_toL2CLM]

end PeriodicSobolev

end

end TruthMines.Core.Analysis.FluidKinetic
