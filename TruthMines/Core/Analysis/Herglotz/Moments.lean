module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupPositiveType
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier moments of finite positive measures on the torus

The native multivariate Fourier monomials separate measures. Positive
measures have positive-type lattice moment functions, using the
existing group positive-type predicate on the multiplicative version
of the additive lattice.
-/

@[expose] public section

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ComplexOrder BigOperators Topology ENNReal
noncomputable section

namespace TruthMines.Core.Analysis.Herglotz

open UnitAddTorus
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {d : Type*} [Fintype d]

/-- Existing group positive type on the additive integer lattice, with Gram entries
`φ (xⱼ - xᵢ)`. The reversed displacement convention gives the transposed Gram matrix
and is equivalent. -/
abbrev IsLatticePositiveType (φ : (d → ℤ) → ℂ) : Prop :=
  IsPositiveType (fun x : Multiplicative (d → ℤ) ↦ φ (Multiplicative.toAdd x))

/-- Fourier–Stieltjes moments with the positive character convention
`χₖ(z) = exp(2πi ∑ⱼ kⱼ zⱼ)`, rather than the negative sign of Fourier coefficients. -/
def latticeMoment (μ : FiniteMeasure (UnitAddTorus d)) (k : d → ℤ) : ℂ :=
  ∫ z, mFourier k z ∂(μ : Measure (UnitAddTorus d))

private theorem continuous_integrable_torus {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus d → E} {μ : Measure (UnitAddTorus d)} [IsFiniteMeasure μ]
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private abbrev torusHaar (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi (fun _ ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))

private theorem integral_fourier_haar (k : ℤ) :
    (∫ z : UnitAddCircle, fourier k z ∂AddCircle.haarAddCircle) =
      if k=0 then (1:ℂ) else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) (0 : ℤ) k
  simp only [ContinuousMap.inner_toLp, ← fourier_neg, ← fourier_add, neg_zero, add_zero] at h
  simpa only [eq_comm] using h.symm

private theorem integral_mFourier (k : d → ℤ) :
    (∫ z, mFourier k z ∂(torusHaar d)) =
      if k=0 then 1 else 0 := by
  classical
  unfold torusHaar mFourier
  simp only [ContinuousMap.coe_mk]
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_haar]
  by_cases hk : k=0
  · simp [hk]
  · rw [ite_eq_right hk]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private def integrateCLM (μ : FiniteMeasure (UnitAddTorus d)) :
    C(UnitAddTorus d, ℂ) →L[ℂ] ℂ :=
  (MeasureTheory.L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 (μ : Measure (UnitAddTorus d)) ℂ)

private theorem integrateCLM_apply (μ : FiniteMeasure (UnitAddTorus d)) (f : C(UnitAddTorus d, ℂ)) :
    integrateCLM μ f = ∫ z, f z ∂(μ : Measure (UnitAddTorus d)) := by
  rw [integrateCLM, ContinuousLinearMap.comp_apply, ← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp _ _)

/-- Equality of all native lattice Fourier moments forces equality of
the finite Borel measures, by the dense span of the characters. -/
theorem latticeMoment_injective : Function.Injective (latticeMoment (d := d)) := by
  intro μ ν h
  let L := integrateCLM μ - integrateCLM ν
  have hspan : Submodule.span ℂ (Set.range (mFourier (d := d))) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change integrateCLM μ (mFourier k)-integrateCLM ν (mFourier k)=0
    rw [integrateCLM_apply,integrateCLM_apply]
    exact sub_eq_zero.mpr (congrFun h k)
  have htop := Submodule.topologicalClosure_minimal _ hspan L.isClosed_ker
  rw [span_mFourier_closure_eq_top] at htop
  have heq (f : C(UnitAddTorus d, ℂ)) :
      (∫ z, f z ∂(μ : Measure (UnitAddTorus d))) = ∫ z, f z ∂(ν : Measure (UnitAddTorus d)) := by
    have hh := htop (show f ∈ (⊤ : Submodule ℂ C(UnitAddTorus d, ℂ)) from trivial)
    change integrateCLM μ f-integrateCLM ν f=0 at hh
    rw [integrateCLM_apply,integrateCLM_apply] at hh
    exact sub_eq_zero.mp hh
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let fc : C(UnitAddTorus d, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hh := heq fc
  change (∫ z, (f z:ℂ) ∂(μ : Measure (UnitAddTorus d))) = ∫ z, (f z:ℂ) ∂(ν : Measure (UnitAddTorus d)) at hh
  rw [integral_complex_ofReal,integral_complex_ofReal] at hh
  exact Complex.ofReal_injective hh

private theorem latticeMoment_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → FiniteMeasure (UnitAddTorus d)} {μ : FiniteMeasure (UnitAddTorus d)}
    (h : Tendsto μs l (𝓝 μ)) (k : d → ℤ) :
    Tendsto (fun i ↦ latticeMoment (μs i) k) l (𝓝 (latticeMoment μ k)) := by
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (ContinuousMap.equivBoundedOfCompact (UnitAddTorus d) ℂ (mFourier k))

/-- Every finite positive torus measure has a positive-type lattice
Fourier–Stieltjes transform. -/
theorem latticeMoment_positiveType (μ : FiniteMeasure (UnitAddTorus d)) :
    IsLatticePositiveType (latticeMoment μ) := by
  classical
  intro n xs
  let X : Fin n → d → ℤ := fun i ↦ Multiplicative.toAdd (xs i)
  change Matrix.PosSemidef (fun i j ↦ latticeMoment μ (-X i+X j))
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    change star (latticeMoment μ (-X j+X i)) = latticeMoment μ (-X i+X j)
    unfold latticeMoment
    change (starRingEnd ℂ) (∫ z, mFourier (-X j+X i) z ∂(μ : Measure (UnitAddTorus d))) = _
    rw [← integral_conj]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      simp only [mFourier_add, mFourier_neg, map_mul, starRingEnd_apply, star_star]
      ring
  · intro c
    let f (z : UnitAddTorus d) : ℂ := ∑ i, c i*mFourier (X i) z
    change 0 ≤ ∑ i, star (c i)*(∑ j, latticeMoment μ (-X i+X j)*c j)
    simp only [Finset.mul_sum]
    have he (i j : Fin n) :
        star (c i)*(latticeMoment μ (-X i+X j)*c j) =
          ∫ z, star (c i)*(mFourier (-X i+X j) z*c j) ∂(μ : Measure (UnitAddTorus d)) := by
      rw [integral_const_mul,integral_mul_const,latticeMoment]
    simp_rw [he]
    have hinner (i : Fin n) :
        (∑ j : Fin n, ∫ z, star (c i)*(mFourier (-X i+X j) z*c j)
          ∂(μ : Measure (UnitAddTorus d))) =
          ∫ z, (∑ j : Fin n, star (c i)*(mFourier (-X i+X j) z*c j))
            ∂(μ : Measure (UnitAddTorus d)) := by
      rw [integral_finsetSum]
      intro j _
      exact continuous_integrable_torus (by fun_prop)
    simp_rw [hinner]
    rw [← integral_finsetSum]
    · have hpt (z : UnitAddTorus d) :
          (∑ i : Fin n, ∑ j : Fin n, star (c i)*(mFourier (-X i+X j) z*c j)) =
            ((Complex.normSq (f z) : ℝ) : ℂ) := by
        rw [← Complex.mul_conj, mul_comm]
        unfold f
        rw [map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [mFourier_add, mFourier_neg, map_mul, starRingEnd_apply]
        ring
      simp_rw [hpt]
      rw [integral_complex_ofReal]
      exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ Complex.normSq_nonneg _)
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact continuous_integrable_torus (by fun_prop)

end TruthMines.Core.Analysis.Herglotz
