module

public import TruthMines.Results.LatticeSpectralCondition.Reconstruction
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Changing slices for an entire family of observables
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- A time pad b multiplies the spectral measure by λ^b. -/
def padded (ν : Measure SpectralBox) (b : ℕ) : Measure SpectralBox :=
  ν.withDensity fun p => ENNReal.ofReal (p.1.val ^ b)

private theorem continuous_time : Continuous fun p : SpectralBox => p.1.val :=
  continuous_subtype_val.comp continuous_fst

instance (ν : Measure SpectralBox) [IsFiniteMeasure ν] (b : ℕ) :
    IsFiniteMeasure (padded ν b) :=
  isFiniteMeasure_withDensity_ofReal (((continuous_time.pow b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral)

theorem mem_support_padded {ν : Measure SpectralBox} {p : SpectralBox}
    (hp : p ∈ ν.support) (hpos : 0 < p.1.val) (b : ℕ) :
    p ∈ (padded ν b).support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro U hU
  have hm : Measurable (fun y : SpectralBox => ENNReal.ofReal (y.1.val ^ b)) :=
    (continuous_time.pow b).measurable.ennreal_ofReal
  apply pos_of_ne_zero
  intro he
  have hn := (withDensity_apply_eq_zero hm).mp he
  have ho : IsOpen {y : SpectralBox | 0 < y.1.val} := isOpen_lt continuous_const continuous_time
  apply (hp _ (Filter.inter_mem (ho.mem_nhds hpos) hU)).ne'
  refine measure_mono_null ?_ hn
  intro y hy
  exact ⟨(ENNReal.ofReal_pos.mpr (pow_pos hy.1 b)).ne', hy.2⟩

theorem padded_kernel (ν : Measure SpectralBox) [IsFiniteMeasure ν]
    (b n : ℕ) (a : Fin 3 → ℤ) :
    integralFunctional (padded ν b) (kernel n a) = integralFunctional ν (kernel (b+n) a) := by
  have hm : Measurable (fun p : SpectralBox => ENNReal.ofReal (p.1.val ^ b)) :=
    (continuous_time.pow b).measurable.ennreal_ofReal
  rw [integralFunctional_apply, integralFunctional_apply, padded,
    integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  change (ENNReal.ofReal (p.1.val^b)).toReal • kernel n a p = kernel (b+n) a p
  rw [ENNReal.toReal_ofReal (pow_nonneg p.1.property.1 b), Complex.real_smul,
      Complex.ofReal_pow]
  simp only [kernel, ContinuousMap.mul_apply, ContinuousMap.pow_apply, pow_add, mul_assoc]
  rfl

namespace Kernel

variable {ι κ : Type*} {F : Correlation ι} {H : Correlation κ}

/-- Re-centering a fixed observable can cost an arbitrary finite time pad,
but it is independent of both moment orders and of spectator displacements.
The target labels may differ: they are the two insertions in the other
reflection-positive space. -/
def ChangeOfSlice (i : Fin 3) (r : ℕ) (F : Correlation ι) (H : Correlation κ) : Prop :=
  ∀ x : ι, ∃ (b : ℕ) (y z : κ), ∀ (n j : ℕ) (a : Fin 3 → ℤ),
    F x x (b + (n+j)) (erase i a + n • axis i + -(j • axis i)) =
      H y z (r*n) (erase i a + (r*j) • axis i)

theorem ChangeOfSlice.compared (hF : Positive F) (hH : Positive H)
    {i : Fin 3} {r : ℕ} (hc : ChangeOfSlice i r F H)
    {p : SpectralBox} (hp : p ∈ hF.jointSupport) (hs : 0 < p.1.val) :
    ComparedAt hH.jointSupport (mask i) (step i) (lambda^r) (phase i^r) p := by
  have ho : IsOpen {y : SpectralBox | 0 < y.1.val} := isOpen_lt continuous_const continuous_time
  let A := ⋃ x, (hF.spectrumOf x : Measure SpectralBox).support
  have hpa : p ∈ closure ({y : SpectralBox | 0 < y.1.val} ∩ A) :=
    ho.inter_closure ⟨hs, hp⟩
  refine closure_minimal ?_ (comparedAt_closed hH.compact_joint (mask i)
    (step i) (lambda^r) (phase i^r)) hpa
  rintro q ⟨hq, hq'⟩
  obtain ⟨x, hx⟩ := mem_iUnion.mp hq'
  obtain ⟨b, y, z, hxyz⟩ := hc x
  have hh : SameMoments (padded (hF.spectrumOf x : Measure _) b)
      (hH.mixed y z) (mask i) (step i) (lambda^r) (phase i^r) := by
    apply sameMoments_of_steps
    intro n j a
    rw [padded_kernel, integralFunctional_apply, hF.represents x, hH.mixed_kernel, hxyz]
  exact hh.compare hH.compact_joint (hH.mixed_controlled y z) (mem_support_padded hx hq b)

theorem slice_pair (hF : Positive F) (hH : Positive H) {i : Fin 3}
    (hf : ChangeOfSlice i 1 F H) (hr : ChangeOfSlice i 2 H F) :
    SlicePair i hF.jointSupport hH.jointSupport :=
  ⟨hF.compact_joint, hH.compact_joint, fun _ hp hs => by
    simpa using hf.compared hF hH hp hs, fun _ hp hs => hr.compared hH hF hp hs⟩

end Kernel

end TruthMines.LatticeSpectralCondition
