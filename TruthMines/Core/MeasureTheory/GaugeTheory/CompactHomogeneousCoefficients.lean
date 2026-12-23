module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarRepresentationTrace
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGroupConvolutionAction
public import Mathlib.RepresentationTheory.Invariants

/-!
# Averaging matrix coefficients over a closed subgroup

The subgroup-fixed space is Mathlib's invariant submodule of the
restricted Core irreducible representation. Haar averaging produces
actual continuous functions on the left coset space and sends each
ambient coefficient to the coefficient of an averaged vector.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal Topology ComplexConjugate

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous

open TruthMines.Core.MeasureTheory.InverseCoset

open CompactGraph

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G)

abbrev subgroupFixed (a : IrrepClass G) : Submodule ℂ (IrrepCarrier a) :=
  Representation.invariants ((euclideanMatrixRep a.representative.matrices).comp H.subtype)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepAction_apply_mul (a : IrrepClass G) (x y : G) (w : IrrepCarrier a) :
    irrepActionCLM a (x * y) w = irrepActionCLM a x (irrepActionCLM a y w) := by
  change (euclideanMatrixRep a.representative.matrices) (x * y) w = _
  rw [map_mul]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepAction_inner (a : IrrepClass G) (x : G) (v w : IrrepCarrier a) :
    ⟪irrepActionCLM a x v, irrepActionCLM a x w⟫_ℂ = ⟪v, w⟫_ℂ :=
  euclideanMatrixRep_preservesInner a.representative.matrices x v w

def fixedCoefficient (a : IrrepClass G) (u : subgroupFixed H a) (v : IrrepCarrier a) :
    C(G ⧸ H, ℂ) where
  toFun := Quotient.lift (fun x : G => ⟪(u : IrrepCarrier a), irrepActionCLM a x⁻¹ v⟫_ℂ)
    (by
      intro x y hxy
      let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
      have hy : y = x * (h : G) := by simp [h]
      have hfix : irrepActionCLM a ((h⁻¹ : H) : G) u = u := u.property h⁻¹
      rw [hy, mul_inv_rev, irrepAction_apply_mul]
      change _ = ⟪(u : IrrepCarrier a), irrepActionCLM a ((h⁻¹ : H) : G) _⟫_ℂ
      have he := irrepAction_inner a ((h⁻¹ : H) : G) u (irrepActionCLM a x⁻¹ v)
      rw [hfix] at he
      exact he.symm)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (continuous_const.inner ((ContinuousLinearMap.apply ℂ (IrrepCarrier a) v).continuous.comp
      ((continuous_irrepActionCLM a).comp continuous_inv)))

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem fixedCoefficient_inverseCoset (a : IrrepClass G) (u : subgroupFixed H a) (v : IrrepCarrier a)
    (g : G) :
    fixedCoefficient H a u v (inverseCoset H g) = ⟪(u : IrrepCarrier a), irrepActionCLM a g v⟫_ℂ := by
  change ⟪(u : IrrepCarrier a), irrepActionCLM a (g⁻¹)⁻¹ v⟫_ℂ = _
  rw [inv_inv]

section Average

variable [IsClosed (H : Set G)]

private local instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (inferInstance : IsClosed (H : Set G)).isCompact

/-- The subgroup's Haar measure normalized to mass one. -/
def subgroupHaar : Measure H := by
  letI : CompactSpace H :=
    isCompact_iff_compactSpace.mp (inferInstance : IsClosed (H : Set G)).isCompact
  exact Measure.haarMeasure
    (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts H)

instance : IsProbabilityMeasure (subgroupHaar H) :=
  ⟨Measure.haarMeasure_self⟩

instance : Measure.IsMulLeftInvariant (subgroupHaar H) :=
  inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure _))

theorem integrable_vectorTranslate (a : IrrepClass G) (v : IrrepCarrier a) :
    Integrable (fun h : H => irrepActionCLM a (h : G) v) (subgroupHaar H) :=
  ((ContinuousLinearMap.apply ℂ (IrrepCarrier a) v).continuous.comp
    ((continuous_irrepActionCLM a).comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The existing Core Haar projector applied to the restriction of the irreducible. -/
def averageVector (a : IrrepClass G) (v : IrrepCarrier a) : subgroupFixed H a := by
  letI : CompactSpace H :=
    isCompact_iff_compactSpace.mp (inferInstance : IsClosed (H : Set G)).isCompact
  letI : Measure.IsMulRightInvariant (subgroupHaar H) :=
    compactProbability_isMulRightInvariant (subgroupHaar H)
  let R : Representation ℂ H (IrrepCarrier a) :=
    (euclideanMatrixRep a.representative.matrices).comp H.subtype
  let hR (x : IrrepCarrier a) : Continuous (fun h : H => R h x) :=
    (euclideanMatrixRep_continuousOrbits a.representative.matrices
      a.representative.continuous_matrices x).comp continuous_subtype_val
  exact ⟨HaarRepresentation.haarRepAverage R (subgroupHaar H) v,
    HaarRepresentation.haarRepAverage_mem R (subgroupHaar H) hR v⟩

/-- The projector agrees with the direct, rather than inverse, Haar average. -/
theorem averageVector_apply (a : IrrepClass G) (v : IrrepCarrier a) :
    (averageVector H a v : IrrepCarrier a) =
      ∫ h : H, irrepActionCLM a (h : G) v ∂subgroupHaar H := by
  let R : Representation ℂ H (IrrepCarrier a) :=
    (euclideanMatrixRep a.representative.matrices).comp H.subtype
  let hR (x : IrrepCarrier a) : Continuous (fun h : H => R h x) :=
    (euclideanMatrixRep_continuousOrbits a.representative.matrices
      a.representative.continuous_matrices x).comp continuous_subtype_val
  have : (subgroupHaar H).IsInvInvariant := compactHaarInvInvariant (subgroupHaar H)
  change HaarRepresentation.haarRepAverage R (subgroupHaar H) v = _
  rw [HaarRepresentation.haarRepAverage_apply R (subgroupHaar H) hR]
  exact integral_inv_eq_self (fun h : H => irrepActionCLM a (h : G) v) (subgroupHaar H)

def subgroupTranslate (f : C(G, ℂ)) : C(H, C(G, ℂ)) :=
  ContinuousMap.curry ⟨fun p : H × G => f ((p.1 : G)⁻¹ * p.2),
    f.continuous.comp (((continuous_subtype_val.comp continuous_fst).inv).mul continuous_snd)⟩

theorem integrable_subgroupTranslate (f : C(G, ℂ)) :
    Integrable (subgroupTranslate H f) (subgroupHaar H) :=
  (subgroupTranslate H f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def subgroupAverage (f : C(G, ℂ)) : C(G, ℂ) :=
  ∫ h : H, subgroupTranslate H f h ∂subgroupHaar H

theorem subgroupAverage_apply (f : C(G, ℂ)) (x : G) :
    subgroupAverage H f x = ∫ h : H, f ((h : G)⁻¹ * x) ∂subgroupHaar H := by
  let L : C(G, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  show L (∫ h : H, subgroupTranslate H f h ∂subgroupHaar H) = _
  rw [← L.integral_comp_comm (integrable_subgroupTranslate H f)]
  rfl

theorem subgroupAverage_fixed (f : C(G, ℂ)) (k : H) (x : G) :
    subgroupAverage H f ((k : G) * x) = subgroupAverage H f x := by
  rw [subgroupAverage_apply, subgroupAverage_apply]
  let A (h : H) := f ((h : G)⁻¹ * ((k : G) * x))
  calc
    (∫ h, A h ∂subgroupHaar H) = ∫ h : H, A (k * h) ∂subgroupHaar H :=
      (integral_mul_left_eq_self A k).symm
    _ = _ := integral_congr_ae (.of_forall (fun h => by simp [A, mul_inv_rev, mul_assoc]))

def descendInverseCoset (f : C(G, ℂ)) (hf : ∀ (k : H) (x : G), f ((k : G) * x) = f x) :
    C(G ⧸ H, ℂ) where
  toFun := Quotient.lift (fun x : G => f x⁻¹) (by
    intro x y hxy
    let h : H := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩
    have hy : y = x * (h : G) := by simp [h]
    rw [hy, mul_inv_rev]
    exact (hf h⁻¹ x⁻¹).symm)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (f.continuous.comp continuous_inv)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsClosed (H : Set G)] in
theorem descendInverseCoset_apply (f : C(G, ℂ)) (hf : ∀ (k : H) (x : G), f ((k : G) * x) = f x)
    (x : G) : descendInverseCoset H f hf (inverseCoset H x) = f x := by
  change f (x⁻¹)⁻¹ = f x
  rw [inv_inv]

end Average

section Projection

variable [IsClosed (H : Set G)]
private local instance : CompactSpace H :=
  isCompact_iff_compactSpace.mp (inferInstance : IsClosed (H : Set G)).isCompact

def cosetAverageFn (f : C(G, ℂ)) : C(G ⧸ H, ℂ) :=
  descendInverseCoset H (subgroupAverage H f) (subgroupAverage_fixed H f)

theorem cosetAverageFn_apply (f : C(G, ℂ)) (x : G) :
    cosetAverageFn H f (inverseCoset H x) = ∫ h : H, f ((h : G)⁻¹ * x) ∂subgroupHaar H := by
  rw [cosetAverageFn, descendInverseCoset_apply, subgroupAverage_apply]

theorem integrable_pullAlongSubgroup (f : C(G, ℂ)) (x : G) :
    Integrable (fun h : H => f ((h : G)⁻¹ * x)) (subgroupHaar H) :=
  (f.continuous.comp ((continuous_subtype_val.inv).mul continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def cosetAverage : C(G, ℂ) →L[ℂ] C(G ⧸ H, ℂ) :=
  LinearMap.mkContinuous
    { toFun := cosetAverageFn H
      map_add' := by
        intro f₁ f₂
        ext y
        obtain ⟨x, rfl⟩ := inverseCoset_surj H y
        simp only [ContinuousMap.add_apply, cosetAverageFn_apply]
        exact integral_add (integrable_pullAlongSubgroup H f₁ x) (integrable_pullAlongSubgroup H f₂ x)
      map_smul' := by
        intro c f
        ext y
        obtain ⟨x, rfl⟩ := inverseCoset_surj H y
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, cosetAverageFn_apply, integral_smul] }
    1 (fun f => by
      rw [one_mul]
      refine (ContinuousMap.norm_le (cosetAverageFn H f) (norm_nonneg f)).2 (fun y => ?_)
      obtain ⟨x, rfl⟩ := inverseCoset_surj H y
      rw [cosetAverageFn_apply]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        _ ≤ ∫ _ : H, ‖f‖ ∂subgroupHaar H := integral_mono
          (integrable_pullAlongSubgroup H f x).norm (integrable_const _) (fun _ => f.norm_coe_le_norm _)
        _ = ‖f‖ := by simp)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsClosed (H : Set G)] in
theorem inverseCoset_subgroup_mul (h : H) (x : G) :
    inverseCoset H ((h : G)⁻¹ * x) = inverseCoset H x := by
  change QuotientGroup.mk (((h : G)⁻¹ * x)⁻¹) = QuotientGroup.mk x⁻¹
  have hq : (((h : G)⁻¹ * x)⁻¹)⁻¹ * x⁻¹ ∈ H := by
    rw [inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    exact H.inv_mem h.property
  exact Quotient.sound (QuotientGroup.leftRel_apply.mpr hq)

theorem cosetAverage_surjective : Function.Surjective (cosetAverage H) := by
  intro F
  refine ⟨F.comp ⟨inverseCoset H, continuous_inverseCoset H⟩, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := inverseCoset_surj H y
  change cosetAverageFn H (F.comp ⟨inverseCoset H, continuous_inverseCoset H⟩) (inverseCoset H x) = _
  rw [cosetAverageFn_apply]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, inverseCoset_subgroup_mul, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepAction_apply_one (a : IrrepClass G) (v : IrrepCarrier a) :
    irrepActionCLM a 1 v = v := by
  change (euclideanMatrixRep a.representative.matrices) 1 v = _
  rw [map_one]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem irrepAction_inner_inv (a : IrrepClass G) (g : G) (v w : IrrepCarrier a) :
    ⟪v, irrepActionCLM a g⁻¹ w⟫_ℂ = ⟪irrepActionCLM a g v, w⟫_ℂ := by
  rw [← irrepAction_inner a g v (irrepActionCLM a g⁻¹ w), ← irrepAction_apply_mul,
    mul_inv_cancel, irrepAction_apply_one]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem normalizedCoefficient_inner (a : IrrepClass G) (i j : Fin a.dimension) (x : G) :
    normalizedCoefficient a i j x = irrepCoefficientScale a *
      ⟪EuclideanSpace.basisFun (Fin a.dimension) ℂ i,
        irrepActionCLM a x (EuclideanSpace.basisFun (Fin a.dimension) ℂ j)⟫_ℂ := by
  rw [normalizedCoefficient_apply, ← OrthonormalBasis.repr_apply_apply]
  change irrepCoefficientScale a * _ = irrepCoefficientScale a *
    irrepActionCLM a x (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) i
  simp [irrepActionCLM_apply_coordinates, EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']

def normalizedFixedCoefficient (a : IrrepClass G) (u : subgroupFixed H a) (v : IrrepCarrier a) :
    C(G ⧸ H, ℂ) := irrepCoefficientScale a • fixedCoefficient H a u v

theorem cosetAverage_normalizedCoefficient (a : IrrepClass G) (i j : Fin a.dimension) :
    cosetAverage H (normalizedCoefficient a i j) = normalizedFixedCoefficient H a
      (averageVector H a (EuclideanSpace.basisFun (Fin a.dimension) ℂ i))
      (EuclideanSpace.basisFun (Fin a.dimension) ℂ j) := by
  ext y
  obtain ⟨x, rfl⟩ := inverseCoset_surj H y
  let e := EuclideanSpace.basisFun (Fin a.dimension) ℂ
  change cosetAverageFn H (normalizedCoefficient a i j) (inverseCoset H x) =
    irrepCoefficientScale a * fixedCoefficient H a (averageVector H a (e i)) (e j) (inverseCoset H x)
  rw [cosetAverageFn_apply, fixedCoefficient_inverseCoset]
  simp_rw [normalizedCoefficient_inner, irrepAction_apply_mul, irrepAction_inner_inv]
  rw [integral_const_mul]
  congr 1
  have hi := congrArg (fun z : ℂ => conj z)
    (integral_inner (integrable_vectorTranslate H a (e i)) (irrepActionCLM a x (e j)))
  rw [← integral_conj] at hi
  simpa only [inner_conj_symm, e, averageVector_apply] using hi

end Projection

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic.Homogeneous
