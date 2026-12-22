module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphVertexAction

/-!
# Spin tensors and vertex averaging

The product of local tensor coordinates is synthesized in the original
graph Fourier coefficients. The formula intertwines the gauge action,
and independent vertex Haar integrations average each local tensor.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Group G] [TopologicalSpace G]
variable (a : E → IrrepClass G) (s t : E → V)

def tensorWeight (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v)) (p : GraphIndex a) : ℂ :=
  ∏ v, X v (endpointSlotEquiv a s t p v)

def spinTensorObservable (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v)) : C(E → G, ℂ) :=
  ∑ p : GraphIndex a, tensorWeight a s t X p • graphCoefficient a p

omit [DecidableEq V] in
theorem spinTensorObservable_apply (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v)) (u : E → G) :
    spinTensorObservable a s t X u =
      ∑ p : GraphIndex a, tensorWeight a s t X p * graphCoefficient a p u := by
  simp only [spinTensorObservable, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

private theorem tensorWeight_afterVertexAction (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (g : V → G) (q : GraphIndex a) :
    tensorWeight a s t
      (fun v => (euclideanMatrixRep (vertexTensorRep a s t v)) ((g v)⁻¹) (X v)) q =
      ∑ p : GraphIndex a, tensorWeight a s t X p *
        ∏ v, vertexTensorMatrix a s t v ((g v)⁻¹)
          (endpointSlotEquiv a s t q v) (endpointSlotEquiv a s t p v) := by
  classical
  simp only [tensorWeight, vertexTensorRep_apply_pointwise]
  rw [Fintype.prod_sum]
  let S := endpointSlotEquiv a s t
  calc
    _ = ∑ p : GraphIndex a,
        ∏ v, vertexTensorMatrix a s t v ((g v)⁻¹) (S q v) (S p v) * X v (S p v) :=
      (S.sum_comp fun r => ∏ v, vertexTensorMatrix a s t v ((g v)⁻¹) (S q v) (r v) * X v (r v)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.prod_mul_distrib, mul_comm]

theorem spinTensorObservable_apply_edgeAction (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (g : V → G) (u : E → G) :
    spinTensorObservable a s t X (edgeAction s t g u) =
      spinTensorObservable a s t
        (fun v => (euclideanMatrixRep (vertexTensorRep a s t v)) ((g v)⁻¹) (X v)) u := by
  classical
  simp only [spinTensorObservable_apply, graphCoefficient_apply_edgeAction, Finset.mul_sum,
    tensorWeight_afterVertexAction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem spinTensorObservable_invariant (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (hX : ∀ v, X v ∈ vertexInvariantSpace a s t v) (g : V → G) (u : E → G) :
    spinTensorObservable a s t X (edgeAction s t g u) = spinTensorObservable a s t X u := by
  rw [spinTensorObservable_apply_edgeAction]
  have h : (fun v => (euclideanMatrixRep (vertexTensorRep a s t v)) ((g v)⁻¹) (X v)) = X :=
    funext fun v => (mem_vertexInvariantSpace a s t v).1 (hX v) ((g v)⁻¹)
  rw [h]

private theorem spinTensorObservable_pure_basis (p : GraphIndex a) :
    spinTensorObservable a s t
      (fun v => EuclideanSpace.basisFun (VertexSlot a s t v) ℂ (endpointSlotEquiv a s t p v)) =
      graphCoefficient a p := by
  classical
  ext u
  rw [spinTensorObservable_apply, Finset.sum_eq_single p]
  · simp [tensorWeight, EuclideanSpace.basisFun_apply]
  · intro q _ hqp
    have h : endpointSlotEquiv a s t q ≠ endpointSlotEquiv a s t p :=
      fun h' => hqp ((endpointSlotEquiv a s t).injective h')
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    have h0 : tensorWeight a s t
        (fun v => EuclideanSpace.basisFun (VertexSlot a s t v) ℂ (endpointSlotEquiv a s t p v)) q =
        0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [hv]
    rw [h0, zero_mul]
  · simp

section Haar

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]

def spinTensorL2 (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (hX : ∀ v, X v ∈ vertexInvariantSpace a s t v) :
    graphGaugeFixed μ s t :=
  ⟨graphToL2 μ (spinTensorObservable a s t X), by
    rw [mem_graphGaugeFixed]
    intro g
    rw [edgePullL2_toL2]
    congr 1
    exact ContinuousMap.ext (spinTensorObservable_invariant a s t X hX g)⟩

set_option maxHeartbeats 800000 in
omit [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] in
theorem vertexAverage_spinTensorObservable (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v)) :
    vertexAverage μ s t (spinTensorObservable a s t X) =
      spinTensorObservable a s t (fun v => vertexTensorAverage a s t v μ (X v)) := by
  classical
  ext u
  rw [vertexAverage_apply]
  simp_rw [spinTensorObservable_apply_edgeAction, spinTensorObservable_apply, tensorWeight]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_mul_const]
    congr 1
    let f (v : V) (g : G) :=
      ((euclideanMatrixRep (vertexTensorRep a s t v)) g⁻¹ (X v)) (endpointSlotEquiv a s t p v)
    change (∫ g : V → G, ∏ v, f v (g v) ∂Measure.pi (fun _ : V => μ)) = _
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_congr rfl
    intro v _
    exact (vertexTensorAverage_apply a s t v μ (X v) (endpointSlotEquiv a s t p v)).symm
  · intro p _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd _ fun v _ => ?_
    let J := VertexSlot a s t v
    let q := endpointSlotEquiv a s t p v
    let ev : (J → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj q
    let L := (ev.comp (WithLp.linearEquiv 2 ℂ (J → ℂ)).toLinearMap).toContinuousLinearMap
    have h := (euclideanMatrixRep_continuousOrbits (vertexTensorRep a s t v)
      (continuous_vertexTensorRep a s t v) (X v)).comp continuous_inv
    exact L.continuous.comp (h.comp (continuous_apply v))

theorem projected_graphCoefficient_eq_spinTensorL2 (p : GraphIndex a) :
    (graphGaugeFixed μ s t).orthogonalProjectionOnto (graphToL2 μ (graphCoefficient a p)) =
      spinTensorL2 a s t μ
        (fun v => vertexTensorAverage a s t v μ
          (EuclideanSpace.basisFun (VertexSlot a s t v) ℂ (endpointSlotEquiv a s t p v)))
        (fun v => vertexTensorAverage_mem a s t v μ _) := by
  apply Subtype.ext
  change (graphGaugeFixed μ s t).starProjection (graphToL2 μ (graphCoefficient a p)) =
    graphToL2 μ (spinTensorObservable a s t _)
  rw [vertexAverage_eq_graphProjection, ← spinTensorObservable_pure_basis a s t p,
    vertexAverage_spinTensorObservable]

end Haar
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
