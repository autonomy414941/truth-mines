module

public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleCoefficientAlgebra
public import Mathlib.RepresentationTheory.Invariants

/-!
# The actual vertex tensor representation of a finite graph

An edge has a target slot and a source slot, even when it is a loop.
Putting the original representation at the target and its conjugate
at the source is the coordinate form of the inverse-pullback action
on coefficient tensors in the Wilson orientation.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Matrix BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

open RepCoeff

variable {E V G : Type*} [Group G] [TopologicalSpace G]

abbrev VertexIncidence (s t : E → V) (v : V) :=
  {e : E // t e = v} ⊕ {e : E // s e = v}

def incidenceEdge {s t : E → V} {v : V} (p : VertexIncidence s t v) : E :=
  p.elim Subtype.val Subtype.val

abbrev VertexSlot (a : E → IrrepClass G) (s t : E → V) (v : V) :=
  ∀ p : VertexIncidence s t v, Fin (a (incidenceEdge p)).dimension

def endpointSlotEquiv (a : E → IrrepClass G) (s t : E → V) :
    GraphIndex a ≃ (∀ v : V, VertexSlot a s t v) where
  toFun p v := fun
    | .inl e => (p e.1).2
    | .inr e => (p e.1).1
  invFun p e := (p (s e) (.inr ⟨e, rfl⟩), p (t e) (.inl ⟨e, rfl⟩))
  left_inv p := by
    funext e
    rfl
  right_inv p := by
    funext v i
    rcases i with ⟨e, he⟩ | ⟨e, he⟩
    · cases he
      rfl
    · cases he
      rfl

section Matrices

variable [Fintype E] [DecidableEq E] [DecidableEq V]
variable (a : E → IrrepClass G) (s t : E → V) (v : V)

def incidenceMatrixRep (p : VertexIncidence s t v) :
    G →* Matrix.unitaryGroup (Fin (a (incidenceEdge p)).dimension) ℂ :=
  match p with
  | .inl e => (a e.1).representative.matrices
  | .inr e => conjugateMatrixRep (a e.1).representative.matrices

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem continuous_incidenceMatrixRep (p : VertexIncidence s t v) :
    Continuous (incidenceMatrixRep a s t v p) := by
  cases p with
  | inl e => exact (a e.1).representative.continuous_matrices
  | inr e => exact conjugateMatrixRep_continuous _ (a e.1).representative.continuous_matrices

def vertexTensorMatrix (g : G) : Matrix (VertexSlot a s t v) (VertexSlot a s t v) ℂ :=
  fun p q => ∏ j : VertexIncidence s t v,
    ((incidenceMatrixRep a s t v j) g).1 (p j) (q j)

omit [DecidableEq E] in
theorem vertexTensorMatrix_one : vertexTensorMatrix a s t v (1 : G) = 1 := by
  classical
  ext p q
  simp only [vertexTensorMatrix, map_one, Submonoid.coe_one, Matrix.one_apply]
  by_cases h : p = q
  · subst q
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem vertexTensorMatrix_mul (g h : G) :
    vertexTensorMatrix a s t v (g*h) = vertexTensorMatrix a s t v g * vertexTensorMatrix a s t v h := by
  classical
  ext p q
  simp only [vertexTensorMatrix, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq E] in
theorem vertexTensorMatrix_conjTranspose (g : G) :
    (vertexTensorMatrix a s t v g).conjTranspose = vertexTensorMatrix a s t v g⁻¹ := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, vertexTensorMatrix, star_prod, map_inv]
  apply Finset.prod_congr rfl
  intro j _
  rfl

def vertexTensorRep : G →* Matrix.unitaryGroup (VertexSlot a s t v) ℂ where
  toFun g := ⟨vertexTensorMatrix a s t v g, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, vertexTensorMatrix_conjTranspose,
      ← vertexTensorMatrix_mul, inv_mul_cancel, vertexTensorMatrix_one]⟩
  map_one' := Subtype.ext (vertexTensorMatrix_one a s t v)
  map_mul' g h := Subtype.ext (vertexTensorMatrix_mul a s t v g h)

theorem continuous_vertexTensorRep : Continuous (vertexTensorRep a s t v) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun p => continuous_pi fun q => ?_
  change Continuous fun g : G => ∏ j : VertexIncidence s t v,
    ((incidenceMatrixRep a s t v j) g).1 (p j) (q j)
  apply continuous_finsetProd _ fun j _ => ?_
  have hM : Continuous (fun g : G => ((incidenceMatrixRep a s t v j) g).1) :=
    continuous_subtype_val.comp (continuous_incidenceMatrixRep a s t v j)
  have hRow : Continuous (fun g : G => ((incidenceMatrixRep a s t v j) g).1 (p j)) :=
    (continuous_apply (p j)).comp hM
  exact (continuous_apply (q j)).comp hRow

abbrev vertexInvariantSpace :
    Submodule ℂ (EuclideanSpace ℂ (VertexSlot a s t v)) :=
  (euclideanMatrixRep (vertexTensorRep a s t v)).invariants

theorem mem_vertexInvariantSpace {x : EuclideanSpace ℂ (VertexSlot a s t v)} :
    x ∈ vertexInvariantSpace a s t v ↔
      ∀ g : G, (euclideanMatrixRep (vertexTensorRep a s t v)) g x = x :=
  Representation.mem_invariants _ x

theorem vertexTensorRep_apply_pointwise (g : G)
    (x : EuclideanSpace ℂ (VertexSlot a s t v)) (q : VertexSlot a s t v) :
    ((euclideanMatrixRep (vertexTensorRep a s t v)) g x) q =
      ∑ p, vertexTensorMatrix a s t v g q p * x p := by
  rfl

section Average
variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]

/-- Average the inverse-pullback tensor action over this vertex. -/
def vertexTensorAverage (x : EuclideanSpace ℂ (VertexSlot a s t v)) :
    EuclideanSpace ℂ (VertexSlot a s t v) :=
  ∫ g : G, (euclideanMatrixRep (vertexTensorRep a s t v)) g⁻¹ x ∂μ

omit [SecondCountableTopology G] [Measure.IsMulRightInvariant μ] in
private theorem integrable_vertexTensorOrbit (x : EuclideanSpace ℂ (VertexSlot a s t v)) :
    Integrable (fun g : G => (euclideanMatrixRep (vertexTensorRep a s t v)) g⁻¹ x) μ := by
  have h := euclideanMatrixRep_continuousOrbits (vertexTensorRep a s t v)
    (continuous_vertexTensorRep a s t v) x
  exact (h.comp continuous_inv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology G] in
theorem vertexTensorAverage_mem (x : EuclideanSpace ℂ (VertexSlot a s t v)) :
    vertexTensorAverage a s t v μ x ∈ vertexInvariantSpace a s t v := by
  rw [mem_vertexInvariantSpace]
  intro h
  let R := euclideanMatrixRep (vertexTensorRep a s t v)
  let L := (R h).toContinuousLinearMap
  calc
    _ = L (∫ g : G, R g⁻¹ x ∂μ) := rfl
    _ = ∫ g : G, R h (R g⁻¹ x) ∂μ :=
      (L.integral_comp_comm (integrable_vertexTensorOrbit a s t v μ x)).symm
    _ = ∫ g : G, R (g*h⁻¹)⁻¹ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with g
      simp only [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
    _ = _ := by
      let e := MeasurableEquiv.mulRight h⁻¹
      have he : MeasurePreserving e μ μ := measurePreserving_mul_right μ h⁻¹
      exact he.integral_comp' (fun g : G => R g⁻¹ x)

omit [SecondCountableTopology G] [μ.IsMulRightInvariant] in
theorem vertexTensorAverage_apply (x : EuclideanSpace ℂ (VertexSlot a s t v))
    (q : VertexSlot a s t v) :
    (vertexTensorAverage a s t v μ x) q =
      ∫ g : G, ((euclideanMatrixRep (vertexTensorRep a s t v)) g⁻¹ x) q ∂μ := by
  let ev : (VertexSlot a s t v → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj q
  let L := (ev.comp (WithLp.linearEquiv 2 ℂ (VertexSlot a s t v → ℂ)).toLinearMap).toContinuousLinearMap
  let R := euclideanMatrixRep (vertexTensorRep a s t v)
  calc
    _ = L (∫ g : G, R g⁻¹ x ∂μ) := rfl
    _ = _ := (L.integral_comp_comm (integrable_vertexTensorOrbit a s t v μ x)).symm

end Average
end Matrices
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
