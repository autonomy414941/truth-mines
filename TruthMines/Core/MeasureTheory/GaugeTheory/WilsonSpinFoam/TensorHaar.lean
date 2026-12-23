module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphVertexTensor
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Haar integration on tensor-product intertwiner spaces

Tensoring a link representation with a Wilson-line representation inserts the
observable before, not after, orthogonal projection onto the invariants.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Kronecker BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {G I J : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The two factors are acted on by the same group element (diagonal action). -/
def tensorUnitaryRep (ρ : G →* Matrix.unitaryGroup I ℂ) (σ : G →* Matrix.unitaryGroup J ℂ) :
    G →* Matrix.unitaryGroup (I × J) ℂ where
  toFun g := ⟨(ρ g).1 ⊗ₖ (σ g).1, Matrix.kronecker_mem_unitary (ρ g).2 (σ g).2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [Matrix.mul_kronecker_mul])

theorem continuous_tensorUnitaryRep [TopologicalSpace G] (ρ : G →* Matrix.unitaryGroup I ℂ)
    (σ : G →* Matrix.unitaryGroup J ℂ) (hρ : Continuous ρ) (hσ : Continuous σ) :
    Continuous (tensorUnitaryRep ρ σ) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun p => continuous_pi fun q => ?_
  exact (finiteMatrixEntry ρ hρ p.1 q.1).continuous.mul (finiteMatrixEntry σ hσ p.2 q.2).continuous

/-- Rank-one expansion of a subspace projector in the actual Euclidean coordinates. -/
theorem projectionEntry_eq_basis {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (Z : Submodule ℂ (EuclideanSpace ℂ I)) (B : OrthonormalBasis K ℂ Z) (i j : I) :
    (Z.starProjection (EuclideanSpace.basisFun I ℂ j)) i =
      ∑ k, (B k).1 i * star ((B k).1 j) := by
  let v := EuclideanSpace.basisFun I ℂ j
  let ev : EuclideanSpace ℂ I →ₗ[ℂ] ℂ :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap
  change ev (Z.starProjection v) = _
  rw [B.starProjection_eq_sum_rankOne]
  simp only [sum_apply, map_sum]
  apply Finset.sum_congr rfl fun k _ => ?_
  change ev (⟪(B k).1, v⟫_ℂ • (B k).1) = _
  rw [map_smul]
  change ⟪(B k).1, v⟫_ℂ * (B k).1 i = _
  simp [v, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, mul_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (μ : Measure G)
  [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]

include hρ

/-- For every unitary representation the inverse Haar average is the orthogonal projector. -/
theorem matrixRep_starProjection (x : EuclideanSpace ℂ I) :
    (euclideanMatrixRep ρ).invariants.starProjection x = ∫ g : G, euclideanMatrixRep ρ g⁻¹ x ∂μ := by
  let R := euclideanMatrixRep ρ
  let hR := euclideanMatrixRep_continuousOrbits ρ hρ
  apply R.invariants.eq_starProjection_of_mem_of_inner_eq_zero
  · have h := CompactHarmonic.HaarRepresentation.haarRepAverage_mem R μ hR x
    rwa [CompactHarmonic.HaarRepresentation.haarRepAverage_apply R μ hR] at h
  · intro w hw
    rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero]
    let F := innerSL ℂ w
    have hi : Integrable (fun g : G => R g⁻¹ x) μ :=
      ((hR x).comp continuous_inv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ⟪w, x⟫_ℂ = F (∫ g : G, R g⁻¹ x ∂μ)
    rw [← F.integral_comp_comm hi]
    exact (integral_eq_const (Filter.Eventually.of_forall (fun g : G => show F (R g⁻¹ x) = ⟪w, x⟫_ℂ from
      calc
        _ = ⟪R g⁻¹ w, R g⁻¹ x⟫_ℂ := by rw [(Representation.mem_invariants R w).mp hw g⁻¹]; rfl
        _ = _ := euclideanMatrixRep_preservesInner ρ g⁻¹ w x))).symm

/-- Haar mean of a matrix entry as a sum over an actual invariant orthonormal basis. -/
theorem integral_matrixEntry_eq_intertwiners [Measure.IsInvInvariant μ] {K : Type*} [Fintype K]
    (B : OrthonormalBasis K ℂ (euclideanMatrixRep ρ).invariants) (i j : I) :
    (∫ g : G, (ρ g).1 i j ∂μ) = ∑ k, (B k).1 i * star ((B k).1 j) := by
  classical
  let R := euclideanMatrixRep ρ
  let v := EuclideanSpace.basisFun I ℂ j
  let ev := ((LinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).comp
    (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap).toContinuousLinearMap
  have hi : Integrable (fun g : G => R g⁻¹ v) μ :=
    (((euclideanMatrixRep_continuousOrbits ρ hρ) v).comp continuous_inv
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g : G, ev (R g⁻¹ v) ∂μ := by
      rw [← integral_inv_eq_self (f := fun g : G => (ρ g).1 i j) μ]
      apply integral_congr_ae
      filter_upwards with g
      change _ = ∑ k, (ρ g⁻¹).1 i k * v k
      simp [v, EuclideanSpace.basisFun_apply]
    _ = ev (R.invariants.starProjection v) := by
      rw [matrixRep_starProjection ρ hρ μ]
      exact ev.integral_comp_comm hi
    _ = _ := projectionEntry_eq_basis R.invariants B i j

omit hρ

section Inserted

variable {E V H : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] [Group H] [TopologicalSpace H]
  (a : E → IrrepClass H) (s t : E → V) (v : V) (b : IrrepClass H)

/-- Diagonal link action with the additional external representation. -/
abbrev insertedRep :=
  tensorUnitaryRep (vertexTensorRep a s t v) b.representative.matrices

abbrev insertedInvariants := (euclideanMatrixRep (insertedRep a s t v b)).invariants
abbrev insertedIndex := Fin (Module.finrank ℂ (insertedInvariants a s t v b))
abbrev insertedBasis := stdOrthonormalBasis ℂ (insertedInvariants a s t v b)

/-- The continuous, unintegrated matrix coefficient on a link with a source insertion. -/
def insertedEntry (q r : VertexSlot a s t v) (i j : Fin b.dimension) : C(H, ℂ) :=
  (finiteMatrixEntry (vertexTensorRep a s t v) (continuous_vertexTensorRep a s t v) q r) *
    (finiteMatrixEntry b.representative.matrices b.representative.continuous_matrices i j)

theorem integral_insertedEntry [IsTopologicalGroup H] [CompactSpace H] [MeasurableSpace H]
    [BorelSpace H] (ν : Measure H) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]
    [Measure.IsInvInvariant ν] (q r : VertexSlot a s t v) (i j : Fin b.dimension) :
    (∫ g : H, vertexTensorMatrix a s t v g q r * (b.representative.matrices g).1 i j ∂ν) =
    ∑ k, (insertedBasis a s t v b k).1 (q,i) * star ((insertedBasis a s t v b k).1 (r,j)) :=
  integral_matrixEntry_eq_intertwiners (insertedRep a s t v b)
    (continuous_tensorUnitaryRep _ _ (continuous_vertexTensorRep a s t v)
      b.representative.continuous_matrices) ν (insertedBasis a s t v b) (q,i) (r,j)

end Inserted

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
