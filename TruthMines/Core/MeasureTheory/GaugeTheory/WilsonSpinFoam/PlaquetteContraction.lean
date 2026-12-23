module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.InvariantProjector
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphVertexAction

/-!
# The exact intertwiner contraction for a complex of oriented quadrangles

The four sides are labelled occurrences, not a set of links. In particular
the formula imposes no distinctness (even within one face). The contraction
contains only ordinary finite sums and entries of orthogonal projections.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam

open CompactGraph

variable {F V G : Type*} [Group G] [TopologicalSpace G]

/-- Opposite sides belong to two distinct strands at each face. -/
abbrev strands (A : F → IrrepClass G) : F ⊕ F → IrrepClass G := Sum.elim A A

/-- Four cyclic magnetic indices around an oriented face. -/
abbrev corners (a : IrrepClass G) :=
  Fin a.dimension × Fin a.dimension × Fin a.dimension × Fin a.dimension

/-- Row slots: positive matrices and conjugate negative matrices at each link origin. -/
def rows (A : F → IrrepClass G) (i : ∀ f, corners (A f)) : GraphIndex (strands A)
  | .inl f => ((i f).2.2.2, (i f).1)
  | .inr f => ((i f).1, (i f).2.1)

/-- Column slots at the link target; the inverse occurrences reverse the two indices. -/
def cols (A : F → IrrepClass G) (i : ∀ f, corners (A f)) : GraphIndex (strands A)
  | .inl f => ((i f).2.2.1, (i f).2.1)
  | .inr f => ((i f).2.2.2, (i f).2.2.1)

private def faceTerm (a : IrrepClass G) (x y z w : G) (i : corners a) : ℂ :=
  let ρ := a.representative.matrices
  (ρ x).1 i.1 i.2.1 * (ρ y).1 i.2.1 i.2.2.1 *
    (ρ z⁻¹).1 i.2.2.1 i.2.2.2 * (ρ w⁻¹).1 i.2.2.2 i.1

private theorem trace_eq_sum (a : IrrepClass G) (x y z w : G) :
    (a.representative.matrices (x*y*z⁻¹*w⁻¹)).1.trace = ∑ i, faceTerm a x y z w i := by
  let ρ := a.representative.matrices
  rw [map_mul, map_mul, map_mul]
  change ((ρ x).1 * (ρ y).1 * (ρ z⁻¹).1 * (ρ w⁻¹).1).trace = _
  simp only [Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.mul_sum, Fintype.sum_prod_type, faceTerm]
  apply Finset.sum_congr rfl fun _ _ => ?_
  apply Finset.sum_congr rfl fun _ _ => ?_
  apply Finset.sum_congr rfl fun _ _ => ?_
  apply Finset.sum_congr rfl fun _ _ => ?_
  dsimp [ρ]
  ring

variable [Fintype F] [DecidableEq F] [Fintype V] [DecidableEq V]
variable (A : F → IrrepClass G) (b₀ b₁ b₂ b₃ : F → V)

/-- Attach a strand source to the third or fourth side of its face. -/
abbrev src := Sum.elim b₂ b₃
/-- Attach a strand target to the first or second side of its face. -/
abbrev tgt := Sum.elim b₀ b₁

/-- Regroup the strand endpoints into magnetic indices on each incident link. -/
abbrev slot (p : GraphIndex (strands A)) :=
  endpointSlotEquiv (strands A) (src b₂ b₃) (tgt b₀ b₁) p

/-- The network value after integration: a finite contraction of the
canonical intertwiner projectors of the genuine oriented link tensors. -/
def contraction : ℂ :=
  ∑ i : (∀ f, corners (A f)), ∏ v : V,
    invariantProjectorEntry (strands A) (src b₂ b₃) (tgt b₀ b₁) v
      (slot A b₀ b₁ b₂ b₃ (rows A i) v) (slot A b₀ b₁ b₂ b₃ (cols A i) v)

omit [DecidableEq F] in
private theorem regroup (U : V → G) (i : ∀ f, corners (A f)) :
    (∏ v : V, vertexTensorMatrix (strands A) (src b₂ b₃) (tgt b₀ b₁) v (U v)
      (slot A b₀ b₁ b₂ b₃ (rows A i) v) (slot A b₀ b₁ b₂ b₃ (cols A i) v)) =
      ∏ f, faceTerm (A f) (U (b₀ f)) (U (b₁ f)) (U (b₂ f)) (U (b₃ f)) (i f) := by
  have h := endpointTensor_product (strands A) (src b₂ b₃) (tgt b₀ b₁)
    (fun v => (U v)⁻¹) (cols A i) (rows A i)
  simp only [inv_inv] at h
  rw [h, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl fun f _ => ?_
  let ρ := (A f).representative.matrices
  let j := i f
  let m₀ := (ρ (U (b₀ f))).1 j.1 j.2.1
  let m₁ := (ρ (U (b₁ f))).1 j.2.1 j.2.2.1
  let m₂ := (ρ (U (b₂ f))⁻¹).1 j.2.2.1 j.2.2.2
  let m₃ := (ρ (U (b₃ f))⁻¹).1 j.2.2.2 j.1
  change (m₀ * m₂) * (m₁ * m₃) = m₀ * m₁ * m₂ * m₃
  ring

/-- Expand all face traces and regroup every magnetic incidence on its physical link, before integration. -/
theorem faceTraces_eq_linkTerms (U : V → G) :
    (∏ f : F, ((A f).representative.matrices
      (U (b₀ f) * U (b₁ f) * (U (b₂ f))⁻¹ * (U (b₃ f))⁻¹)).1.trace) =
      ∑ i, ∏ v, vertexTensorMatrix (strands A) (src b₂ b₃) (tgt b₀ b₁) v (U v)
        (slot A b₀ b₁ b₂ b₃ (rows A i) v) (slot A b₀ b₁ b₂ b₃ (cols A i) v) := by
    simp_rw [trace_eq_sum]
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun i _ => (regroup A b₀ b₁ b₂ b₃ U i).symm

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
  [Measure.IsInvInvariant μ]

/-- The exact Haar integral equals a finite contraction of true link
intertwiners for arbitrary finite quadrangle data and all irrep labels. -/
theorem integral_faceTraces_eq_contraction :
    (∫ U : V → G, ∏ f : F, ((A f).representative.matrices
      (U (b₀ f) * U (b₁ f) * (U (b₂ f))⁻¹ * (U (b₃ f))⁻¹)).1.trace
      ∂Measure.pi (fun _ : V => μ)) = contraction A b₀ b₁ b₂ b₃ := by
  classical
  let T (v : V) (i : ∀ f, corners (A f)) (g : G) :=
    vertexTensorMatrix (strands A) (src b₂ b₃) (tgt b₀ b₁) v g
      (slot A b₀ b₁ b₂ b₃ (rows A i) v) (slot A b₀ b₁ b₂ b₃ (cols A i) v)
  have ht (i : ∀ f, corners (A f)) (v : V) : Continuous (T v i) :=
    (finiteMatrixEntry (vertexTensorRep (strands A) (src b₂ b₃) (tgt b₀ b₁) v)
      (continuous_vertexTensorRep _ _ _ _) _ _).continuous
  simp_rw [faceTraces_eq_linkTerms A b₀ b₁ b₂ b₃]
  change (∫ U : V → G, ∑ i, ∏ v, T v i (U v) ∂_) = _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl fun i _ => ?_
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_congr rfl fun v _ => integral_vertexTensorMatrix _ _ _ _ μ _ _
  · intro i _
    exact (continuous_finsetProd _ fun v _ => (ht i v).comp (continuous_apply v)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam
