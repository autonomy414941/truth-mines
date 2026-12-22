module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SpinTensorSynthesis

/-!
# Inner products of finite-graph spin networks

Unequal edge labels give orthogonal states. For equal labels the physical
inner product is the product of the vertex tensor inner products.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]
variable (s t : E → V)

omit [DecidableEq V] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] in
private theorem graphToL2_spinTensorObservable (a : E → IrrepClass G)
    (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v)) :
    graphToL2 μ (spinTensorObservable a s t X) =
      ∑ p : GraphIndex a, tensorWeight a s t X p • graphCoefficientL2 μ ⟨a, p⟩ := by
  simp only [spinTensorObservable, map_sum, map_smul, graphCoefficientL2]

private theorem spinTensorL2_inner_expansion (a b : E → IrrepClass G)
    (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (Y : ∀ v, EuclideanSpace ℂ (VertexSlot b s t v))
    (hX : ∀ v, X v ∈ vertexInvariantSpace a s t v) (hY : ∀ v, Y v ∈ vertexInvariantSpace b s t v) :
    ⟪spinTensorL2 a s t μ X hX, spinTensorL2 b s t μ Y hY⟫_ℂ =
      ∑ p : GraphIndex a, ∑ q : GraphIndex b,
        star (tensorWeight a s t X p) *
          (tensorWeight b s t Y q * ⟪graphCoefficientL2 μ ⟨a,p⟩, graphCoefficientL2 μ ⟨b,q⟩⟫_ℂ) := by
  change ⟪graphToL2 μ (spinTensorObservable a s t X),
    graphToL2 μ (spinTensorObservable b s t Y)⟫_ℂ = _
  rw [graphToL2_spinTensorObservable μ s t a X, graphToL2_spinTensorObservable μ s t b Y]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum, starRingEnd_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem spinTensorL2_inner_ne {a b : E → IrrepClass G} (h : a ≠ b)
    (X : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (Y : ∀ v, EuclideanSpace ℂ (VertexSlot b s t v))
    (hX : ∀ v, X v ∈ vertexInvariantSpace a s t v) (hY : ∀ v, Y v ∈ vertexInvariantSpace b s t v) :
    ⟪spinTensorL2 a s t μ X hX, spinTensorL2 b s t μ Y hY⟫_ℂ = 0 := by
  classical
  rw [spinTensorL2_inner_expansion]
  have hOrth := orthonormal_iff_ite.mp (orthonormal_graphCoefficientL2 (E := E) μ)
  simp_rw [hOrth]
  have hneq (p : GraphIndex a) (q : GraphIndex b) :
      (⟨a, p⟩ : Σ c : E → IrrepClass G, GraphIndex c) ≠ ⟨b, q⟩ :=
    fun he => h (congrArg Sigma.fst he)
  simp [hneq]

theorem spinTensorL2_inner_same (a : E → IrrepClass G)
    (X Y : ∀ v, EuclideanSpace ℂ (VertexSlot a s t v))
    (hX : ∀ v, X v ∈ vertexInvariantSpace a s t v) (hY : ∀ v, Y v ∈ vertexInvariantSpace a s t v) :
    ⟪spinTensorL2 a s t μ X hX, spinTensorL2 a s t μ Y hY⟫_ℂ =
      ∏ v, ⟪X v, Y v⟫_ℂ := by
  classical
  rw [spinTensorL2_inner_expansion]
  have hOrth := orthonormal_iff_ite.mp (orthonormal_graphCoefficientL2 (E := E) μ)
  have hsum : (∑ p : GraphIndex a, ∑ q : GraphIndex a,
      star (tensorWeight a s t X p) *
        (tensorWeight a s t Y q * ⟪graphCoefficientL2 μ ⟨a,p⟩, graphCoefficientL2 μ ⟨a,q⟩⟫_ℂ)) =
      ∑ p : GraphIndex a, star (tensorWeight a s t X p) * tensorWeight a s t Y p := by
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single p]
    · simp only [hOrth, ite_true, mul_one]
    · intro q _ hqp
      have hneq : (⟨a,p⟩ : Σ c : E → IrrepClass G, GraphIndex c) ≠ ⟨a,q⟩ := by
        simpa using hqp.symm
      simp only [hOrth, ite_eq_right hneq, mul_zero]
    · simp
  rw [hsum]
  let S := endpointSlotEquiv a s t
  calc
    _ = ∑ p : GraphIndex a, ∏ v, star (X v (S p v)) * Y v (S p v) := by
      simp only [tensorWeight, star_prod, Finset.prod_mul_distrib, S]
    _ = ∑ q : ∀ v, VertexSlot a s t v, ∏ v, star (X v (q v)) * Y v (q v) :=
      S.sum_comp (fun q => ∏ v, star (X v (q v)) * Y v (q v))
    _ = ∏ v, ∑ p : VertexSlot a s t v, star (X v p) * Y v p :=
      (Fintype.prod_sum fun v p => star (X v p) * Y v p).symm
    _ = _ := by simp only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply]

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
