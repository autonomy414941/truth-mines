module

public import TruthMines.Core.Geometry.Hodge.ChernWeil.BundleIsomorphism
public import TruthMines.Core.Geometry.Hodge.ChernWeil.TensorCurvature
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Native smooth tensor bundles of complex bundles

The tensor bundle core uses the Kronecker products of actual complex
bundle transition operators. Its fibers are the actual tensor products
under the coordinate equivalence. Restriction of scalars supplies
the native real smooth bundle structure without changing the topological
fiber bundle. The product partition is subordinate to the native
tensor atlas.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped TensorProduct
noncomputable section

variable {ι κ R : Type*} [CommSemiring R]

private def piProductSwap : (κ → ι → R) ≃ₗ[R] ((ι × κ) → R) where
  toFun f p := f p.2 p.1
  invFun f j i := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The native tensor product of two finite coordinate modules is
the coordinate space indexed by the product of the indices. -/
public def tensorCoordinates (ι κ : Type*) [Fintype κ] [DecidableEq κ] :
    (ι → R) ⊗[R] (κ → R) ≃ₗ[R] ((ι × κ) → R) :=
  (TensorProduct.piScalarRight R R (ι → R) κ).trans piProductSwap

@[simp] public theorem tensorCoordinates_tmul [Fintype κ] [DecidableEq κ]
    (a : ι → R) (b : κ → R) (i : ι) (j : κ) :
    tensorCoordinates ι κ (a ⊗ₜ[R] b) (i, j) = a i * b j := by
  change TensorProduct.piScalarRight R R (ι → R) κ (a ⊗ₜ[R] b) j i = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  exact mul_comm (b j) (a i)

end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge

open scoped ContDiff Manifold
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A matrix on a finite complex coordinate space acts by a continuous
complex-linear operator. -/
@[expose] public def matrixComplexAction (A : Matrix ι ι ℂ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  (Matrix.toLin' A).toContinuousLinearMap

/-- The matrix-to-operator construction is itself continuous linear. -/
def matrixComplexActionCLM : (ι → ι → ℂ) →L[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun A := matrixComplexAction (Matrix.of A)
      map_add' A B := by
        apply ContinuousLinearMap.ext
        intro y
        change Matrix.mulVec (Matrix.of A + Matrix.of B) y = Matrix.mulVec (Matrix.of A) y + Matrix.mulVec (Matrix.of B) y
        exact Matrix.add_mulVec (Matrix.of A) (Matrix.of B) y
      map_smul' a A := by
        apply ContinuousLinearMap.ext
        intro y
        change Matrix.mulVec (a • Matrix.of A) y = a • Matrix.mulVec (Matrix.of A) y
        exact Matrix.smul_mulVec a (Matrix.of A) y }

@[simp] theorem matrixComplexActionCLM_apply (A : Matrix ι ι ℂ) :
    matrixComplexActionCLM (fun i j => A i j) = matrixComplexAction A := rfl

theorem matrixComplexAction_mul (A B : Matrix ι ι ℂ) :
    matrixComplexAction (A * B) = (matrixComplexAction A).comp (matrixComplexAction B) := by
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.mulVec (A * B) v = Matrix.mulVec A (Matrix.mulVec B v)
  exact (Matrix.mulVec_mulVec v A B).symm

@[simp] theorem matrixComplexAction_one :
    matrixComplexAction (1 : Matrix ι ι ℂ) = ContinuousLinearMap.id ℂ (ι → ℂ) := by
  apply ContinuousLinearMap.ext
  intro v
  change Matrix.mulVec (1 : Matrix ι ι ℂ) v = v
  exact Matrix.one_mulVec v

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Smoothness of matrix entries gives smoothness as complex-linear operators
on a bundle considered over its real smooth base. -/
public theorem contMDiffAt_matrixComplexAction {A : M → Matrix ι ι ℂ} {x : M}
    (h : ∀ i j, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => A y i j) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, (ι → ℂ) →L[ℂ] (ι → ℂ)) ∞
      (fun y => matrixComplexAction (A y)) x := by
  have hA : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ι → ℂ) ∞ (fun y i j => A y i j) x :=
    contMDiffAt_pi_module_iff.mpr (fun i => contMDiffAt_pi_module_iff.mpr (h i))
  have ht := ((matrixComplexActionCLM (ι := ι)).restrictScalars ℝ).contMDiff.contMDiffAt.comp x hA
  have hfun : ((matrixComplexActionCLM (ι := ι)).restrictScalars ℝ) ∘ (fun y i j => A y i j) =
      (fun y => matrixComplexAction (A y)) := by
    funext y
    exact matrixComplexActionCLM_apply (A y)
  rw [hfun] at ht
  exact ht

/-- Ordinary complex multiplication is smooth over the real scalar field. -/
theorem contMDiffAt_real_complex_mul {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => f y * g y) x := by
  exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x hf).clm_apply hg

end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] {ι : Type*}

/-- Scalar restriction preserves the underlying native bundle core. -/
@[expose] public def restrictComplexBundleCore (C : VectorBundleCore ℂ M F ι) : VectorBundleCore ℝ M F ι where
  baseSet := C.baseSet
  isOpen_baseSet := C.isOpen_baseSet
  indexAt := C.indexAt
  mem_baseSet_at := C.mem_baseSet_at
  coordChange i j x := (C.coordChange i j x).restrictScalars ℝ
  coordChange_self := C.coordChange_self
  coordChange_comp := C.coordChange_comp
  continuousOn_coordChange i j :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).continuous.comp_continuousOn
      (C.continuousOn_coordChange i j)

/-- A complex vector bundle with real-smooth complex transition operators
is a native real smooth vector bundle after scalar restriction. -/
public theorem restrictComplexBundleCore_isContMDiff (C : VectorBundleCore ℂ M F ι)
    (hC : ∀ i j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℂ] F) ∞
      (C.coordChange i j) (C.baseSet i ∩ C.baseSet j)) :
    (restrictComplexBundleCore C).IsContMDiff 𝓘(ℝ, E) ∞ := by
  refine ⟨fun i j => ?_⟩
  let L : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ F F ℝ ℝ).toContinuousLinearMap
  change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F →L[ℝ] F) ∞
    (L ∘ C.coordChange i j) (C.baseSet i ∩ C.baseSet j)
  exact (L.contMDiff.contMDiffOn (s := univ)).comp (hC i j) (mapsTo_univ _ _)

end
end TruthMines.Core.Geometry.Hodge




namespace TruthMines.Core.Geometry.Hodge

open Set
open scoped ContDiff Manifold Topology
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Product weights form a smooth partition subordinate to the intersections
of the two finite covers. This is the partition for the tensor-product atlas. -/
public def productSmoothPartition
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M))
    (σ : SmoothPartitionOfUnity κ 𝓘(ℝ, E) M (univ : Set M)) :
    SmoothPartitionOfUnity (ι × κ) 𝓘(ℝ, E) M (univ : Set M) := by
  let f (p : ι × κ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x => ρ p.1 x * σ p.2 x, (ρ p.1).contMDiff.mul (σ p.2).contMDiff⟩
  have h (x : M) : ∑ᶠ p, f p x = 1 := by
    have hρ : (∑ i, ρ i x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
    have hσ : (∑ j, σ j x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using σ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype]
    change (∑ p : ι × κ, ρ p.1 x * σ p.2 x) = 1
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hσ, mul_one, hρ]
  exact { toFun := f
          locallyFinite' := locallyFinite_of_finite _
          nonneg' := fun p x => mul_nonneg (ρ.nonneg p.1 x) (σ.nonneg p.2 x)
          sum_eq_one' := fun x _ => h x
          sum_le_one' := fun x => (h x).le }

@[simp] public theorem productSmoothPartition_apply
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M))
    (σ : SmoothPartitionOfUnity κ 𝓘(ℝ, E) M (univ : Set M)) (p : ι × κ) (x : M) :
    productSmoothPartition ρ σ p x = ρ p.1 x * σ p.2 x := by
  unfold productSmoothPartition
  rfl

public theorem productSmoothPartition_subordinate
    {ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M)}
    {σ : SmoothPartitionOfUnity κ 𝓘(ℝ, E) M (univ : Set M)}
    {U : ι → Set M} {V : κ → Set M} (hρ : ρ.IsSubordinate U) (hσ : σ.IsSubordinate V) :
    (productSmoothPartition ρ σ).IsSubordinate (fun p => U p.1 ∩ V p.2) := by
  intro p x hx
  have h : x ∈ tsupport (fun y => ρ p.1 y * σ p.2 y) := hx
  exact ⟨hρ _ (tsupport_mul_subset_left h), hσ _ (tsupport_mul_subset_right h)⟩

public theorem productSmoothPartition_squareWeightSum
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M (univ : Set M))
    (σ : SmoothPartitionOfUnity κ 𝓘(ℝ, E) M (univ : Set M)) (x : M) :
    (∑ p : ι × κ, productSmoothPartition ρ σ p x ^ 2) =
      (∑ i, ρ i x ^ 2) * (∑ j, σ j x ^ 2) := by
  simp only [productSmoothPartition_apply, mul_pow, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

end
end TruthMines.Core.Geometry.Hodge

namespace TruthMines.Core.Geometry.Hodge.SmoothFormMatrix

open scoped DirectSum ContDiff Manifold
open Matrix
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem ofHomogeneous_reindexRingEquiv (e : ι ≃ κ) {k : ℕ}
    (A : Matrix ι ι (SmoothForm E M k)) :
    ofHomogeneous (Matrix.reindex e e A) =
      Matrix.reindexRingEquiv (SmoothExteriorRing E M) e (ofHomogeneous A) := by
  ext1 i j
  simp only [ofHomogeneous_apply, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_apply]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem trace_reindexRingEquiv_smooth (e : ι ≃ κ) (A : Matrix ι ι (SmoothExteriorRing E M)) :
    Matrix.trace (Matrix.reindexRingEquiv (SmoothExteriorRing E M) e A) = Matrix.trace A := by
  change (∑ j : κ, A (e.symm j) (e.symm j)) = ∑ i : ι, A i i
  exact e.symm.sum_comp (fun i => A i i)

omit [DecidableEq κ] in
/-- Permuting the finite coordinates of a smooth idempotent preserves
its geometric idempotent equation. -/
public theorem wedge_projector_reindex (e : ι ≃ κ) {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) :
    wedge (Matrix.reindex e e p) (Matrix.reindex e e p) = Matrix.reindex e e p := by
  apply ofHomogeneous_injective
  change ofHomogeneous (wedge (Matrix.reindex e e p) (Matrix.reindex e e p)) =
    ofHomogeneous (Matrix.reindex e e p)
  rw [ofHomogeneous_wedge, ofHomogeneous_reindexRingEquiv, ← map_mul, ofHomogeneous_projector hp]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private theorem exteriorDerivative_reindexMatrix {k : ℕ} (e : ι ≃ κ)
    (A : Matrix ι ι (SmoothForm E M k)) :
    exteriorDerivative (Matrix.reindex e e A) = Matrix.reindex e e (exteriorDerivative A) := by
  ext1 i j
  simp only [exteriorDerivative_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Permuting the finite projector coordinates leaves the Chern character
unchanged in each degree. -/
public theorem projectorChernClass_reindex (e : ι ≃ κ)
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (n : ℕ) :
    projectorChernClass (Matrix.reindex e e p) (wedge_projector_reindex e hp) n =
      projectorChernClass p hp n := by
  have hc : projectorChernClosedForm (Matrix.reindex e e p) (wedge_projector_reindex e hp) n =
      projectorChernClosedForm p hp n := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * n)
    rw [of_projectorChernClosedForm, of_projectorChernClosedForm, exteriorDerivative_reindexMatrix,
      ofHomogeneous_reindexRingEquiv, ofHomogeneous_reindexRingEquiv, ← map_pow, ← map_mul,
      trace_reindexRingEquiv_smooth]
  rw [projectorChernClass_eq, projectorChernClass_eq, hc]

end
end TruthMines.Core.Geometry.Hodge.SmoothFormMatrix


namespace TruthMines.Core.Geometry.Hodge

open Bundle Set Filter
open scoped BigOperators ContDiff Manifold Kronecker TensorProduct
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {V : M → Type*}
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]

private def chartChangeMatrix (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (x : M) : Matrix κ κ ℂ :=
  LinearMap.toMatrix' ((e.coordChangeL ℂ e' x : (κ → ℂ) →L[ℂ] (κ → ℂ)).toLinearMap)

omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V] in
private theorem chartChangeMatrix_self (e : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) : chartChangeMatrix e e x = 1 := by
  ext1 i j
  unfold chartChangeMatrix
  rw [LinearMap.toMatrix'_apply]
  change (e.coordChangeL ℂ e x (Pi.single j 1)) i = _
  rw [e.coordChangeL_apply e ⟨hx, hx⟩, e.apply_mk_symm hx]
  simp [Matrix.one_apply, Pi.single_apply]

omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V] in
private theorem chartChangeMatrix_comp (e e' e'' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] [MemTrivializationAtlas e'']
    {x : M} (hx : x ∈ e.baseSet) (hy : x ∈ e'.baseSet) (hz : x ∈ e''.baseSet) :
    chartChangeMatrix e' e'' x * chartChangeMatrix e e' x = chartChangeMatrix e e'' x := by
  unfold chartChangeMatrix
  rw [← LinearMap.toMatrix'_comp]
  apply congrArg LinearMap.toMatrix'
  apply LinearMap.ext
  intro v
  change e'.coordChangeL ℂ e'' x (e.coordChangeL ℂ e' x v) = e.coordChangeL ℂ e'' x v
  rw [e'.coordChangeL_apply e'' ⟨hy, hz⟩, e.coordChangeL_apply e' ⟨hx, hy⟩,
    e'.symm_apply_apply_mk hy, e.coordChangeL_apply e'' ⟨hx, hz⟩]

private theorem chartChangeMatrix_entry_smooth (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : M} (hx : x ∈ e.baseSet) (hy : x ∈ e'.baseSet) (i j : κ) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y => chartChangeMatrix e e' y i j) x := by
  refine (contMDiffAt_native_crossChart e e' hx hy i j).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx, e'.open_baseSet.mem_nhds hy] with y hy₁ hy₂
  unfold chartChangeMatrix
  rw [LinearMap.toMatrix'_apply]
  change (e.coordChangeL ℂ e' y (Pi.single j 1)) i =
    (e'.continuousLinearMapAt ℂ y (e.symmL ℂ y (Pi.single j 1))) i
  rw [e.coordChangeL_apply e' ⟨hy₁, hy₂⟩, e'.continuousLinearMapAt_apply_of_mem ℂ hy₂, e.symmL_apply hy₁]

variable {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {W : M → Type*}
  [TopologicalSpace (TotalSpace (κ' → ℂ) W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommMonoid (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle (κ' → ℂ) W] [VectorBundle ℝ (κ' → ℂ) W] [VectorBundle ℂ (κ' → ℂ) W]
  [ContMDiffVectorBundle ∞ (κ' → ℂ) W 𝓘(ℝ, E)]

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
  (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
  (d : WeightedBundleCharts (E := E) (κ := κ') W ι')

private def tensorCoreBaseSet (i : ι × ι') : Set M :=
  (c.triv i.1).baseSet ∩ (d.triv i.2).baseSet

private def tensorCoreMatrix (i j : ι × ι') (x : M) : Matrix (κ × κ') (κ × κ') ℂ :=
  chartChangeMatrix (c.triv i.1) (c.triv j.1) x ⊗ₖ
  chartChangeMatrix (d.triv i.2) (d.triv j.2) x

omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [∀ x : M, Module ℝ (W x)] [VectorBundle ℝ (κ' → ℂ) W] [Fintype ι] [Fintype ι'] in
private theorem tensorCoreMatrix_self (i : ι × ι') {x : M}
    (hx : x ∈ tensorCoreBaseSet c d i) : tensorCoreMatrix c d i i x = 1 := by
  unfold tensorCoreMatrix
  rw [chartChangeMatrix_self _ hx.1, chartChangeMatrix_self _ hx.2, Matrix.one_kronecker_one]

omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V]
  [∀ x : M, Module ℝ (W x)] [VectorBundle ℝ (κ' → ℂ) W] [Fintype ι] [Fintype ι'] in
private theorem tensorCoreMatrix_comp (i j k : ι × ι') {x : M}
    (hx : x ∈ tensorCoreBaseSet c d i ∩ tensorCoreBaseSet c d j ∩ tensorCoreBaseSet c d k) :
    tensorCoreMatrix c d j k x * tensorCoreMatrix c d i j x = tensorCoreMatrix c d i k x := by
  unfold tensorCoreMatrix
  rw [← Matrix.mul_kronecker_mul, chartChangeMatrix_comp _ _ _ hx.1.1.1 hx.1.2.1 hx.2.1,
    chartChangeMatrix_comp _ _ _ hx.1.1.2 hx.1.2.2 hx.2.2]

omit [Fintype ι] [Fintype ι'] in
private theorem tensorCoreMatrix_action_smooth (i j : ι × ι') :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ((κ × κ') → ℂ) →L[ℂ] ((κ × κ') → ℂ)) ∞
      (fun x => matrixComplexAction (tensorCoreMatrix c d i j x))
      (tensorCoreBaseSet c d i ∩ tensorCoreBaseSet c d j) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_matrixComplexAction
  intro a b
  exact contMDiffAt_real_complex_mul
    (chartChangeMatrix_entry_smooth _ _ hx.1.1 hx.2.1 a.1 b.1)
    (chartChangeMatrix_entry_smooth _ _ hx.1.2 hx.2.2 a.2 b.2)

private def tensorCoreIndex (x : M) : ι × ι' :=
  (Classical.choose (c.weight.exists_pos_of_mem (mem_univ x)),
    Classical.choose (d.weight.exists_pos_of_mem (mem_univ x)))

omit [Fintype κ] [DecidableEq κ] [∀ x : M, Module ℝ (V x)] [∀ x : M, Module ℂ (V x)]
  [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V] [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]
  [Fintype κ'] [DecidableEq κ'] [∀ x : M, Module ℝ (W x)] [∀ x : M, Module ℂ (W x)]
  [VectorBundle ℝ (κ' → ℂ) W] [VectorBundle ℂ (κ' → ℂ) W] [ContMDiffVectorBundle ∞ (κ' → ℂ) W 𝓘(ℝ, E)]
  [Fintype ι] [Fintype ι'] [∀ x : M, AddCommMonoid (V x)] [∀ x : M, AddCommMonoid (W x)] in
private theorem tensorCoreIndex_mem (x : M) :
    x ∈ tensorCoreBaseSet c d (tensorCoreIndex c d x) := by
  exact ⟨c.subordinate _ (subset_tsupport _ (Classical.choose_spec
    (c.weight.exists_pos_of_mem (mem_univ x))).ne'),
    d.subordinate _ (subset_tsupport _ (Classical.choose_spec
      (d.weight.exists_pos_of_mem (mem_univ x))).ne')⟩

/-- The native complex tensor bundle core, using the products of the
chosen genuine local trivializations. -/
public def weightedTensorComplexCore : VectorBundleCore ℂ M ((κ × κ') → ℂ) (ι × ι') where
  baseSet := tensorCoreBaseSet c d
  isOpen_baseSet i := (c.triv i.1).open_baseSet.inter (d.triv i.2).open_baseSet
  indexAt := tensorCoreIndex c d
  mem_baseSet_at := tensorCoreIndex_mem c d
  coordChange i j x := matrixComplexAction (tensorCoreMatrix c d i j x)
  coordChange_self i x hx v := by
    rw [tensorCoreMatrix_self c d i hx, matrixComplexAction_one]
    rfl
  coordChange_comp i j k x hx v := by
    change ((matrixComplexAction (tensorCoreMatrix c d j k x)).comp
      (matrixComplexAction (tensorCoreMatrix c d i j x))) v = _
    rw [← matrixComplexAction_mul, tensorCoreMatrix_comp c d i j k hx]
  continuousOn_coordChange i j := (tensorCoreMatrix_action_smooth c d i j).continuousOn

omit [Fintype ι] [Fintype ι'] in
/-- The native tensor charts are the intersections of the factor charts. -/
public theorem weightedTensorComplexCore_baseSet (i : ι × ι') :
    (weightedTensorComplexCore c d).baseSet i = (c.triv i.1).baseSet ∩ (d.triv i.2).baseSet := by
  unfold weightedTensorComplexCore tensorCoreBaseSet
  rfl

omit [Fintype ι] [Fintype ι'] in
/-- The actual tensor transition in finite coordinates is the Kronecker
product of the actual factor transitions. -/
public theorem weightedTensorComplexCore_coordChange (i j : ι × ι') (x : M) :
    (weightedTensorComplexCore c d).coordChange i j x =
      matrixComplexAction
        (LinearMap.toMatrix' ((c.triv i.1).coordChangeL ℂ (c.triv j.1) x).toLinearMap ⊗ₖ
         LinearMap.toMatrix' ((d.triv i.2).coordChangeL ℂ (d.triv j.2) x).toLinearMap) := by
  unfold weightedTensorComplexCore tensorCoreMatrix chartChangeMatrix
  rfl

omit [Fintype ι] [Fintype ι'] in
public theorem weightedTensorComplexCore_restrict_smooth :
    (restrictComplexBundleCore (weightedTensorComplexCore c d)).IsContMDiff 𝓘(ℝ, E) ∞ :=
  restrictComplexBundleCore_isContMDiff _ (tensorCoreMatrix_action_smooth c d)

/-- The actual algebraic complex tensor product of the fibers, identified
with the fiber of the native tensor bundle core at the same point. -/
public def weightedTensorCore_fiberEquiv (x : M) :
    (V x) ⊗[ℂ] (W x) ≃ₗ[ℂ] (weightedTensorComplexCore c d).Fiber x := by
  let i := tensorCoreIndex c d x
  have h := tensorCoreIndex_mem c d x
  have hx : x ∈ (c.triv i.1).baseSet := h.1
  have hy : x ∈ (d.triv i.2).baseSet := h.2
  exact (TensorProduct.congr ((c.triv i.1).continuousLinearEquivAt ℂ x hx).toLinearEquiv
    ((d.triv i.2).continuousLinearEquivAt ℂ x hy).toLinearEquiv).trans (tensorCoordinates κ κ')

public instance weightedTensorCore_realVectorBundle :
    VectorBundle ℝ ((κ × κ') → ℂ) (weightedTensorComplexCore c d).Fiber := by
  exact (restrictComplexBundleCore (weightedTensorComplexCore c d)).vectorBundle

public instance weightedTensorCore_realSmooth :
    ContMDiffVectorBundle ∞ ((κ × κ') → ℂ) (weightedTensorComplexCore c d).Fiber 𝓘(ℝ, E) := by
  let R := restrictComplexBundleCore (weightedTensorComplexCore c d)
  let _ : R.IsContMDiff 𝓘(ℝ, E) ∞ := weightedTensorComplexCore_restrict_smooth c d
  exact R.instContMDiffVectorBundle

/-- The product partition is subordinate to the actual atlas of the
native tensor core. -/
public def weightedTensorCore_atlas :
    WeightedBundleCharts (E := E) (κ := κ × κ') (weightedTensorComplexCore c d).Fiber (ι × ι') where
  triv := (weightedTensorComplexCore c d).localTriv
  memAtlas i := ⟨⟨i, rfl⟩⟩
  weight := productSmoothPartition c.weight d.weight
  subordinate := productSmoothPartition_subordinate c.subordinate d.subordinate


/-- The weighted atlas uses the actual local trivializations of the core. -/
public theorem weightedTensorCore_atlas_triv (p : ι × ι') :
    (weightedTensorCore_atlas c d).triv p = (weightedTensorComplexCore c d).localTriv p := by
  unfold weightedTensorCore_atlas
  rfl

/-- Each tensor weight is the product of the corresponding factor weights. -/
public theorem weightedTensorCore_atlas_weight (p : ι × ι') (x : M) :
    (weightedTensorCore_atlas c d).weight p x = c.weight p.1 x * d.weight p.2 x := by
  unfold weightedTensorCore_atlas
  exact productSmoothPartition_apply c.weight d.weight p x


omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V] in
private theorem chartChangeMatrix_apply_of_mem
    (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : M} (hx : x ∈ e.baseSet) (hy : x ∈ e'.baseSet) (a b : κ) :
    chartChangeMatrix e e' x a b =
      (e'.continuousLinearMapAt ℂ x (e.symmL ℂ x (Pi.single b 1))) a := by
  unfold chartChangeMatrix
  rw [LinearMap.toMatrix'_apply]
  change (e.coordChangeL ℂ e' x (Pi.single b 1)) a =
    (e'.continuousLinearMapAt ℂ x (e.symmL ℂ x (Pi.single b 1))) a
  rw [e.coordChangeL_apply e' ⟨hx, hy⟩, e'.continuousLinearMapAt_apply_of_mem ℂ hy, e.symmL_apply hx]

private theorem matrixComplexAction_single {η : Type*} [Fintype η] [DecidableEq η]
    (A : Matrix η η ℂ) (a b : η) : matrixComplexAction A (Pi.single b 1) a = A a b := by
  change Matrix.mulVec A (Pi.single b 1) a = A a b
  exact congrArg (fun v => v a) (Matrix.mulVec_single_one A b)

private theorem weightedTensorCore_entry
    (row col : ι × ι') {x : M}
    (hx : x ∈ tensorCoreBaseSet c d row) (hy : x ∈ tensorCoreBaseSet c d col)
    (a b : κ × κ') :
    (((weightedTensorCore_atlas c d).triv row).continuousLinearMapAt ℂ x
      (((weightedTensorCore_atlas c d).triv col).symmL ℂ x (Pi.single b 1))) a =
      ((c.triv row.1).continuousLinearMapAt ℂ x ((c.triv col.1).symmL ℂ x (Pi.single b.1 1))) a.1 *
      ((d.triv row.2).continuousLinearMapAt ℂ x ((d.triv col.2).symmL ℂ x (Pi.single b.2 1))) a.2 := by
  let Z := weightedTensorComplexCore c d
  have hcol : x ∈ (Z.localTriv col).baseSet := by
    change x ∈ (weightedTensorComplexCore c d).baseSet col
    rw [weightedTensorComplexCore_baseSet]
    exact hy
  have hrow : x ∈ (Z.localTriv row).baseSet := hx
  change ((Z.localTriv row).continuousLinearMapAt ℂ x
    ((Z.localTriv col).symmL ℂ x (Pi.single b 1))) a = _
  rw [(Z.localTriv row).continuousLinearMapAt_apply_of_mem ℂ hrow, (Z.localTriv col).symmL_apply hcol,
    ← Trivialization.coordChangeL_apply (R := ℂ) (Z.localTriv col) (Z.localTriv row)
      ⟨hcol, hrow⟩ (Pi.single b 1)]
  have hz := Z.localTriv_coordChange_eq col row ⟨hcol, hrow⟩ (Pi.single b 1)
  change (Z.localTriv col).coordChangeL ℂ (Z.localTriv row) x (Pi.single b 1) a = _
  rw [congrArg (fun z => z a) hz]
  change matrixComplexAction (tensorCoreMatrix c d col row x) (Pi.single b 1) a = _
  rw [matrixComplexAction_single]
  unfold tensorCoreMatrix
  simp only [Matrix.kroneckerMap_apply, chartChangeMatrix_apply_of_mem _ _ hy.1 hx.1,
    chartChangeMatrix_apply_of_mem _ _ hy.2 hx.2]


omit [∀ x : M, Module ℝ (V x)] [VectorBundle ℝ (κ → ℂ) V] in
private theorem chartChangeMatrix_action_comp
    (e e' : Trivialization (κ → ℂ) (π (κ → ℂ) V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : M} (hx : x ∈ e.baseSet) (hy : x ∈ e'.baseSet) (u : V x) :
    matrixComplexAction (chartChangeMatrix e e' x) (e.continuousLinearMapAt ℂ x u) =
      e'.continuousLinearMapAt ℂ x u := by
  unfold chartChangeMatrix
  change (LinearMap.toMatrix' _).mulVec _ = _
  rw [LinearMap.toMatrix'_mulVec]
  change e.coordChangeL ℂ e' x (e.continuousLinearMapAt ℂ x u) = _
  rw [e.coordChangeL_apply e' ⟨hx, hy⟩, e.continuousLinearMapAt_apply_of_mem ℂ hx,
    e.symm_apply_apply_mk hx, e'.continuousLinearMapAt_apply_of_mem ℂ hy]

private theorem matrixComplexAction_kronecker_pure
    (A : Matrix κ κ ℂ) (B : Matrix κ' κ' ℂ) (u : κ → ℂ) (v : κ' → ℂ) :
    matrixComplexAction (A ⊗ₖ B) (fun p => u p.1 * v p.2) =
      fun p => matrixComplexAction A u p.1 * matrixComplexAction B v p.2 := by
  funext p
  change (A ⊗ₖ B).mulVec (fun q => u q.1 * v q.2) p = A.mulVec u p.1 * B.mulVec v p.2
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The intrinsic fiberwise tensor equivalence matches every chart of
the native smooth tensor bundle on pure tensors. -/
public theorem weightedTensorCore_fiberEquiv_tmul (row : ι × ι') {x : M}
    (hx : x ∈ (c.triv row.1).baseSet) (hy : x ∈ (d.triv row.2).baseSet)
    (u : V x) (v : W x) (a : κ) (b : κ') :
    (((weightedTensorCore_atlas c d).triv row).continuousLinearMapAt ℂ x
      (weightedTensorCore_fiberEquiv c d x (u ⊗ₜ[ℂ] v))) (a, b) =
      (c.triv row.1).continuousLinearMapAt ℂ x u a * (d.triv row.2).continuousLinearMapAt ℂ x v b := by
  let Z := weightedTensorComplexCore c d
  let i := tensorCoreIndex c d x
  have hi : x ∈ tensorCoreBaseSet c d i := tensorCoreIndex_mem c d x
  have hrow : x ∈ (Z.localTriv row).baseSet := ⟨hx, hy⟩
  change ((Z.localTriv row).continuousLinearMapAt ℂ x
    (weightedTensorCore_fiberEquiv c d x (u ⊗ₜ[ℂ] v))) (a, b) = _
  rw [(Z.localTriv row).continuousLinearMapAt_apply_of_mem ℂ hrow, Z.localTriv_apply]
  change matrixComplexAction (tensorCoreMatrix c d i row x)
    (weightedTensorCore_fiberEquiv c d x (u ⊗ₜ[ℂ] v)) (a, b) = _
  have ht : weightedTensorCore_fiberEquiv c d x (u ⊗ₜ[ℂ] v) =
      (fun p : κ × κ' => (c.triv i.1).continuousLinearMapAt ℂ x u p.1 *
        (d.triv i.2).continuousLinearMapAt ℂ x v p.2) := by
    funext ⟨s, t⟩
    change ((TensorProduct.congr
      ((c.triv i.1).continuousLinearEquivAt ℂ x hi.1).toLinearEquiv
      ((d.triv i.2).continuousLinearEquivAt ℂ x hi.2).toLinearEquiv).trans
        (tensorCoordinates κ κ')) (u ⊗ₜ[ℂ] v) (s, t) = _
    rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, tensorCoordinates_tmul]
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv,
      Trivialization.coe_continuousLinearEquivAt_eq]
  rw [ht, tensorCoreMatrix, matrixComplexAction_kronecker_pure,
    chartChangeMatrix_action_comp _ _ hi.1 hx, chartChangeMatrix_action_comp _ _ hi.2 hy]


variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [DecidableEq ι] [DecidableEq ι']

/-- The genuine native tensor atlas realizes exactly the Kronecker product
of the two weighted smooth projector presentations, after rearranging the
chart and fiber coordinates. -/
public theorem weightedTensorCore_projector_eq :
    (weightedTensorCore_atlas c d).projector =
      Matrix.reindex (Equiv.prodProdProdComm ι κ ι' κ') (Equiv.prodProdProdComm ι κ ι' κ')
        (SmoothFormMatrix.wedgeKronecker c.projector d.projector) := by
  apply SmoothFormMatrix.matrix_eval_injective
  intro x
  ext1 row col
  rcases row with ⟨⟨i, j⟩, ⟨a, b⟩⟩
  rcases col with ⟨⟨k, l⟩, ⟨u, v⟩⟩
  simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
    SmoothFormMatrix.wedgeKronecker_apply, evalDegreeZero_wedge,
    WeightedBundleCharts.projector_apply_weighted]
  have hd : squareWeightSum (fun p => (weightedTensorCore_atlas c d).weight p x) =
      squareWeightSum (fun p => c.weight p x) * squareWeightSum (fun p => d.weight p x) :=
    by simpa only [squareWeightSum_eq_sum, weightedTensorCore_atlas] using
      productSmoothPartition_squareWeightSum c.weight d.weight x
  rw [hd, weightedTensorCore_atlas_weight, weightedTensorCore_atlas_weight]
  by_cases hi : c.weight i x = 0
  · simp [hi]
  by_cases hj : d.weight j x = 0
  · simp [hj]
  by_cases hk : c.weight k x = 0
  · simp [hk]
  by_cases hl : d.weight l x = 0
  · simp [hl]
  have hx : x ∈ tensorCoreBaseSet c d (i, j) :=
    ⟨c.subordinate i (subset_tsupport _ hi), d.subordinate j (subset_tsupport _ hj)⟩
  have hy : x ∈ tensorCoreBaseSet c d (k, l) :=
    ⟨c.subordinate k (subset_tsupport _ hk), d.subordinate l (subset_tsupport _ hl)⟩
  rw [weightedTensorCore_entry c d (i, j) (k, l) hx hy (a, b) (u, v)]
  simp only [Complex.ofReal_mul, div_eq_mul_inv, mul_inv_rev]
  ring



private theorem projectorChernClass_congr_tensor
    {η : Type*} [Fintype η] [DecidableEq η] {p q : Matrix η η (SmoothForm E M 0)}
    (h : p = q) (hp : SmoothFormMatrix.wedge p p = p) (hq : SmoothFormMatrix.wedge q q = q)
    (n : ℕ) :
    SmoothFormMatrix.projectorChernClass p hp n = SmoothFormMatrix.projectorChernClass q hq n := by
  subst q
  rfl

/-- Chern-character tensor multiplicativity for actual native complex
smooth bundles. The left side is computed from an arbitrary weighted
atlas of the geometric tensor bundle, not a chosen fiberwise projector. -/
public theorem weightedTensorCore_bundleChernCharacterComponent_eq [T2Space M] [CompactSpace M] (n : ℕ) :
    bundleChernCharacterComponent (E := E) (κ := κ × κ') (V := (weightedTensorComplexCore c d).Fiber) n =
      ∑ m : ↥(Finset.antidiagonal n),
        cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (SmoothFormMatrix.chernTensorDegree m))
          (deRhamCup
            (bundleChernCharacterComponent (E := E) (κ := κ) (V := V) m.val.1)
            (bundleChernCharacterComponent (E := E) (κ := κ') (V := W) m.val.2)) := by
  rw [bundleChernCharacterComponent_eq (weightedTensorCore_atlas c d),
    WeightedBundleCharts.chernComponent_eq_projector]
  let e := Equiv.prodProdProdComm ι κ ι' κ'
  let p := SmoothFormMatrix.wedgeKronecker c.projector d.projector
  let hp : SmoothFormMatrix.wedge p p = p :=
    SmoothFormMatrix.wedgeKronecker_projector c.isProjector d.isProjector
  have h := projectorChernClass_congr_tensor (weightedTensorCore_projector_eq c d)
    (weightedTensorCore_atlas c d).isProjector (SmoothFormMatrix.wedge_projector_reindex e hp) n
  rw [h, SmoothFormMatrix.projectorChernClass_reindex e hp]
  have ht := SmoothFormMatrix.projectorChernClass_kronecker c.isProjector d.isProjector n
  rw [ht]
  simp only [← WeightedBundleCharts.chernComponent_eq_projector]
  apply Finset.sum_congr rfl
  intro m _
  rw [bundleChernCharacterComponent_eq c, bundleChernCharacterComponent_eq d]


/-- The tensor product of two actual finite-rank smooth complex bundles on a
compact Hausdorff smooth manifold has the degreewise cup-convolution Chern
character. Finite smooth weighted atlases are constructed, not required from
the caller. The more general chart formula shows that those choices do not
affect the Chern character. -/
public theorem bundleChernCharacterComponent_tensor [T2Space M] [CompactSpace M] (n : ℕ) :
    let c := (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2
    let d := (chosenWeightedBundleCharts (E := E) (κ := κ') (V := W)).2
    bundleChernCharacterComponent (E := E) (κ := κ × κ') (V := (weightedTensorComplexCore c d).Fiber) n =
      ∑ m : ↥(Finset.antidiagonal n),
        cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (SmoothFormMatrix.chernTensorDegree m))
          (deRhamCup
            (bundleChernCharacterComponent (E := E) (κ := κ) (V := V) m.val.1)
            (bundleChernCharacterComponent (E := E) (κ := κ') (V := W) m.val.2)) := by
  classical
  exact weightedTensorCore_bundleChernCharacterComponent_eq _ _ n


section IntrinsicTensor

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {T : M → Type*}
  [TopologicalSpace (TotalSpace (τ → ℂ) T)] [∀ x, TopologicalSpace (T x)]
  [∀ x, AddCommMonoid (T x)] [∀ x, Module ℝ (T x)] [∀ x, Module ℂ (T x)]
  [FiberBundle (τ → ℂ) T] [VectorBundle ℝ (τ → ℂ) T] [VectorBundle ℂ (τ → ℂ) T]
  [ContMDiffVectorBundle ∞ (τ → ℂ) T 𝓘(ℝ,E)]

local notation "Iτ" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,τ → ℂ))
local notation "It" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(κ × κ') → ℂ))

/-- The same tensor-product formula holds for any native tensor-bundle
model, as long as the chosen identification of its fibres with the actual
complex tensor products and its inverse are smooth on total spaces.
The conclusion has no dependence on either weighted atlas. -/
public theorem bundleChernCharacterComponent_tensor_of_smoothIso [T2Space M] [CompactSpace M]
    (φ : ∀ x, T x ≃ₗ[ℂ] (V x ⊗[ℂ] W x))
    (hφ : ContMDiff Iτ It ∞ (complexBundleMapTotal (κ := τ) (η := κ × κ') (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).toLinearMap)))
    (hψ : ContMDiff It Iτ ∞ (complexBundleMapTotal (κ := κ × κ') (η := τ) (fun x =>
      ((φ x).trans (weightedTensorCore_fiberEquiv c d x)).symm.toLinearMap))) (n : ℕ) :
    bundleChernCharacterComponent (E := E) (κ := τ) (V := T) n =
      ∑ m : ↥(Finset.antidiagonal n),
        cast (congrArg (SmoothDeRhamCohomology (E := E) (M := M)) (SmoothFormMatrix.chernTensorDegree m))
          (deRhamCup
            (bundleChernCharacterComponent (E := E) (κ := κ) (V := V) m.val.1)
            (bundleChernCharacterComponent (E := E) (κ := κ') (V := W) m.val.2)) :=
  (bundleChernCharacterComponent_eq_of_smoothIso
    (fun x => (φ x).trans (weightedTensorCore_fiberEquiv c d x)) hφ hψ n).trans
      (weightedTensorCore_bundleChernCharacterComponent_eq c d n)

end IntrinsicTensor


end
end TruthMines.Core.Geometry.Hodge
