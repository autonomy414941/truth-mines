
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.EvenDeRhamRing
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothTensorBundle

/-!
# The total Chern character, with values in the genuine even de Rham ring

The finite support in real dimensions is provided by the vanishing
of alternating tensors above the dimension. The character is additive
on block sums and multiplicative on tensor products as an equality in
the native graded ring, not only one degree at a time.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix

open scoped BigOperators ContDiff Manifold DirectSum
open Matrix
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The dimension-finite normalized Chern character of a smooth idempotent. -/
@[no_expose] def projectorTotalChernCharacter (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    EvenSmoothDeRham E M :=
  evenDeRhamOfFamily (projectorChernClass p hp)

/-- Every homogeneous coordinate recovers the geometric component. -/
theorem projectorTotalChernCharacter_apply
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (n : ℕ) :
    projectorTotalChernCharacter p hp n = projectorChernClass p hp n := by
  unfold projectorTotalChernCharacter
  exact evenDeRhamOfFamily_apply _ n

/-- The character is additive on block sums in genuine even cohomology. -/
theorem projectorTotalChernCharacter_blockDiagonal
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    projectorTotalChernCharacter (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) =
      projectorTotalChernCharacter p hp + projectorTotalChernCharacter q hq := by
  apply DFinsupp.ext
  intro n
  change projectorTotalChernCharacter (fromBlocks p 0 0 q) (wedge_projector_blockDiagonal hp hq) n =
    projectorTotalChernCharacter p hp n + projectorTotalChernCharacter q hq n
  rw [projectorTotalChernCharacter_apply, projectorTotalChernCharacter_apply, projectorTotalChernCharacter_apply]
  exact projectorChernClass_blockDiagonal hp hq n

/-- The character of the smooth tensor projector is the cup product
in the genuine even de Rham ring. -/
theorem projectorTotalChernCharacter_kronecker
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) :
    projectorTotalChernCharacter (wedgeKronecker p q) (wedgeKronecker_projector hp hq) =
      projectorTotalChernCharacter p hp * projectorTotalChernCharacter q hq := by
  apply DFinsupp.ext
  intro n
  rw [projectorTotalChernCharacter_apply, evenDeRham_mul_apply, projectorChernClass_kronecker]
  apply Finset.sum_congr rfl
  intro m _
  rw [projectorTotalChernCharacter_apply, projectorTotalChernCharacter_apply, evenCup_eq, cast_cast]

/-- Reindexing a projector's coordinates does not change its total character. -/
theorem projectorTotalChernCharacter_reindex (e : ι ≃ κ)
    {p : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) :
    projectorTotalChernCharacter (Matrix.reindex e e p) (wedge_projector_reindex e hp) =
      projectorTotalChernCharacter p hp := by
  apply DFinsupp.ext
  intro n
  rw [projectorTotalChernCharacter_apply, projectorTotalChernCharacter_apply]
  exact projectorChernClass_reindex e hp n

/-- The zero projector has zero character. -/
theorem projectorTotalChernCharacter_zero (h : wedge (0 : Matrix ι ι (SmoothForm E M 0)) 0 = 0) :
    projectorTotalChernCharacter 0 h = 0 := by
  apply DFinsupp.ext
  intro n
  rw [projectorTotalChernCharacter_apply, projectorChernClass_zero, DFinsupp.zero_apply]

/-- A smooth mutually inverse pair of maps of image bundles preserves the
total Chern character. -/
theorem projectorTotalChernCharacter_of_isomorphic_images
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q)
    (u : Matrix κ ι (SmoothForm E M 0)) (v : Matrix ι κ (SmoothForm E M 0))
    (hup : wedge u p = u) (hqu : wedge q u = u) (hpv : wedge p v = v) (hvq : wedge v q = v)
    (huv : wedge u v = q) (hvu : wedge v u = p) :
    projectorTotalChernCharacter p hp = projectorTotalChernCharacter q hq := by
  apply DFinsupp.ext
  intro n
  simp only [projectorTotalChernCharacter_apply]
  exact projectorChernClass_of_isomorphic_images hp hq u v hup hqu hpv hvq huv hvu n

/-- The projector presentation of the trivial complex line. -/
def trivialLineProjector : Matrix (Fin 1) (Fin 1) (SmoothForm E M 0) :=
  Matrix.of fun _ _ => constantZeroForm 1

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem ofHomogeneous_trivialLine :
    ofHomogeneous (trivialLineProjector (E := E) (M := M)) = 1 := by
  ext1 i j
  rw [Subsingleton.elim j i, Matrix.one_apply_eq, ofHomogeneous_apply]
  change DirectSum.of (SmoothForm E M) 0 (constantZeroForm 1) = 1
  rw [← smoothExteriorConstants_apply, map_one]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The trivially presented complex line is a smooth idempotent. -/
theorem trivialLineProjector_isProjector :
    wedge (trivialLineProjector (E := E) (M := M)) trivialLineProjector = trivialLineProjector := by
  apply ofHomogeneous_injective
  change ofHomogeneous (wedge (trivialLineProjector (E := E) (M := M)) trivialLineProjector) =
    ofHomogeneous trivialLineProjector
  rw [ofHomogeneous_wedge, ofHomogeneous_trivialLine, one_mul]

omit [FiniteDimensional ℝ E] in
private theorem exteriorDerivative_trivialLine :
    exteriorDerivative (trivialLineProjector (E := E) (M := M)) = 0 := by
  ext1 i j
  rw [exteriorDerivative_apply]
  change (constantZeroForm (E := E) (M := M) 1).exteriorDerivative = 0
  exact constantZeroForm_exteriorDerivative 1

private theorem projectorChernClass_trivialLine_zeroDegree :
    projectorChernClass (trivialLineProjector (E := E) (M := M)) trivialLineProjector_isProjector 0 =
      deRhamConstant 1 := by
  rw [projectorChernClass_eq, deRhamConstant_eq_class]
  apply congrArg deRhamClass
  apply Subtype.ext
  rw [projectorChernClosedForm_zero, closedConstantZeroForm_val]
  simp [Matrix.trace, Matrix.diag, trivialLineProjector]

private theorem projectorChernClass_trivialLine_positiveDegree (n : ℕ) :
    projectorChernClass (trivialLineProjector (E := E) (M := M)) trivialLineProjector_isProjector (n + 1) = 0 := by
  rw [projectorChernClass_eq]
  have h : projectorChernClosedForm (trivialLineProjector (E := E) (M := M))
      trivialLineProjector_isProjector (n + 1) = 0 := by
    apply Subtype.ext
    apply DirectSum.of_injective (β := SmoothForm E M) (2 * (n + 1))
    rw [of_projectorChernClosedForm, exteriorDerivative_trivialLine, ofHomogeneous_zero,
      zero_pow (by omega), Matrix.mul_zero, Matrix.trace_zero, mul_zero]
    exact (map_zero (DirectSum.of (SmoothForm E M) (2 * (n + 1)))).symm
  rw [h]
  exact deRhamClass_zero (2 * (n + 1))

/-- The Chern character of the trivial complex line is the cohomology unit. -/
theorem projectorTotalChernCharacter_trivialLine :
    projectorTotalChernCharacter (trivialLineProjector (E := E) (M := M))
      trivialLineProjector_isProjector = 1 := by
  apply DFinsupp.ext
  intro n
  rw [projectorTotalChernCharacter_apply, evenSmoothDeRham_one]
  cases n with
  | zero => simpa only [DirectSum.of_eq_same] using
      (projectorChernClass_trivialLine_zeroDegree (E := E) (M := M))
  | succ n => simpa only [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero _)] using
      (projectorChernClass_trivialLine_positiveDegree (E := E) (M := M) n)

end
end TruthMines.Core.AlgebraicGeometry.Hodge.SmoothFormMatrix



namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle
open scoped BigOperators ContDiff Manifold DirectSum
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {V : M → Type*}
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]

/-- The total Chern character of a genuine smooth complex vector bundle
on a compact manifold. -/
@[no_expose] def bundleTotalChernCharacter :
    EvenSmoothDeRham E M :=
  evenDeRhamOfFamily (bundleChernCharacterComponent (κ := κ) (V := V))

/-- The total character recovers the intrinsic class in every even degree. -/
theorem bundleTotalChernCharacter_apply (n : ℕ) :
    bundleTotalChernCharacter (E := E) (κ := κ) (V := V) n =
      bundleChernCharacterComponent (E := E) (κ := κ) (V := V) n := by
  unfold bundleTotalChernCharacter
  exact evenDeRhamOfFamily_apply _ n

variable {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {W : M → Type*}
  [TopologicalSpace (TotalSpace (κ' → ℂ) W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommMonoid (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle (κ' → ℂ) W] [VectorBundle ℝ (κ' → ℂ) W] [VectorBundle ℂ (κ' → ℂ) W]
  [ContMDiffVectorBundle ∞ (κ' → ℂ) W 𝓘(ℝ, E)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- Tensor multiplicativity for the intrinsic total characters of native
smooth complex bundles, in the genuine even de Rham ring. -/
theorem weightedTensorCore_bundleTotalChernCharacter
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
    (d : WeightedBundleCharts (E := E) (κ := κ') W ι') :
    bundleTotalChernCharacter (E := E) (κ := κ × κ') (V := (weightedTensorComplexCore c d).Fiber) =
      bundleTotalChernCharacter (E := E) (κ := κ) (V := V) *
        bundleTotalChernCharacter (E := E) (κ := κ') (V := W) := by
  apply DFinsupp.ext
  intro n
  rw [bundleTotalChernCharacter_apply, weightedTensorCore_bundleChernCharacterComponent_eq,
    evenDeRham_mul_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [bundleTotalChernCharacter_apply, bundleTotalChernCharacter_apply, evenCup_eq, cast_cast]

end
end TruthMines.Core.AlgebraicGeometry.Hodge
