
module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothProjectorKZero

/-!
# The Grothendieck class of a genuine finite-rank smooth complex bundle

A weighted smooth atlas presents a genuine bundle by an idempotent. The
resulting Grothendieck class is independent of the atlas, and its ring
Chern character is exactly the intrinsic geometric character.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle SmoothFormMatrix
open scoped BigOperators ContDiff Manifold DirectSum
noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private theorem wedge_reindex_rect
    {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e : α ≃ α') (f : β ≃ β') (g : γ ≃ γ')
    (a : Matrix α β (SmoothForm E M 0)) (b : Matrix β γ (SmoothForm E M 0)) :
    wedge (Matrix.reindex e f a) (Matrix.reindex f g b) =
      Matrix.reindex e g (wedge a b) := by
  ext1 i j
  simp only [wedge_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact f.symm.sum_comp (fun k => (a (e.symm i) k).wedge (b k (g.symm j)))

namespace SmoothProjectorRep

/-- Choose standard finite coordinates for a projector in arbitrary finite
coordinates. No class calculation depends on the chosen reindexing. -/
def ofFinite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) : SmoothProjectorRep E M :=
  let e := Fintype.equivFin ι
  ⟨Fintype.card ι, Matrix.reindex e e p, wedge_projector_reindex e hp⟩

/-- The Grothendieck class respects the defining equivalence of image bundles. -/
theorem toGrothendieckClass_congr {p q : SmoothProjectorRep E M} (h : p.Equivalent q) :
    p.toGrothendieckClass = q.toGrothendieckClass := by
  apply sub_eq_zero.mp
  rw [toGrothendieckClass, toGrothendieckClass, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact (GrothendieckRelation.equiv p q h).mem_ideal

/-- Rectangular smooth image equivalences survive the choice of finite coordinates. -/
theorem ofFinite_equiv_of_rect
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {p : Matrix ι ι (SmoothForm E M 0)} {q : Matrix κ κ (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q)
    (u : Matrix κ ι (SmoothForm E M 0)) (v : Matrix ι κ (SmoothForm E M 0))
    (hup : wedge u p = u) (hqu : wedge q u = u) (hpv : wedge p v = v) (hvq : wedge v q = v)
    (huv : wedge u v = q) (hvu : wedge v u = p) :
    (ofFinite p hp).Equivalent (ofFinite q hq) := by
  unfold Equivalent
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  change ∃ (u' : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card ι)) (SmoothForm E M 0))
      (v' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) (SmoothForm E M 0)),
    wedge u' (Matrix.reindex e e p) = u' ∧ wedge (Matrix.reindex f f q) u' = u' ∧
      wedge (Matrix.reindex e e p) v' = v' ∧ wedge v' (Matrix.reindex f f q) = v' ∧
      wedge u' v' = Matrix.reindex f f q ∧ wedge v' u' = Matrix.reindex e e p
  refine ⟨Matrix.reindex f e u, Matrix.reindex e f v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wedge_reindex_rect f e e u p, hup]
  · rw [wedge_reindex_rect f f e q u, hqu]
  · rw [wedge_reindex_rect e e f p v, hpv]
  · rw [wedge_reindex_rect e f f v q, hvq]
  · rw [wedge_reindex_rect f e f u v, huv]
  · rw [wedge_reindex_rect e f e v u, hvu]


/-- Choose explicitly specified finite coordinates for a projector. -/
def inCoordinates {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) : SmoothProjectorRep E M :=
  ⟨n, Matrix.reindex e e p, wedge_projector_reindex e hp⟩

private theorem mk_eq_of_mat {n : ℕ} {p q : Matrix (Fin n) (Fin n) (SmoothForm E M 0)}
    (hp : wedge p p = p) (hq : wedge q q = q) (h : p = q) :
    SmoothProjectorRep.mk n p hp = SmoothProjectorRep.mk n q hq := by
  subst q
  rfl

/-- The positive class does not depend on the finite coordinates. -/
theorem ofFinite_class_eq_inCoordinates {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin n) (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    (ofFinite p hp).toGrothendieckClass = (inCoordinates e p hp).toGrothendieckClass := by
  apply toGrothendieckClass_congr
  unfold Equivalent
  let f := Fintype.equivFin ι
  change ∃ (u : Matrix (Fin n) (Fin (Fintype.card ι)) (SmoothForm E M 0))
    (v : Matrix (Fin (Fintype.card ι)) (Fin n) (SmoothForm E M 0)),
    wedge u (Matrix.reindex f f p) = u ∧ wedge (Matrix.reindex e e p) u = u ∧
      wedge (Matrix.reindex f f p) v = v ∧ wedge v (Matrix.reindex e e p) = v ∧
      wedge u v = Matrix.reindex e e p ∧ wedge v u = Matrix.reindex f f p
  refine ⟨Matrix.reindex e f p, Matrix.reindex f e p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wedge_reindex_rect e f f, hp]
  · rw [wedge_reindex_rect e e f, hp]
  · rw [wedge_reindex_rect f f e, hp]
  · rw [wedge_reindex_rect f e e, hp]
  · rw [wedge_reindex_rect e f e, hp]
  · rw [wedge_reindex_rect f e f, hp]

private theorem reindex_twice {ι κ ν A : Type*} (e : ι ≃ κ) (f : κ ≃ ν) (a : Matrix ι ι A) :
    Matrix.reindex f f (Matrix.reindex e e a) =
      Matrix.reindex (e.trans f) (e.trans f) a := rfl

/-- Reindexing a smooth idempotent does not change its positive class. -/
theorem ofFinite_class_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    (ofFinite (Matrix.reindex e e p) (wedge_projector_reindex e hp)).toGrothendieckClass =
      (ofFinite p hp).toGrothendieckClass := by
  let f := Fintype.equivFin κ
  rw [ofFinite_class_eq_inCoordinates (e.trans f) p hp]
  apply congrArg toGrothendieckClass
  exact mk_eq_of_mat _ _ (reindex_twice e f p)

private theorem wedgeKronecker_reindex {ι κ ι' κ' : Type*} (e : ι ≃ ι') (f : κ ≃ κ')
    (p : Matrix ι ι (SmoothForm E M 0)) (q : Matrix κ κ (SmoothForm E M 0)) :
    wedgeKronecker (Matrix.reindex e e p) (Matrix.reindex f f q) =
      Matrix.reindex (e.prodCongr f) (e.prodCongr f) (wedgeKronecker p q) := by
  ext1 i j
  rcases i with ⟨i, i'⟩
  rcases j with ⟨j, j'⟩
  simp only [wedgeKronecker_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]

/-- The Kronecker projector in arbitrary finite coordinates has the
product class in the Grothendieck ring. -/
theorem ofFinite_class_kronecker
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : Matrix ι ι (SmoothForm E M 0)) (q : Matrix κ κ (SmoothForm E M 0))
    (hp : wedge p p = p) (hq : wedge q q = q) :
    (ofFinite (wedgeKronecker p q) (wedgeKronecker_projector hp hq)).toGrothendieckClass =
      (ofFinite p hp).toGrothendieckClass * (ofFinite q hq).toGrothendieckClass := by
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  let g := finProdFinEquiv (m := Fintype.card ι) (n := Fintype.card κ)
  rw [ofFinite_class_eq_inCoordinates ((e.prodCongr f).trans g) _ _, ← toGrothendieckClass_tensor]
  apply congrArg toGrothendieckClass
  apply mk_eq_of_mat
  change Matrix.reindex ((e.prodCongr f).trans g) ((e.prodCongr f).trans g) (wedgeKronecker p q) =
    Matrix.reindex g g (wedgeKronecker (Matrix.reindex e e p) (Matrix.reindex f f q))
  rw [wedgeKronecker_reindex, reindex_twice]

/-- The class also respects equality of projector matrices independently
of the proof of the idempotent equation. -/
theorem ofFinite_class_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : Matrix ι ι (SmoothForm E M 0)} (hp : wedge p p = p) (hq : wedge q q = q) (h : p = q) :
    (ofFinite p hp).toGrothendieckClass = (ofFinite q hq).toGrothendieckClass := by
  subst q
  rfl


variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The Chern character of an arbitrary finite smooth projector's
Grothendieck class is the intrinsic total projector character. -/
theorem grothendieckChernCharacter_ofFinite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    grothendieckChernCharacter (ofFinite p hp).toGrothendieckClass = projectorTotalChernCharacter p hp := by
  rw [grothendieckChernCharacter_class]
  unfold cch ofFinite
  exact projectorTotalChernCharacter_reindex _ hp

end SmoothProjectorRep

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {V : M → Type*}
  [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The positive class presented by any finite weighted atlas on a native
smooth complex vector bundle. -/
def WeightedBundleCharts.grothendieckClass
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι) :
    SmoothProjectorRep.GrothendieckRing (E := E) (M := M) :=
  (SmoothProjectorRep.ofFinite c.projector c.isProjector).toGrothendieckClass

/-- Any two finite weighted atlases on the same bundle give the same
Grothendieck class, by actual smooth inverse maps on their images. -/
theorem WeightedBundleCharts.grothendieckClass_eq
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
    (d : WeightedBundleCharts (E := E) (κ := κ) V ι') :
    c.grothendieckClass = d.grothendieckClass := by
  unfold WeightedBundleCharts.grothendieckClass
  exact SmoothProjectorRep.toGrothendieckClass_congr
    (SmoothProjectorRep.ofFinite_equiv_of_rect c.isProjector d.isProjector
      (c.crossMatrix d) (d.crossMatrix c)
      (by simpa only [projector_eq_crossMatrix] using c.wedge_crossMatrix c d)
      (by simpa only [projector_eq_crossMatrix] using c.wedge_crossMatrix d d)
      (by simpa only [projector_eq_crossMatrix] using d.wedge_crossMatrix c c)
      (by simpa only [projector_eq_crossMatrix] using d.wedge_crossMatrix d c)
      (by simpa only [projector_eq_crossMatrix] using d.wedge_crossMatrix c d)
      (by simpa only [projector_eq_crossMatrix] using c.wedge_crossMatrix d c))

variable [T2Space M] [CompactSpace M]

/-- The positive Grothendieck class of the actual complex bundle over a
compact smooth Hausdorff manifold. -/
@[no_expose] def bundleGrothendieckClass :
    SmoothProjectorRep.GrothendieckRing (E := E) (M := M) := by
  classical
  exact (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2.grothendieckClass

/-- The positive class of a bundle can be evaluated in every finite
weighted atlas. -/
theorem bundleGrothendieckClass_eq
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι) :
    bundleGrothendieckClass (E := E) (κ := κ) (V := V) = c.grothendieckClass := by
  classical
  unfold bundleGrothendieckClass
  exact WeightedBundleCharts.grothendieckClass_eq _ c

/-- The ring Chern character of the actual bundle class agrees with the
intrinsic total smooth de Rham Chern character. -/
theorem grothendieckChernCharacter_bundle :
    SmoothProjectorRep.grothendieckChernCharacter (bundleGrothendieckClass (E := E) (κ := κ) (V := V)) =
      bundleTotalChernCharacter (E := E) (κ := κ) (V := V) := by
  classical
  let c := (chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)).2
  rw [bundleGrothendieckClass_eq c]
  unfold WeightedBundleCharts.grothendieckClass
  rw [SmoothProjectorRep.grothendieckChernCharacter_ofFinite]
  apply DFinsupp.ext
  intro n
  rw [projectorTotalChernCharacter_apply, bundleTotalChernCharacter_apply,
    bundleChernCharacterComponent_eq c, WeightedBundleCharts.chernComponent_eq_projector]



variable {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {W : M → Type*}
  [TopologicalSpace (TotalSpace (κ' → ℂ) W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommMonoid (W x)] [∀ x, Module ℝ (W x)] [∀ x, Module ℂ (W x)]
  [FiberBundle (κ' → ℂ) W] [VectorBundle ℝ (κ' → ℂ) W] [VectorBundle ℂ (κ' → ℂ) W]
  [ContMDiffVectorBundle ∞ (κ' → ℂ) W 𝓘(ℝ, E)]

/-- The positive class of the genuine smooth tensor bundle is the ring
product of the positive classes of the two actual bundles. -/
theorem weightedTensorCore_bundleGrothendieckClass
    (c : WeightedBundleCharts (E := E) (κ := κ) V ι)
    (d : WeightedBundleCharts (E := E) (κ := κ') W ι') :
    bundleGrothendieckClass (E := E) (κ := κ × κ') (V := (weightedTensorComplexCore c d).Fiber) =
      bundleGrothendieckClass (E := E) (κ := κ) (V := V) *
        bundleGrothendieckClass (E := E) (κ := κ') (V := W) := by
  rw [bundleGrothendieckClass_eq (weightedTensorCore_atlas c d), bundleGrothendieckClass_eq c,
    bundleGrothendieckClass_eq d]
  unfold WeightedBundleCharts.grothendieckClass
  let e := Equiv.prodProdProdComm ι κ ι' κ'
  let hp := wedgeKronecker_projector c.isProjector d.isProjector
  have h := SmoothProjectorRep.ofFinite_class_congr (weightedTensorCore_atlas c d).isProjector
    (wedge_projector_reindex e hp) (weightedTensorCore_projector_eq c d)
  rw [h, SmoothProjectorRep.ofFinite_class_reindex _ _ hp,
    SmoothProjectorRep.ofFinite_class_kronecker _ _ c.isProjector d.isProjector]


end
end TruthMines.Core.AlgebraicGeometry.Hodge
