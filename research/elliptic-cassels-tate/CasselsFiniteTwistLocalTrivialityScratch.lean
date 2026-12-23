import CasselsGlobalPointFiniteStageScratch
import CasselsFixedPointOverCompletionEmbeddingScratch
import CasselsLocalShaConjugateCoboundaryScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteTwistLocalTrivialityScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalPointFiniteStageScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsWeierstrassCompletionTwistScratch CasselsPlaceEmbeddingComparisonScratch
open CasselsFixedPointOverCompletionEmbeddingScratch CasselsLocalShaConjugateCoboundaryScratch
open CasselsNativeScalarLiftScratch CasselsNormalEmbeddingComparisonScratch
open WeierstrassCurve Affine MulAction
open scoped Classical

attribute [local instance] qbAlg

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable (W : WeierstrassCurve K) [W.IsElliptic]

local instance : DecidableEq C := Classical.decEq _

private def globalToLocalEmbedding (h : K ≤ C) (v : Place K) :
    letI := incAlg h
    C →ₐ[K] AlgebraicClosure v.Completion :=
  letI := incAlg h
  letI := tower_qb h
  (placeQbarMap K v).comp (IsScalarTower.toAlgHom K C qbar)

private theorem globalToLocalEmbedding_equivariant (h : K ≤ C) [(GKrel K C).Normal]
    (v : Place K) (s : Field.absoluteGaloisGroup v.Completion) :
    letI := incAlg h
    (globalToLocalEmbedding h v).comp (restrictRel h (gkPlaceRestriction K v s)).toAlgHom =
    (absAutOver K v.Completion s).toAlgHom.comp (globalToLocalEmbedding h v) := by
  letI := incAlg h
  letI := tower_qb h
  let f := placeQbarMap K v
  let u := gkPlaceRestriction K v s
  apply AlgHom.ext
  intro x
  have h₁ := inclAlg_restrictRel h u x
  have h₂ := DFunLike.congr_fun (placeQbarMap_commutes K v s) (inclAlg C x)
  exact (congrArg f h₁).trans h₂

private def finitePointAction [Algebra K C] :
    Gal(C/K) →* AddMonoid.End ((W.toAffine.baseChange C).Point) where
  toFun g := CasselsWeierstrassTwistScratch.pointCoeff W.toAffine g
  map_one' := AddMonoidHom.ext fun p => Point.map_id p
  map_mul' g h := AddMonoidHom.ext fun p => (Point.map_map h.toAlgHom g.toAlgHom p).symm

/-- The local primitive in the absolute completion model descends to
a rational point on the actual finite twist, at any upper place.
The change from the global embedding to that upper completion is
handled by a conjugator in the finite Galois group. -/
theorem finite_twistPoint_of_absolute_coboundary (h : K ≤ C) [(GKrel K C).Normal] :
    letI := incAlg h
    letI := galoisRel h
    ∀ (z : GK K → GeometricPoints W)
      (a : PointCocycle W.toAffine (MonoidHom.id Gal(C/K))),
      (∀ g, pointInclusion W h (a.toFun (restrictRel h g)) = z g) →
      ∀ (v : Place K) (w : Place C) (hw : w.comap (algebraMap K C) = v),
        (∃ P : (absPointRep K v.Completion W),
          ∀ s : Field.absoluteGaloisGroup v.Completion,
            (placePointCoeff K v W).hom (z (gkPlaceRestriction K v s)) =
              (absPointRep K v.Completion W).ρ s P - P) →
        hasLocalTwistedPoint W.toAffine a w := by
  letI := incAlg h
  letI := galoisRel h
  letI := tower_qb h
  intro z a ha v w hw hP₀
  obtain ⟨P,hP₀⟩ := hP₀
  let T := AlgebraicClosure v.Completion
  let E := (W.toAffine.baseChange C).Point
  let F := (absPointRep K v.Completion W)
  let S := Field.absoluteGaloisGroup v.Completion
  let e := globalToLocalEmbedding h v
  let r (s : S) := restrictRel h (gkPlaceRestriction K v s)
  let jg (s : S) := upperStabilizerMap hw s
  have heq (s : S) : e.comp (r s).toAlgHom = (absAutOver K v.Completion s).toAlgHom.comp e :=
    globalToLocalEmbedding_equivariant h v s
  obtain ⟨g,hg,hConj⟩ := completion_restriction_conjugate hw e r
    (fun s x => DFunLike.congr_fun (heq s) x)
  let α := finitePointAction (C := C) W
  let β := action F
  let m : E →+ F := Point.map (W' := W.toAffine) e
  have hEquiv (s : S) (p : E) : m (α (r s) p) = β s (m p) := by
    change Point.map e (Point.map (r s).toAlgHom p) =
      Point.map (absAutOver K v.Completion s).toAlgHom (Point.map e p)
    rw [Point.map_map,Point.map_map,heq]
  have hP (s : S) : m (a.toFun (r s)) = β s P - P := by
    let ν := IsScalarTower.toAlgHom K C qbar
    change Point.map ((placeQbarMap K v).comp ν) (a.toFun (r s)) = _
    rw [← Point.map_map]
    change (placePointCoeff K v W).hom (pointInclusion W h (a.toFun (r s))) = _
    rw [ha]
    exact hP₀ s
  let P' : F := P + m (a.toFun g)
  have hShift (s : S) :
      Point.map (placeUpperEmbedding hw) (a.toFun (jg s).val) = β s P' - P' := by
    have hs := conjugate_coboundary_primitive α β m r
      (fun s => (jg s).val) g hConj hEquiv a.toFun a.mul' P hP s
    change Point.map e (Point.map g.toAlgHom (a.toFun (jg s).val)) = _ at hs
    rw [Point.map_map,hg] at hs
    exact hs
  have hFixed : letI := Place.mapAlgebra (algebraMap K C) hw
      letI := Place.mapAlgebra_isGalois hw
      ∀ s : S, restrictAlong (upperCompletionEmbedding hw) s = 1 →
        Point.map (absAutOver K v.Completion s).toAlgHom (show Affine.Point (W.toAffine.baseChange T) from P') =
          (show Affine.Point (W.toAffine.baseChange T) from P') := by
    letI := Place.mapAlgebra (algebraMap K C) hw
    letI := Place.mapAlgebra_isGalois hw
    intro s hs
    have hOne : jg s = 1 := upperStabilizerMap_of_embedding_kernel hw s hs
    have hh := hShift s
    change β s P' = P'
    apply sub_eq_zero.mp
    rw [hOne] at hh
    change Point.map (placeUpperEmbedding hw) (a.toFun 1) = _ at hh
    rw [a.one,map_zero] at hh
    exact hh.symm
  letI := completionAlg (K := K) w
  let κ := upperCompletionRestrictedEmbedding hw
  obtain ⟨Q,hQ⟩ := exists_completionPoint_of_fixed hw W.toAffine
    (show Affine.Point (W.toAffine.baseChange T) from P') hFixed
  refine ⟨-Q,?_⟩
  intro s
  obtain ⟨u,rfl⟩ := upperStabilizerMap_surjective hw s
  have hR :
      (localCocycle W.toAffine a w).toFun (jg u) =
        CasselsWeierstrassTwistScratch.pointCoeff W.toAffine (completionAutHom w (jg u)) Q - Q := by
    apply Point.map_injective κ
    have hc :
        Point.map κ (CasselsWeierstrassTwistScratch.pointCoeff W.toAffine (completionAutHom w (jg u)) Q) =
          β u (Point.map κ Q) := by
      change Point.map κ (Point.map (completionAutHom w (jg u)).toAlgHom Q) =
        Point.map (absAutOver K v.Completion u).toAlgHom (Point.map κ Q)
      rw [Point.map_map,Point.map_map,upperCompletionRestricted_equivariant]
    change Point.map κ (Point.map (completionInclusion w) (a.toFun (jg u).val)) =
      Point.map κ
        (CasselsWeierstrassTwistScratch.pointCoeff W.toAffine (completionAutHom w (jg u)) Q - Q)
    rw [Point.map_map,upperCompletionRestricted_comp,map_sub,hc,hQ]
    exact hShift u
  rw [hR,map_neg]
  abel

#print axioms finite_twistPoint_of_absolute_coboundary

end CasselsFiniteTwistLocalTrivialityScratch
