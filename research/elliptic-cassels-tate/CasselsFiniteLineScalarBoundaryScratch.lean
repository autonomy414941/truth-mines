import CasselsGeometricLineScalarCocycleScratch
import CasselsRationalConstantsDescentScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteLineScalarBoundaryScratch

open WeierstrassCurve Affine
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsTwistedLineCochainScratch CasselsGeometricLineScalarCocycleScratch
open CasselsNormalEmbeddingComparisonScratch CasselsRationalConstantsDescentScratch
open CasselsNativeUnitPrimitiveScratch
open scoped Classical

variable {K F T : Type} [Field K] [Field F] [Field T] [Algebra K F] [Algebra K T]
variable [IsGalois K F] [IsGalois K T] [IsAlgClosed T]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
local notation "G" => Gal(F/K)
local notation "H" => Gal(T/K)
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (W.baseChange T)

private theorem restricted_embedding_commutes (ν : F →ₐ[K] T) (s : H) :
    ν.comp (restrictAlong ν s).toAlgHom = s.toAlgHom.comp ν :=
  AlgHom.ext (restrictAlong_commutes ν s)

/-- The actual line-ratio differential has the same scalar boundary
before or after embedding the finite Galois field into a geometric
overfield. In particular the resulting scalar belongs to the finite
field of definition, not merely to the algebraic closure. -/
theorem exists_finite_line_scalar_boundary (ν : F →ₐ[K] T)
    (a b : PointCocycle W (MonoidHom.id G)) :
    letI := rationalUnitAction W a
    ∃ u : G → G → G → Fˣ, ∀ g h k,
      differential2 (MulDistribMulAction.toMulAut G Lˣ) (lineCochain W (MonoidHom.id G) a b) g h k =
        Units.map (algebraMap F L).toMonoidHom (u g h k) := by
  letI := rationalUnitAction W a
  let q := restrictAlong ν
  let a' := a.push W (MonoidHom.id G) (MonoidHom.id H) q ν (restricted_embedding_commutes ν)
  let b' := b.push W (MonoidHom.id G) (MonoidHom.id H) q ν (restricted_embedding_commutes ν)
  letI := rationalUnitAction W a'
  let i := Units.map (functionFieldMap W ν).toMonoidHom
  let f := lineCochain W (MonoidHom.id G) a b
  let f' := lineCochain W (MonoidHom.id H) a' b'
  let α := MulDistribMulAction.toMulAut G Lˣ
  let β := MulDistribMulAction.toMulAut H Mˣ
  have hf (g h : H) : i (f (q g) (q h)) = f' g h :=
    lineCochain_push W (MonoidHom.id G) (MonoidHom.id H) q ν
      (restricted_embedding_commutes ν) a b g h
  have hi (g : H) (x : Lˣ) : i (α (q g) x) = β g (i x) := by
    apply Units.ext
    exact twistMap_push W (MonoidHom.id G) (MonoidHom.id H) q ν
      (restricted_embedding_commutes ν) a g x.val
  have hd (g h k : H) :
      i (differential2 α f (q g) (q h) (q k)) = differential2 β f' g h k := by
    simp only [differential2,map_mul,map_inv,hi]
    simp only [← q.map_mul,hf]
  have hl (g h k : G) :
      ∃ c : Fˣ, differential2 α f g h k = Units.map (algebraMap F L).toMonoidHom c := by
    obtain ⟨g,rfl⟩ := restrictAlong_surjective ν g
    obtain ⟨h,rfl⟩ := restrictAlong_surjective ν h
    obtain ⟨k,rfl⟩ := restrictAlong_surjective ν k
    obtain ⟨c,hc⟩ := lineCochain_boundary_is_scalar W a' b' g h k
    obtain ⟨p,hp⟩ := scalarUnit_descends W ν _ c ((hd g h k).trans hc.symm)
    exact ⟨p,hp.symm⟩
  choose u hu using hl
  exact ⟨u,hu⟩

#print axioms exists_finite_line_scalar_boundary

end CasselsFiniteLineScalarBoundaryScratch
