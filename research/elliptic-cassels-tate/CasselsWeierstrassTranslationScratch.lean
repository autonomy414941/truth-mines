import CasselsWeierstrassGenericPointScratch
import Mathlib.FieldTheory.IsAlgClosed.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTranslationScratch

open WeierstrassCurve Affine Polynomial
open scoped Classical
open CasselsWeierstrassGenericPointScratch

variable {F : Type} [Field F] [IsAlgClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "A" => W.CoordinateRing
local notation "L" => W.FunctionField

private abbrev constantPoint : W.Point →+ (W.baseChange L).Point :=
  Point.baseChange (W' := W) F L

private theorem integral_is_constant {x : L} (h : IsIntegral F x) :
    ∃ u : F, algebraMap F L u = x := by
  have hir := minpoly.irreducible h
  obtain ⟨u,hu⟩ := (IsAlgClosed.splits (minpoly F x)).exists_eval_eq_zero
    (Polynomial.degree_ne_of_natDegree_ne hir.natDegree_pos.ne')
  exact ⟨u,minpoly.root h hu⟩

private theorem affine_point_is_constant {x y : L} (h : (W.baseChange L).Nonsingular x y)
    (hx : ¬Transcendental F x) :
    ∃ P : W.Point, constantPoint W P = Point.some x y h := by
  have hx₀ : IsAlgebraic F x := by
    exact not_not.mp hx
  obtain ⟨a,ha⟩ := integral_is_constant W hx₀.isIntegral
  let p := W.polynomial.map (Polynomial.evalRingHom a)
  have hp : p.Monic := (Affine.monic_polynomial (W := W)).map _
  have hc : (algebraMap F L).comp (Polynomial.evalRingHom a) =
      (Polynomial.aeval x : F[X] →ₐ[F] L).toRingHom := by
    rw [← ha]
    apply RingHom.ext
    intro q
    exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval a q).symm
  have hy₀ : IsIntegral F y := ⟨p,hp,by
    change p.eval₂ (algebraMap F L) y = 0
    rw [Polynomial.eval₂_map,hc]
    exact (equation_iff_eval₂ W x y).1 h.1⟩
  obtain ⟨b,hb⟩ := integral_is_constant W hy₀
  have hP : W.Nonsingular a b := by
    apply (W.map_nonsingular (RingHom.injective (algebraMap F L)) a b).1
    rw [ha,hb]
    exact h
  refine ⟨Point.some a b hP,?_⟩
  change Point.some (algebraMap F L a) (algebraMap F L b) _ = Point.some x y h
  subst x
  subst y
  rfl

private theorem generic_not_constant (P : W.Point) : constantPoint W P ≠ genericPoint W := by
  cases P with
  | zero =>
    change 0 ≠ Point.some (genericX W) (genericY W) _
    exact (Point.some_ne_zero _).symm
  | some a b h =>
    intro he
    change Point.some (algebraMap F L a) (algebraMap F L b) _ =
      Point.some (genericX W) (genericY W) _ at he
    have hx := (Point.some.inj he).1
    apply genericX_transcendental W
    rw [← hx]
    exact isIntegral_algebraMap.isAlgebraic

/-- The translated generic point has transcendental x-coordinate:
a constant translate would make the tautological point constant. -/
theorem exists_translated_generic_coords (P : W.Point) :
    ∃ x y : L, ∃ h : (W.baseChange L).Nonsingular x y, Transcendental F x ∧
      Point.some x y h = genericPoint W + constantPoint W P := by
  let Q := genericPoint W + constantPoint W P
  have hn (S : W.Point) : constantPoint W S ≠ Q := by
    intro hs
    apply generic_not_constant W (S-P)
    rw [map_sub,hs]
    exact add_sub_cancel_right _ _
  have h (Q' : (W.baseChange L).Point) (he : Q' = Q) :
      ∃ x y : L, ∃ h : (W.baseChange L).Nonsingular x y, Transcendental F x ∧ Point.some x y h = Q := by
    cases Q' with
    | zero => exact (hn 0 ((map_zero _).trans he)).elim
    | some x y hj =>
      refine ⟨x,y,hj,?_ ,he⟩
      by_contra hx
      obtain ⟨S,hS⟩ := affine_point_is_constant W hj hx
      exact hn S (hS.trans he)
  exact h Q rfl

private structure TranslationData {K T : Type} [Field K] [Field T] [Algebra K T]
    (C : WeierstrassCurve.Affine T) where
  x : T
  y : T
  nonsingular : C.Nonsingular x y
  nonconstant : Transcendental K x

private theorem some_congr {T : Type} [Field T] {C : WeierstrassCurve.Affine T}
    {x y x' y' : T} (h : C.Nonsingular x y) (h' : C.Nonsingular x' y')
    (hx : x = x') (hy : y = y') : Point.some x y h = Point.some x' y' h' := by
  subst x'
  subst y'
  rfl

private theorem exists_translationData (P : W.Point) :
    ∃ d : TranslationData (K := F) (W.baseChange L), Point.some d.x d.y d.nonsingular =
      genericPoint W + constantPoint W P := by
  obtain ⟨x,y,h,hx,he⟩ := exists_translated_generic_coords W P
  exact ⟨⟨x,y,h,hx⟩,he⟩

private def translationData (P : W.Point) : TranslationData (K := F) (W.baseChange L) :=
  Classical.choose (exists_translationData W P)

/-- Pullback by translation on the actual Weierstrass function field. -/
def translationHom (P : W.Point) : L →ₐ[F] L :=
  let d := translationData W P
  rationalEvaluation W d.x d.y d.nonsingular.1 d.nonconstant

theorem translationHom_on_generic (P : W.Point) :
    Point.map (W' := W) (translationHom W P) (genericPoint W) =
      genericPoint W + constantPoint W P := by
  let d := translationData W P
  refine Eq.trans ?_ (Classical.choose_spec (exists_translationData W P))
  change Point.some (translationHom W P (genericX W)) (translationHom W P (genericY W)) _ =
    Point.some d.x d.y d.nonsingular
  have hx : translationHom W P (genericX W) = d.x :=
    rationalEvaluation_genericX W d.x d.y d.nonsingular.1 d.nonconstant
  have hy : translationHom W P (genericY W) = d.y :=
    rationalEvaluation_genericY W d.x d.y d.nonsingular.1 d.nonconstant
  exact some_congr _ _ hx hy

private theorem algHom_eq_of_genericMap_eq {f g : L →ₐ[F] L}
    (h : Point.map (W' := W) f (genericPoint W) = Point.map (W' := W) g (genericPoint W)) :
    f = g := by
  change Point.some (f (genericX W)) (f (genericY W)) _ =
    Point.some (g (genericX W)) (g (genericY W)) _ at h
  exact rationalHom_ext W (Point.some.inj h).1 (Point.some.inj h).2

theorem translationHom_zero : translationHom W 0 = AlgHom.id F L := by
  apply algHom_eq_of_genericMap_eq W
  rw [translationHom_on_generic, map_zero, add_zero]
  exact (Point.map_id _).symm

theorem translationHom_add (P Q : W.Point) :
    translationHom W (P+Q) = (translationHom W P).comp (translationHom W Q) := by
  apply algHom_eq_of_genericMap_eq W
  rw [translationHom_on_generic, ← Point.map_map, translationHom_on_generic]
  simp only [map_add,translationHom_on_generic]
  have hq := Point.map_baseChange (W' := W) (translationHom W P) Q
  change (Point.map (W' := W) (translationHom W P)) (constantPoint W Q) =
    constantPoint W Q at hq
  rw [hq,add_assoc]

/-- The actual rational-function automorphism induced by translation,
with inverse translation by the opposite point. -/
def translation (P : W.Point) : L ≃ₐ[F] L :=
  AlgEquiv.ofAlgHom (translationHom W P) (translationHom W (-P))
    (by rw [← translationHom_add,add_neg_cancel,translationHom_zero])
    (by rw [← translationHom_add,neg_add_cancel,translationHom_zero])

#print axioms exists_translated_generic_coords
#print axioms translationHom_add
#print axioms translation

end CasselsWeierstrassTranslationScratch
