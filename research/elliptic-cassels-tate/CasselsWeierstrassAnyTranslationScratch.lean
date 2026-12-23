import CasselsWeierstrassGenericPointScratch
import Mathlib.FieldTheory.AlgebraicClosure

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAnyTranslationScratch

open WeierstrassCurve Affine Polynomial
open scoped Classical
open CasselsWeierstrassGenericPointScratch

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "A" => W.CoordinateRing
local notation "L" => W.FunctionField

private abbrev constantPoint : W.Point →+ (W.baseChange L).Point :=
  Point.baseChange (W' := W) F L

local notation "E" => algebraicClosure F L

private abbrev algebraicPointMap : (W.baseChange E).Point →+ (W.baseChange L).Point :=
  Point.map (W' := W) (IsScalarTower.toAlgHom F E L)

private theorem affine_point_over_algebraicClosure {x y : L}
    (h : (W.baseChange L).Nonsingular x y) (hx : ¬Transcendental F x) :
    ∃ P : (W.baseChange E).Point, algebraicPointMap W P = Point.some x y h := by
  let a : E := ⟨x,mem_algebraicClosure_iff.mpr (not_not.mp hx)⟩
  let r := (Polynomial.aeval a : F[X] →ₐ[F] E).toRingHom
  let q := W.polynomial.map r
  have hq : q.Monic := (Affine.monic_polynomial (W := W)).map _
  have hr : (algebraMap E L).comp r = (Polynomial.aeval x : F[X] →ₐ[F] L).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change (algebraMap E L) ((Polynomial.aeval a : F[X] →ₐ[F] E) (C c)) =
        (Polynomial.aeval x : F[X] →ₐ[F] L) (C c)
      rw [Polynomial.aeval_C,Polynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply F E L c).symm
    · change (algebraMap E L) ((Polynomial.aeval a : F[X] →ₐ[F] E) X) =
        (Polynomial.aeval x : F[X] →ₐ[F] L) X
      rw [Polynomial.aeval_X,Polynomial.aeval_X]
      rfl
  have hyE : IsIntegral E y := ⟨q,hq,by
    change q.eval₂ (algebraMap E L) y = 0
    rw [Polynomial.eval₂_map,hr]
    exact (equation_iff_eval₂ W x y).1 h.1⟩
  have hyF : IsIntegral F y := isIntegral_trans y hyE
  let b : E := ⟨y,mem_algebraicClosure_iff'.mpr hyF⟩
  have hP : (W.baseChange E).Nonsingular a b :=
    (W.baseChange_nonsingular (IsScalarTower.toAlgHom F E L).injective a b).1 h
  exact ⟨Point.some a b hP,rfl⟩

private theorem generic_not_algebraicPoint (P : (W.baseChange E).Point) :
    algebraicPointMap W P ≠ genericPoint W := by
  cases P with
  | zero =>
    change 0 ≠ Point.some (genericX W) (genericY W) _
    exact (Point.some_ne_zero _).symm
  | some a b h =>
    intro he
    change Point.some (a : L) (b : L) _ = Point.some (genericX W) (genericY W) _ at he
    have hx := (Point.some.inj he).1
    apply genericX_transcendental W
    rw [← hx]
    exact mem_algebraicClosure_iff.mp a.prop

/-- Translation preserves transcendence of a generic point over any
ground field. An algebraic translated point would lie over the actual
relative algebraic closure, where subtracting the ground-field point
would also make the tautological point algebraic. -/
theorem exists_translated_generic_coords (P : W.Point) :
    ∃ x y : L, ∃ h : (W.baseChange L).Nonsingular x y, Transcendental F x ∧
      Point.some x y h = genericPoint W + constantPoint W P := by
  let Q := genericPoint W + constantPoint W P
  let P₀ : (W.baseChange E).Point := Point.baseChange (W' := W) F E P
  have hP : algebraicPointMap W P₀ = constantPoint W P := by
    cases P <;> rfl
  have hn (S : (W.baseChange E).Point) : algebraicPointMap W S ≠ Q := by
    intro hs
    apply generic_not_algebraicPoint W (S-P₀)
    rw [map_sub,hs,hP,add_sub_cancel_right]
  have h (Q' : (W.baseChange L).Point) (he : Q' = Q) :
      ∃ x y : L, ∃ h : (W.baseChange L).Nonsingular x y, Transcendental F x ∧ Point.some x y h = Q := by
    cases Q' with
    | zero => exact (hn 0 ((map_zero _).trans he)).elim
    | some x y hj =>
      refine ⟨x,y,hj,?_ ,he⟩
      by_contra hx
      obtain ⟨S,hS⟩ := affine_point_over_algebraicClosure W hj hx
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

end CasselsWeierstrassAnyTranslationScratch
