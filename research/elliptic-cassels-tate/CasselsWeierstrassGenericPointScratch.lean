import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassGenericPointScratch

open WeierstrassCurve Affine Polynomial
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField

/-- The actual two coordinate functions in Mathlib's function field. -/
def genericX : L := algebraMap Crd L (algebraMap F[X] Crd X)

def genericY : L := algebraMap Crd L (AdjoinRoot.root W.polynomial)

private def coefficientInclusion : F[X] →ₐ[F] L :=
  (IsScalarTower.toAlgHom F Crd L).comp (IsScalarTower.toAlgHom F F[X] Crd)

private theorem evaluate_genericX : (aeval (genericX W) : F[X] →ₐ[F] L) = coefficientInclusion W := by
  apply Polynomial.algHom_ext
  rw [Polynomial.aeval_X]
  rfl

theorem genericX_transcendental : Transcendental F (genericX W) := by
  apply (transcendental_iff_injective).2
  rw [evaluate_genericX W]
  exact (IsFractionRing.injective Crd L).comp (FaithfulSMul.algebraMap_injective F[X] Crd)

variable {T : Type} [Field T] [Algebra F T]

theorem equation_iff_eval₂ (x y : T) :
    (W.baseChange T).Equation x y ↔ W.polynomial.eval₂ (aeval x : F[X] →ₐ[F] T).toRingHom y = 0 := by
  rw [Affine.equation_iff',Affine.polynomial]
  have hX : (aeval x : F[X] →ₐ[F] T).toRingHom X = x := aeval_X x
  have hC (z : F) : (aeval x : F[X] →ₐ[F] T).toRingHom (C z) = algebraMap F T z :=
    aeval_C x z
  simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    map_mul,map_add,map_pow,hX,hC,add_mul,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,add_assoc]

theorem generic_equation : (W.baseChange L).Equation (genericX W) (genericY W) := by
  rw [equation_iff_eval₂ W, evaluate_genericX W]
  change W.polynomial.eval₂ ((algebraMap Crd L).comp (AdjoinRoot.of W.polynomial))
    ((algebraMap Crd L) (AdjoinRoot.root W.polynomial)) = 0
  rw [← Polynomial.hom_eval₂,AdjoinRoot.eval₂_root,map_zero]

/-- The tautological actual elliptic point, not an independent
indeterminate pair with an assumed relation. -/
def genericPoint [W.IsElliptic] : (W.baseChange L).Point := by
  letI : (W.baseChange L).IsElliptic :=
    inferInstanceAs (W.map (algebraMap F L)).IsElliptic
  exact Point.mk (generic_equation W)

/-- Evaluation in an actual point lands in the given field, at the
level of the coordinate ring with the same Weierstrass equation. -/
def coordinateEvaluation (x y : T) (h : (W.baseChange T).Equation x y) :
    Crd →ₐ[F] T :=
  AdjoinRoot.liftAlgHom W.polynomial (aeval x) y ((equation_iff_eval₂ W x y).1 h)

theorem coordinateEvaluation_injective (x y : T) (h : (W.baseChange T).Equation x y)
    (hx : Transcendental F x) : Function.Injective (coordinateEvaluation W x y h) := by
  let g := coordinateEvaluation W x y h
  have hg : g.toRingHom.comp (algebraMap F[X] Crd) = (aeval x : F[X] →ₐ[F] T).toRingHom :=
    AdjoinRoot.lift_comp_of ((equation_iff_eval₂ W x y).1 h)
  let : Module.Finite F[X] Crd := Module.Finite.of_basis (CoordinateRing.basis W)
  apply (injective_iff_map_eq_zero g).2
  intro z hz
  let p := minpoly F[X] z
  have hI : IsIntegral F[X] z := Algebra.IsIntegral.isIntegral z
  have he : p.eval₂ (algebraMap F[X] Crd) z = 0 := minpoly.aeval F[X] z
  have he' := congrArg g he
  change g.toRingHom (p.eval₂ (algebraMap F[X] Crd) z) = g.toRingHom 0 at he'
  rw [Polynomial.hom_eval₂,hg,show g.toRingHom z = 0 from hz,
    Polynomial.eval₂_at_zero] at he'
  have hz' : (aeval x : F[X] →ₐ[F] T) (p.coeff 0) = 0 :=
    he'.trans g.toRingHom.map_zero
  have hin := (transcendental_iff_injective).1 hx
  have hp : p.coeff 0 = 0 := hin (hz'.trans (map_zero _).symm)
  by_contra hn
  obtain ⟨p',hpp⟩ := Polynomial.X_dvd_iff.2 hp
  have hpM : p.Monic := minpoly.monic hI
  have hpM' : p'.Monic := by
    unfold Polynomial.Monic at *
    rwa [hpp,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_X,one_mul] at hpM
  have he'₀ : Polynomial.aeval z p' = 0 := by
    change Polynomial.aeval z p = 0 at he
    rw [hpp,map_mul,aeval_X,mul_eq_zero] at he
    exact he.resolve_left hn
  have hl : p.natDegree ≤ p'.natDegree :=
    Polynomial.natDegree_le_natDegree (minpoly.min F[X] z hpM' he'₀)
  rw [hpp,Polynomial.natDegree_X_mul hpM'.ne_zero] at hl
  omega

/-- Evaluation of rational functions at a point with transcendental
x-coordinate. This supplies translation by an actual curve point once
the translated generic point is shown to remain nonconstant. -/
def rationalEvaluation (x y : T) (h : (W.baseChange T).Equation x y)
    (hx : Transcendental F x) : L →ₐ[F] T where
  toRingHom := IsFractionRing.lift (coordinateEvaluation_injective W x y h hx)
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply F Crd L]
    exact (IsFractionRing.lift_algebraMap (coordinateEvaluation_injective W x y h hx) _).trans
      ((coordinateEvaluation W x y h).commutes a)

@[simp]
theorem rationalEvaluation_genericX (x y : T) (h : (W.baseChange T).Equation x y)
    (hx : Transcendental F x) : rationalEvaluation W x y h hx (genericX W) = x := by
  change IsFractionRing.lift (coordinateEvaluation_injective W x y h hx) (genericX W) = x
  rw [genericX,IsFractionRing.lift_algebraMap]
  change AdjoinRoot.liftAlgHom W.polynomial (aeval x) y ((equation_iff_eval₂ W x y).1 h)
    (AdjoinRoot.of W.polynomial X) = x
  exact (AdjoinRoot.liftAlgHom_of W.polynomial (aeval x) y
    ((equation_iff_eval₂ W x y).1 h) X).trans (aeval_X x)

@[simp]
theorem rationalEvaluation_genericY (x y : T) (h : (W.baseChange T).Equation x y)
    (hx : Transcendental F x) : rationalEvaluation W x y h hx (genericY W) = y := by
  change IsFractionRing.lift (coordinateEvaluation_injective W x y h hx) (genericY W) = y
  rw [genericY,IsFractionRing.lift_algebraMap]
  change AdjoinRoot.liftAlgHom W.polynomial (aeval x) y ((equation_iff_eval₂ W x y).1 h)
    (AdjoinRoot.root W.polynomial) = y
  exact AdjoinRoot.liftAlgHom_root ..

/-- The two generic coordinates determine a field map. This is
the basis for proving the actual translation composition law. -/
theorem rationalHom_ext {r s : L →ₐ[F] T}
    (hX : r (genericX W) = s (genericX W)) (hY : r (genericY W) = s (genericY W)) : r = s := by
  let r₀ := r.comp (IsScalarTower.toAlgHom F Crd L)
  let s₀ := s.comp (IsScalarTower.toAlgHom F Crd L)
  have he : r₀ = s₀ := AdjoinRoot.algHom_ext'
    (Polynomial.algHom_ext hX) hY
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := Crd)
  intro a
  exact congrArg (fun k : Crd →ₐ[F] T => k a) he

#print axioms genericPoint
#print axioms rationalEvaluation_genericX
#print axioms rationalEvaluation_genericY

end CasselsWeierstrassGenericPointScratch
