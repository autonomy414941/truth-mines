import CasselsVerticalModelTransportScratch
import CasselsPrimitiveCompletionPolynomialScratch
import CasselsWeierstrassFunctionFieldMapScratch

set_option autoImplicit false
noncomputable section

namespace CasselsRationalFunctionFiniteCoefficientsScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassFunctionFieldMapScratch
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalPrimitiveBasisScratch
open CasselsVerticalModelTransportScratch CasselsPrimitiveCompletionPolynomialScratch
open TruthMines.Core.NumberTheory.Arith.Local IsLocalRing
open scoped Polynomial.Bivariate WithZero Classical

variable {K T : Type} [Field K] [Field T] [Algebra K T]
variable (W : WeierstrassCurve.Affine K)
local notation "C" => WeierstrassCurve.baseChange W T
local notation "L" => Affine.FunctionField C
local notation "A" => Affine.CoordinateRing C

private def basisElement (p q : T[X]) : A :=
  p • (1 : A) + q • AdjoinRoot.root (Affine.polynomial C)

/-- The four coefficients in a rational function's rank-two
numerator and denominator. -/
structure BasisFraction (T : Type) [Semiring T] where
  np : T[X]
  nq : T[X]
  dp : T[X]
  dq : T[X]

def Represents (z : Lˣ) (u : BasisFraction T) : Prop :=
  basisElement W u.np u.nq ≠ 0 ∧ basisElement W u.dp u.dq ≠ 0 ∧
    z.val * algebraMap A L (basisElement W u.dp u.dq) = algebraMap A L (basisElement W u.np u.nq)

theorem exists_basisFraction (z : Lˣ) : ∃ u : BasisFraction T, Represents W z u := by
  obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective A z.val
  obtain ⟨p,q,ha⟩ := CoordinateRing.exists_smul_basis_eq a
  obtain ⟨r,s,hb'⟩ := CoordinateRing.exists_smul_basis_eq b
  have ha' : a ≠ 0 := by
    intro hn
    exact z.ne_zero (by rw [← hz,hn,map_zero,zero_div])
  have hbn : algebraMap A L b ≠ 0 := fun h0 =>
    (nonZeroDivisors.ne_zero hb) ((IsFractionRing.injective A L) (h0.trans (map_zero _).symm))
  have hEq := (eq_div_iff hbn).1 hz.symm
  refine ⟨⟨p,q,r,s⟩,?_,?_,?_⟩
  · change p • (1 : A) + q • CoordinateRing.mk C Y ≠ 0
    rwa [ha]
  · change r • (1 : A) + s • CoordinateRing.mk C Y ≠ 0
    rw [hb']
    exact nonZeroDivisors.ne_zero hb
  · change z.val * algebraMap A L (r • (1 : A) + s • CoordinateRing.mk C Y) =
      algebraMap A L (p • (1 : A) + q • CoordinateRing.mk C Y)
    rwa [hb',ha]

def BasisFraction.units (u : BasisFraction T) : Finset Tˣ :=
  coefficientUnits u.np ∪ coefficientUnits u.nq ∪ coefficientUnits u.dp ∪ coefficientUnits u.dq

section Completed

variable {F : Type} [NormedField F] [IsUltrametricDist F] [Algebra K F]
variable (f : T →ₐ[K] F)
variable [IsNoetherianRing (integers F)]

local notation "R" => integers F
local notation "CF" => WeierstrassCurve.baseChange W F
local notation "LF" => Affine.FunctionField CF

variable (M : WeierstrassCurve.Affine (integers F))
variable (hM : M.map (algebraMap (integers F) F) = WeierstrassCurve.baseChange W F)
variable (π : integers F) (hπ : π ≠ 0)
variable (hker : RingHom.ker (residue (integers F)) = Ideal.span {π})

private theorem generic_polynomial_eval {S : Type} [Field S] (V : WeierstrassCurve.Affine S)
    (q : S[X]) :
    algebraMap V.CoordinateRing V.FunctionField (algebraMap S[X] V.CoordinateRing q) =
      q.eval₂ (algebraMap S V.FunctionField) (genericX V) := by
  have h : (algebraMap V.CoordinateRing V.FunctionField).comp (algebraMap S[X] V.CoordinateRing) =
      Polynomial.eval₂RingHom (algebraMap S V.FunctionField) (genericX V) := by
    apply Polynomial.ringHom_ext
    · intro a
      change algebraMap V.CoordinateRing V.FunctionField (algebraMap S V.CoordinateRing a) =
        Polynomial.eval₂ _ _ (Polynomial.C a)
      rw [Polynomial.eval₂_C,← IsScalarTower.algebraMap_apply]
    · change genericX V = Polynomial.eval₂ _ _ X
      rw [Polynomial.eval₂_X]
  exact DFunLike.congr_fun h q

private theorem liftedPolynomial_image (p : T[X]) (q : R[X])
    (hq : q.map (algebraMap R F) = p.map f.toRingHom) :
    modelCoordinate M CF hM (algebraMap R[X] M.CoordinateRing q) =
      functionFieldMap W f (algebraMap A L (algebraMap T[X] A p)) := by
  rw [modelCoordinate_poly,functionFieldMap_coord,coordinateMap_poly,generic_polynomial_eval,
    ← Polynomial.eval₂_map,hq]

private theorem basis_image_has_value_one (p q : T[X]) (h : basisElement W p q ≠ 0)
    (hp : ∀ a ∈ coefficientUnits p, ‖f a.val‖ = 1)
    (hq : ∀ a ∈ coefficientUnits q, ‖f a.val‖ = 1) :
    modelValuation M CF hM (residue R) π hπ hker
      (functionFieldMap W f (algebraMap A L (basisElement W p q))) = 1 := by
  obtain ⟨p₀,hp₀,hp₁⟩ := exists_primitive_polynomial_lift f.toRingHom p hp
  obtain ⟨q₀,hq₀,hq₁⟩ := exists_primitive_polynomial_lift f.toRingHom q hq
  have he : p ≠ 0 ∨ q ≠ 0 := by
    by_contra! hn
    exact h (by simp [basisElement,hn.1,hn.2])
  let r : M.CoordinateRing := p₀ • (1 : M.CoordinateRing) + q₀ • AdjoinRoot.root M.polynomial
  have hr : specializeCoordinate M (residue R) r ≠ 0 :=
    (specialize_basis_ne_zero M (residue R) p₀ q₀).2 (he.imp hp₁ hq₁)
  have hEq : modelCoordinate M CF hM r =
      functionFieldMap W f (algebraMap A L (basisElement W p q)) := by
    simp only [r,basisElement,Algebra.smul_def,map_add,map_mul,map_one,
      liftedPolynomial_image W f M hM p p₀ hp₀,liftedPolynomial_image W f M hM q q₀ hq₀,
      modelCoordinate_Y]
    have hy := functionFieldMap_Y W f
    change functionFieldMap W f (algebraMap A L (AdjoinRoot.root (Affine.polynomial C))) =
      genericY CF at hy
    rw [hy]
  rw [← hEq,modelValuation_coordinate_eq_one]
  exact hr

/-- At a good place, only the finitely many nonzero coefficients of
one actual rational function affect whether its vertical value is one. -/
theorem basisFraction_image_value_one {z : Lˣ} (u : BasisFraction T) (hu : Represents W z u)
    (h : ∀ a ∈ u.units, ‖f a.val‖ = 1) :
    modelValuation M CF hM (residue R) π hπ hker (functionFieldMap W f z.val) = 1 := by
  let V := modelValuation M CF hM (residue R) π hπ hker
  have hn := basis_image_has_value_one W f M hM π hπ hker u.np u.nq hu.1
    (fun a ha => h a (by simp [BasisFraction.units,ha]))
    (fun a ha => h a (by simp [BasisFraction.units,ha]))
  have hd := basis_image_has_value_one W f M hM π hπ hker u.dp u.dq hu.2.1
    (fun a ha => h a (by simp [BasisFraction.units,ha]))
    (fun a ha => h a (by simp [BasisFraction.units,ha]))
  have e := congrArg (fun x : L => V (functionFieldMap W f x)) hu.2.2
  change V (functionFieldMap W f (z.val * algebraMap A L (basisElement W u.dp u.dq))) =
    V (functionFieldMap W f (algebraMap A L (basisElement W u.np u.nq))) at e
  rw [map_mul,map_mul,hd,hn,mul_one] at e
  exact e

end Completed

#print axioms exists_basisFraction
#print axioms basisFraction_image_value_one

end CasselsRationalFunctionFiniteCoefficientsScratch
