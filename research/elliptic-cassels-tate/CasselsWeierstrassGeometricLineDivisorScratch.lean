import CasselsFiniteWeierstrassLineDivisorScratch
import CasselsWeierstrassProjectiveDivisorExactScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassGeometricLineDivisorScratch

open WeierstrassCurve Affine CoordinateRing IsDedekindDomain FractionalIdeal
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassProjectiveDivisorExactScratch
open CasselsWeierstrassClosedPointEquivScratch CasselsNativeFractionalDivisorScratch
open CasselsDegreeZeroOmitPointScratch CasselsWeierstrassAffineDedekindScratch
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [IsAlgClosed F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "R" => W.CoordinateRing
local notation "L" => W.FunctionField
local notation "D₀" => AddMonoidHom.ker (degree W.Point)
local notation "Div" => HeightOneSpectrum R →₀ ℤ

local instance : IsDedekindDomain R := coordinateRing_isDedekindDomain W

/-- The genuine degree-zero divisor `[P]-[O]`. -/
def pointDiv (P : W.Point) : D₀ :=
  ⟨Finsupp.single P 1 - Finsupp.single 0 1, by
    change degree W.Point (Finsupp.single P 1 - Finsupp.single 0 1) = 0
    rw [map_sub,degree_single,degree_single,sub_self]⟩

private theorem image_pointDiv_nonzero (P : W.Point) (hP : P ≠ 0) :
    projectiveToAffine W (pointDiv W P) = Finsupp.single (affinePointPrime W ⟨P,hP⟩) 1 := by
  let e := affinePointPrimeEquiv W
  let Q : {x : W.Point // x ≠ 0} := ⟨P,hP⟩
  apply Finsupp.ext
  intro p
  let Z := e.symm p
  change ((Finsupp.single P 1 - Finsupp.single 0 1) : W.Point →₀ ℤ) Z.val =
    Finsupp.single (e Q) 1 p
  rw [Finsupp.sub_apply,Finsupp.single_eq_of_ne Z.prop,sub_zero]
  have hEq : Z.val = P ↔ p = e Q := by
    constructor
    · intro h
      exact (e.apply_symm_apply p).symm.trans (congrArg e (Subtype.ext h))
    · intro h
      exact congrArg Subtype.val ((congrArg e.symm h).trans (e.symm_apply_apply Q))
  by_cases he : Z.val = P
  · have hp := hEq.1 he
    have hL : Finsupp.single P (1 : ℤ) Z.val = 1 := by
      rw [he,Finsupp.single_eq_same]
    have hR : Finsupp.single (e Q) (1 : ℤ) p = 1 := by
      rw [hp,Finsupp.single_eq_same]
    exact hL.trans hR.symm
  · rw [Finsupp.single_eq_of_ne he,Finsupp.single_eq_of_ne (fun h => he (hEq.2 h))]

private theorem pointIdeal_divisor (P : W.Point) :
    fractionalDivisorEquiv L (Additive.ofMul (pointIdeal W P)) =
      projectiveToAffine W (pointDiv W P) := by
  cases P with
  | zero =>
    have h : pointDiv W (0 : W.Point) = 0 := by
      apply Subtype.ext
      exact sub_self _
    change fractionalDivisorEquiv L (Additive.ofMul 1) =
      projectiveToAffine W (pointDiv W (0 : W.Point))
    rw [h]
    exact (map_zero (fractionalDivisorEquiv L)).trans (map_zero (projectiveToAffine W)).symm
  | some x y h =>
    let P := Point.some x y h
    let p := affinePointPrime W ⟨P,Point.some_ne_zero h⟩
    rw [image_pointDiv_nonzero W P (Point.some_ne_zero h)]
    apply Finsupp.ext
    intro q
    rw [fractionalDivisorEquiv_apply]
    change FractionalIdeal.count L q (p.asIdeal : FractionalIdeal R⁰ L) = Finsupp.single p 1 q
    rw [FractionalIdeal.count_maximal]
    by_cases he : q = p
    · simp [he]
    · simp [he,Ne.symm he]

/-- The explicit rational line unit has the genuine geometric
principal divisor `[P]+[Q]-[P+Q]-[O]`. -/
theorem lineUnit_projectivePrincipal (P Q : W.Point) :
    projectivePrincipal W (Additive.ofMul (lineUnit W P Q)) =
      pointDiv W P + pointDiv W Q - pointDiv W (P+Q) := by
  apply (projectiveToAffine W).injective
  change (projectiveToAffine W)
    ((projectiveToAffine W).symm (affinePrincipalDivisor L (Additive.ofMul (lineUnit W P Q)))) =
      (projectiveToAffine W) (pointDiv W P + pointDiv W Q - pointDiv W (P+Q))
  rw [AddEquiv.apply_symm_apply,map_sub,map_add]
  change fractionalDivisorEquiv L (Additive.ofMul (toPrincipalIdeal R L (lineUnit W P Q))) = _
  rw [lineUnit_principal,ofMul_div,ofMul_mul,map_sub,map_add,
    pointIdeal_divisor,pointIdeal_divisor,pointIdeal_divisor]

/-- A ratio of two actual line units gives the genuine four-point
divisor whenever their two endpoint sums agree. -/
theorem fourPoint_projectivePrincipal (P Q S T : W.Point) (h : P+Q = S+T) :
    projectivePrincipal W (Additive.ofMul (lineUnit W P Q / lineUnit W S T)) =
      (pointDiv W P + pointDiv W Q) - (pointDiv W S + pointDiv W T) := by
  rw [ofMul_div,map_sub,lineUnit_projectivePrincipal,lineUnit_projectivePrincipal,h]
  abel

#print axioms lineUnit_projectivePrincipal
#print axioms fourPoint_projectivePrincipal

end CasselsWeierstrassGeometricLineDivisorScratch
