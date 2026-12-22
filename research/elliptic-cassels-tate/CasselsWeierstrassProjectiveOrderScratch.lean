import CasselsWeierstrassProjectiveDivisorExactScratch
import CasselsWeierstrassNormDegreeDivisorScratch
import CasselsWeierstrassTranslatedOrderScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassProjectiveOrderScratch

open WeierstrassCurve Affine IsDedekindDomain
open CasselsWeierstrassClosedPointEquivScratch CasselsWeierstrassAffineDedekindScratch
open CasselsDegreeZeroOmitPointScratch CasselsNativeFractionalDivisorScratch
open CasselsWeierstrassProjectiveDivisorExactScratch CasselsWeierstrassNormDegreeDivisorScratch
open CasselsWeierstrassTranslatedOrderScratch CasselsWeierstrassTranslationScratch
open CasselsWeierstrassInfinityValuationScratch CasselsPrincipalDivisorOrderScratch
open scoped Classical WithZero

variable {F : Type} [Field F] [IsAlgClosed F]
variable (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "Crd" => W.CoordinateRing
local notation "L" => W.FunctionField
local notation "D₀" => AddMonoidHom.ker (degree W.Point)
local instance : IsDedekindDomain Crd := coordinateRing_isDedekindDomain W

private theorem projectiveToAffine_apply (D : D₀) (P : {P : W.Point // P ≠ 0}) :
    projectiveToAffine W D (affinePointPrimeEquiv W P) = D.val P.val := by
  change (Finsupp.domCongr (affinePointPrimeEquiv W))
      (restrictAway (0 : W.Point) D) (affinePointPrimeEquiv W P) = D.val P.val
  simp [Finsupp.domCongr]

private theorem degree_projectiveToAffine (D : D₀) :
    degree (HeightOneSpectrum Crd) (projectiveToAffine W D) =
      degree {P : W.Point // P ≠ 0} (restrictAway (0 : W.Point) D) := by
  change degree (HeightOneSpectrum Crd)
    ((Finsupp.domCongr (affinePointPrimeEquiv W)) (restrictAway (0 : W.Point) D)) = _
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_eq_mapDomain]
  exact degree_mapDomain _ _

@[simp]
theorem projectiveToAffine_principal (f : Lˣ) :
    projectiveToAffine W (projectivePrincipal W (Additive.ofMul f)) =
      affinePrincipalDivisor (R := Crd) L (Additive.ofMul f) :=
  (projectiveToAffine W).apply_symm_apply _

/-- Every coefficient of the projective principal divisor is the
actual integer order, including the point omitted by the affine model. -/
theorem projectivePrincipal_apply_eq_neg_log (f : Lˣ) (P : W.Point) :
    (projectivePrincipal W (Additive.ofMul f)).val P =
      -WithZero.log (valuationAtPoint W P (f : L)) := by
  cases P with
  | zero =>
    have hV : valuationAtPoint W (0 : W.Point) (f : L) = infinityValuation W (f : L) := by
      change infinityValuation W (translationHom W 0 (f : L)) = _
      rw [translationHom_zero]
      rfl
    change (projectivePrincipal W (Additive.ofMul f)).val 0 =
      -WithZero.log (valuationAtPoint W (0 : W.Point) (f : L))
    rw [hV,omitted_eq_neg_degree,← degree_projectiveToAffine,
      projectiveToAffine_principal,affinePrincipal_degree_eq_log_infinity]
  | some a b h =>
    let P : {P : W.Point // P ≠ 0} := ⟨Point.some a b h,Point.some_ne_zero h⟩
    change (projectivePrincipal W (Additive.ofMul f)).val P.val = _
    rw [← projectiveToAffine_apply W _ P, projectiveToAffine_principal,
      affinePrincipalDivisor_apply_eq_neg_log, valuationAtPoint_some_eq_adic W h]
    rfl

/-- Actual point translations transport the projective principal
divisor with the inverse permutation, including at the origin. -/
theorem projectivePrincipal_translation_apply (f : Lˣ) (P Q : W.Point) :
    (projectivePrincipal W (Additive.ofMul (Units.map (translation W Q).toRingHom f))).val P =
      (projectivePrincipal W (Additive.ofMul f)).val (P+Q) := by
  rw [projectivePrincipal_apply_eq_neg_log,projectivePrincipal_apply_eq_neg_log]
  have h : translationHom W (P+Q) (f : L) =
      translationHom W P (translationHom W Q (f : L)) := by rw [translationHom_add]; rfl
  change -WithZero.log (infinityValuation W
    (translationHom W P (translationHom W Q (f : L)))) =
      -WithZero.log (infinityValuation W (translationHom W (P+Q) (f : L)))
  rw [h]

#print axioms projectivePrincipal_apply_eq_neg_log
#print axioms projectivePrincipal_translation_apply

end CasselsWeierstrassProjectiveOrderScratch
