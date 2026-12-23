import CasselsWeierstrassProductInvolutionScratch
import CasselsWeierstrassSymmetricLineOneVariableScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassSymmetricProductCorrectionScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductInvolutionScratch CasselsWeierstrassSquareIdentityScratch
open CasselsWeierstrassSymmetricLineOneVariableScratch CasselsFiniteWeierstrassLineDivisorScratch
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] baseProductAlg

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "L" => Affine.FunctionField W
local notation "M" => Affine.FunctionField (W.baseChange (Affine.FunctionField W))

local instance : (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap F L)).IsElliptic

/-- Actual rational unit for the theorem-of-the-square divisor
correction at the degree-zero divisor [R]-[O]. -/
def squareCorrectionUnit (R : W.Point) : Mˣ :=
  (lineUnit (W.baseChange L) (Point.map (W' := W) (Algebra.ofId F L) R) (-genericPoint W))⁻¹

private theorem correctionUnit_value (a b : F) (h : W.Nonsingular a b) :
    (squareCorrectionUnit W (Point.some a b h) : M) =
      symmetricCorrection (W.baseChange M) (algebraMap F M a) (algebraMap F M b)
        (firstFactor W (genericX W)) (firstFactor W (genericY W))
        (secondFactor W (genericX W)) (secondFactor W (genericY W)) := by
  let i := algebraMap F L
  let V := W.baseChange L
  let a₀ := i a
  let b₀ := i b
  let u := genericX W
  let v := genericY W
  have hR : V.Nonsingular a₀ b₀ := (W.map_nonsingular i.injective a b).2 h
  have hQ : V.Nonsingular u v := (V.equation_iff_nonsingular).1 (generic_equation W)
  have hau : a₀ ≠ u := by
    intro e
    apply genericX_transcendental W
    change algebraMap F L a = genericX W at e
    rw [← e]
    exact isAlgebraic_algebraMap a
  have e := inverse_secant_is_symmetric_correction V hR hQ hau
  rw [firstFactor_X,firstFactor_Y,secondFactor_X,secondFactor_Y]
  exact e

/-- The actual unit is invariant under exchange of the two
tautological points, including R = O. -/
theorem squareCorrectionUnit_swap (R : W.Point) :
    Units.map (productSwapHom W).toMonoidHom (squareCorrectionUnit W R) =
      squareCorrectionUnit W R := by
  cases R with
  | zero =>
    have h : squareCorrectionUnit W (0 : W.Point) = 1 := by
      change (lineUnit (W.baseChange L)
        (0 : (W.baseChange L).Point) (-genericPoint W))⁻¹ = 1
      rfl
    change Units.map (productSwapHom W).toMonoidHom (squareCorrectionUnit W (0 : W.Point)) =
      squareCorrectionUnit W (0 : W.Point)
    rw [h,map_one]
  | some a b h =>
    apply Units.ext
    change productSwapHom W (squareCorrectionUnit W (Point.some a b h) : M) =
      (squareCorrectionUnit W (Point.some a b h) : M)
    rw [correctionUnit_value W a b h]
    let u := firstFactor W (genericX W)
    let v := firstFactor W (genericY W)
    let x := secondFactor W (genericX W)
    let y := secondFactor W (genericY W)
    have e : productSwapHom W (symmetricCorrection (W.baseChange M)
          (algebraMap F M a) (algebraMap F M b) u v x y) =
        symmetricCorrection (W.baseChange M)
          (algebraMap F M a) (algebraMap F M b) x y u v := by
      dsimp only [u,v,x,y,symmetricCorrection]
      simp only [map_div₀,map_sub,map_add,map_mul,productSwap_first,productSwap_second,
        WeierstrassCurve.baseChange,WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃,AlgHom.commutes]
    exact e.trans (symmetricCorrection_swap (W.baseChange M)
      (algebraMap F M a) (algebraMap F M b) x y u v)

#print axioms squareCorrectionUnit_swap

end CasselsWeierstrassSymmetricProductCorrectionScratch
