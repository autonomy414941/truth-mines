import CasselsWeierstrassSymmetricProductCorrectionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassReverseChordScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassSymmetricProductCorrectionScratch CasselsFiniteWeierstrassLineDivisorScratch
open scoped Classical WeierstrassCurve.Affine

theorem lineUnit_comm_distinctX {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] {x y z t : F} (h₀ : W.Nonsingular x y) (h₁ : W.Nonsingular z t)
    (hx : x ≠ z) :
    lineUnit W (Point.some x y h₀) (Point.some z t h₁) =
      lineUnit W (Point.some z t h₁) (Point.some x y h₀) := by
  let s := W.slope x z y t
  have hₙ : x-z ≠ 0 := sub_ne_zero.mpr hx
  have hsec : s*(x-z) = y-t := by
    dsimp only [s]
    rw [slope_of_X_ne hx]
    exact div_mul_cancel₀ _ hₙ
  have hsl : W.slope z x t y = s := by
    dsimp only [s]
    rw [slope_of_X_ne hx,slope_of_X_ne hx.symm]
    apply (div_eq_div_iff (sub_ne_zero.mpr hx.symm) hₙ).2
    ring
  have hX : W.addX x z s = W.addX z x s := by unfold WeierstrassCurve.Affine.addX; ring
  have hy : y-s*x = t-s*z := by linear_combination -hsec
  have hY : linePolynomial x y s = linePolynomial z t s := by
    have hC := congrArg Polynomial.C hy
    simp only [linePolynomial,map_sub,map_mul] at hC ⊢
    linear_combination hC
  simp only [lineUnit,if_neg (fun h : x = z ∧ _ => hx h.1),
    if_neg (fun h : z = x ∧ _ => hx.symm h.1)]
  change coordUnit W (CoordinateRing.YClass W (linePolynomial x y s)) _ /
      coordUnit W (CoordinateRing.XClass W (W.addX x z s)) _ =
    coordUnit W (CoordinateRing.YClass W (linePolynomial z t (W.slope z x t y))) _ /
      coordUnit W (CoordinateRing.XClass W (W.addX z x (W.slope z x t y))) _
  apply Units.ext
  simp only [Units.val_div_eq_div_val,coordUnit,Units.val_mk0]
  rw [hsl,hX,hY]

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "L" => Affine.FunctionField W
local notation "M" => Affine.FunctionField (W.baseChange (Affine.FunctionField W))
local instance : (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap F L)).IsElliptic

/-- The reverse gauge chord gives exactly the symmetric square unit,
including the origin. -/
theorem inv_reverse_gauge_chord (R : W.Point) :
    (lineUnit (W.baseChange L) (-genericPoint W)
      (Point.map (W' := W) (Algebra.ofId F L) R))⁻¹ = squareCorrectionUnit W R := by
  cases R with
  | zero =>
    change (lineUnit (W.baseChange L) (-genericPoint W) (0 : (W.baseChange L).Point))⁻¹ = _
    change (lineUnit (W.baseChange L) (-genericPoint W) (0 : (W.baseChange L).Point))⁻¹ = 1
    cases -genericPoint W <;> rfl
  | some x y h =>
    have hx : genericX W ≠ algebraMap F L x := fun hh =>
      genericX_transcendental W (hh.symm ▸ isAlgebraic_algebraMap x)
    change (lineUnit (W.baseChange L)
      (Point.some (genericX W) ((W.baseChange L).negY (genericX W) (genericY W)) _)
      (Point.some (algebraMap F L x) (algebraMap F L y) _))⁻¹ =
      (lineUnit (W.baseChange L) (Point.some (algebraMap F L x) (algebraMap F L y) _)
        (Point.some (genericX W) ((W.baseChange L).negY (genericX W) (genericY W)) _))⁻¹
    apply congrArg (fun Z : Mˣ => Z⁻¹)
    exact lineUnit_comm_distinctX (F := L) (W.baseChange L) _ _ hx

#print axioms inv_reverse_gauge_chord

end CasselsWeierstrassReverseChordScratch
