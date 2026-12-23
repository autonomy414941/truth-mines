import CasselsWeierstrassSquareIdentityScratch
import CasselsWeierstrassProductFieldScratch
import CasselsFiniteWeierstrassLineDivisorScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassSymmetricLineOneVariableScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsFiniteWeierstrassLineDivisorScratch CasselsWeierstrassSquareIdentityScratch
open scoped Classical WeierstrassCurve.Affine

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "C" => Affine.CoordinateRing W
local notation "L" => Affine.FunctionField W

private theorem XClass_field_value (a : F) :
    algebraMap C L (CoordinateRing.XClass W a) = genericX W - algebraMap F L a := by
  change algebraMap C L (algebraMap F[X] C (X-Polynomial.C a)) = _
  have e := congrArg (fun (j : F[X] →+* L) => j (X - Polynomial.C a))
    (polynomial_algebraMap_eq_aeval W)
  exact e.trans (by simp)

private theorem YClass_line_field_value (a b s : F) :
    algebraMap C L (CoordinateRing.YClass W (linePolynomial a b s)) =
      genericY W - (algebraMap F L b + algebraMap F L s * (genericX W - algebraMap F L a)) := by
  change algebraMap C L (AdjoinRoot.root W.polynomial -
    algebraMap F[X] C (linePolynomial a b s)) = _
  rw [map_sub]
  have e := congrArg (fun (j : F[X] →+* L) => j (linePolynomial a b s))
    (polynomial_algebraMap_eq_aeval W)
  rw [show algebraMap C L (algebraMap F[X] C (linePolynomial a b s)) =
        aeval (genericX W) (linePolynomial a b s) from e]
  simp only [linePolynomial,map_add,map_mul,map_sub,aeval_C,aeval_X,genericY]
  ring

private theorem secant_with_explicit_slope {A : Type} [Field A] (U : WeierstrassCurve.Affine A)
    {a b x y u v : A} (hb : U.Equation a b) (hp : U.Equation x y) (hq : U.Equation u v)
    (hxa : x ≠ a) (hua : u ≠ a) (hxu : x ≠ u) :
    let s := (b - U.negY u v) / (a-u)
    x - U.addX a u s = (y-(b+s*(x-a))) * symmetricCorrection U a b x y u v := by
  have h := symmetricCorrection_secant U hb hp hq hxa hua hxu
  dsimp only at h
  rw [slope_of_X_ne hua.symm] at h
  exact h

/-- Evaluate the inverse of the actual secant unit as the symmetric
correction expression, in the actual one-variable function field. -/
theorem inverse_secant_is_symmetric_correction
    {a b u v : F} (hr : W.Nonsingular a b) (hq : W.Nonsingular u v) (hau : a ≠ u) :
    let i := algebraMap F L
    let B := W.baseChange L
    (((lineUnit W (Point.some a b hr) (-(Point.some u v hq)))⁻¹ : Lˣ) : L) =
      symmetricCorrection B (i a) (i b) (genericX W) (genericY W) (i u) (i v) := by
  let i := algebraMap F L
  let B := W.baseChange L
  let s := W.slope a u b (W.negY u v)
  let t := W.addX a u s
  let n : L := genericY W - (i b + i s * (genericX W - i a))
  let d : L := genericX W - i t
  let Y := coordUnit W (CoordinateRing.YClass W (linePolynomial a b s)) (CoordinateRing.YClass_ne_zero _)
  let X := coordUnit W (CoordinateRing.XClass W t) (CoordinateRing.XClass_ne_zero _)
  have h₀ : lineUnit W (Point.some a b hr) (-(Point.some u v hq)) = Y / X := by
    change lineUnit W (Point.some a b hr) (Point.some u (W.negY u v) _) = _
    simp only [lineUnit,if_neg (fun h : a = u ∧ _ => hau h.1)]
    rfl
  have hY : (Y : L) = n := YClass_line_field_value W a b s
  have hX : (X : L) = d := XClass_field_value W t
  have hn : n ≠ 0 := hY ▸ Y.ne_zero
  have ha : genericX W ≠ i a := fun e =>
    genericX_transcendental W (e.symm ▸ isAlgebraic_algebraMap a)
  have hu : genericX W ≠ i u := fun e =>
    genericX_transcendental W (e.symm ▸ isAlgebraic_algebraMap u)
  have hhneq : i u ≠ i a := fun e => hau (i.injective e.symm)
  have hb : B.Equation (i a) (i b) := hr.1.map i
  have hq' : B.Equation (i u) (i v) := hq.1.map i
  have h : d = n * symmetricCorrection B (i a) (i b) (genericX W) (genericY W) (i u) (i v) := by
    have hneg : B.negY (i u) (i v) = i (W.negY u v) :=
      WeierstrassCurve.Affine.map_negY (W' := W) i u v
    have ht : B.addX (i a) (i u) (i s) = i t :=
      WeierstrassCurve.Affine.map_addX (W' := W) i a u s
    have hs : (i b - i (W.negY u v)) / (i a - i u) = i s := by
      change _ = i (W.slope a u b (W.negY u v))
      rw [slope_of_X_ne hau,map_div₀,map_sub,map_sub]
    have e := secant_with_explicit_slope B hb (generic_equation W) hq' ha hhneq hu
    dsimp only at e
    rw [hneg,hs,ht] at e
    exact e
  rw [h₀,inv_div,Units.val_div_eq_div_val,hX,hY]
  apply (div_eq_iff hn).2
  rw [mul_comm]
  exact h

#print axioms inverse_secant_is_symmetric_correction

end CasselsWeierstrassSymmetricLineOneVariableScratch
