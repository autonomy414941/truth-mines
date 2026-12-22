import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassSquareIdentityScratch

open WeierstrassCurve Affine Polynomial
open scoped Polynomial.Bivariate Classical

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)

/-- A symmetric rational difference quotient for a degree-zero divisor
class on a long Weierstrass model. -/
def symmetricCorrection (a b x y u v : F) : F :=
  (((y+b+W.a₁*x+W.a₃)/(x-a))-((v+b+W.a₁*u+W.a₃)/(u-a))) / (x-u)

theorem symmetricCorrection_swap (a b x y u v : F) :
    symmetricCorrection W a b x y u v = symmetricCorrection W a b u v x y := by
  unfold symmetricCorrection
  rw [show (u-x) = -(x-u) by ring,
    show (v+b+W.a₁*u+W.a₃)/(u-a) - (y+b+W.a₁*x+W.a₃)/(x-a) =
       -((y+b+W.a₁*x+W.a₃)/(x-a) - (v+b+W.a₁*u+W.a₃)/(u-a)) by ring,
    neg_div_neg_eq]

/-- In either variable the same difference quotient is the ratio of
the vertical class at the sum and the Weierstrass secant class.
This algebraic identity imposes no short-model or characteristic
restriction. -/
theorem symmetricCorrection_secant {a b x y u v : F}
    (hb : W.Equation a b) (hp : W.Equation x y) (hq : W.Equation u v)
    (hxa : x ≠ a) (hua : u ≠ a) (hxu : x ≠ u) :
    let s := W.slope a u b (W.negY u v)
    x - W.addX a u s =
      (y-(b+s*(x-a))) * symmetricCorrection W a b x y u v := by
  let s := W.slope a u b (W.negY u v)
  let l := b+s*(x-a)
  have hneg : W.Equation u (W.negY u v) := (W.equation_neg u v).mpr hq
  have hs : s = (-v-W.a₁*u-W.a₃-b)/(u-a) := by
    unfold s
    rw [slope_of_X_ne hua.symm,negY]
    field_simp [sub_ne_zero.mpr hua,sub_ne_zero.mpr hua.symm] <;> ring
  have hfactor := W.addPolynomial_slope hb hneg (fun h => hua h.1.symm)
  change W.addPolynomial a b s = _ at hfactor
  have h := congrArg (fun p : F[X][Y] => p.evalEval x y) (W.C_addPolynomial a b s)
  have hh : W.polynomial.evalEval x y = 0 := hp
  rw [evalEval_C,hfactor] at h
  simp only [Polynomial.eval_neg,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,evalEval_add,evalEval_mul,evalEval_sub,evalEval_X,evalEval_C,
    W.evalEval_negPolynomial,hh,add_zero,linePolynomial] at h
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,negY] at h
  have h₁ : (x-W.addX a u s)*((x-a)*(x-u)) = (y-l)*(l+y+W.a₁*x+W.a₃) := by
    change -((x-a)*(x-u)*(x-W.addX a u s)) =
      (y-(s*(x-a)+b))*(-y-W.a₁*x-W.a₃-(s*(x-a)+b)) at h
    unfold l
    linear_combination -h
  have h₂ : symmetricCorrection W a b x y u v * ((x-a)*(x-u)) =
      l+y+W.a₁*x+W.a₃ := by
    rw [symmetricCorrection]
    unfold l
    rw [hs]
    field_simp [sub_ne_zero.mpr hxa,sub_ne_zero.mpr hua,sub_ne_zero.mpr hxu] <;> ring
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxu))
  change (x-W.addX a u s)*((x-a)*(x-u)) =
    ((y-l)*symmetricCorrection W a b x y u v)*((x-a)*(x-u))
  rw [mul_assoc,h₂,h₁]

#print axioms symmetricCorrection_swap
#print axioms symmetricCorrection_secant

end CasselsWeierstrassSquareIdentityScratch
