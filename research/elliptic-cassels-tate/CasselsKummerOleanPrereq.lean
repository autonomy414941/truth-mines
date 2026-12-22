module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.NumberTheory.Arith.Local.Action
public import TruthMines.Core.NumberTheory.Arith.Local.Basic
public import TruthMines.Core.NumberTheory.Arith.Local.Frob
public import TruthMines.Core.NumberTheory.Arith.Local.PointedFrob
public import TruthMines.Core.NumberTheory.Arith.Local.Unramified
public import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import TruthMines.Core.NumberTheory.Arith.Relative
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.GeometricTrace
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary
public import TruthMines.Core.NumberTheory.Transcendence.Shared.PadicSpread
public import Mathlib.Algebra.Module.Torsion.Field

@[expose] public section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical

noncomputable section
namespace CasselsIntegralSecantScratch

variable {A : Type} [NormedField A] [IsUltrametricDist A]

private theorem addB {a b : A} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖a + b‖ ≤ R :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

private theorem subB {a b : A} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖a - b‖ ≤ R := by
  rw [sub_eq_add_neg]
  exact addB ha (norm_neg b ▸ hb)

private theorem addLt {a b : A} {R : ℝ} (ha : ‖a‖ < R) (hb : ‖b‖ < R) :
    ‖a + b‖ < R :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)

private theorem subLt {a b : A} {R : ℝ} (ha : ‖a‖ < R) (hb : ‖b‖ < R) :
    ‖a - b‖ < R := by
  rw [sub_eq_add_neg]
  exact addLt ha (norm_neg b ▸ hb)

private theorem largeTerm {a b : A} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  apply le_antisymm ((IsUltrametricDist.norm_add_le_max a b).trans (max_eq_left h.le).le)
  by_contra! hl
  have hh := IsUltrametricDist.norm_add_le_max (a+b) (-b)
  rw [add_neg_cancel_right, norm_neg] at hh
  exact (not_lt_of_ge hh) (max_lt hl h)

omit [IsUltrametricDist A] in
private theorem mulB {x y : A} {R S : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ S) :
    ‖x*y‖ ≤ R*S := by
  rw [norm_mul]
  exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

omit [IsUltrametricDist A] in
private theorem mulOne {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  simpa only [one_mul] using mulB hx hy

omit [IsUltrametricDist A] in
private theorem mulSmall {x y : A} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

private theorem twoB : ‖(2 : A)‖ ≤ 1 := by
  rw [show (2 : A) = 1+1 by ring]
  exact addB (norm_one.le) (norm_one.le)

abbrev I (A : Type) [NormedField A] [IsUltrametricDist A] := integers A
abbrev intMap (A : Type) [NormedField A] [IsUltrametricDist A] : I A →+* A := (integers A).subtype
abbrev gen (W : WeierstrassCurve.Affine (I A)) : WeierstrassCurve.Affine A := W.map (intMap A)
abbrev red (W : WeierstrassCurve.Affine (I A)) : WeierstrassCurve.Affine (res A) :=
  W.map (residue (I A))

private theorem a₁B (W : WeierstrassCurve.Affine (I A)) : ‖(gen W).a₁‖ ≤ 1 :=
  norm_coe_le_one W.a₁

private theorem a₂B (W : WeierstrassCurve.Affine (I A)) : ‖(gen W).a₂‖ ≤ 1 :=
  norm_coe_le_one W.a₂

private theorem a₃B (W : WeierstrassCurve.Affine (I A)) : ‖(gen W).a₃‖ ≤ 1 :=
  norm_coe_le_one W.a₃

private theorem a₄B (W : WeierstrassCurve.Affine (I A)) : ‖(gen W).a₄‖ ≤ 1 :=
  norm_coe_le_one W.a₄

private theorem a₆B (W : WeierstrassCurve.Affine (I A)) : ‖(gen W).a₆‖ ≤ 1 :=
  norm_coe_le_one W.a₆

theorem integralY_of_integralX (W : WeierstrassCurve.Affine (I A))
    {x y : A} (h : (gen W).Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  by_contra! hy
  rw [equation_iff] at h
  have hx₂ : ‖x^2‖ ≤ 1 := by rw [pow_two]; exact mulOne hx hx
  have hx₃ : ‖x^3‖ ≤ 1 := by rw [show x^3=x^2*x by ring]; exact mulOne hx₂ hx
  let b := (gen W).a₁ * x + (gen W).a₃
  have hb : ‖b‖ ≤ 1 := addB (mulOne (a₁B W) hx) (a₃B W)
  have hby : ‖b*y‖ ≤ ‖y‖ := by
    simpa only [one_mul] using mulB hb (le_refl ‖y‖)
  have hdom : ‖b*y‖ < ‖y^2‖ := by
    rw [norm_pow]
    exact hby.trans_lt (by nlinarith)
  have hle : ‖x^3 + (gen W).a₂*x^2 + (gen W).a₄*x + (gen W).a₆‖ ≤ 1 :=
    addB (addB (addB hx₃ (mulOne (a₂B W) hx₂)) (mulOne (a₄B W) hx)) (a₆B W)
  have hm : y^2 + b*y = x^3 + (gen W).a₂*x^2 + (gen W).a₄*x + (gen W).a₆ := by
    calc
      _ = y ^ 2 + (gen W).a₁ * x * y + (gen W).a₃ * y := by dsimp [b]; ring
      _ = _ := h
  rw [← hm, largeTerm hdom, norm_pow] at hle
  nlinarith

theorem integralNegY (W : WeierstrassCurve.Affine (I A))
    {x y : A} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(gen W).negY x y‖ ≤ 1 := by
  rw [negY]
  exact subB (subB (by rwa [norm_neg]) (mulOne (a₁B W) hx)) (a₃B W)

omit [IsUltrametricDist A] in
theorem slope_line_second (W : WeierstrassCurve.Affine A) {x₁ x₂ y₁ y₂ : A}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hn : ¬ (x₁=x₂ ∧ y₁=W.negY x₂ y₂)) :
    W.slope x₁ x₂ y₁ y₂ * (x₂-x₁) + y₁ = y₂ := by
  by_cases hx : x₁=x₂
  · have hy := Y_eq_of_Y_ne h₁ h₂ hx (fun hy => hn ⟨hx,hy⟩)
    rw [← hx,sub_self,mul_zero,zero_add,hy]
  · rw [slope_of_X_ne hx]
    field_simp
    ring

omit [IsUltrametricDist A] in
theorem addPolynomial_pairwise (W : WeierstrassCurve.Affine A) {x₁ x₂ y₁ y₂ : A}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hn : ¬ (x₁=x₂ ∧ y₁=W.negY x₂ y₂)) :
    let l := W.slope x₁ x₂ y₁ y₂
    let x₃ := W.addX x₁ x₂ l
    2*x₁*l^2+(W.a₁*x₁-2*y₁-W.a₃)*l+(-W.a₁*y₁+W.a₄) =
      x₁*x₂+x₁*x₃+x₂*x₃ := by
  have hh := addPolynomial_slope h₁ h₂ hn
  rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at hh
  exact congrArg Cubic.c hh

theorem slope_sq_bound (W : WeierstrassCurve.Affine (I A)) {x₁ x₂ x₃ l : A}
    (hX : x₃ = (gen W).addX x₁ x₂ l) {B : ℝ}
    (hB : 1 ≤ B) (hx₁ : ‖x₁‖ ≤ B) (hx₂ : ‖x₂‖ ≤ B) (hx₃ : ‖x₃‖ ≤ B) :
    ‖l‖^2 ≤ B := by
  by_cases hl : ‖l‖ ≤ 1
  · exact (pow_le_one₀ (norm_nonneg _) hl).trans hB
  · have hl' : 1 < ‖l‖ := lt_of_not_ge hl
    have hs : ‖(gen W).a₁*l - (gen W).a₂‖ ≤ ‖l‖ := subB
      (by simpa only [one_mul] using mulB (a₁B W) (le_refl ‖l‖))
      ((a₂B W).trans hl'.le)
    have hz : ‖(gen W).a₁*l - (gen W).a₂‖ < ‖l^2‖ := by
      rw [norm_pow]
      exact hs.trans_lt (by nlinarith)
    have hsum : x₁+x₂+x₃ = l^2 + ((gen W).a₁*l - (gen W).a₂) := by
      rw [hX,addX]; ring
    have hb := addB (addB hx₁ hx₂) hx₃
    rw [hsum,largeTerm hz,norm_pow] at hb
    exact hb

/-- A secant or tangent through an integral point cannot have its two remaining
intersections with equal, nonintegral abscissa norms. -/
theorem secant_other_integral (W : WeierstrassCurve.Affine (I A))
    {x₁ x₂ y₁ y₂ : A} (h₁ : (gen W).Equation x₁ y₁) (h₂ : (gen W).Equation x₂ y₂)
    (hn : ¬ (x₁=x₂ ∧ y₁=(gen W).negY x₂ y₂))
    (hx₁ : ‖x₁‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1)
    (heq : ‖(gen W).addX x₁ x₂ ((gen W).slope x₁ x₂ y₁ y₂)‖ = ‖x₂‖) :
    ‖x₂‖ ≤ 1 := by
  by_contra! h₂x
  let V := gen W
  let l := V.slope x₁ x₂ y₁ y₂
  let x₃ := V.addX x₁ x₂ l
  let R := ‖x₂‖
  have hR : 1 < R := h₂x
  have h₃ : ‖x₃‖ = R := heq
  have hL := slope_sq_bound W (show x₃ = V.addX x₁ x₂ l from rfl) hR.le
    (hx₁.trans hR.le) (le_refl R) h₃.le
  have hl : ‖l‖ ≤ R := by
    by_cases h : ‖l‖ ≤ 1
    · exact h.trans hR.le
    · exact (show ‖l‖ ≤ ‖l‖^2 by have h' : 1 < ‖l‖ := lt_of_not_ge h; nlinarith).trans hL
  have hFirst : ‖2*x₁*l^2‖ ≤ R := by
    have hh := mulB (mulOne twoB hx₁) (show ‖l^2‖ ≤ R from norm_pow l 2 ▸ hL)
    simpa only [one_mul] using hh
  have hc : ‖V.a₁*x₁-2*y₁-V.a₃‖ ≤ 1 :=
    subB (subB (mulOne (a₁B W) hx₁) (mulOne twoB hy₁)) (a₃B W)
  have hSecond : ‖(V.a₁*x₁-2*y₁-V.a₃)*l‖ ≤ R := by
    simpa only [one_mul] using mulB hc hl
  have hThird : ‖-V.a₁*y₁+V.a₄‖ ≤ R := by
    have h' : ‖-V.a₁‖ ≤ 1 := by rw [norm_neg]; exact a₁B W
    exact (addB (mulOne h' hy₁) (a₄B W)).trans hR.le
  have hPoly : ‖2*x₁*l^2+(V.a₁*x₁-2*y₁-V.a₃)*l+(-V.a₁*y₁+V.a₄)‖ ≤ R :=
    addB (addB hFirst hSecond) hThird
  have hDom : ‖x₁*x₂+x₁*x₃‖ < ‖x₂*x₃‖ := by
    rw [norm_mul,h₃]
    have h₁b : ‖x₁*x₂‖ ≤ R := by simpa only [one_mul] using mulB hx₁ (le_refl R)
    have h₂b : ‖x₁*x₃‖ ≤ R := by simpa only [one_mul] using mulB hx₁ h₃.le
    exact (addB h₁b h₂b).trans_lt (by change R < R*R; nlinarith)
  have hp := addPolynomial_pairwise V h₁ h₂ hn
  change 2*x₁*l^2+(V.a₁*x₁-2*y₁-V.a₃)*l+(-V.a₁*y₁+V.a₄) =
    x₁*x₂+x₁*x₃+x₂*x₃ at hp
  rw [hp, add_comm (x₁*x₂+x₁*x₃),largeTerm hDom,norm_mul,h₃] at hPoly
  change R*R ≤ R at hPoly
  nlinarith

omit [IsUltrametricDist A] in
theorem eval_derivative_line (W : WeierstrassCurve.Affine A) (x y l t : A) :
    (W.addPolynomial x y l).derivative.eval t =
      W.polynomialX.evalEval t (l*(t-x)+y) + l * W.polynomialY.evalEval t (l*(t-x)+y) := by
  rw [addPolynomial_eq,Cubic.toPoly]
  simp only [derivative_neg, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X,
    derivative_C, eval_neg, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero,
    evalEval_polynomialX, evalEval_polynomialY]
  ring

theorem integralSmooth_not_both_small (W : WeierstrassCurve.Affine (I A)) [(red W).IsElliptic]
    {x y : A} (h : (gen W).Equation x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ¬(‖(gen W).polynomialX.evalEval x y‖ < 1 ∧
      ‖(gen W).polynomialY.evalEval x y‖ < 1) := by
  let x₀ : I A := ⟨x,hx⟩
  let y₀ : I A := ⟨y,hy⟩
  have H : W.Equation x₀ y₀ := (map_equation (W := W) (f := intMap A) Subtype.val_injective x₀ y₀).1 h
  have hred : (red W).Equation (residue (I A) x₀) (residue (I A) y₀) :=
    H.map (residue (I A))
  have hn := (red W).equation_iff_nonsingular.mp hred
  intro b
  have hpX :
      (intMap A) (W.polynomialX.evalEval x₀ y₀) = (gen W).polynomialX.evalEval x y := by
    change (intMap A) (W.polynomialX.evalEval x₀ y₀) =
      (gen W).polynomialX.evalEval ((intMap A) x₀) ((intMap A) y₀)
    rw [map_polynomialX, map_mapRingHom_evalEval]
  have hpY :
      (intMap A) (W.polynomialY.evalEval x₀ y₀) = (gen W).polynomialY.evalEval x y := by
    change (intMap A) (W.polynomialY.evalEval x₀ y₀) =
      (gen W).polynomialY.evalEval ((intMap A) x₀) ((intMap A) y₀)
    rw [map_polynomialY, map_mapRingHom_evalEval]
  have hu : residue (I A) (W.polynomialX.evalEval x₀ y₀) = 0 :=
    residue_eq_zero_iff_norm.mpr (by change ‖(intMap A) _‖ < 1; rw [hpX]; exact b.1)
  have hv : residue (I A) (W.polynomialY.evalEval x₀ y₀) = 0 :=
    residue_eq_zero_iff_norm.mpr (by change ‖(intMap A) _‖ < 1; rw [hpY]; exact b.2)
  rcases hn.2 with hn|hn
  · apply hn
    rw [map_polynomialX, map_mapRingHom_evalEval, hu]
  · apply hn
    rw [map_polynomialY, map_mapRingHom_evalEval, hv]

/-- For a good integral Weierstrass model, a secant anchored at an integral
point cannot have two other integral intersections that reduce to inverse points
with the same abscissa and the same positively oriented ordinate. -/
theorem secant_integral_residue_obstruction (W : WeierstrassCurve.Affine (I A))
    [(red W).IsElliptic] {x₁ x₂ y₁ y₂ : A}
    (h₁ : (gen W).Equation x₁ y₁) (h₂ : (gen W).Equation x₂ y₂)
    (hn : ¬(x₁=x₂ ∧ y₁=(gen W).negY x₂ y₂))
    (hx₁ : ‖x₁‖ ≤ 1) (hx₂ : ‖x₂‖ ≤ 1) (hy₂ : ‖y₂‖ ≤ 1)
    (hx₃ : ‖(gen W).addX x₁ x₂ ((gen W).slope x₁ x₂ y₁ y₂)‖ ≤ 1)
    (hxclose : ‖(gen W).addX x₁ x₂ ((gen W).slope x₁ x₂ y₁ y₂)-x₂‖ < 1)
    (hclose : ‖(gen W).negAddY x₁ x₂ y₁ ((gen W).slope x₁ x₂ y₁ y₂) -
      (gen W).negY x₂ y₂‖ < 1) : False := by
  let V := gen W
  let l := V.slope x₁ x₂ y₁ y₂
  let x₃ := V.addX x₁ x₂ l
  have hL := slope_sq_bound W (show x₃ = V.addX x₁ x₂ l from rfl)
    (le_refl 1) hx₁ hx₂ hx₃
  have hl : ‖l‖ ≤ 1 := by nlinarith [norm_nonneg l]
  have hl₂ : l*(x₂-x₁)+y₁=y₂ := slope_line_second V h₁ h₂ hn
  have hyc : ‖V.negAddY x₁ x₂ y₁ l-y₂‖ < 1 := by
    rw [← hl₂,negAddY,show l*(x₃-x₁)+y₁-(l*(x₂-x₁)+y₁)= (x₃-x₂)*l by ring]
    exact mulSmall hxclose hl
  have hsmallY : ‖V.polynomialY.evalEval x₂ y₂‖ < 1 := by
    rw [evalEval_polynomialY,
      show 2*y₂+V.a₁*x₂+V.a₃ =
        (V.negAddY x₁ x₂ y₁ l - V.negY x₂ y₂) - (V.negAddY x₁ x₂ y₁ l - y₂) by
          rw [negY]; ring]
    exact subLt hclose hyc
  have he : (V.addPolynomial x₁ y₁ l).derivative.eval x₂ = -((x₂-x₁)*(x₂-x₃)) := by
    change (V.addPolynomial x₁ y₁ (V.slope x₁ x₂ y₁ y₂)).derivative.eval x₂ = _
    rw [derivative_addPolynomial_slope (W := V) h₁ h₂ hn]
    simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, mul_zero, zero_mul, zero_add, add_zero]
    rfl
  have hder : ‖(V.addPolynomial x₁ y₁ l).derivative.eval x₂‖ < 1 := by
    have hdiff : ‖x₂-x₃‖ < 1 := by
      rw [← norm_neg (x₂-x₃),neg_sub]
      exact hxclose
    rw [he,norm_neg, mul_comm]
    exact mulSmall hdiff (subB hx₂ hx₁)
  rw [eval_derivative_line,hl₂] at hder
  have hsmallX : ‖V.polynomialX.evalEval x₂ y₂‖ < 1 := by
    rw [show V.polynomialX.evalEval x₂ y₂ =
      (V.polynomialX.evalEval x₂ y₂ + l * V.polynomialY.evalEval x₂ y₂) -
        l * V.polynomialY.evalEval x₂ y₂ by ring]
    exact subLt hder (by rw [mul_comm]; exact mulSmall hsmallY hl)
  exact integralSmooth_not_both_small W h₂ hx₂ hy₂ ⟨hsmallX,hsmallY⟩



/-- An affine integral point cannot be the nonzero difference between a point
and its inertia conjugate on a good-reduction Weierstrass model. This does not
construct or assume a group scheme over the valuation ring. -/
theorem inertia_integral_translate_impossible {p : ℕ} [Fact p.Prime]
    (W : WeierstrassCurve.Affine (I (Qpbar p))) [(red W).IsElliptic]
    (g : GQp p) (hg : g ∈ inertia p) {x₁ y₁ x₂ y₂ : Qpbar p}
    (h₁ : (gen W).Nonsingular x₁ y₁) (h₂ : (gen W).Nonsingular x₂ y₂)
    (h₃ : (gen W).Nonsingular (g x₂) (g y₂))
    (he : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ = Point.some (g x₂) (g y₂) h₃)
    (hx₁ : ‖x₁‖ ≤ 1) (hy₁ : ‖y₁‖ ≤ 1) : False := by
  let V := gen W
  have hn : ¬(x₁=x₂ ∧ y₁=V.negY x₂ y₂) := by
    rintro ⟨hx,hy⟩
    have e := Point.add_of_Y_eq (W := V) (h₁ := h₁) (h₂ := h₂) hx hy
    rw [e] at he
    exact Point.some_ne_zero h₃ he.symm
  rw [Point.add_some (W:=V) hn,Point.some.injEq] at he
  let l := V.slope x₁ x₂ y₁ y₂
  have h₃x : V.addX x₁ x₂ l = g x₂ := he.1
  have hgx : ‖g x₂‖ = ‖x₂‖ :=
    (isometry_algHom g.toAlgHom).norm_map_of_map_zero (map_zero _) _
  have hx₂ := secant_other_integral W h₁.1 h₂.1 hn hx₁ hy₁
    (h₃x.symm ▸ hgx)
  have hy₂ := integralY_of_integralX W h₂.1 hx₂
  have hcX := (mem_inertia_iff_norm.mp hg) x₂ hx₂
  have hcY := (mem_inertia_iff_norm.mp hg) y₂ hy₂
  have hdiff : ‖V.negY (g x₂) (g y₂) - V.negY x₂ y₂‖ < 1 := by
    rw [show V.negY (g x₂) (g y₂) - V.negY x₂ y₂ =
      -(g y₂-y₂) - (g x₂-x₂)*V.a₁ by rw [negY,negY]; ring]
    exact subLt (by rwa [norm_neg]) (mulSmall hcX (a₁B W))
  have hny : V.negAddY x₁ x₂ y₁ l = V.negY (g x₂) (g y₂) := by
    have hh : V.addY x₁ x₂ y₁ l = g y₂ := he.2
    rw [← h₃x, ← hh, addY, negY_negY]
  refine secant_integral_residue_obstruction W h₁.1 h₂.1 hn hx₁ hx₂ hy₂ ?_ ?_ ?_
  · change ‖V.addX x₁ x₂ l‖ ≤ 1
    rw [h₃x,hgx]
    exact hx₂
  · change ‖V.addX x₁ x₂ l - x₂‖ < 1
    rw [h₃x]
    exact hcX
  · change ‖V.negAddY x₁ x₂ y₁ l - V.negY x₂ y₂‖ < 1
    rw [hny]
    exact hdiff


end CasselsIntegralSecantScratch
section
open Polynomial PrimeSpectrum

namespace CasselsFiniteTorsionSpread
open TruthMines.Core.NumberTheory.EllipticArithmetic

private theorem basicOpen_subset_range_of_injective
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    (f : R →+* A) (hf : Function.Injective f) (hfp : f.FinitePresentation) :
    ∃ r : R, r ≠ 0 ∧ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap f) := by
  let oR : PrimeSpectrum R := ⟨⊥,Ideal.isPrime_bot⟩
  let oA : PrimeSpectrum A := ⟨⊥,Ideal.isPrime_bot⟩
  have hoe : PrimeSpectrum.comap f oA = oR := by
    ext r
    change f r ∈ (⊥ : Ideal A) ↔ r ∈ (⊥ : Ideal R)
    simp only [Ideal.mem_bot]
    exact ⟨fun h => hf (h.trans (map_zero f).symm), fun h => h.symm ▸ map_zero f⟩
  have ho : oR ∈ Set.range (PrimeSpectrum.comap f) := ⟨oA,hoe⟩
  obtain ⟨V,hV⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2
    (PrimeSpectrum.isConstructible_range_comap hfp)
  rw [← hV] at ho
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at ho
  obtain ⟨C,hC,ho⟩ := ho
  change oR ∈ zeroLocus (Set.range C.g) ∧ oR ∉ zeroLocus {C.f} at ho
  have heng (i : Fin C.n) : C.g i = 0 := Ideal.mem_bot.1 (ho.1 ⟨i,rfl⟩)
  refine ⟨C.f, ?_, ?_⟩
  · intro hc
    apply ho.2
    rintro r ⟨rfl⟩
    exact Ideal.mem_bot.2 hc
  · intro x hx
    rw [← hV]
    simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨C,hC,?_,?_⟩
    · rintro y ⟨i,rfl⟩
      rw [heng i]
      exact x.asIdeal.zero_mem
    · simpa only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff] using hx

theorem finite_exceptional_specializations
    {F A : Type*} [Field F] [IsAlgClosed F] [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A]
    (f : F[X] →ₐ[F] A) (hf : Function.Injective f) :
    ∃ p : F[X], p ≠ 0 ∧ ∀ x : F, p.eval x ≠ 0 →
      ∃ q : A →ₐ[F] F, q (f X) = x := by
  have hcomp : f.toRingHom.comp Polynomial.C = algebraMap F A :=
    RingHom.ext fun x => f.commutes x
  have hp : f.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_comp_finiteType (Polynomial.C : F →+* F[X])
    · rw [hcomp, RingHom.finitePresentation_algebraMap]
      exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
    · change (algebraMap F F[X]).FiniteType
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨p,hn,hs⟩ := basicOpen_subset_range_of_injective f.toRingHom hf hp
  refine ⟨p,hn,fun x hx => ?_⟩
  let M := RingHom.ker (Polynomial.evalRingHom x)
  have hm : M.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a : F => ⟨C a,eval_C⟩)
  let a : PrimeSpectrum F[X] := ⟨M,hm.isPrime⟩
  have ha : a ∈ (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum F[X])) := by
    change p ∉ M
    exact hx
  obtain ⟨b,hb⟩ := hs ha
  obtain ⟨N,hN,hbN⟩ := b.asIdeal.exists_le_maximal b.isPrime.ne_top
  have he : M = N.comap f.toRingHom := by
    apply hm.eq_of_le (Ideal.comap_ne_top f.toRingHom hN.ne_top)
    have hb' : b.asIdeal.comap f.toRingHom = M := congrArg PrimeSpectrum.asIdeal hb
    rw [← hb']
    exact Ideal.comap_mono hbN
  have : N.IsMaximal := hN
  let _ : Field (A ⧸ N) := Ideal.Quotient.field N
  have := finite_of_finite_type_of_isJacobsonRing F (A ⧸ N)
  let e : F ≃ₐ[F] A ⧸ N := AlgEquiv.ofBijective (Algebra.ofId F (A ⧸ N))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F))
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F N), ?_⟩
  apply e.injective
  change e (e.symm (Ideal.Quotient.mk N (f X))) = e x
  rw [e.apply_symm_apply]
  change Ideal.Quotient.mk N (f X) = algebraMap F (A ⧸ N) x
  have hxm : X - C x ∈ M := by
    change (X - C x).eval x = 0
    simp
  have hxn : f (X - C x) ∈ N := by
    change X - C x ∈ N.comap f.toRingHom
    rw [← he]
    exact hxm
  have hz := (Ideal.Quotient.eq_zero_iff_mem).2 hxn
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz.trans (congrArg (Ideal.Quotient.mk N) (f.commutes x))


end CasselsFiniteTorsionSpread
end

section
namespace CasselsFiniteTorsionSpread
open TruthMines.Core.NumberTheory.EllipticArithmetic

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

private theorem subgroup_of_finite_compl {M : Type*} [AddGroup M] [Infinite M]
    (H : AddSubgroup M) (h : ((H : Set M)ᶜ).Finite) : H = ⊤ := by
  apply top_unique
  intro a _
  have hinj : Function.Injective (fun z : M => a - z) := by
    intro x y hxy
    exact (Equiv.subLeft a).injective hxy
  have hf : ((fun z : M => a-z) ⁻¹' (H : Set M)ᶜ).Finite :=
    Set.Finite.preimage hinj.injOn h
  obtain ⟨z,hz⟩ := (h.union hf).exists_notMem
  have h₁ : z ∈ H := by
    by_contra hn
    exact hz (Or.inl hn)
  have h₂ : a-z ∈ H := by
    by_contra hn
    exact hz (Or.inr hn)
  simpa only [sub_add_cancel] using H.add_mem h₂ h₁

section

variable {F : Type*} [Field F] [IsAlgClosed F] [Infinite F] [DecidableEq F]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]

omit [Infinite F] [DecidableEq F] in
private theorem point_of_given_x (x : F) : ∃ y : F, W.Nonsingular x y := by
  let p : F[X] := X^2 + C (W.a₁*x+W.a₃)*X - C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
  have hc : p.coeff 2 = 1 := by
    simp only [p, coeff_sub, coeff_add, coeff_X_pow_self, coeff_mul_X, coeff_C,
      Nat.reduceEqDiff, ite_false, add_zero, sub_zero]
  have hd : p.degree ≠ 0 := by
    intro h
    have hlt : p.degree < 2 := by rw [h]; norm_num
    rw [Polynomial.coeff_eq_zero_of_degree_lt hlt] at hc
    exact zero_ne_one hc
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root p hd
  refine ⟨y, W.equation_iff_nonsingular.1 ((W.equation_iff' x y).2 ?_)⟩
  change p.eval y = 0 at hy
  simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

omit [DecidableEq F] in
private theorem infinite_points : Infinite W.Point := by
  let xCoord : W.Point → F := fun P => P.xRep 0
  refine Infinite.of_surjective xCoord ?_
  intro x
  obtain ⟨y,hy⟩ := point_of_given_x W x
  exact ⟨Point.some x y hy,rfl⟩

omit [IsAlgClosed F] [Infinite F] [DecidableEq F] [W.IsElliptic] in
private theorem finite_xRep_fiber (r : Fin 2 → F) :
    (Point.xRep (W' := W) ⁻¹' {r}).Finite := by
  by_cases h : ∃ P : W.Point, P.xRep = r
  · obtain ⟨P,hP⟩ := h
    refine ((Set.finite_singleton (-P)).insert P).subset ?_
    intro Q hQ
    have he : Q.xRep = P.xRep := (Set.mem_singleton_iff.mp hQ).trans hP.symm
    exact Set.mem_insert_iff.mpr (WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep he)
  · exact Set.finite_empty.subset (fun Q hQ => (h ⟨Q,Set.mem_singleton_iff.mp hQ⟩).elim)

/-- It suffices to show that multiplication hits all but finitely many affine
abscissae: the image is a subgroup stable under negation, so both points over
each of those abscissae are already in the image. -/
theorem nsmul_surjective_of_cofinite_x_image (n : ℕ) {S : Set F} (hS : S.Finite)
    (h : ∀ x ∉ S, ∃ P : W.Point, (n • P).xRep = ![x, 1]) :
    Function.Surjective (fun P : W.Point => n • P) := by
  have : Infinite W.Point := infinite_points W
  let fn : W.Point →+ W.Point := {
    toFun := fun P => n • P
    map_zero' := nsmul_zero n
    map_add' := fun P Q => nsmul_add P Q n }
  let H := fn.range
  let T : Set (Fin 2 → F) := (fun x => ![x,1]) '' S
  have hT : T.Finite := hS.image _
  have hf : (Point.xRep (W' := W) ⁻¹' T).Finite :=
    hT.preimage' fun z _ => finite_xRep_fiber W z
  have hc : ((H : Set W.Point)ᶜ).Finite := hf.subset (by
    intro P hP
    cases P with
    | zero => exact (hP H.zero_mem).elim
    | some x y hy =>
        by_cases hx : x ∈ S
        · exact ⟨x,hx,rfl⟩
        · obtain ⟨Q,hQ⟩ := h x hx
          have hq : n • Q ∈ H := ⟨Q,rfl⟩
          have he : (Point.some x y hy).xRep = (n • Q).xRep := hQ.symm
          rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep he with he | he
          · exact (hP (he.symm ▸ hq)).elim
          · exact (hP (he.symm ▸ H.neg_mem hq)).elim)
  have ht := subgroup_of_finite_compl H hc
  intro P
  have hp : P ∈ H := ht.symm ▸ AddSubgroup.mem_top P
  exact (show ∃ Q, fn Q = P from hp)

end


end CasselsFiniteTorsionSpread
end

section
open WeierstrassCurve.Affine

namespace CasselsFiniteTorsionSpread
open TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {R F : Type*} [CommRing R] [Field F] [DecidableEq F]

private structure ChartCoordinates (W : WeierstrassCurve.Affine R) where
  x : R
  y : R
  equation : W.Equation x y

private def tangentDen (W : WeierstrassCurve.Affine R) (x y : R) : R :=
  y - W.negY x y

private def tangentNum (W : WeierstrassCurve.Affine R) (x y : R) : R :=
  3*x^2+2*W.a₂*x+W.a₄-W.a₁*y

private def ChartCoordinates.specialize {W : WeierstrassCurve.Affine R} (f : R →+* F)
    [(W.map f).IsElliptic] (P : ChartCoordinates W) : (W.map f).Point :=
  Point.mk <| P.equation.map f

private structure ChartSum {W : WeierstrassCurve.Affine R} (P Q T : ChartCoordinates W) where
  slope : R
  inverse : R
  chart :
    (P.x = Q.x ∧ P.y = Q.y ∧ tangentDen W P.x P.y * inverse = 1 ∧
      slope * tangentDen W P.x P.y = tangentNum W P.x P.y) ∨
    ((P.x-Q.x)*inverse = 1 ∧ slope*(P.x-Q.x) = P.y-Q.y)
  x_eq : T.x = W.addX P.x Q.x slope
  y_eq : T.y = W.addY P.x Q.x P.y slope

omit [DecidableEq F] in
private theorem map_tangentDen (f : R →+* F) (W : WeierstrassCurve.Affine R) (x y : R) :
    f (tangentDen W x y) = tangentDen (W.map f) (f x) (f y) := by
  simp only [tangentDen, map_sub, map_negY]

omit [DecidableEq F] in
private theorem map_tangentNum (f : R →+* F) (W : WeierstrassCurve.Affine R) (x y : R) :
    f (tangentNum W x y) = tangentNum (W.map f) (f x) (f y) := by
  simp only [tangentNum, map_add, map_sub, map_mul, map_pow, map_ofNat,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄]

omit [DecidableEq F] in
private theorem survives (f : R →+* F) {a b : R} (h : a*b = 1) : f a ≠ 0 := by
  intro hz
  have he := congrArg f h
  rw [map_mul, hz, zero_mul, map_one] at he
  exact zero_ne_one he

private theorem ChartSum.specialize {W : WeierstrassCurve.Affine R} (f : R →+* F)
    [(W.map f).IsElliptic] {P Q T : ChartCoordinates W} (h : ChartSum P Q T) :
    P.specialize f + Q.specialize f = T.specialize f := by
  let U := W.map f
  have hX : U.addX (f P.x) (f Q.x) (f h.slope) = f T.x := by
    rw [map_addX, h.x_eq]
  have hY : U.addY (f P.x) (f Q.x) (f P.y) (f h.slope) = f T.y := by
    rw [map_addY, h.y_eq]
  change Point.some _ _ _ + Point.some _ _ _ = Point.some _ _ _
  obtain ⟨hx,hy,hunit,hs⟩ | ⟨hunit,hs⟩ := h.chart
  · have hne : f P.y ≠ U.negY (f Q.x) (f Q.y) := by
      have h' := survives f hunit
      rw [map_tangentDen, tangentDen, sub_ne_zero] at h'
      simpa only [← hx, ← hy] using h'
    have he : f h.slope = U.slope (f P.x) (f Q.x) (f P.y) (f Q.y) := by
      rw [slope_of_Y_ne (congrArg f hx) hne, ← tangentNum, ← tangentDen]
      have h' := survives f hunit
      rw [map_tangentDen] at h'
      apply (eq_div_iff h').2
      simpa only [map_mul, map_tangentNum, map_tangentDen] using congrArg f hs
    rw [Point.add_of_Y_ne hne, Point.some.injEq, ← he]
    exact ⟨hX,hY⟩
  · have hne : f P.x ≠ f Q.x := by simpa only [map_sub,sub_ne_zero] using survives f hunit
    have he : f h.slope = U.slope (f P.x) (f Q.x) (f P.y) (f Q.y) := by
      rw [slope_of_X_ne hne]
      apply (eq_div_iff (sub_ne_zero.mpr hne)).2
      simpa only [map_sub,map_mul] using congrArg f hs
    rw [Point.add_of_X_ne hne, Point.some.injEq, ← he]
    exact ⟨hX,hY⟩


end

end CasselsFiniteTorsionSpread
end

section
open Polynomial WeierstrassCurve.Affine

namespace CasselsFiniteTorsionSpread
open TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [DecidableEq F] [DecidableEq K] [IsAlgClosed F]

private def chartTransport {U V : WeierstrassCurve.Affine F} (e : U=V) :
    U.Point ≃+ V.Point := by
  cases e
  exact AddEquiv.refl _

omit [IsAlgClosed F] in
private theorem chartTransport_some {U V : WeierstrassCurve.Affine F} (e : U=V)
    {x y : F} (h : U.Nonsingular x y) :
    chartTransport e (Point.some x y h) = Point.some x y (e ▸ h) := by
  cases e
  rfl

private theorem cofinite_x_image_of_laurent_trace
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n k : ℕ) (hk : k ≤ n)
    (x y : ℕ → K) (h : ∀ m, (W.map (algebraMap F K)).Nonsingular (x m) (y m))
    (htrace : ∀ m, Point.some (x m) (y m) (h m) =
      (m+1) • Point.some (x 0) (y 0) (h 0))
    (htan : y 0 ≠ (W.map (algebraMap F K)).negY (x 0) (y 0))
    (hsec : ∀ m, m ≠ 0 → x m ≠ x 0)
    (htrans : Transcendental F (x k)) :
    ∃ S : Set F, S.Finite ∧ ∀ a ∉ S, ∃ P : W.Point, ((k+1) • P).xRep = ![a,1] ∧ (n+1) • P ≠ 0 := by
  classical
  let U := W.map (algebraMap F K)
  let d (m : ℕ) : K := if m=0 then tangentDen U (x m) (y m) else x m-x 0
  let s (m : ℕ) := U.slope (x m) (x 0) (y m) (y 0)
  have hd (m : ℕ) : d m ≠ 0 := by
    by_cases hm : m=0
    · subst m
      simpa only [d, ite_eq_left rfl, tangentDen, sub_ne_zero] using htan
    · simpa only [d, ite_eq_right hm, sub_ne_zero] using hsec m hm
  have hv (m : ℕ) : ¬(x m = x 0 ∧ y m = U.negY (x 0) (y 0)) := by
    by_cases hm : m=0
    · subst m
      exact fun hxy => htan hxy.2
    · exact fun hxy => hsec m hm hxy.1
  have hstep (m : ℕ) :
      x (m+1) = U.addX (x m) (x 0) (s m) ∧
      y (m+1) = U.addY (x m) (x 0) (y m) (s m) := by
    have h' : Point.some (x (m+1)) (y (m+1)) (h (m+1)) =
        Point.some (x m) (y m) (h m) + Point.some (x 0) (y 0) (h 0) := by
      rw [htrace (m+1),htrace m,succ_nsmul]
    rw [Point.add_some (hv m),Point.some.injEq] at h'
    exact h'
  let I : Set ℕ := Set.Iic n
  let b (m : ℕ) := (d m)⁻¹
  let G : Set K := ((x '' I ∪ y '' I) ∪ s '' I) ∪ b '' I
  let A := Algebra.adjoin F G
  have hI : I.Finite := Set.finite_Iic _
  let : Algebra.FiniteType F A := Algebra.FiniteType.adjoin_of_finite
    (((hI.image x).union (hI.image y)).union (hI.image s) |>.union (hI.image b))
  let ι : A →+* K := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  let xA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨x m,Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨m,hm,rfl⟩)))⟩
  let yA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨y m,Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨m,hm,rfl⟩)))⟩
  let sA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨s m,Algebra.subset_adjoin (Or.inl (Or.inr ⟨m,hm,rfl⟩))⟩
  let bA (m : ℕ) (hm : m ≤ n) : A :=
    ⟨b m,Algebra.subset_adjoin (Or.inr ⟨m,hm,rfl⟩)⟩
  let V := W.map (algebraMap F A)
  have hV : V.map ι = U := rfl
  let C (m : ℕ) (hm : m ≤ n) : ChartCoordinates V :=
    ⟨xA m hm,yA m hm,(V.map_equation hι _ _).1 (hV.symm ▸ (h m).1)⟩
  have hz : (0:ℕ) ≤ n := Nat.zero_le n
  have Cert (m : ℕ) (hm : m+1 ≤ n) :
      ChartSum (C m (Nat.le_of_succ_le hm)) (C 0 hz) (C (m+1) hm) := by
    let hm' : m ≤ n := Nat.le_of_succ_le hm
    refine ⟨sA m hm',bA m hm',?_,?_,?_⟩
    · by_cases hj : m=0
      · subst m
        apply Or.inl
        refine ⟨rfl,rfl,?_,?_⟩
        · apply hι
          rw [map_mul,map_one,map_tangentDen,hV]
          change tangentDen U (x 0) (y 0) * b 0 = 1
          have hb : d 0 = tangentDen U (x 0) (y 0) := ite_eq_left rfl
          rw [← hb]
          exact mul_inv_cancel₀ (hd 0)
        · apply hι
          rw [map_mul,map_tangentDen,map_tangentNum,hV]
          change s 0 * tangentDen U (x 0) (y 0) = tangentNum U (x 0) (y 0)
          have hb : d 0 = tangentDen U (x 0) (y 0) := ite_eq_left rfl
          change U.slope (x 0) (x 0) (y 0) (y 0) * _ = _
          rw [slope_of_Y_ne rfl htan]
          change tangentNum U (x 0) (y 0) / tangentDen U (x 0) (y 0) * _ = _
          exact div_mul_cancel₀ _ (hb ▸ hd 0)
      · apply Or.inr
        constructor
        · apply hι
          rw [map_mul,map_sub,map_one]
          change (x m-x 0)*b m = 1
          have hb : d m = x m-x 0 := ite_eq_right hj
          rw [← hb]
          exact mul_inv_cancel₀ (hd m)
        · apply hι
          rw [map_mul,map_sub,map_sub]
          change s m * (x m-x 0) = y m-y 0
          change U.slope (x m) (x 0) (y m) (y 0) * _ = _
          rw [slope_of_X_ne (hsec m hj)]
          exact div_mul_cancel₀ _ (sub_ne_zero.mpr (hsec m hj))
    · apply hι
      rw [← map_addX,hV]
      exact (hstep m).1
    · apply hι
      rw [← map_addY,hV]
      exact (hstep m).2
  let f : F[X] →ₐ[F] A := aeval (xA k hk)
  have hf : Function.Injective f :=
    transcendental_iff_injective.1 (Subalgebra.transcendental_iff_transcendental_val.2 htrans)
  obtain ⟨p,hp,hp'⟩ := finite_exceptional_specializations f hf
  refine ⟨p.roots.toFinset,(p.roots.toFinset).finite_toSet,?_⟩
  intro a ha
  have hpa : p.eval a ≠ 0 := by
    intro hr
    exact ha (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).2 hr))
  obtain ⟨q,hqa⟩ := hp' a hpa
  have hq : V.map q.toRingHom = W := by
    change W.map (q.toRingHom.comp (algebraMap F A)) = W
    have hq' : q.toRingHom.comp (algebraMap F A) = RingHom.id F := by
      apply RingHom.ext
      intro z
      change q (algebraMap F A z) = z
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using q.commutes z
    exact (congrArg W.map hq').trans rfl
  let e := chartTransport hq
  let pt (m : ℕ) (hm : m ≤ n) : (V.map q.toRingHom).Point := (C m hm).specialize q.toRingHom
  have hpt (m : ℕ) (hm : m≤n) : pt m hm = (m+1) • pt 0 hz := by
    induction m with
    | zero => rw [zero_add,one_nsmul]
    | succ m IH =>
      rw [succ_nsmul,← IH (Nat.le_of_succ_le hm)]
      exact ((Cert m hm).specialize q.toRingHom).symm
  refine ⟨e (pt 0 hz),?_,?_⟩
  · rw [← map_nsmul,← hpt k hk]
    change (chartTransport hq (Point.some (q (xA k hk)) _ _)).xRep = _
    rw [chartTransport_some]
    change ![q (xA k hk),1] = ![a,1]
    simpa only [f,aeval_X] using congrArg (fun z : F => (![z,1] : Fin 2 → F)) hqa
  · intro hzero
    rw [← map_nsmul,← hpt n le_rfl] at hzero
    have hfalse : pt n le_rfl = 0 := e.injective (hzero.trans e.map_zero.symm)
    change Point.some _ _ _ = 0 at hfalse
    cases hfalse


end
end CasselsFiniteTorsionSpread
end

section
open scoped PowerSeries LaurentSeries

namespace CasselsFiniteTorsionSpread
open TruthMines.Core.NumberTheory.EllipticArithmetic

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed F]

private theorem transcendental_of_nonscalar {x : K} (h : ∀ a : F, x ≠ algebraMap F K a) :
    Transcendental F x := by
  intro ha
  let A := Algebra.adjoin F ({x} : Set K)
  let : Algebra.IsIntegral F A :=
    Algebra.IsIntegral.adjoin (by simpa only [Set.mem_singleton_iff, forall_eq] using
      isAlgebraic_iff_isIntegral.1 ha)
  let z : A := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  obtain ⟨a,hea⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := F) (K := A)).2 z
  exact h a (congrArg Subtype.val hea).symm

variable [CharZero F] [DecidableEq F]

section

/-- Multiplication by every positive integer on the points of an elliptic
Weierstrass curve over an algebraically closed characteristic-zero field is
surjective.  This is the geometric multiplication theorem used in Kummer theory. -/
theorem nsmul_surjective_algebraicallyClosed (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) : Function.Surjective (fun P : W.Point => n • P) := by
  classical
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    obtain ⟨x,y,h,htrace,htan,hsec,hnon⟩ := exists_laurent_multiplication_trace W
    have ht := transcendental_of_nonscalar (hnon n)
    obtain ⟨S,hS,hS'⟩ := cofinite_x_image_of_laurent_trace W n n le_rfl x y h htrace htan hsec ht
    exact nsmul_surjective_of_cofinite_x_image W (n+1) hS
      (fun a ha => (hS' a ha).imp (fun _ hp => hp.1))

/-- Finiteness of the geometric torsion kernel for a positive multiplication map. -/
theorem finite_nsmul_kernel_algebraicallyClosed (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (hn : n ≠ 0) : { P : W.Point | n • P = 0 }.Finite := by
  classical
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    obtain ⟨x,y,h,htrace,htan,hsec,hnon⟩ := exists_laurent_multiplication_trace W
    have ht := transcendental_of_nonscalar (hnon 0)
    obtain ⟨S,hS,hGood⟩ := cofinite_x_image_of_laurent_trace W n 0 (Nat.zero_le n)
      x y h htrace htan hsec ht
    let T : Set (Fin 2 → F) := ((fun a => ![a,1]) '' S) ∪ {(0 : W.Point).xRep}
    have hT : T.Finite := (hS.image _).union (Set.finite_singleton _)
    refine (hT.preimage' (fun z _ => finite_xRep_fiber W z)).subset ?_
    intro P hP
    change (n+1) • P = 0 at hP
    cases P with
    | zero => exact Or.inr rfl
    | some a b hnb =>
      by_cases ha : a ∈ S
      · exact Or.inl ⟨a,ha,rfl⟩
      · exfalso
        obtain ⟨Q,hQ,hnQ⟩ := hGood a ha
        rw [Nat.zero_add,one_nsmul] at hQ
        have he : (WeierstrassCurve.Affine.Point.some a b hnb).xRep = Q.xRep := hQ.symm
        obtain hsame | hneg := WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep he
        · exact hnQ (hsame ▸ hP)
        · apply hnQ
          simpa only [hneg,smul_neg,neg_eq_zero] using hP



end


end
end CasselsFiniteTorsionSpread
end
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open TruthMines.Core.NumberTheory.EllipticArithmetic
open IntermediateField Polynomial
open scoped Classical WeierstrassCurve.Affine LaurentSeries PowerSeries

noncomputable section
namespace CasselsKummerTorsionScratch

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem alg_y (W : WeierstrassCurve.Affine F) (a : F) (b : K)
    (h : (W⁄K).Equation (algebraMap F K a) b) : IsAlgebraic F b := by
  let p : F[X] := X^2 + C (W.a₁ * a + W.a₃) * X -
    C (a^3 + W.a₂ * a^2 + W.a₄ * a + W.a₆)
  have hp : p.coeff 2 = 1 := by
    dsimp only [p]
    rw [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
    norm_num
  refine ⟨p,fun h₀ => one_ne_zero (hp.symm.trans (by rw [h₀,coeff_zero])),?_⟩
  have he := ((W⁄K).equation_iff _ _).1 h
  simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  change b^2 + ((algebraMap F K W.a₁) * (algebraMap F K a) + (algebraMap F K W.a₃)) * b -
      ((algebraMap F K a)^3 + (algebraMap F K W.a₂) * (algebraMap F K a)^2 +
        (algebraMap F K W.a₄) * (algebraMap F K a) + algebraMap F K W.a₆) = 0
  change b^2 + (algebraMap F K W.a₁) * (algebraMap F K a) * b + (algebraMap F K W.a₃) * b =
      (algebraMap F K a)^3 + (algebraMap F K W.a₂) * (algebraMap F K a)^2 +
        (algebraMap F K W.a₄) * (algebraMap F K a) + algebraMap F K W.a₆ at he
  linear_combination he

theorem scalar_of_algebraic [IsAlgClosed F] {z : K} (hz : IsAlgebraic F z) :
    ∃ a : F, algebraMap F K a = z := by
  have hA : algebraicClosure F K = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F K)
  have hz' : z ∈ algebraicClosure F K := mem_algebraicClosure_iff.2 hz
  exact IntermediateField.mem_bot.1 (hA ▸ hz')

set_option maxHeartbeats 400000 in
theorem not_torsion_of_two_generic_abscissae {L : Type} [Field L] [Algebra F L] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    {x y : L} (hn : (W⁄L).Nonsingular x y) (htx : Transcendental F x)
    {t b : K} (h : (W⁄K).Nonsingular t b) (ht : Transcendental F t) (n : ℕ)
    (htrace : (n+1) • (Point.some x y hn) ≠ 0) :
    (n+1) • (Point.some t b h) ≠ 0 := by
  classical
  let S := F⟮x⟯
  let a : S := AdjoinSimple.gen F x
  let e : S ≃ₐ[F] F⟮t⟯ :=
    (RatFunc.algEquivOfTranscendental x htx).symm.trans
      (RatFunc.algEquivOfTranscendental t ht)
  let u : S →ₐ[F] K := (F⟮t⟯).val.comp e.toAlgHom
  have hua : u a = t := by
    change (↑(((RatFunc.algEquivOfTranscendental x htx).symm.trans
      (RatFunc.algEquivOfTranscendental t ht)) (AdjoinSimple.gen F x)) : K) = t
    rw [AlgEquiv.trans_apply,RatFunc.algEquivOfTranscendental_symm_gen]
    exact RatFunc.algEquivOfTranscendental_X t ht
  let : Algebra S K := u.toAlgebra
  let : IsScalarTower F S K := IsScalarTower.of_algebraMap_eq
    (fun z => (u.commutes z).symm)
  let A := algebraicClosure S L
  let a₀ : A := algebraMap S A a
  have hy : IsAlgebraic S y := by
    apply alg_y (W.map (algebraMap F S)) a y
    change (W.map ((algebraMap S L).comp (algebraMap F S))).Equation x y
    rw [← IsScalarTower.algebraMap_eq F S L]
    exact hn.1
  let b₀ : A := ⟨y, mem_algebraicClosure_iff.2 hy⟩
  let uL : A →ₐ[F] L := A.val.restrictScalars F
  let : Algebra.IsAlgebraic S A := algebraicClosure.isAlgebraic S L
  let : Module.IsTorsionFree S A := DivisionSemiring.to_moduleIsTorsionFree
  let v : A →ₐ[S] K := IsAlgClosed.lift
  let uK : A →ₐ[F] K := v.restrictScalars F
  have huK (a' : S) : uK (algebraMap S A a') = u a' := v.commutes a'
  have hx₀ : uL a₀ = x := rfl
  have hy₀ : uL b₀ = y := rfl
  have hnA : (W⁄A).Nonsingular a₀ b₀ := by
    apply (W.baseChange_nonsingular uL.injective a₀ b₀).1
    rwa [hx₀,hy₀]
  let P : (W⁄A).Point := Point.some a₀ b₀ hnA
  have hPmap : Point.map (W' := W) uL P = Point.some x y hn := by
    dsimp only [P]
    rw [Point.map_some,Point.some.injEq]
    exact ⟨hx₀,hy₀⟩
  have hP : (n+1) • P ≠ 0 := by
    intro hzero
    have hz := congrArg (Point.map (W' := W) uL) hzero
    rw [map_nsmul,hPmap,_root_.map_zero] at hz
    exact htrace hz
  let Q : (W⁄K).Point := Point.map (W' := W) uK P
  have hQ : (n+1) • Q ≠ 0 := by
    intro hq
    apply hP
    apply Point.map_injective (W' := W) uK
    simpa only [map_nsmul,_root_.map_zero,Q] using hq
  have hQx : Q.xRep = (Point.some t b h).xRep := by
    change ![uK (algebraMap S A a),1] = ![t,1]
    rw [huK,hua]
  intro hz
  obtain he | he := Point.eq_or_eq_neg_of_xRep_eq_xRep hQx
  · exact hQ (he ▸ hz)
  · apply hQ
    rw [he,smul_neg,hz,_root_.neg_zero]

theorem not_torsion_of_transcendental_x [CharZero F] [IsAlgClosed F] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    {t b : K} (h : (W⁄K).Nonsingular t b) (ht : Transcendental F t) (n : ℕ) :
    (n+1) • (Point.some t b h) ≠ 0 := by
  classical
  obtain ⟨x,y,hn,htrace,_,_,hnon⟩ := exists_laurent_multiplication_trace W
  have htx : Transcendental F (x 0) := fun ha => by
    obtain ⟨a,ha'⟩ := scalar_of_algebraic ha
    exact hnon 0 a ha'.symm
  apply not_torsion_of_two_generic_abscissae W (hn 0) htx h ht n
  intro he
  have hh := (htrace n).trans he
  cases hh



theorem descends_torsion_point [CharZero F] [IsAlgClosed F] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (P : (W⁄K).Point) (hP : (n+1) • P = 0) :
    ∃ Q : (W⁄F).Point, (n+1) • Q = 0 ∧
      Point.map (W' := W) (Algebra.ofId F K) Q = P := by
  classical
  cases P with
  | zero => exact ⟨0,nsmul_zero _,_root_.map_zero _⟩
  | some x y h =>
    have hx : IsAlgebraic F x := by
      by_contra hx
      exact not_torsion_of_transcendental_x W h hx n hP
    obtain ⟨a,ha⟩ := scalar_of_algebraic hx
    have hy := alg_y W a y (by rw [ha]; exact h.1)
    obtain ⟨b,hb⟩ := scalar_of_algebraic hy
    let u := Algebra.ofId F K
    have hQ : (W⁄F).Nonsingular a b := by
      apply (W.baseChange_nonsingular u.injective a b).1
      change (W⁄K).Nonsingular (algebraMap F K a) (algebraMap F K b)
      rwa [ha,hb]
    let Q : (W⁄F).Point := Point.some a b hQ
    have hU : Point.map (W' := W) u Q = Point.some x y h := by
      dsimp only [Q]
      rw [Point.map_some,Point.some.injEq]
      exact ⟨ha,hb⟩
    refine ⟨Q,?_ ,hU⟩
    apply Point.map_injective (W' := W) u
    rw [map_nsmul,hU,_root_.map_zero]
    exact hP



omit [Field K] [Algebra F K] in
def transportCurve (U V : WeierstrassCurve.Affine F) (h : U = V) :
    U.Point ≃+ V.Point := by
  cases h
  exact AddEquiv.refl _

omit [Field K] [Algebra F K] in
theorem transportCurve_some {U V : WeierstrassCurve.Affine F} (h : U = V)
    {x y : F} (hn : U.Nonsingular x y) :
    transportCurve U V h (Point.some x y hn) = Point.some x y (h ▸ hn) := by
  cases h
  rfl

theorem descends_torsion_of_tower {E : Type} [Field E] [Algebra F E] [Algebra E K]
    [IsScalarTower F E K] [CharZero E] [IsAlgClosed E] [IsAlgClosed K]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (n : ℕ) (P : (W⁄K).Point) (hP : (n+1) • P = 0) :
    ∃ Q : (W⁄E).Point, (n+1) • Q = 0 ∧
      Point.map (W' := W) (Algebra.ofId E K) Q = P := by
  classical
  have hE : ((W⁄E)⁄E) = (W⁄E) := by
    exact WeierstrassCurve.map_baseChange W (Algebra.ofId E E)
  have hK : ((W⁄E)⁄K) = (W⁄K) := by
    exact WeierstrassCurve.map_baseChange W (Algebra.ofId E K)
  let eE := transportCurve _ _ hE
  let eK := transportCurve _ _ hK
  let P₀ := eK.symm P
  have hy₀ : (n+1) • P₀ = 0 := by rw [← map_nsmul,hP,_root_.map_zero]
  have hh (Q : ((W⁄E)⁄E).Point) :
      eK (Point.map (W' := W⁄E) (Algebra.ofId E K) Q) =
        Point.map (W' := W) (Algebra.ofId E K) (eE Q) := by
    cases Q with
    | zero =>
      change eK (Point.map (W' := W⁄E) (Algebra.ofId E K) 0) =
        Point.map (W' := W) (Algebra.ofId E K) (eE 0)
      simp only [_root_.map_zero]
    | some x y h =>
      simp only [eK,eE,Point.map_some,transportCurve_some]
  obtain ⟨Q,hQ,hQmap⟩ := descends_torsion_point (W⁄E) n P₀ hy₀
  refine ⟨eE Q,?_,?_⟩
  · rw [← map_nsmul,hQ,_root_.map_zero]
  · rw [← hh,hQmap]
    exact eK.apply_symm_apply P

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

attribute [local instance] qbAlg

theorem actual_placeTorsionCoeff_bijective (F : IntermediateField ℚ ℂ) [NumberField F]
    (v : Place F) (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) :
    Function.Bijective (placeTorsionCoeff F v W (n+1)).hom := by
  let u := placeQbarMap F v
  let : Algebra qbar (AlgebraicClosure v.Completion) := u.toAlgebra
  let : IsScalarTower F qbar (AlgebraicClosure v.Completion) :=
    IsScalarTower.of_algebraMap_eq (fun x => (u.commutes x).symm)
  constructor
  · intro P Q h
    apply Subtype.ext
    apply Point.map_injective (W' := W.toAffine) u
    exact congrArg Subtype.val h
  · intro P
    obtain ⟨Q,hQ,hQp⟩ := descends_torsion_of_tower (E := qbar) (K := AlgebraicClosure v.Completion)
      W.toAffine n P.val P.prop
    have hQ' : Q ∈ multiplicationKernel (WModule W) (n+1) := by
      let eqn (D : DecidableEq qbar) : Prop :=
        letI : DecidableEq qbar := D
        (n+1) • Q = 0
      have hEq : Classical.decEq qbar = (inferInstance : DecidableEq qbar) := Subsingleton.elim _ _
      have hClassical : eqn (Classical.decEq qbar) := hQ
      exact (congrArg eqn hEq).mp hClassical
    exact ⟨⟨Q,hQ'⟩,Subtype.ext hQp⟩


end CasselsKummerTorsionScratch

open Set Filter
open scoped Topology
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

noncomputable section

namespace CasselsKummerTransportScratch

attribute [local instance] qbAlg

variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The actual completion embedding, for the place represented by the initial point. -/
def completionPadicEmbedding {p : ℕ} [Fact p.Prime] (i : qbar →+* Qpbar p) :
    (pPlace F i).place.Completion →ₐ[ℚ_[p]] Qpbar p :=
  (localField F i).val.comp (completionEquiv F i).toAlgHom

theorem exists_padicClosureEquiv {p : ℕ} [Fact p.Prime] (i : qbar →+* Qpbar p) :
    ∃ e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p,
      ∀ x : (pPlace F i).place.Completion,
        e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x := by
  let L := (pPlace F i).place.Completion
  let j := completionPadicEmbedding F i
  let : Algebra L (Qpbar p) := j.toRingHom.toAlgebra
  have h : ∀ x : L, algebraMap L (Qpbar p) x = j x := fun _ => rfl
  let : IsScalarTower ℚ_[p] L (Qpbar p) :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let : Algebra.IsAlgebraic L (Qpbar p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let : IsAlgClosure L (Qpbar p) := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (Qpbar p)
  exact ⟨e.toRingEquiv, fun x => (e.commutes x).trans (h x)⟩

variable {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p}

def padicClosureAut
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) : GQp p where
  toRingEquiv := (e.symm.trans (show AlgebraicClosure (pPlace F i).place.Completion ≃ₐ[
    (pPlace F i).place.Completion] AlgebraicClosure (pPlace F i).place.Completion from s).toRingEquiv).trans e
  commutes' x := by
    have h : e (algebraMap (pPlace F i).place.Completion _
        (algebraMap ℚ_[p] (pPlace F i).place.Completion x)) = algebraMap ℚ_[p] _ x :=
      (he _).trans ((completionPadicEmbedding F i).commutes x)
    let ss : AlgebraicClosure (pPlace F i).place.Completion ≃ₐ[
        (pPlace F i).place.Completion] AlgebraicClosure (pPlace F i).place.Completion := s
    change e (ss (e.symm (algebraMap ℚ_[p] (Qpbar p) x))) = _
    rw [← h, e.symm_apply_apply, ss.commutes]

def carriedPoint
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p) :
    qbar →+* Qpbar p :=
  e.toRingHom.comp (placeQbarMap F (pPlace F i).place).toRingHom

theorem carriedPoint_emb
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (x : F) : emb F (carriedPoint F e) x = emb F i x := by
  change e (placeQbarMap F (pPlace F i).place (algebraMap F qbar x)) = _
  rw [(placeQbarMap F (pPlace F i).place).commutes,
    IsScalarTower.algebraMap_apply F (pPlace F i).place.Completion, he]
  change ((completionEquiv F i (algebraMap F _ x) : localField F i) : Qpbar p) = _
  rw [completionEquiv_apply]
  rfl

theorem carriedPoint_place
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x) :
    finPlace F (carriedPoint F e) = finPlace F i := by
  apply (finPlace_eq_iff ..).2
  apply (samePlace_iff ..).2
  intro x
  rw [carriedPoint_emb F e he]

theorem padicClosureAut_restriction
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    resQ (carriedPoint F e) (padicClosureAut F e he s) =
      (gkPlaceRestriction F (pPlace F i).place s : GQ) := by
  apply AlgEquiv.ext
  intro x
  apply (carriedPoint F e).injective
  rw [resQ_apply]
  change e (absAutOver F (pPlace F i).place.Completion s
      (e.symm (e (placeQbarMap F (pPlace F i).place x)))) =
    e (placeQbarMap F (pPlace F i).place ((gkPlaceRestriction F (pPlace F i).place s : GQ) x))
  rw [e.symm_apply_apply]
  have h := DFunLike.congr_fun (placeQbarMap_commutes F (pPlace F i).place s) x
  change placeQbarMap F (pPlace F i).place (GKEquiv F (gkPlaceRestriction F (pPlace F i).place s) x) = _ at h
  rw [GKEquiv_apply] at h
  exact (congrArg e h).symm

def padicClosureLocal
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    localGal F (carriedPoint F e) :=
  ⟨padicClosureAut F e he s, (mem_localGal ..).2 (by
    rw [padicClosureAut_restriction]
    exact (gkPlaceRestriction F (pPlace F i).place s).prop)⟩

theorem padicClosureLocal_res
    (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
    (he : ∀ x : (pPlace F i).place.Completion,
      e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x)
    (s : Field.absoluteGaloisGroup (pPlace F i).place.Completion) :
    resK F (carriedPoint F e) (padicClosureLocal F e he s) =
      gkPlaceRestriction F (pPlace F i).place s :=
  Subtype.ext (padicClosureAut_restriction F e he s)


end CasselsKummerTransportScratch
open CategoryTheory groupCohomology Rep
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open scoped Classical WeierstrassCurve.Affine

noncomputable section



namespace CasselsEventualKummerScratch

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open WeierstrassCurve WeierstrassCurve.Affine
open IsLocalRing Polynomial Filter
open CasselsIntegralSecantScratch
open scoped Classical WeierstrassCurve.Affine Topology

noncomputable section

private def pointX {B : Type} [Field B] {W : WeierstrassCurve.Affine B} : W.Point → B
  | .zero => 0
  | .some x _ _ => x

private def pointY {B : Type} [Field B] {W : WeierstrassCurve.Affine B} : W.Point → B
  | .zero => 0
  | .some _ y _ => y

private theorem globalNormBound (a : qbar) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : qbar →+* Qpbar p, ‖j a‖ ≤ 1 :=
  (primes_eventually_norm_le_one (Algebra.IsAlgebraic.isAlgebraic a)).mono
    (fun p h j => h (Qpbar p) j)

private theorem globalNormUnit (a : qbar) (h : a ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : qbar →+* Qpbar p, ‖j a‖ = 1 :=
  (primes_eventually_norm_eq_one (Algebra.IsAlgebraic.isAlgebraic a) h).mono
    (fun p h j => h (Qpbar p) j)

theorem eventually_good_integral_model (W : WeierstrassCurve.Affine qbar) [W.IsElliptic] :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : qbar →+* Qpbar p,
      ∃ X : WeierstrassCurve.Affine (I (Qpbar p)),
        gen X = W.map j ∧ (red X).IsElliptic := by
  filter_upwards [globalNormBound W.a₁,globalNormBound W.a₂,globalNormBound W.a₃,
    globalNormBound W.a₄,globalNormBound W.a₆,globalNormUnit W.Δ W.isUnit_Δ.ne_zero]
    with p h₁ h₂ h₃ h₄ h₆ hd j
  let X : WeierstrassCurve.Affine (I (Qpbar p)) :=
    ⟨⟨j W.a₁,h₁ j⟩,⟨j W.a₂,h₂ j⟩,⟨j W.a₃,h₃ j⟩,⟨j W.a₄,h₄ j⟩,⟨j W.a₆,h₆ j⟩⟩
  have hX : gen X = W.map j := by ext <;> rfl
  have hunit : IsUnit X.Δ := isUnit_iff_norm.mpr (by
    have hD : (intMap (Qpbar p)) X.Δ = j W.Δ :=
      (X.map_Δ _).symm.trans ((congrArg WeierstrassCurve.Δ hX).trans (W.map_Δ j))
    exact (congrArg norm hD).trans (hd j))
  refine ⟨X,hX,?_⟩
  rw [isElliptic_iff,map_Δ]
  exact hunit.map (residue (I (Qpbar p)))

theorem eventually_torsion_affine_integral (W : WeierstrassCurve.Affine qbar) [W.IsElliptic]
    (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : qbar →+* Qpbar p,
      ∀ x y : Qpbar p, ∀ h : (W.map j).Nonsingular x y,
        r • Point.some x y h = 0 → ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  classical
  have hF := CasselsFiniteTorsionSpread.finite_nsmul_kernel_algebraicallyClosed (W⁄qbar) r hr
  have hBound :
      ∀ᶠ p : Nat.Primes in cofinite,
        ∀ P ∈ { P : (W⁄qbar).Point | r • P = 0 }, ∀ j : qbar →+* Qpbar p,
          ‖j (pointX P)‖ ≤ 1 ∧ ‖j (pointY P)‖ ≤ 1 := by
    apply (eventually_all_finite hF).2
    intro P _
    filter_upwards [globalNormBound (pointX P),globalNormBound (pointY P)]
      with _ hx hy j
    exact ⟨hx j,hy j⟩
  filter_upwards [hBound] with p hp j x y h hz
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let : Algebra qbar (Qpbar p) := j.toAlgebra
  have hn : Nat.succ n • (Point.some x y h : (W⁄(Qpbar p)).Point) = 0 := hz
  obtain ⟨P,hP,hP'⟩ :=
    CasselsKummerTorsionScratch.descends_torsion_point W n (Point.some x y h) hn
  cases P with
  | zero =>
    have e : (0 : (W⁄(Qpbar p)).Point) = Point.some x y h := hP'
    exact (Point.some_ne_zero h e.symm).elim
  | some a b ha =>
    have hxa : j a = x := congrArg pointX hP'
    have hyb : j b = y := congrArg pointY hP'
    let D (d : DecidableEq qbar) : Prop :=
      letI := d
      (n+1) • (Point.some a b ha : (W⁄qbar).Point) = 0
    have hC : D (Classical.decEq qbar) := hP
    have hEq : D (Classical.decEq qbar) = D (inferInstance : DecidableEq qbar) :=
      congrArg D (Subsingleton.elim _ _)
    have H := hp (Point.some a b ha) (hEq.mp hC) j
    change ‖j a‖ ≤ 1 ∧ ‖j b‖ ≤ 1 at H
    simpa only [hxa,hyb] using H

/-- For every fixed level, every division of an inertia-fixed point is fixed
by inertia outside finitely many rational primes. This statement concerns
actual geometric Weierstrass points, uniformly under all local embeddings. -/
theorem eventually_inertia_fixes_divisions (W : WeierstrassCurve.Affine qbar)
    [W.IsElliptic] (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : qbar →+* Qpbar p,
      ∀ g : GQp p, g ∈ inertia p → ∀ x y,
      ∀ (h : (W.map j).Nonsingular x y)
        (h' : (W.map j).Nonsingular (g x) (g y)),
      r • Point.some x y h = r • Point.some (g x) (g y) h' →
        Point.some x y h = Point.some (g x) (g y) h' := by
  filter_upwards [eventually_good_integral_model W,eventually_torsion_affine_integral W r hr]
    with p hm ht j
  obtain ⟨X,hX,hEll⟩ := hm j
  let : (red X).IsElliptic := hEll
  have hT := ht j
  rw [← hX] at hT ⊢
  intro g hg x y h h' he
  let P := Point.some x y h
  let Pg := Point.some (g x) (g y) h'
  let T := Pg - P
  have htors : r • T = 0 := by
    change r • (Pg-P) = 0
    rw [nsmul_sub,show r • P = r • Pg from he,sub_self]
  have hadd : T + P = Pg := sub_add_cancel _ _
  cases hTmodel : T with
  | zero =>
    exact (sub_eq_zero.mp (show Pg-P=0 from hTmodel)).symm
  | some a b hab =>
    have htors' : r • Point.some a b hab = 0 := hTmodel ▸ htors
    have hadd' : Point.some a b hab + P = Pg := hTmodel ▸ hadd
    obtain ⟨ha,hb⟩ := hT a b hab htors'
    exact (inertia_integral_translate_impossible X g hg hab h h' hadd' ha hb).elim


end
end CasselsEventualKummerScratch


namespace CasselsActualKummerInertiaScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsKummerTransportScratch CasselsEventualKummerScratch
open WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped Classical WeierstrassCurve.Affine Topology

noncomputable section

attribute [local instance] qbAlg
variable (F : IntermediateField ℚ ℂ) [NumberField F]

theorem eventually_completion_inertia_fixes_divisions
    (W : WeierstrassCurve F) [W.IsElliptic] (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
        (he : ∀ x : (pPlace F i).place.Completion,
          e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x),
        ∀ s : Field.absoluteGaloisGroup (pPlace F i).place.Completion,
        padicClosureAut F e he s ∈ inertia p →
        ∀ Q : absPointRep F (pPlace F i).place.Completion W,
        r • ((absPointRep F (pPlace F i).place.Completion W).ρ s Q) = r • Q →
          (absPointRep F (pPlace F i).place.Completion W).ρ s Q = Q := by
  filter_upwards [eventually_inertia_fixes_divisions (W.toAffine⁄qbar) r hr] with p h i e he
  let v := (pPlace F i).place
  let j := carriedPoint F e
  let : Algebra F (Qpbar p) := (j.comp (algebraMap F qbar)).toAlgebra
  let ae : AlgebraicClosure v.Completion →ₐ[F] Qpbar p :=
    { toRingHom := e.toRingHom
      commutes' x := by
        change e (algebraMap F _ x) = e (placeQbarMap F v (algebraMap F qbar x))
        rw [(placeQbarMap F v).commutes] }
  let J := Point.map (W' := W.toAffine) ae
  have hw : (W.toAffine⁄qbar).map j = (W.toAffine⁄(Qpbar p)) := by ext <;> rfl
  specialize h j
  rw [hw] at h
  intro s hg Q hQ
  let g := padicClosureAut F e he s
  have hg' (x : AlgebraicClosure v.Completion) : g (e x) = e (absAutOver F v.Completion s x) := by
    change e (absAutOver F v.Completion s (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  cases Q with
  | zero => exact _root_.map_zero _
  | some x y hq =>
    let P := Point.some x y hq
    have hbase :
        (W.toAffine⁄(Qpbar p)).Nonsingular (e x) (e y) :=
      (W.toAffine.baseChange_nonsingular ae.injective x y).2 hq
    have hσ :
        (W.toAffine⁄(AlgebraicClosure v.Completion)).Nonsingular
          (absAutOver F v.Completion s x) (absAutOver F v.Completion s y) :=
      (W.toAffine.baseChange_nonsingular (f := (absAutOver F v.Completion s).toAlgHom)
        (absAutOver F v.Completion s).injective x y).2 hq
    have hbase' :
        (W.toAffine⁄(Qpbar p)).Nonsingular (g (e x)) (g (e y)) := by
      rw [hg' x,hg' y]
      exact (W.toAffine.baseChange_nonsingular ae.injective _ _).2 hσ
    have hJ : J P = Point.some (e x) (e y) hbase := by
      change Point.map ae (Point.some x y hq) = _
      rw [Point.map_some]
      rfl
    have hJ' : J ((absPointRep F v.Completion W).ρ s P) =
        Point.some (g (e x)) (g (e y)) hbase' := by
      change Point.map ae (Point.map (absAutOver F v.Completion s).toAlgHom (Point.some x y hq)) = _
      rw [Point.map_some,Point.map_some,Point.some.injEq]
      exact ⟨(hg' x).symm,(hg' y).symm⟩
    have ht := congrArg J hQ
    change J (r • ((absPointRep F v.Completion W).ρ s P)) = J (r • P) at ht
    have ht₂ : r • J ((absPointRep F v.Completion W).ρ s P) = r • J P :=
      (map_nsmul J _ _).symm.trans (ht.trans (map_nsmul J _ _))
    rw [hJ',hJ] at ht₂
    apply (Point.map_injective ae)
    change J ((absPointRep F v.Completion W).ρ s P) = J P
    rw [hJ',hJ]
    exact (h g hg _ _ hbase hbase' ht₂.symm).symm


end
end CasselsActualKummerInertiaScratch


namespace CasselsNativeUnramifiedKummerScratch

open CategoryTheory Rep groupCohomology Filter
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsKummerTransportScratch CasselsActualKummerInertiaScratch
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine Topology

noncomputable section

section Formula

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual continuous connecting class has the representative formed
from a geometric division point; it vanishes on any subgroup fixing that point. -/
theorem connecting_division_representative (A : Rep ℤ G) (r : ℕ)
    (hA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hs : (multiplicationSequence A r).ShortExact)
    (P : A.ρ.invariants) (Q : A) (hQ : r • Q = P.val) :
    ∃ z : cocycles₁ (repTorsion A r),
      IsLocallyConstant (z : G → repTorsion A r) ∧
      (discreteH1Comparison (repTorsion A r) (repTorsion_locallyConstant A r hA)
        (nativeConnecting hs (repTorsion_locallyConstant A r hA) hA P)).val =
          H1π (repTorsion A r) z ∧
      ∀ g : G, A.ρ g Q = Q → z g = 0 := by
  let S := multiplicationSequence A r
  have hi (g : G) : r • (A.ρ g Q - Q) = 0 := by
    rw [nsmul_sub, ← map_nsmul,hQ,P.prop g,sub_self]
  let d (g : G) : repTorsion A r := ⟨A.ρ g Q - Q, hi g⟩
  have hd : S.f.hom ∘ d = d₀₁ S.X₂ Q := rfl
  have hd' : IsLocallyConstant (S.f.hom ∘ d) := by
    rw [hd]
    exact (hA Q).sub (IsLocallyConstant.const Q)
  let z : cocycles₁ (repTorsion A r) := ⟨d,mem_cocycles₁_of_comp_eq_d₀₁ hs hd⟩
  refine ⟨z, IsLocallyConstant.desc d S.f.hom hd' Subtype.val_injective, ?_,?_⟩
  · calc
      _ = groupCohomology.δ hs 0 1 rfl ((H0Iso A).inv P) :=
        nativeConnecting_compare_val hs (repTorsion_locallyConstant A r hA) hA P
      _ = H1π (repTorsion A r) z := δ₀_apply hs P Q hQ d hd
  · intro g hg
    apply Subtype.ext
    change A.ρ g Q-Q=0
    rw [hg,sub_self]


omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A coboundary cannot alter values on a subgroup acting trivially. -/
theorem sameClass_vanishes_on_trivial (B : Rep ℤ G) (z z₀ : cocycles₁ B)
    (h : H1π B z = H1π B z₀)
    (s : G) (hs : ∀ b : B, B.ρ s b = b) (hz₀ : z₀ s = 0) : z s = 0 := by
  obtain ⟨b,hb⟩ := (H1π_eq_iff z z₀).1 h
  have e := congrFun hb s
  change B.ρ s b - b = z s - z₀ s at e
  rw [hs,sub_self,hz₀,sub_zero] at e
  exact e.symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cocycle_right_invariance (B : Rep ℤ G) (z : cocycles₁ B)
    (s t : G) (ht : z t = 0) : z (s*t) = z s := by
  have h := (mem_cocycles₁_iff (z : G → B)).1 z.prop s t
  simpa only [ht,_root_.map_zero,zero_add] using h

end Formula

attribute [local instance] qbAlg
variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- At all but finitely many rational primes, the actual local Kummer map
admits representatives vanishing on the actual inertia group, uniformly
for every point over every completion and every compatible closure lift. -/
theorem eventually_localKummer_has_unramified_representative
    (W : WeierstrassCurve F) [W.IsElliptic] (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
        (he : ∀ x : (pPlace F i).place.Completion,
          e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x),
      let v := (pPlace F i).place
      let A := absPointRep F v.Completion W
      let B := localPointTorsion F v W r
      ∀ P : (W.toAffine⁄v.Completion).Point,
      ∃ z : groupCohomology.cocycles₁ B,
        IsLocallyConstant (z : Field.absoluteGaloisGroup v.Completion → B) ∧
        (discreteH1Comparison B
          (repTorsion_locallyConstant A r (absPointRep_locallyConstant F v.Completion W))
          (localPointKummerMap F v W r hr P)).val = groupCohomology.H1π B z ∧
        ∀ s : Field.absoluteGaloisGroup v.Completion,
          padicClosureAut F e he s ∈ inertia p → z s = 0 := by
  filter_upwards [eventually_completion_inertia_fixes_divisions F W r hr] with p hh i e he
  let v := (pPlace F i).place
  let A := absPointRep F v.Completion W
  let B := localPointTorsion F v W r
  let hA := absPointRep_locallyConstant F v.Completion W
  let hB := repTorsion_locallyConstant A r hA
  let hm := localPoint_nsmul_surjective F v W r hr
  change ∀ P : (W.toAffine⁄v.Completion).Point,
    ∃ z : cocycles₁ B, IsLocallyConstant (z : Field.absoluteGaloisGroup v.Completion → B) ∧
      (discreteH1Comparison B hB (localPointKummerMap F v W r hr P)).val = H1π B z ∧
      ∀ s : Field.absoluteGaloisGroup v.Completion,
        padicClosureAut F e he s ∈ inertia p → z s = 0
  intro P
  let a := absBasePointsEquivInvariants F v.Completion W P
  obtain ⟨Q,hQ⟩ := hm a.val
  obtain ⟨z,hz,hclass,hfix⟩ := connecting_division_representative A r hA
    (multiplicationSequence_shortExact A r hm) a Q hQ
  refine ⟨z,hz,hclass,?_⟩
  intro s hs
  apply hfix
  apply hh i e he s hs
  change r • Q = a.val at hQ
  change r • (A.ρ s Q) = r • Q
  calc
    _ = A.ρ s (r • Q) := (map_nsmul (A.ρ s) r Q).symm
    _ = A.ρ s a.val := congrArg (fun x : A => A.ρ s x) hQ
    _ = a.val := a.prop s
    _ = _ := hQ.symm


/-- Every continuous cocycle representing an actual Kummer class vanishes
on inertia at the same good places away from finitely many rational primes.
In particular this applies to exact representatives chosen to lift an already
fixed Selmer cochain, without changing its cochain identity. -/
theorem eventually_localKummer_all_representatives_unramified
    (W : WeierstrassCurve F) [W.IsElliptic] (r : ℕ) (hr : r ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ i : qbar →+* Qpbar p,
      ∀ (e : AlgebraicClosure (pPlace F i).place.Completion ≃+* Qpbar p)
        (he : ∀ x : (pPlace F i).place.Completion,
          e (algebraMap (pPlace F i).place.Completion _ x) = completionPadicEmbedding F i x),
      let v := (pPlace F i).place
      let A := absPointRep F v.Completion W
      let B := localPointTorsion F v W r
      ∀ P : (W.toAffine⁄v.Completion).Point, ∀ z : groupCohomology.cocycles₁ B,
        (discreteH1Comparison B
          (repTorsion_locallyConstant A r (absPointRep_locallyConstant F v.Completion W))
          (localPointKummerMap F v W r hr P)).val = groupCohomology.H1π B z →
        ∀ s : Field.absoluteGaloisGroup v.Completion,
          padicClosureAut F e he s ∈ inertia p → z s = 0 := by
  filter_upwards [eventually_localKummer_has_unramified_representative F W r hr,
    eventually_completion_inertia_fixes_divisions F W r hr] with p hrepr hfixed i e he
  let v := (pPlace F i).place
  let A := absPointRep F v.Completion W
  let B := localPointTorsion F v W r
  let hA := absPointRep_locallyConstant F v.Completion W
  let hB := repTorsion_locallyConstant A r hA
  change ∀ P : (W.toAffine⁄v.Completion).Point, ∀ z : cocycles₁ B,
    (discreteH1Comparison B hB (localPointKummerMap F v W r hr P)).val = H1π B z →
    ∀ s : Field.absoluteGaloisGroup v.Completion, padicClosureAut F e he s ∈ inertia p → z s = 0
  intro P z hz s hs
  obtain ⟨z₀,_,h₀,h₀fix⟩ := hrepr i e he P
  refine sameClass_vanishes_on_trivial B z z₀ (hz.symm.trans h₀) s ?_ (h₀fix s hs)
  intro b
  apply Subtype.ext
  change A.ρ s b.val = b.val
  apply hfixed i e he s hs
  change r • (A.ρ s b.val) = r • b.val
  have hb : r • b.val = 0 := b.prop
  rw [← map_nsmul,hb,_root_.map_zero]


end
end CasselsNativeUnramifiedKummerScratch
