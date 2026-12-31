/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingConnectionTable
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every entry in the reduced connection table is identified with
the exact derivative of the actual metric, in real rational algebra.
No precomputed numerical jet is accepted as an axiom. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr

namespace RationalExpr

@[simp] theorem deriv_const_value (i : I) (a : ℝ) (x : E) : (deriv i (const a)).value x=0 := rfl
@[simp] theorem deriv_coord_value (i j : I) (x : E) : (deriv i (coord j)).value x=e i j := rfl
@[simp] theorem deriv_zero_value (i : I) (x : E) : (deriv i 0).value x=0 := rfl
@[simp] theorem deriv_one_value (i : I) (x : E) : (deriv i 1).value x=0 := rfl
@[simp] theorem deriv_add_value (i : I) (p q : RationalExpr) (x : E) :
    (deriv i (p+q)).value x=(deriv i p).value x+(deriv i q).value x := rfl
@[simp] theorem deriv_mul_value (i : I) (p q : RationalExpr) (x : E) :
    (deriv i (p*q)).value x=(deriv i p).value x*q.value x+p.value x*(deriv i q).value x := rfl
@[simp] theorem deriv_neg_value (i : I) (p : RationalExpr) (x : E) :
    (deriv i (-p)).value x= -(deriv i p).value x := rfl
@[simp] theorem deriv_sub_value (i : I) (p q : RationalExpr) (x : E) :
    (deriv i (p-q)).value x=(deriv i p).value x-(deriv i q).value x := by
  change (deriv i p).value x+(-(deriv i q).value x)=_
  rw [sub_eq_add_neg]
@[simp] theorem deriv_inv_value (i : I) (p : RationalExpr) (x : E) :
    (deriv i p⁻¹).value x= -(p.value x)⁻¹*(p.value x)⁻¹*(deriv i p).value x := by
  change -((p.value x)⁻¹*(p.value x)⁻¹*(deriv i p).value x)=_
  ring
@[simp] theorem deriv_div_value (i : I) (p q : RationalExpr) (x : E) :
    (deriv i (p/q)).value x=(deriv i p).value x*(q.value x)⁻¹-
      p.value x*(q.value x)⁻¹*(q.value x)⁻¹*(deriv i q).value x := by
  change (deriv i (p*q⁻¹)).value x=_
  rw [deriv_mul_value,deriv_inv_value,value_inv]
  ring

end RationalExpr

namespace ReducedExpr

@[simp] theorem even_add (p q : ReducedExpr) : (p+q).even=p.even+q.even := rfl
@[simp] theorem odd_add (p q : ReducedExpr) : (p+q).odd=p.odd+q.odd := rfl
@[simp] theorem even_sub (p q : ReducedExpr) : (p-q).even=p.even-q.even := rfl
@[simp] theorem odd_sub (p q : ReducedExpr) : (p-q).odd=p.odd-q.odd := rfl

end ReducedExpr

theorem F_factor (ν z : ℝ) : F ν z=(ν^2+2*ν*z+1)/(1+ν^2) := by
  unfold F lam
  field_simp [show 1+ν^2≠0 by positivity]
  ring

theorem G_factor (ν z : ℝ) : G ν z= -(z-1)*(z+1)*(ν*z+1) := by
  unfold G
  ring

/-- Exactly the possible denominators of the reduced connection table. -/
structure Denominators (ν : ℝ) (x : E) : Prop where
  oneMinusV : 1-ν≠0
  vMinusOne : ν-1≠0
  onePlusV : 1+ν≠0
  vPlusOne : ν+1≠0
  onePlusV2 : 1+ν^2≠0
  v2PlusOne : ν^2+1≠0
  F1 : ν^2+2*ν*x 1+1≠0
  F2 : ν^2+2*ν*x 2+1≠0
  x1m : x 1-1≠0
  x1p : x 1+1≠0
  x2m : x 2-1≠0
  x2p : x 2+1≠0
  vx1 : ν*x 1+1≠0
  vx2 : ν*x 2+1≠0
  diff : x 1-x 2≠0

theorem denominators {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈belt ν) :
    Denominators ν x := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  rw [F_factor] at hF1 hF2
  rw [G_factor] at hG1 hG2
  have hGG1 := (mul_ne_zero_iff.mp hG1)
  have hGG2 := (mul_ne_zero_iff.mp hG2)
  exact ⟨(sub_pos.mpr hν1).ne',(sub_neg.mpr hν1).ne,
    (by positivity : 0<1+ν).ne',(by positivity : 0<ν+1).ne',
    (by positivity : 0<1+ν^2).ne',(by positivity : 0<ν^2+1).ne',
    (div_ne_zero_iff.mp hF1).1,(div_ne_zero_iff.mp hF2).1,
    neg_ne_zero.mp (mul_ne_zero_iff.mp hGG1.1).1,(mul_ne_zero_iff.mp hGG1.1).2,
    neg_ne_zero.mp (mul_ne_zero_iff.mp hGG2.1).1,(mul_ne_zero_iff.mp hGG2.1).2,
    hGG1.2,hGG2.2,hD⟩

-- Expand only rational expressions and their actual derivative rules.
-- The separate even and odd coefficients contain no radical variables.
macro "ring_conn_simp" : tactic => `(tactic|
  simp [gammaSimple,rPow,ReducedExpr.gammaP,ReducedExpr.sum,ReducedExpr.scale,
    ReducedExpr.times,ReducedExpr.diff,ReducedExpr.metricP,ReducedExpr.inverseP,
    ReducedExpr.sparse,ReducedExpr.aP,ReducedExpr.bP,ReducedExpr.cP,
    ReducedExpr.pure,ReducedExpr.spin,ReducedExpr.divEven,
    exprA,exprX,exprY,exprP,exprDelta,exprF,exprG,difference,
    lam,scaleSq,angleScaleSq,crossSquare,RationalExpr.value,e,Pi.single_apply])

theorem gammaSimple_even {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (gammaP ν a i j).even.value x=(gammaSimple ν a i j).even.value x := by
  have h := denominators hν hν1 hx
  fin_cases a <;> fin_cases i <;> fin_cases j <;> ring_conn_simp
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff] <;> ring

theorem gammaSimple_odd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (gammaP ν a i j).odd.value x=(gammaSimple ν a i j).odd.value x := by
  have h := denominators hν hν1 hx
  fin_cases a <;> fin_cases i <;> fin_cases j <;> ring_conn_simp
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff] <;> ring

theorem gammaSimple_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    eval ν (gammaSimple ν a i j) x=Coordinate.christoffel D (metric ν) x a i j := by
  rw [← gammaP_value hν hν1 hx]
  unfold eval
  rw [gammaSimple_even hν hν1 hx,gammaSimple_odd hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
