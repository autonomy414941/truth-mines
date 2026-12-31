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
  simp [ReducedExpr.gammaP,ReducedExpr.sum,ReducedExpr.scale,
    ReducedExpr.times,ReducedExpr.diff,ReducedExpr.metricP,ReducedExpr.inverseP,
    ReducedExpr.sparse,ReducedExpr.aP,ReducedExpr.bP,ReducedExpr.cP,
    ReducedExpr.pure,ReducedExpr.spin,ReducedExpr.divEven,
    exprA,exprX,exprY,exprP,exprDelta,exprF,exprG,difference,
    lam,scaleSq,angleScaleSq,crossSquare,RationalExpr.value,e,Pi.single_apply])

/-- The raw linear factors are normalized before clearing denominators.
This avoids introducing inverse atoms of expanded polynomial products. -/
private theorem hfRaw {ν : ℝ} (z : ℝ) :
    1+2*ν/(1+ν^2)*z=(ν^2+2*ν*z+1)/(1+ν^2) := by
  have h : 1+ν^2≠0 := by positivity
  field_simp [h]
  ring

private theorem hgRaw (ν z : ℝ) :
    (1-z*z)*(1+ν*z)= -(z-1)*(z+1)*(ν*z+1) := by ring


private theorem gamma_even_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 0 j).even.value x=(gammaSimple ν 0 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 1 j).even.value x=(gammaSimple ν 0 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 2 j).even.value x=(gammaSimple ν 0 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 3 j).even.value x=(gammaSimple ν 0 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 4 j).even.value x=(gammaSimple ν 0 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 0 j).even.value x=(gammaSimple ν 1 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 1 j).even.value x=(gammaSimple ν 1 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 2 j).even.value x=(gammaSimple ν 1 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 3 j).even.value x=(gammaSimple ν 1 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 4 j).even.value x=(gammaSimple ν 1 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 0 j).even.value x=(gammaSimple ν 2 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 1 j).even.value x=(gammaSimple ν 2 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 2 j).even.value x=(gammaSimple ν 2 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 3 j).even.value x=(gammaSimple ν 2 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 4 j).even.value x=(gammaSimple ν 2 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 0 j).even.value x=(gammaSimple ν 3 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 1 j).even.value x=(gammaSimple ν 3 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 2 j).even.value x=(gammaSimple ν 3 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 3 j).even.value x=(gammaSimple ν 3 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 4 j).even.value x=(gammaSimple ν 3 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 0 j).even.value x=(gammaSimple ν 4 0 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 1 j).even.value x=(gammaSimple ν 4 1 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 2 j).even.value x=(gammaSimple ν 4 2 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 3 j).even.value x=(gammaSimple ν 4 3 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_even_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 4 j).even.value x=(gammaSimple ν 4 4 j).even.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_even_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

theorem gammaSimple_even {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (gammaP ν a i j).even.value x=(gammaSimple ν a i j).even.value x := by
  fin_cases a <;> fin_cases i
  · exact gamma_even_00 hν hν1 hx j
  · exact gamma_even_01 hν hν1 hx j
  · exact gamma_even_02 hν hν1 hx j
  · exact gamma_even_03 hν hν1 hx j
  · exact gamma_even_04 hν hν1 hx j
  · exact gamma_even_10 hν hν1 hx j
  · exact gamma_even_11 hν hν1 hx j
  · exact gamma_even_12 hν hν1 hx j
  · exact gamma_even_13 hν hν1 hx j
  · exact gamma_even_14 hν hν1 hx j
  · exact gamma_even_20 hν hν1 hx j
  · exact gamma_even_21 hν hν1 hx j
  · exact gamma_even_22 hν hν1 hx j
  · exact gamma_even_23 hν hν1 hx j
  · exact gamma_even_24 hν hν1 hx j
  · exact gamma_even_30 hν hν1 hx j
  · exact gamma_even_31 hν hν1 hx j
  · exact gamma_even_32 hν hν1 hx j
  · exact gamma_even_33 hν hν1 hx j
  · exact gamma_even_34 hν hν1 hx j
  · exact gamma_even_40 hν hν1 hx j
  · exact gamma_even_41 hν hν1 hx j
  · exact gamma_even_42 hν hν1 hx j
  · exact gamma_even_43 hν hν1 hx j
  · exact gamma_even_44 hν hν1 hx j

private theorem gamma_odd_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 0 j).odd.value x=(gammaSimple ν 0 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 1 j).odd.value x=(gammaSimple ν 0 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 2 j).odd.value x=(gammaSimple ν 0 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 3 j).odd.value x=(gammaSimple ν 0 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 0 4 j).odd.value x=(gammaSimple ν 0 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 0 j).odd.value x=(gammaSimple ν 1 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 1 j).odd.value x=(gammaSimple ν 1 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 2 j).odd.value x=(gammaSimple ν 1 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 3 j).odd.value x=(gammaSimple ν 1 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 1 4 j).odd.value x=(gammaSimple ν 1 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 0 j).odd.value x=(gammaSimple ν 2 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 1 j).odd.value x=(gammaSimple ν 2 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 2 j).odd.value x=(gammaSimple ν 2 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 3 j).odd.value x=(gammaSimple ν 2 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 2 4 j).odd.value x=(gammaSimple ν 2 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 0 j).odd.value x=(gammaSimple ν 3 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 1 j).odd.value x=(gammaSimple ν 3 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 2 j).odd.value x=(gammaSimple ν 3 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 3 j).odd.value x=(gammaSimple ν 3 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 3 4 j).odd.value x=(gammaSimple ν 3 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 0 j).odd.value x=(gammaSimple ν 4 0 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 1 j).odd.value x=(gammaSimple ν 4 1 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 2 j).odd.value x=(gammaSimple ν 4 2 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 3 j).odd.value x=(gammaSimple ν 4 3 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

private theorem gamma_odd_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) :
    (gammaP ν 4 4 j).odd.value x=(gammaSimple ν 4 4 j).odd.value x := by
  have h := denominators hν hν1 hx
  have hf1 : 1+2*ν/(1+ν^2)*x 1≠0 := hx.1
  have hf2 : 1+2*ν/(1+ν^2)*x 2≠0 := hx.2.1
  have hg1 : (1-x 1*x 1)*(1+ν*x 1)≠0 := by simpa [G,pow_two] using hx.2.2.1
  have hg2 : (1-x 2*x 2)*(1+ν*x 2)≠0 := by simpa [G,pow_two] using hx.2.2.2.1
  have hg11 := (mul_ne_zero_iff.mp hg1).1
  have hg12 := (mul_ne_zero_iff.mp hg1).2
  have hg21 := (mul_ne_zero_iff.mp hg2).1
  have hg22 := (mul_ne_zero_iff.mp hg2).2
  rw [gammaSimple_odd_real]
  fin_cases j <;> simp only [gammaReal,connectionFormula] <;> ring_conn_simp
  all_goals simp only [hfRaw,hgRaw, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, ← sub_eq_add_neg, ← add_assoc]
  all_goals simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_neg, inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hf1,hf2,hg1,hg2,hg11,hg12,hg21,hg22] <;> ring

theorem gammaSimple_odd {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    (gammaP ν a i j).odd.value x=(gammaSimple ν a i j).odd.value x := by
  fin_cases a <;> fin_cases i
  · exact gamma_odd_00 hν hν1 hx j
  · exact gamma_odd_01 hν hν1 hx j
  · exact gamma_odd_02 hν hν1 hx j
  · exact gamma_odd_03 hν hν1 hx j
  · exact gamma_odd_04 hν hν1 hx j
  · exact gamma_odd_10 hν hν1 hx j
  · exact gamma_odd_11 hν hν1 hx j
  · exact gamma_odd_12 hν hν1 hx j
  · exact gamma_odd_13 hν hν1 hx j
  · exact gamma_odd_14 hν hν1 hx j
  · exact gamma_odd_20 hν hν1 hx j
  · exact gamma_odd_21 hν hν1 hx j
  · exact gamma_odd_22 hν hν1 hx j
  · exact gamma_odd_23 hν hν1 hx j
  · exact gamma_odd_24 hν hν1 hx j
  · exact gamma_odd_30 hν hν1 hx j
  · exact gamma_odd_31 hν hν1 hx j
  · exact gamma_odd_32 hν hν1 hx j
  · exact gamma_odd_33 hν hν1 hx j
  · exact gamma_odd_34 hν hν1 hx j
  · exact gamma_odd_40 hν hν1 hx j
  · exact gamma_odd_41 hν hν1 hx j
  · exact gamma_odd_42 hν hν1 hx j
  · exact gamma_odd_43 hν hν1 hx j
  · exact gamma_odd_44 hν hν1 hx j

theorem gammaSimple_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    eval ν (gammaSimple ν a i j) x=Coordinate.christoffel D (metric ν) x a i j := by
  rw [← gammaP_value hν hν1 hx]
  unfold eval
  rw [gammaSimple_even hν hν1 hx,gammaSimple_odd hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
