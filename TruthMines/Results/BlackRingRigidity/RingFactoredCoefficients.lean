/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingReducedCurvature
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

/-- The raw linear factors are normalized before clearing denominators.
This avoids introducing inverse atoms of expanded polynomial products. -/
theorem hfRaw {ν : ℝ} (z : ℝ) :
    1+2*ν/(1+ν^2)*z=(ν^2+2*ν*z+1)/(1+ν^2) := by
  have h : 1+ν^2≠0 := by positivity
  field_simp [h]
  ring

theorem hgRaw (ν z : ℝ) :
    (1-z*z)*(1+ν*z)= -(z-1)*(z+1)*(ν*z+1) := by ring



/-- Polynomial factors of the canonical metric.  The cubic is minus G. -/
def fq (ν : ℝ) (i : I) : RationalExpr := const (ν^2)+const (2*ν)*coord i+1
def gq (ν : ℝ) (i : I) : RationalExpr :=
  (coord i-1)*(coord i+1)*(const ν*coord i+1)
def dq : RationalExpr := difference
def bq (ν : ℝ) : RationalExpr := const (1-ν)
def aq (ν : ℝ) : RationalExpr := const (2*ν^2*(1+ν)^3)
def cq (ν : ℝ) : RationalExpr := const (1+ν^2)
def yp : RationalExpr := coord 2+1

/-- A factored version of the very same reduced metric. -/
def factoredMetric (ν : ℝ) : Matrix I I ReducedExpr :=
  ReducedExpr.sparse
    (pure (-fq ν 2/fq ν 1))
    (spin (cq ν*yp/fq ν 1))
    (pure (-aq ν*yp*yp/(bq ν*bq ν*fq ν 1*fq ν 2) +
      fq ν 1*gq ν 2/(bq ν*dq*dq*fq ν 2)))
    (pure (-fq ν 1/(bq ν*dq*dq*gq ν 1)))
    (pure (fq ν 1/(bq ν*dq*dq*gq ν 2)))
    (pure (-gq ν 1/(bq ν*dq*dq)))

def factoredInverse (ν : ℝ) : Matrix I I ReducedExpr :=
  ReducedExpr.sparse
    (pure (aq ν*yp*yp*dq*dq/(bq ν*fq ν 1*fq ν 2*gq ν 2) - fq ν 1/fq ν 2))
    (spin (cq ν*yp*bq ν*dq*dq/(fq ν 1*gq ν 2)))
    (pure (bq ν*fq ν 2*dq*dq/(fq ν 1*gq ν 2)))
    (pure (-bq ν*dq*dq*gq ν 1/fq ν 1))
    (pure (bq ν*dq*dq*gq ν 2/fq ν 1))
    (pure (-bq ν*dq*dq/gq ν 1))

@[simp] theorem fq_value (ν : ℝ) (i : I) (x : E) :
    (fq ν i).value x=ν^2+2*ν*x i+1 := rfl

@[simp] theorem gq_value (ν : ℝ) (i : I) (x : E) :
    (gq ν i).value x=(x i-1)*(x i+1)*(ν*x i+1) := by
  simp [gq,value,sub_eq_add_neg]

@[simp] theorem dq_value (x : E) : dq.value x=x 1-x 2 := by simp [dq,difference,value,sub_eq_add_neg]
@[simp] theorem bq_value (ν : ℝ) (x : E) : (bq ν).value x=1-ν := rfl
@[simp] theorem aq_value (ν : ℝ) (x : E) : (aq ν).value x=2*ν^2*(1+ν)^3 := rfl
@[simp] theorem cq_value (ν : ℝ) (x : E) : (cq ν).value x=1+ν^2 := rfl
@[simp] theorem yp_value (x : E) : yp.value x=x 2+1 := rfl

theorem fq_good (ν : ℝ) (i : I) (x : E) : (fq ν i).defined x := by simp [fq]
theorem gq_good (ν : ℝ) (i : I) (x : E) : (gq ν i).defined x := by simp [gq]

private theorem rawScale (ν : ℝ) :
    scaleSq ν*angleScaleSq ν=1/(1-ν) := by
  unfold scaleSq angleScaleSq
  have h : 1+ν^2≠0 := by positivity
  field_simp [h]

private theorem rawMetricScale (ν : ℝ) (z : ℝ) :
    scaleSq ν*F ν z=(ν^2+2*ν*z+1)/(1-ν) := by
  rw [F_factor]
  unfold scaleSq
  have h : 1+ν^2≠0 := by positivity
  field_simp [h]

macro "factor_coeffs" : tactic => `(tactic|
  simp [factoredMetric,factoredInverse,metricP,inverseP,ReducedExpr.sparse,aP,bP,cP,
    ReducedExpr.pure,spin,divEven,ReducedExpr.scale,exprA,exprX,exprY,exprP,exprDelta,
    exprF_value,exprG_value,rawScale,rawMetricScale,F_factor,G_factor,
    difference,RationalExpr.value,crossSquare,scaleSq,angleScaleSq,lam])

private theorem scalarFactorComparison {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) :
    ((factoredMetric ν i j).even.value x,(factoredMetric ν i j).odd.value x) =
    ((metricP ν i j).even.value x,(metricP ν i j).odd.value x) := by
  have h := denominators hν hν1 hx
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  fin_cases i <;> fin_cases j <;> factor_coeffs
  all_goals try simp only [← sub_eq_add_neg]
  all_goals try simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg,inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hx1,hx2] <;> ring

private theorem inverseFactorComparison {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) :
    ((factoredInverse ν i j).even.value x,(factoredInverse ν i j).odd.value x) =
    ((inverseP ν i j).even.value x,(inverseP ν i j).odd.value x) := by
  have h := denominators hν hν1 hx
  have ha : (aP ν).even.value x=(-fq ν 2/fq ν 1).value x :=
    congrArg Prod.fst (scalarFactorComparison hν hν1 hx 0 0).symm
  have hb : (bP ν).odd.value x=(cq ν*yp/fq ν 1).value x :=
    congrArg Prod.snd (scalarFactorComparison hν hν1 hx 0 4).symm
  have hc : (cP ν).even.value x=
      (-aq ν*yp*yp/(bq ν*bq ν*fq ν 1*fq ν 2) +
        fq ν 1*gq ν 2/(bq ν*dq*dq*fq ν 2)).value x :=
    congrArg Prod.fst (scalarFactorComparison hν hν1 hx 4 4).symm
  have hX : (exprX ν).value x=(-fq ν 1/(bq ν*dq*dq*gq ν 1)).value x :=
    congrArg Prod.fst (scalarFactorComparison hν hν1 hx 1 1).symm
  have hY : (exprY ν).value x=(fq ν 1/(bq ν*dq*dq*gq ν 2)).value x :=
    congrArg Prod.fst (scalarFactorComparison hν hν1 hx 2 2).symm
  have hP : (exprP ν).value x=(-gq ν 1/(bq ν*dq*dq)).value x :=
    congrArg Prod.fst (scalarFactorComparison hν hν1 hx 3 3).symm
  have hΔ : (exprDelta ν).value x=(-(x 2-1)*(x 2+1)*(ν*x 2+1))/((1-ν)*(x 1-x 2)^2) := by
    rw [exprDelta_value,rawScale,G_factor]
    field_simp [h.oneMinusV,h.diff]
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have haz : (aP ν).odd.value x=0 := rfl
  have hbz : (bP ν).even.value x=0 := rfl
  have hcz : (cP ν).odd.value x=0 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [factoredInverse,inverseP,ReducedExpr.sparse,ReducedExpr.pure,spin,divEven,
      ReducedExpr.scale,value_div,value_mul,value_inv,value_neg,ha,hb,hc,hX,hY,hP,hΔ,haz,hbz,hcz,
      show ∀ z, (const z).value x=z by intro; rfl,
      show ∀ i, (coord i).value x=x i by intro; rfl]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc]
  all_goals try simp only [div_eq_mul_inv,mul_inv,inv_inv,inv_neg,inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff,hx1,hx2] <;> try ring
  all_goals try ring_nf
  all_goals rw [show -1-ν*x 1*2-ν^2= -(1+ν*x 1*2+ν^2) by ring,inv_neg]
  all_goals ring

theorem factoredMetric_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) :
    eval ν (factoredMetric ν i j) x=metric ν x i j := by
  rw [← metricP_value hν x i j]
  have h := scalarFactorComparison hν hν1 hx i j
  simp only [eval]
  have he := congrArg Prod.fst h
  have ho := congrArg Prod.snd h
  dsimp only at he ho
  rw [he,ho]

theorem factoredInverse_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) :
    eval ν (factoredInverse ν i j) x=(metric ν x)⁻¹ i j := by
  rw [← inverseP_value hν hν1 hx i j]
  have h := inverseFactorComparison hν hν1 hx i j
  simp only [eval]
  have he := congrArg Prod.fst h
  have ho := congrArg Prod.snd h
  dsimp only at he ho
  rw [he,ho]

theorem factoredMetric_good {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (factoredMetric ν i j) x := by
  have h := denominators hν hν1 hx
  fin_cases i <;> fin_cases j <;>
    simp [factoredMetric,ReducedExpr.sparse,good,ReducedExpr.pure,spin,fq_good,gq_good,
      bq,aq,cq,yp,dq,difference,RationalExpr.value,mul_ne_zero_iff,
      h.oneMinusV,h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

theorem factoredMetric_diff {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j k : I) :
    eval ν (diff k (factoredMetric ν i j)) x=D k (fun y=>metric ν y i j) x := by
  rw [eval_diff _ _ (factoredMetric_good hν hν1 hx i j) _]
  apply Coordinate.partialAlong_congr_nhds e _ k
  filter_upwards [(belt_open ν).mem_nhds hx] with y hy
  exact factoredMetric_value hν hν1 hy i j

def factoredGamma (ν : ℝ) (a i j : I) : ReducedExpr :=
  ReducedExpr.scale (1/2) (ReducedExpr.sum (fun k =>
    times ν (factoredInverse ν a k)
      (diff i (factoredMetric ν j k)+diff j (factoredMetric ν i k)-
        diff k (factoredMetric ν i j))))

theorem factoredGamma_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) :
    eval ν (factoredGamma ν a i j) x=Coordinate.christoffel D (metric ν) x a i j := by
  unfold factoredGamma Coordinate.christoffel
  simp only [eval_scale,eval_sum,eval_mul hν,factoredInverse_value hν hν1 hx,
    eval_add,eval_sub,factoredMetric_diff hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
