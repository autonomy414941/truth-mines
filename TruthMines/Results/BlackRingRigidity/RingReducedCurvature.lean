/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.CanonicalRingJets
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The spin coefficient satisfies a single exact squared relation.
Representing rational even/odd expressions separately makes all
curvature cancellations ordinary polynomial identities, rather than
treating squared radical factors as independent variables. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel

open RationalExpr

def crossSquare (ν : ℝ) := 2*ν^2*(1+ν)^3/((1-ν)^2*(1+ν^2)^2)

theorem crossSquare_eq {ν : ℝ} (hν : 0<ν) : cross ν ^2=crossSquare ν := cross_sq hν

structure ReducedExpr where
  even : RationalExpr
  odd : RationalExpr

namespace ReducedExpr

def pure (p : RationalExpr) : ReducedExpr := ⟨p,0⟩

def spin (p : RationalExpr) : ReducedExpr := ⟨0,p⟩

instance : Zero ReducedExpr := ⟨pure 0⟩
instance : Add ReducedExpr := ⟨fun p q => ⟨p.even+q.even,p.odd+q.odd⟩⟩
instance : Neg ReducedExpr := ⟨fun p => ⟨-p.even,-p.odd⟩⟩
instance : Sub ReducedExpr := ⟨fun p q => ⟨p.even-q.even,p.odd-q.odd⟩⟩

def times (ν : ℝ) (p q : ReducedExpr) : ReducedExpr :=
  ⟨p.even*q.even+const (crossSquare ν)*p.odd*q.odd,
    p.even*q.odd+p.odd*q.even⟩

def divEven (p : ReducedExpr) (q : RationalExpr) : ReducedExpr :=
  ⟨p.even/q,p.odd/q⟩

def scale (s : ℝ) (p : ReducedExpr) : ReducedExpr :=
  ⟨const s*p.even,const s*p.odd⟩

def diff (i : I) (p : ReducedExpr) : ReducedExpr := ⟨deriv i p.even,deriv i p.odd⟩

def eval (ν : ℝ) (p : ReducedExpr) (x : E) : ℝ := p.even.value x+cross ν*p.odd.value x

def good (p : ReducedExpr) (x : E) : Prop := p.even.defined x ∧ p.odd.defined x

@[simp] theorem even_zero : (0:ReducedExpr).even=0 := rfl
@[simp] theorem odd_zero : (0:ReducedExpr).odd=0 := rfl
@[simp] theorem eval_zero (ν : ℝ) (x : E) : eval ν 0 x=0 := by simp [eval]
@[simp] theorem eval_pure (ν : ℝ) (p : RationalExpr) (x : E) : eval ν (pure p) x=p.value x := by simp [eval,pure]
@[simp] theorem eval_spin (ν : ℝ) (p : RationalExpr) (x : E) : eval ν (spin p) x=cross ν*p.value x := by simp [eval,spin]
@[simp] theorem eval_add (ν : ℝ) (p q : ReducedExpr) (x : E) :
    eval ν (p+q) x=eval ν p x+eval ν q x := by
  change (p.even+q.even).value x+cross ν*(p.odd+q.odd).value x=_
  simp [eval]
  ring
@[simp] theorem eval_sub (ν : ℝ) (p q : ReducedExpr) (x : E) :
    eval ν (p-q) x=eval ν p x-eval ν q x := by
  change (p.even-q.even).value x+cross ν*(p.odd-q.odd).value x=_
  simp [eval]
  ring
@[simp] theorem eval_mul {ν : ℝ} (hν : 0<ν) (p q : ReducedExpr) (x : E) :
    eval ν (times ν p q) x=eval ν p x*eval ν q x := by
  simp [eval,times,value]
  linear_combination -(p.odd.value x*q.odd.value x)*crossSquare_eq hν
@[simp] theorem eval_divEven (ν : ℝ) (p : ReducedExpr) (q : RationalExpr) (x : E) :
    eval ν (divEven p q) x=eval ν p x/q.value x := by
  simp [eval,divEven]
  ring
@[simp] theorem eval_scale (ν s : ℝ) (p : ReducedExpr) (x : E) :
    eval ν (scale s p) x=s*eval ν p x := by
  simp [eval,scale,value]
  ring

theorem eval_diff (ν : ℝ) (p : ReducedExpr) {x : E} (h : good p x) (i : I) :
    eval ν (diff i p) x=D i (eval ν p) x := by
  have hp := differentiable_at p.even h.1
  have hq := differentiable_at p.odd h.2
  change (deriv i p.even).value x+cross ν*(deriv i p.odd).value x =
    Coordinate.partialAlong e i (fun y => p.even.value y+cross ν*p.odd.value y) x
  have hc : DifferentiableAt ℝ (fun _ : E => cross ν) x := differentiableAt_const _
  have hm : DifferentiableAt ℝ (fun y => cross ν*p.odd.value y) x := hq.const_mul _
  rw [eval_deriv _ _ h.1,eval_deriv _ _ h.2,
    Coordinate.partialAlong_add e hp hm,
    Coordinate.partialAlong_mul e hc hq,
    Coordinate.partialAlong_const]
  simp [D]

def sum (f : I → ReducedExpr) := f 0+f 1+f 2+f 3+f 4

theorem eval_sum (ν : ℝ) (f : I → ReducedExpr) (x : E) :
    eval ν (sum f) x=∑ i,eval ν (f i) x := by simp [sum,Fin.sum_univ_five,add_assoc]

def sparse (a b c dx dy az : ReducedExpr) : Matrix I I ReducedExpr :=
  !![a,0,0,0,b; 0,dx,0,0,0; 0,0,dy,0,0; 0,0,0,az,0; b,0,0,0,c]

def aP (ν : ℝ) := pure (exprA ν)
def bP (ν : ℝ) := spin ((1+coord 2)/exprF ν (coord 1))
def cP (ν : ℝ) := pure
  (-const (crossSquare ν)*(1+coord 2)*(1+coord 2)/(exprF ν (coord 1)*exprF ν (coord 2)) -
    const (scaleSq ν*angleScaleSq ν)*exprF ν (coord 1)*exprG ν (coord 2)/
      (difference*difference*exprF ν (coord 2)))

def metricP (ν : ℝ) : Matrix I I ReducedExpr :=
  sparse (aP ν) (bP ν) (cP ν) (pure (exprX ν)) (pure (exprY ν)) (pure (exprP ν))

def inverseP (ν : ℝ) : Matrix I I ReducedExpr :=
  sparse (divEven (cP ν) (exprDelta ν)) (divEven (scale (-1) (bP ν)) (exprDelta ν))
    (divEven (aP ν) (exprDelta ν)) (pure (exprX ν)⁻¹) (pure (exprY ν)⁻¹) (pure (exprP ν)⁻¹)

theorem cP_value {ν : ℝ} (hν : 0<ν) (x : E) :
    eval ν (cP ν) x=(exprC ν).value x := by
  simp [cP,exprC,value]
  rw [← crossSquare_eq hν]
  ring

theorem metricP_value {ν : ℝ} (hν : 0<ν) (x : E) (i j : I) :
    eval ν (metricP ν i j) x=metric ν x i j := by
  rw [← table_value]
  fin_cases i <;> fin_cases j <;>
    simp [metricP,sparse,aP,bP,table,RingModel.sparse,exprB,cP_value hν,value] <;> ring

theorem inverseP_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈belt ν) (i j : I) :
    eval ν (inverseP ν i j) x=(metric ν x)⁻¹ i j := by
  rw [← invTable_value hν hν1 hx]
  fin_cases i <;> fin_cases j <;>
    simp [inverseP,sparse,aP,bP,invTable,RingModel.sparse,exprB,cP_value hν,value] <;> ring

theorem metricP_good {ν : ℝ} {x : E} (hx : x∈belt ν) (i j : I) : good (metricP ν i j) x := by
  rcases hx with ⟨hF1,hF2,hG1,hG2,hD⟩
  fin_cases i <;> fin_cases j <;>
    simp [metricP,sparse,good,pure,spin,aP,bP,cP,exprA,exprX,exprY,exprP,
      difference,exprF_value,exprG_value,value,hF1,hF2,hG1,hG2,hD]

def gammaP (ν : ℝ) (a i j : I) : ReducedExpr :=
  scale (1/2) (sum (fun k => times ν (inverseP ν a k)
    (diff i (metricP ν j k)+diff j (metricP ν i k)-diff k (metricP ν i j))))

theorem gammaP_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E} (hx : x∈belt ν) (a i j : I) :
    eval ν (gammaP ν a i j) x=Coordinate.christoffel D (metric ν) x a i j := by
  have he (p q : I) : eval ν (metricP ν p q)=fun y => metric ν y p q :=
    funext fun y => metricP_value hν y p q
  unfold gammaP Coordinate.christoffel
  simp only [eval_scale,eval_sum,eval_mul hν,inverseP_value hν hν1 hx,
    eval_add,eval_sub,eval_diff _ _ (metricP_good hx _ _) _,he]

end ReducedExpr
end TruthMines.Results.BlackRingRigidity.RingModel
