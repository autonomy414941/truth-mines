/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.CanonicalRingMetric
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! Real rational coordinate expressions and their exact derivatives.
The domain predicate records every nonzero denominator; derivative
expressions retain the same domain. This permits a two-variable curvature
calculation without treating any prescribed first or second jet as an
unverified primitive. -/

@[expose] public noncomputable section

open Set TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingModel

inductive RationalExpr where
  | const : ℝ → RationalExpr
  | coord : I → RationalExpr
  | plus : RationalExpr → RationalExpr → RationalExpr
  | times : RationalExpr → RationalExpr → RationalExpr
  | neg : RationalExpr → RationalExpr
  | inv : RationalExpr → RationalExpr

namespace RationalExpr

instance : Zero RationalExpr := ⟨const 0⟩
instance : One RationalExpr := ⟨const 1⟩
instance : Add RationalExpr := ⟨plus⟩
instance : Mul RationalExpr := ⟨times⟩
instance : Neg RationalExpr := ⟨neg⟩
instance : Inv RationalExpr := ⟨inv⟩
instance : Sub RationalExpr := ⟨fun a b => plus a (neg b)⟩
instance : Div RationalExpr := ⟨fun a b => times a (inv b)⟩

def value : RationalExpr → E → ℝ
  | const a => fun _ => a
  | coord i => fun x => x i
  | plus p q => fun x => value p x+value q x
  | times p q => fun x => value p x*value q x
  | neg p => fun x => -value p x
  | inv p => fun x => (value p x)⁻¹

def defined : RationalExpr → E → Prop
  | const _ => fun _ => True
  | coord _ => fun _ => True
  | plus p q => fun x => defined p x ∧ defined q x
  | times p q => fun x => defined p x ∧ defined q x
  | neg p => defined p
  | inv p => fun x => defined p x ∧ value p x ≠ 0

@[simp] theorem value_zero (x : E) : value (0:RationalExpr) x=0 := rfl
@[simp] theorem value_one (x : E) : value (1:RationalExpr) x=1 := rfl
@[simp] theorem value_add (p q : RationalExpr) (x : E) :
    value (p+q) x=value p x+value q x := rfl
@[simp] theorem value_mul (p q : RationalExpr) (x : E) :
    value (p*q) x=value p x*value q x := rfl
@[simp] theorem value_neg (p : RationalExpr) (x : E) :
    value (-p) x= -value p x := rfl
@[simp] theorem value_sub (p q : RationalExpr) (x : E) :
    value (p-q) x=value p x-value q x := by
  change value p x+(-value q x)=value p x-value q x
  rw [sub_eq_add_neg]
@[simp] theorem value_inv (p : RationalExpr) (x : E) :
    value p⁻¹ x=(value p x)⁻¹ := rfl
@[simp] theorem value_div (p q : RationalExpr) (x : E) :
    value (p/q) x=value p x/value q x := rfl

@[simp] theorem defined_zero (x : E) : defined (0:RationalExpr) x := trivial
@[simp] theorem defined_one (x : E) : defined (1:RationalExpr) x := trivial
@[simp] theorem defined_const (a : ℝ) (x : E) : defined (const a) x := trivial
@[simp] theorem defined_coord (i : I) (x : E) : defined (coord i) x := trivial
@[simp] theorem defined_add (p q : RationalExpr) (x : E) :
    defined (p+q) x ↔ defined p x ∧ defined q x := Iff.rfl
@[simp] theorem defined_mul (p q : RationalExpr) (x : E) :
    defined (p*q) x ↔ defined p x ∧ defined q x := Iff.rfl
@[simp] theorem defined_sub (p q : RationalExpr) (x : E) :
    defined (p-q) x ↔ defined p x ∧ defined q x := Iff.rfl
@[simp] theorem defined_neg (p : RationalExpr) (x : E) :
    defined (-p) x ↔ defined p x := Iff.rfl
@[simp] theorem defined_inv (p : RationalExpr) (x : E) :
    defined p⁻¹ x ↔ defined p x ∧ value p x ≠ 0 := Iff.rfl
@[simp] theorem defined_div (p q : RationalExpr) (x : E) :
    defined (p/q) x ↔ defined p x ∧ defined q x ∧ value q x ≠ 0 := Iff.rfl

def deriv (i : I) : RationalExpr → RationalExpr
  | const _ => const 0
  | coord j => const (e i j)
  | plus p q => plus (deriv i p) (deriv i q)
  | times p q => plus (times (deriv i p) q) (times p (deriv i q))
  | neg p => neg (deriv i p)
  | inv p => neg (times (times (inv p) (inv p)) (deriv i p))

theorem deriv_defined (i : I) (p : RationalExpr) {x : E} (h : defined p x) :
    defined (deriv i p) x := by
  induction p with
  | const a => trivial
  | coord j => trivial
  | plus p q hp hq =>
    exact ⟨hp h.1,hq h.2⟩
  | times p q hp hq =>
    exact ⟨⟨hp h.1,h.2⟩,⟨h.1,hq h.2⟩⟩
  | neg p hp => exact hp h
  | inv p hp => exact ⟨⟨h,h⟩,hp h.1⟩

theorem smooth_on (p : RationalExpr) {U : Set E} (h : ∀ x ∈ U, defined p x) :
    ContDiffOn ℝ ∞ p.value U := by
  induction p with
  | const a => exact contDiffOn_const
  | coord i => exact (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).contDiff.contDiffOn
  | plus p q hp hq => exact (hp (fun x hx => (h x hx).1)).add (hq (fun x hx => (h x hx).2))
  | times p q hp hq => exact (hp (fun x hx => (h x hx).1)).mul (hq (fun x hx => (h x hx).2))
  | neg p hp => exact (hp h).neg
  | inv p hp => exact (hp (fun x hx => (h x hx).1)).inv (fun x hx => (h x hx).2)

theorem differentiable_at (p : RationalExpr) {x : E} (h : defined p x) :
    DifferentiableAt ℝ p.value x := by
  induction p with
  | const a => exact differentiableAt_const _
  | coord i => exact (ContinuousLinearMap.proj i : E →L[ℝ] ℝ).differentiableAt
  | plus p q hp hq => exact (hp h.1).add (hq h.2)
  | times p q hp hq => exact (hp h.1).mul (hq h.2)
  | neg p hp => exact (hp h).neg
  | inv p hp => exact (hp h.1).inv h.2

theorem eval_deriv (i : I) (p : RationalExpr) {x : E} (h : defined p x) :
    value (deriv i p) x = D i p.value x := by
  induction p with
  | const a => simp [deriv,value,D,Coordinate.partialAlong_const]
  | coord j =>
    change e i j = fderiv ℝ (ContinuousLinearMap.proj j : E →L[ℝ] ℝ) x (e i)
    rw [ContinuousLinearMap.fderiv]
    rfl
  | plus p q hp hq =>
    change value (deriv i p) x+value (deriv i q) x =
      Coordinate.partialAlong e i (fun y => p.value y+q.value y) x
    rw [Coordinate.partialAlong_add e (differentiable_at p h.1) (differentiable_at q h.2),
      hp h.1,hq h.2]
    rfl
  | times p q hp hq =>
    change value (deriv i p) x*q.value x+p.value x*value (deriv i q) x =
      Coordinate.partialAlong e i (fun y => p.value y*q.value y) x
    rw [Coordinate.partialAlong_mul e (differentiable_at p h.1) (differentiable_at q h.2),
      hp h.1,hq h.2]
    unfold D
    ring
  | neg p hp =>
    simp only [deriv,value,hp h,D,Coordinate.partialAlong]
    rw [fderiv_fun_neg]
    rfl
  | inv p hp =>
    have hd := (hasDerivAt_inv h.2).comp_hasFDerivAt x
      (differentiable_at p h.1).hasFDerivAt
    change -((p.value x)⁻¹*(p.value x)⁻¹*value (deriv i p) x) =
      fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ p.value) x (e i)
    rw [hp h.1,hd.fderiv]
    simp only [D,Coordinate.partialAlong,_root_.smul_apply,smul_eq_mul,neg_mul]
    rw [← mul_inv,← pow_two]

theorem eval_second (i j : I) (p : RationalExpr) {U : Set E} (ho : IsOpen U)
    (h : ∀ x ∈ U, defined p x) {x : E} (hx : x ∈ U) :
    value (deriv i (deriv j p)) x = D i (D j p.value) x := by
  rw [eval_deriv i _ (deriv_defined j p (h x hx))]
  apply Coordinate.partialAlong_congr_nhds e _ i
  filter_upwards [ho.mem_nhds hx] with y hy
  exact eval_deriv j p (h y hy)

end RationalExpr
end TruthMines.Results.BlackRingRigidity.RingModel
