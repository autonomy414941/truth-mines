import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section

namespace Projection
variable {K : Type*} [Field K]

def H (t x : K) := (1-t*x^2)/(1-x^2)
def J (t q x : K) := (1-t*q*x^2)*H t x
def m (t l x : K) := 1-l*t*x/(1+t)
def edge (t l x y f g : K) :=
  J t (x*y) x * g + (1-t*y/x)*(m t l x - H t x) * f

theorem traceTerm (t l x y : K) (hx : x ≠ 0) (h : 1-x^2 ≠ 0) (ht : 1+t ≠ 0) :
    J t (x*y) x + (1-t*y/x)*(m t l x-H t x) =
      1 - l*t/(1+t)*(x-t*y) + t*x*y*(1-t) - t^2*(x*y)*x^2 := by
  unfold J H m
  field_simp
  ring

theorem mean_reflection_iff (t l x y f g k : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : 1-x^2 ≠ 0) (h' : 1-y^2 ≠ 0) (ht : 1+t ≠ 0) :
    edge t l x y f g = edge t l y x f k ↔
    J t (x*y) x * (g-f) - J t (x*y) y * (k-f) =
      (x-y)*(l*t + t^2*(x*y)*(x+y))*f := by
  have h₁ := traceTerm t l x y hx h ht
  have h₂ := traceTerm t l y x hy h' ht
  have hh : J t (x*y) x + (1-t*y/x)*(m t l x-H t x) -
      (J t (y*x) y + (1-t*x/y)*(m t l y-H t y)) =
      -(x-y)*(l*t + t^2*(x*y)*(x+y)) := by
    rw [h₁,h₂]
    field_simp
    ring
  rw [show J t (x*y) y = J t (y*x) y by rw [mul_comm x y]]
  unfold edge
  constructor <;> intro e
  · linear_combination e - f * hh
  · linear_combination e + f * hh

theorem root_reflection (h h' a a' c d : K) (hk : a*a'=1) :
    (h*(d+a*c)) * (h'*(1+a')) = (h'*(c+a'*d))*(h*(1+a)) := by
  linear_combination (h*h'*(c-d))*hk

def factor (b w x y : K) := (x-b*w)*(y-b*w)
def stepPlus (b w x y : K) := (1-b*w*x)*(1-b*w*y)
def stepDiag (b w q : K) := b*q*w*(b^2-1-b^2*(1+q)*w)
def shiftTerm (b w q x y : K) :=
  -b*(1-w)*(1+b*x)*(1-b^2*q*x^2)*(y-b*w)

theorem shift_formula (b w x y : K) (hx : 1-x^2 ≠ 0) (he : 1-b*x ≠ 0) :
    J (b^2) (x*y) x *
       ((1-b*w*x)*(x-b)*(y-b*w)/(1-b*x)-factor b w x y) =
       shiftTerm b w (x*y) x y := by
  unfold J H factor shiftTerm
  field_simp
  ring

set_option maxHeartbeats 1600000 in
theorem dual_qHahn_step (b w x y : K) :
    let q := x*y
    shiftTerm b w q x y - shiftTerm b w q y x -
      b^4*q*(x^2-y^2) * factor b w x y =
    (x-y)*((b^3*q*stepPlus b w x y + b^2*stepDiag b w q) * factor b w x y +
      b*(1-w)*(1+b^2*w)*(1-b^4*q*w^2)) := by
  dsimp only [shiftTerm, stepPlus, stepDiag, factor]
  ring

theorem edge_bad_zero (p : K) (hp : p ≠ 0) (hn : p + 1 ≠ 0) (ho : p ≠ 1) :
    (1 - p⁻¹^2) * ((p+p)/(p+1)) / (1 - p⁻¹) = 2 := by
  have hk : 1-p⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp ho))
  field_simp
  ring

end Projection
