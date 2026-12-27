import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section

namespace Projection.Arch

variable {K : Type*} [Field K] [CharZero K]

def dens (r x : K) := 1-2*r*x
def tau (r : K) := r*(1-4*r^2)
def V (r x : K) := -tau r*x/(2*dens r x)
def Vr (r x : K) := -(1-12*r^2)*x/(2*dens r x)-tau r*x^2/(dens r x)^2
def Vx (r x : K) := -tau r/(2*dens r x^2)
def Vxx (r x : K) := -2*r*tau r/dens r x^3

def D2 (r x fx fxx : K) :=
  dens r x*((1-x^2)*fxx - x*fx)-r*(1-x^2)*fx

theorem heat_potential (r x : K) (h : dens r x ≠ 0) :
    tau r * Vr r x + D2 r x (Vx r x) (Vxx r x) - 2*(V r x)^2 =
      -3/2*r^2*(1-4*r^2) := by
  unfold D2 Vr Vx Vxx V
  field_simp
  unfold tau dens
  ring

omit [CharZero K] in
theorem heat_compatibility (v dv ddv c g tv tc : K)
    (h : tc - 2*c^2 = tv + ddv - 2*v^2) :
    tc - tv - 4*v*(c-v) - 2*dv*g - (2*(c-v)^2-2*dv*g) - ddv = 0 := by
  linear_combination h

theorem heat_gauge (r x u : K) (h : dens r x ≠ 0) :
    u*(u-1)*(2*r*x - 4*r^2*(1-x^2)/dens r x + 4*r^2)/4 =
       -u*(u-1)*V r x := by
  unfold V
  field_simp
  unfold tau dens
  ring

def archScalar (w : K) := w*(1-w^2)
def dbl (w : K) := 4*archScalar w/(1+w^2)^2
def dbl₁ (w : K) := 4*(w^4-6*w^2+1)/(1+w^2)^3
def dbl₂ (w : K) := -8*w*(w^4-14*w^2+9)/(1+w^2)^4
def gen (w f₁ f₂ : K) := (2 * archScalar w*f₂ + (1-3*w^2)*f₁)/3

set_option maxHeartbeats 800000 in
theorem duplication (w f₁ f₂ : K) (h : 1+w^2 ≠ 0) :
    gen w (dbl₁ w*f₁) (dbl₁ w^2*f₂ + dbl₂ w*f₁) =
    4 * gen (dbl w) f₁ f₂ := by
  unfold gen dbl₁ dbl₂ dbl archScalar
  field_simp
  ring

theorem logCorrection (w : K) (h : 1+w^2 ≠ 0) :
    gen w (2*w/(1+w^2)) (2*(1-w^2)/(1+w^2)^2) = 2/3*(dbl w-w) := by
  unfold gen dbl archScalar
  field_simp
  ring

theorem heightCorrection (w c : K) :
    4*(c-1/18 + w/6) - 4*(c-1/18 + dbl w/6) + 2/3*(dbl w-w) = 0 := by
  ring

theorem pencil_doubling (x y n : K) (hy : y ≠ 0) (hx : x+n ≠ 0)
    (he : y^2 = x^3-n^2*x) :
    let m := y/(x+n)
    (x^2+n^2)^2/(4*y^2) = (m^2+n)^2/(4*m^2) := by
  dsimp only
  field_simp
  rw [he]
  ring

end Projection.Arch
