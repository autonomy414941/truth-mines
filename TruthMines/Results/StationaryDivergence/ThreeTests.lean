module

public import TruthMines.Results.StationaryDivergence.BoxIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Combining longitudinal and transverse signs on a four-dimensional section. -/
@[expose] public noncomputable section
open Set
namespace TruthMines.Results.StationaryDivergence

namespace Plane

/-- Parameters at a point of the invariant plane. Here r,s are the components
of minus the gradient of the remaining area in a box, l,m are the longitudinal
coefficients, p is the partial derivative of the graph weight with respect to f,
and u is the reciprocal of twice the lapse. -/
structure Sample where
  r : ℝ
  s : ℝ
  l : ℝ
  m : ℝ
  p : ℝ
  u : ℝ

namespace Sample

variable (j : Sample)

def b : ℝ := (j.r * (j.p - 1) - j.s - 1 - j.m) / (j.l - j.m)
def vx : ℝ := j.s * j.b
def vy : ℝ := j.r * (1 - j.b)
def k : ℝ := j.r * (j.p - 1) - (1 + j.l) * j.b
def ux : ℝ := j.vx + j.s * j.k
def uy : ℝ := j.vy - j.r * j.k

/-- The flux matrix is UUᵀ + TTᵀ + VVᵀ diag(l,m), with T = (-s,r). -/
def xx : ℝ := j.ux ^ 2 + j.s ^ 2 + j.l * j.vx ^ 2
def xy : ℝ := j.ux * j.uy - j.s * j.r + j.m * j.vx * j.vy
def yx : ℝ := j.uy * j.ux - j.r * j.s + j.l * j.vy * j.vx
def yy : ℝ := j.uy ^ 2 + j.r ^ 2 + j.m * j.vy ^ 2

/-- Algebraic normal trace, with the sign determined by the two free blocks. -/
theorem normal (hne : j.l ≠ j.m) (S D : ℝ) :
    j.r * (j.xx * S + j.xy * D) + j.s * (j.yx * S + j.yy * D) =
      -((j.s * j.r) ^ 2 * (S + (D - j.p * S))) := by
  have ha : j.r * j.vx + j.s * j.vy = j.s * j.r := by unfold vx vy; ring
  have hb : j.r * j.ux + j.s * j.uy = j.s * j.r := by
    unfold ux uy
    linarith only [ha]
  have hc : j.ux + j.l * j.vx = j.s * j.r * (j.p - 1) := by unfold ux vx k; ring
  have hd : j.uy + j.m * j.vy = -(j.s * j.r) := by
    have e : j.b * (j.l - j.m) = j.r * (j.p - 1) - j.s - 1 - j.m :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    unfold uy vy k
    linarith only [congrArg (j.r * ·) e]
  calc
    _ = (j.r * j.ux + j.s * j.uy) * (j.ux * S + j.uy * D) +
        (j.r * j.vx + j.s * j.vy) * (j.l * j.vx * S + j.m * j.vy * D) := by
          unfold xx xy yx yy
          ring
    _ = (j.s * j.r) * ((j.ux + j.l * j.vx) * S + (j.uy + j.m * j.vy) * D) := by
          rw [ha, hb]
          ring
    _ = _ := by rw [hc, hd]; ring

/-- The two components of a scalar gradient. -/
structure Grad where
  x : ℝ
  y : ℝ

def Grad.on (d : Grad) (x y : ℝ) : ℝ := x * d.x + y * d.y

variable (A S D : Grad)

def cross (x y e : ℝ) : ℝ := x * S.on x y + y * D.on x y + e * A.on x y

def along (x y : ℝ) : ℝ :=
  j.l * x * S.on x y + j.m * y * D.on x y - j.u * y * A.on x y

def cost : ℝ :=
  (j.ux ^ 2 + j.uy ^ 2 + (j.u * j.vy) ^ 2) +
    (j.s ^ 2 + j.r ^ 2 + (j.k * (j.u * j.vy)) ^ 2) + (j.vx ^ 2 + j.vy ^ 2)

/-- Two transverse tests and one longitudinal test eliminate both derivatives
of the conserved-current coefficient. -/
theorem combine (C : ℝ)
    (ht : ∀ x y e, 0 ≤ cross A S D x y e + C * (x ^ 2 + y ^ 2 + e ^ 2))
    (hl : ∀ x y, 0 ≤ j.along A S D x y + C * (x ^ 2 + y ^ 2)) :
    0 ≤ (j.xx * S.x + j.xy * D.x + j.yx * S.y + j.yy * D.y) + C * j.cost := by
  have h := add_nonneg (add_nonneg (ht j.ux j.uy (j.u * j.vy))
    (ht (-j.s) j.r (j.k * (j.u * j.vy)))) (hl j.vx j.vy)
  unfold cross along Grad.on at h
  unfold xx xy yx yy cost
  have ea : j.u * j.vy * (j.ux * A.x + j.uy * A.y) +
      j.k * (j.u * j.vy) * (-j.s * A.x + j.r * A.y) =
      j.u * j.vy * (j.vx * A.x + j.vy * A.y) := by
    unfold ux uy
    ring
  linarith only [h, ea]

end Sample

end Plane

end TruthMines.Results.StationaryDivergence
