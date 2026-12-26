/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Calculus
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TruthMines.Results.CubicNullContinuation

/-!
The currents below have no negative powers of r. With frozen t, the divergence
used in the estimate is r ∂r − (2t+3) on the radial flux plus the ordinary
tangential divergence. One can thus work on each torus separately.
-/

def gx (g : Matrix2) (u : Profile) := g.a * dx u + g.b * dy u
def gy (g : Matrix2) (u : Profile) := g.b * dx u + g.c * dy u

def multiplier (t : ℝ) (d u : Profile) : Profile :=
  cst 2 * radial * dr u - (cst (2*t+1) - radial*d)*u

def fr (t : ℝ) (g : Matrix2) (d u : Profile) : Profile :=
  cst 2 * (radial * dr u * (radial * dr u) -
    (cst (2*t+1) - radial*d) * u * radial * dr u -
    radial * radial * (gx g u * dx u + gy g u * dy u)) +
  cst (2*t) * (cst (2*t)-radial*d) * u * u

def ft (t : ℝ) (d u G : Profile) : Profile :=
  cst 2 * multiplier t d u * radial * radial * G

def trFlux (z : Profile) : Profile :=
  radial * radial * radial * radial * z * z

def divAt (t : ℝ) (p : Point) (F X Y : Profile) : ℝ :=
  p.1 * ev p (dr F) - (2*t+3) * ev p F + ev p (dx X) + ev p (dy Y)

def normalForm (t v w u p : ℝ) : ℝ :=
  (4*t+4-2*v)*(p-t*u)^2 + (4*v-2*w-4)*u*(p-t*u) +
  ((4+2*v)*t^2-(v^2+5)*t)*u^2

def driftX (g : Matrix2) (d : Profile) : Profile := g.a * dx d + g.b * dy d
def driftY (g : Matrix2) (d : Profile) : Profile := g.b * dx d + g.c * dy d

set_option maxHeartbeats 3200000 in
theorem wave_identity (t : ℝ) (p : Point) (g : Matrix2) (d u : Profile) :
    p.1^4 * (ev p (wave g u))^2 =
    (p.1^2 * ev p (wave g u) - t*ev p (multiplier t d u))^2 +
    t * (divAt t p (fr t g d u) (ft t d u (gx g u)) (ft t d u (gy g u)) +
      normalForm t (p.1*ev p d) (p.1*ev p (dr (radial*d))) (ev p u)
        (p.1 * ev p (dr u)) +
      2*p.1^3 * bend g d p (ev p (dx u)) (ev p (dy u)) -
      2*p.1^3 * ev p u * (ev p (driftX g d)*ev p (dx u)+ev p (driftY g d)*ev p (dy u))) := by
  simp only [divAt, fr, ft, multiplier, normalForm, wave, bend, gx, gy, driftX,
    driftY, dr, dx, dy, diff_add, diff_mul, diff_sub, diff_cst, diff_radial,
    diff_comm er ex, diff_comm er ey, val_ev, map_add, map_mul, map_sub,
    map_zero, ev_cst, ev_radial]
  simp only [er, ex, ey]
  ring

theorem transport_identity (t : ℝ) (p : Point) (v w z : Profile) :
    p.1^6 * (ev p (transport v w z))^2 =
    (p.1^3 * ev p (transport v w z) - p.1^2 * ev p z)^2 +
    divAt t p (trFlux z) (radial * trFlux z * v) (radial * trFlux z * w) +
    (2*t-2-p.1*(ev p (dx v)+ev p (dy w))) * (p.1^4 * (ev p z)^2) := by
  simp only [divAt, trFlux, transport, dr, dx, dy, diff_mul,
    diff_radial, map_add, map_mul, ev_cst, ev_radial, er, ex, ey]
  ring

end TruthMines.Results.CubicNullContinuation
