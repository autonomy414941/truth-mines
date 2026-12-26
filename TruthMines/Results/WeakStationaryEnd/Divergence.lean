module

public import TruthMines.Results.WeakStationaryEnd.Moving
public import TruthMines.Results.WeakStationaryEnd.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # The signed-radius divergence identity

The derivatives on the left are r∂r and ∂θ. The identity is polynomial
in the components of the field and their first derivatives.
-/

namespace Ray
open Disk

def mainPart (g : Sym2Field4) (Z : Field) (y : Plane) :=
  flux g y.1 y.2 (atP Z y) (err g Z y)

def sidePart (g : Sym2Field4) (Z : Field) (y : Plane) :=
  side g y.1 y.2 (atP Z y)

def ft (a c x u v e at' ct xt ut vt et : ℝ) :=
  -(ct*x+c*xt) + 8 * (2*v*vt - 2*(at'*u*v + a*ut*v + a*u*vt) - 2*u*ut) - 4*e*et

def sy (a b x u v ay by' xy uy vy' : ℝ) :=
  ay*x + a*xy - 16*(by'*u*v + b*uy*v + b*u*vy')

lemma identity {a b c u v ut vt uy vy' l n : ℝ}
    (h : a^2 + b*c = -1) (ht : vt - v = a*(ut-u) + b*uy + l)
    (hy : vy' = c*(ut-u) - a*uy + n)
    (q x e at' ct xt et ay by' xy k : ℝ) :
    ft a c x u v e at' ct xt ut vt et + sy a b x u v ay by' xy uy vy' +
      q * (-(c*x) + 8 * quadratic a u v - 2*e^2) -
      (-(c*xt - a*xy + k*x + e*(v+a*u))) =
    (q*c + ct - ay - k) * (-x) + e * (v+a*u) +
      8 * ((2+q) * quadratic a u v + 2*(v - a*u)*l -
        2*b*u*n - 2*(at' + by')*u*v) - 4*e*et - 2*q*e^2 := by
  unfold ft sy quadratic
  linear_combination 16 * (v - a*u) * ht - 16*b*u * hy - 16*u*(ut-u) * h

variable {Z : Field} {g : Sym2Field4} {a R q : ℝ}
variable (h : End g R a) (H : Graph g R q Z)
include h H

lemma main_smooth : ContDiff ℝ ∞ (mainPart g Z) := by
  have hx := smooth_pull H (admX h H)
  have hu := weighted_smooth H (admU h H)
  have hv := weighted_smooth H (twist h H 3)
  have he := smooth_err h H
  have ha := smooth_az h H
  have hc := smooth_cz h H
  exact ((hc.mul hx).neg.add (contDiff_const.mul (((hv.pow 2).sub
    (((contDiff_const.mul ha).mul hu).mul hv)).sub (hu.pow 2)))).sub
    (contDiff_const.mul (he.pow 2))

lemma side_smooth : ContDiff ℝ ∞ (sidePart g Z) := by
  have hx := smooth_pull H (admX h H)
  have hu := weighted_smooth H (admU h H)
  have hv := weighted_smooth H (twist h H 3)
  have ha := smooth_az h H
  have hb := smooth_bz h H
  exact (ha.mul hx).sub (((contDiff_const.mul hb).mul hu).mul hv)

lemma main_dx (r θ : ℝ) :
    let y := (r,θ)
    r * along ex (mainPart g Z) y =
      ft (az g Z y) (cz g Z y) (pull Z (X g) y) (uz g Z y) (vz' g Z y) (err g Z y)
        (r * along ex (az g Z) y) (r * along ex (cz g Z) y) (r * along ex (pull Z (X g)) y)
        (r * along ex (uz g Z) y) (r * along ex (vz' g Z) y) (r * along ex (err g Z) y) := by
  have hx := has_x (smooth_pull H (admX h H)) r θ
  have hu := has_x (weighted_smooth H (admU h H)) r θ
  have hv := has_x (weighted_smooth H (twist h H 3)) r θ
  have he := has_x (smooth_err h H) r θ
  have ha := has_x (smooth_az h H) r θ
  have hc := has_x (smooth_cz h H) r θ
  have hd := ((hc.mul hx).neg.add ((((hv.pow 2).sub
    (((ha.const_mul 2).mul hu).mul hv)).sub (hu.pow 2)).const_mul 8)).sub
    ((he.pow 2).const_mul 2)
  dsimp only
  rw [(has_x (main_smooth h H) r θ).unique hd]
  simp only [ft,uz,vz',Pi.mul_apply]
  ring

lemma side_dy (r θ : ℝ) :
    let y := (r,θ)
    along ey (sidePart g Z) y =
      sy (az g Z y) (bz g Z y) (pull Z (X g) y) (uz g Z y) (vz' g Z y)
        (along ey (az g Z) y) (along ey (bz g Z) y) (along ey (pull Z (X g)) y)
        (along ey (uz g Z) y) (along ey (vz' g Z) y) := by
  have hx := has_y (smooth_pull H (admX h H)) r θ
  have hu := has_y (weighted_smooth H (admU h H)) r θ
  have hv := has_y (weighted_smooth H (twist h H 3)) r θ
  have ha := has_y (smooth_az h H) r θ
  have hb := has_y (smooth_bz h H) r θ
  have hd := (ha.mul hx).sub (((hb.const_mul 16).mul hu).mul hv)
  dsimp only
  rw [(has_y (side_smooth h H) r θ).unique hd]
  simp only [sy,uz,vz',Pi.mul_apply]
  ring

lemma divergence (r θ : ℝ) :
    r * along ex (mainPart g Z) (r,θ) + along ey (sidePart g Z) (r,θ) +
      q * mainPart g Z (r,θ) - form g Z ey (r,θ) =
    balance g q r θ (atP Z (r,θ)) (err g Z (r,θ)) := by
  have he := eq_pair h H r θ
  have hx := identity (rotatedSquare (reg H (r,θ)) θ) he.1 he.2
    q (pull Z (X g) (r,θ)) (err g Z (r,θ))
    (mAt g r θ (atP Z (r,θ))) (mCt g r θ (atP Z (r,θ)))
    (r * along ex (pull Z (X g)) (r,θ)) (errorT g r θ (atP Z (r,θ)) (err g Z (r,θ)))
    (along ey (az g Z) (r,θ)) (along ey (bz g Z) (r,θ))
    (along ey (pull Z (X g)) (r,θ)) (coeff g r θ (atP Z (r,θ)))
  rw [main_dx h H, side_dy h H, dAt h H,dCt h H,err_deriv h H,eq_norm h H]
  rw [dAy h H,dBy h H] at hx ⊢
  exact hx

end Ray
end TruthMines.Results.WeakStationaryEnd
