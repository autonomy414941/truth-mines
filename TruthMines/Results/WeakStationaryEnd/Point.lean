module

public import TruthMines.Results.WeakStationaryEnd.Modes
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

/-! # Pointwise radial fields

At an ambient point p the smooth horizontal lift is specified to first
order by its planar polar coordinates (r,θ) and its transverse error e.
We split angular derivatives into a horizontal part and e times a
vertical derivative. Neither part requires an a priori bound on e.
-/

def rad (θ x y : ℝ) := cos θ*x + sin θ*y
def ang (θ x y : ℝ) := -sin θ*x + cos θ*y

def turnA (θ a b c : ℝ) :=
  (cos θ ^ 2 - sin θ ^ 2)*a + cos θ*sin θ*(b+c)
def turnB (θ a b c : ℝ) :=
  cos θ ^ 2*b - sin θ ^ 2*c - 2*cos θ*sin θ*a
def turnC (θ a b c : ℝ) :=
  cos θ ^ 2*c - sin θ ^ 2*b - 2*cos θ*sin θ*a

def polarM (T : ℝ → ℝ → ℝ → ℝ → ℝ) (g : Sym2Field4) (θ : ℝ) (p : Vec4) :=
  T θ (aa g p) (bb g p) (cc g p)

abbrev ma := polarM turnA
abbrev mb := polarM turnB
abbrev mc := polarM turnC

variable {g : Sym2Field4} {p : Vec4} {U : Set Vec4}

theorem rotatedSquare (hr : Regular g U p) (θ : ℝ) :
    ma g θ p ^ 2 + mb g θ p * mc g θ p = -1 := by
  have he : ma g θ p ^ 2 + mb g θ p * mc g θ p =
      (aa g p ^ 2 + bb g p * cc g p) * (cos θ ^ 2 + sin θ ^ 2) ^ 2 := by
    unfold ma mb mc polarM turnA turnB turnC
    ring
  rw [he, square hr, Real.cos_sq_add_sin_sq]
  norm_num

theorem rotateRows {x y v w l m : ℝ} (h : RowsAt g p x y v w l m) (θ : ℝ) :
    rad θ v w = ma g θ p * rad θ x y + mb g θ p * ang θ x y + rad θ l m ∧
    ang θ v w = mc g θ p * rad θ x y - ma g θ p * ang θ x y + ang θ l m := by
  rw [h.fst,h.snd]
  unfold ma mb mc polarM turnA turnB turnC ang rad
  have hu := Real.cos_sq_add_sin_sq θ
  constructor
  · linear_combination -(cos θ * (aa g p*x + bb g p*y) +
      sin θ * (cc g p*x - aa g p*y)) * hu
  · linear_combination -(-sin θ * (aa g p*x + bb g p*y) +
      cos θ * (cc g p*x - aa g p*y)) * hu

def dr (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (f : Scalar) :=
  r * rad θ (horizontal g f 0 p) (horizontal g f 1 p)
def dy (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (f : Scalar) :=
  r * ang θ (horizontal g f 0 p) (horizontal g f 1 p)
def dz (r : ℝ) (p : Vec4) (f : Scalar) := r * part 2 f p

def applyM (T : ℝ → ℝ → ℝ → ℝ → ℝ) (θ : ℝ) (g : Sym2Field4) (D : Scalar → ℝ) :=
  T θ (D (aa g)) (D (bb g)) (D (cc g))

def mAt (g : Sym2Field4) (r θ : ℝ) (p : Vec4) := applyM turnA θ g (dr g r θ p)
def mCt (g : Sym2Field4) (r θ : ℝ) (p : Vec4) := applyM turnC θ g (dr g r θ p)
def mAy (g : Sym2Field4) (r θ : ℝ) (p : Vec4) :=
  mb g θ p + mc g θ p + applyM turnA θ g (dy g r θ p)
def mBy (g : Sym2Field4) (r θ : ℝ) (p : Vec4) :=
  -2 * ma g θ p + applyM turnB θ g (dy g r θ p)
def mAz (g : Sym2Field4) (r θ : ℝ) (p : Vec4) := applyM turnA θ g (dz r p)
def mBz (g : Sym2Field4) (r θ : ℝ) (p : Vec4) := applyM turnB θ g (dz r p)

def coeff (g : Sym2Field4) (r θ : ℝ) (p : Vec4) := r * ang θ (h₁ g p) (h₂ g p)
def speedZ (g : Sym2Field4) (r θ : ℝ) (p : Vec4) :=
  r * rad θ (part 2 (A g 1) p) (part 2 (A g 2) p)
def errorT (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (e : ℝ) :=
  -e - r * curvature g p + speedZ g r θ p * e

def ux (g : Sym2Field4) (r : ℝ) (p : Vec4) := r * Xd g 3 p
def vy (g : Sym2Field4) (r : ℝ) (p : Vec4) := r * tw g 3 p

def lo (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (e : ℝ) :=
  r^2 * rad θ (err₁ g p) (err₂ g p) - mb g θ p * e * (r^2 * part 2 (Xd g 3) p)
def up (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (e : ℝ) :=
  r^2 * ang θ (err₁ g p) (err₂ g p) +
    e * (r^2 * part 2 (tw g 3) p + ma g θ p * (r^2 * part 2 (Xd g 3) p))

def quadratic (a u v : ℝ) := v^2 - 2*a*u*v - u^2

def flux (g : Sym2Field4) (r θ : ℝ) (p : Vec4) (e : ℝ) :=
  -(mc g θ p * X g p) + 8 * quadratic (ma g θ p) (ux g r p) (vy g r p) - 2*e^2

def side (g : Sym2Field4) (r θ : ℝ) (p : Vec4) :=
  ma g θ p * X g p - 16 * mb g θ p * ux g r p * vy g r p

/-- The expression left by weighted log-polar differentiation after
cancelling every derivative of the vertical pair. -/
def balance (g : Sym2Field4) (q r θ : ℝ) (p : Vec4) (e : ℝ) :=
  let a := ma g θ p
  let b := mb g θ p
  let u := ux g r p
  let v := vy g r p
  (q * mc g θ p + mCt g r θ p - (mAy g r θ p + e*mAz g r θ p) - coeff g r θ p) *
    (-X g p) + e * (v + a*u) +
    8 * ((2+q) * quadratic a u v + 2*(v - a*u)*lo g r θ p e -
      2*b*u*up g r θ p e - 2*(mAt g r θ p + (mBy g r θ p + e*mBz g r θ p))*u*v) -
    4*e*errorT g r θ p e - 2*q*e^2

end TruthMines.Results.WeakStationaryEnd
