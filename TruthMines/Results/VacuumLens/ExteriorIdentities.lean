module

public import TruthMines.Results.VacuumLens.Factors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar identities used to exclude two exterior corners
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.VacuumLens

open Finset Filter Topology

namespace Chain

variable (A : Chain)

open Test

def dual : Test := ⟨-A.p,-1,A.f⟩

/-- End conditions for the meromorphic pair. The angular cofactor of
the inverse is tested on all real angular vectors in the local frame.
The time component of the opposite end is finite at each corner. -/
structure EndConditions (h : ℝ) (B : Chain) (jFree jAxis : ℝ) : Prop where
  pole : A.central h B
  tip_mem : A.tip ∈ A.sites
  horizon_mem : h ∈ A.sites
  bounds : ∀ i ∈ A.sites, h ≤ i ∧ i ≤ A.tip
  positive : ∀ i ∈ A.corners h, 0 < A.lapse i
  lapse : ∀ i ∈ A.corners h,
    B.form h A clock clock (h-i) = 1/A.lapse i^2
  angular_inverse : ∀ i ∈ A.corners h, ∀ a b : ℝ, ∀ᶠ X in 𝓝[≠] i,
    A.form h B (angular a b) (angular a b) X =
      -B.form h A clock clock (h-X) * B.form h A (angular a b) (angular a b) (h-X) +
        B.form h A clock (angular a b) (h-X)^2
  outer_residue : h < A.tip → A.axis A.tip ^ 2 = 1/(A.α*A.r)
  time_row : h < A.tip → A.own A.rowT A.tip = 0
  angle_row : h < A.tip → A.own A.rowF A.tip = 0
  mass : Tendsto (fun X => X*(A.form h B clock clock X-1)) atTop (𝓝 (-1))
  spin_free : Tendsto (fun X => X*A.form h B clock Test.free X) atTop (𝓝 jFree)
  spin_axis : Tendsto (fun X => X^2*A.form h B clock Test.axis X) atTop (𝓝 jAxis)
  axis : Tendsto (fun X => X*A.form h B Test.axis Test.axis X) atTop (𝓝 1)

def energy := (∑ i ∈ A.sites, i * A.time i ^ 2) + A.lead.t^2
def spin := (∑ i ∈ A.sites, i * A.time i * A.axis i) + A.lead.t*A.lead.a
def timeNorm := ∑ i ∈ A.sites, A.time i ^ 2
def angleNorm := ∑ i ∈ A.sites, A.axis i ^ 2
def oppositeNorm (h : ℝ) := ∑ i ∈ A.corners h, A.oppAxis i ^ 2
def product := ∑ i ∈ A.sites, A.time i * A.axis i
def shifted (h a : ℝ) := (∑ i ∈ A.sites, i * A.time i ^ 2 / (i + (a-h))) + A.lead.t^2/a

/-- Slope of the 00 Schur complement in the signed first moment. -/
def u := A.p^2-1+A.r

/-- Exterior-axis constraints in partial fractions. The coefficient of
1/w in the time entry at the opposite end determines its horizon residue.
The lapse equation is the value of that time entry at a corner. -/
structure Moments (h : ℝ) (B : Chain) : Prop where
  pole : A.central h B
  tip_mem : A.tip ∈ A.sites
  horizon_mem : h ∈ A.sites
  bounds : ∀ i ∈ A.sites, h ≤ i ∧ i ≤ A.tip
  positive : ∀ i ∈ A.corners h, 0 < A.lapse i
  lapse_eq : ∀ i ∈ A.corners h,
    (i-h)*(1/A.lapse i^2-1) = 1 + B.shifted h i
  cofactor : ∀ i ∈ A.corners h, A.oppAxis i^2 = A.lapse i^2 * A.axis i^2
  time_coeff : B.jump^2 = 1 + A.timeNorm
  mixed_coeff : A.product = B.jump * B.oppAxis h
  angle_coeff : A.angleNorm + B.oppositeNorm h = 1 + B.oppAxis h ^ 2

/-- Conditions that apply if this end contains a corner. -/
structure Regular (h : ℝ) (B : Chain) : Prop extends A.Moments h B where
  separated : h < A.tip
  outer_residue : A.axis A.tip ^ 2 = 1/(A.α*A.r)
  time_tip : A.time A.tip = A.p * A.axis A.tip
  angle_tip : A.free A.tip = A.f * A.axis A.tip
  opposite_tip : A.oppFree A.tip = A.f * A.oppAxis A.tip

end Chain

namespace Exterior

variable (e : Exterior)

open Test

/-- The first derivative of the angular block of M_L in the original w
coordinate. Its 12 entry comes from the derivative of w-L. -/
def angularJet : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := -deriv (e.A.form e.h e.B e.A.rowF e.A.rowF) e.A.tip
  let b := e.A.form e.h e.B e.A.rowF axis e.A.tip
  !![a, b; b, -(1/(e.A.α*e.A.r))]

/-- The two asymptotic axes, in a common spectral parameter. -/
structure Ends (J₁ J₂ : ℝ) : Prop where
  length : 0 ≤ e.h
  left : e.A.EndConditions e.h e.B J₁ J₂
  right : e.B.EndConditions e.h e.A J₂ (-J₁)
  orientation : e.h < e.B.tip → e.h < e.A.tip ∧ e.B.r ≤ e.A.r
  time_inverse : ∀ᶠ X in atTop,
    e.A.form e.h e.B clock clock X * e.B.form e.h e.A clock clock (e.h-X) -
    e.A.form e.h e.B clock free X * e.B.form e.h e.A clock axis (e.h-X) +
    e.A.form e.h e.B clock axis X * e.B.form e.h e.A clock free (e.h-X) = 1

/-- Consequences of an exterior junction of two cones in the two meromorphic
matrices. The inverse 02 numerator vanishes. The 22 numerator has derivative
equal to the local inverse residue on the original axis. -/
structure Match : Prop where
  time_value : e.A.form e.h e.B e.A.rowT e.A.rowT e.A.tip = e.A.r^2
  mixed_value : e.A.form e.h e.B e.A.rowT e.A.rowF e.A.tip = 0
  jet : e.angularJet 0 0 = (e.A.α^2-(e.n:ℝ)^2)/(e.A.α*e.A.r) ∧ e.angularJet 0 1 = e.n/(e.A.α*e.A.r)
  inverse_mixed : e.B.form e.h e.A clock e.A.dual (e.h-e.A.tip) = 0
  inverse_angle : deriv (e.B.form e.h e.A e.A.dual e.A.dual) (e.h-e.A.tip) =
    ((e.n:ℝ)^2-e.A.α^2)*e.A.r/e.A.α
  next_corner : ∀ t ∈ e.A.inside, (∀ i ∈ e.A.inside, i ≤ t) → e.h < t →
    e.A.own (angular (-1) (e.A.f+e.n*(e.A.tip-t))) t ^ 2 =
      e.A.α*(e.A.tip-t)^2/(e.A.δ*e.A.lapse t)

/-- A diagram with at least one exterior corner. -/
structure Spectral (J₁ J₂ : ℝ) : Prop extends e.Ends J₁ J₂, e.Match where
  separated : e.h < e.A.tip

/-- Time component from the opposite end, supported at the horizon. -/
def β (i : ℝ) := if i = e.h then e.A.jump else 0
def D := e.B.tip+(e.A.tip-e.h)

/-- Left and right entries in the angular divided difference at the first
corner. The pole at the corner itself is omitted. -/
def baseK (i : ℝ) := (e.A.free i-e.A.f*e.A.axis i)/(e.A.tip-i)
def baseK' (j : ℝ) := (e.B.oppFree j-e.A.f*e.B.oppAxis j)/(j+(e.A.tip-e.h))

/-- The second angular entry of the inverse junction residue factor. -/
def baseZ (i : ℝ) :=
  (e.A.f*e.A.oppAxis i-e.A.oppFree i-e.A.p*e.β i)/(e.A.tip-i)
def baseZ' (j : ℝ) :=
  (e.A.f*e.B.axis j-e.B.free j-e.A.p*e.B.time j)/(j+(e.A.tip-e.h))

/-- The nilpotent correction to the two central slots of the
divided difference. It is zero for a horizon of positive length. -/
def adjustK := (e.A.lead.f-e.A.f*e.A.lead.a)/e.A.tip^2
def adjustZ := -(e.A.f*e.B.lead.a-e.B.lead.f-e.A.p*e.B.lead.t)/e.A.tip^2

def k (i : ℝ) := e.baseK i + if i=e.h then e.adjustK else 0
def k' (j : ℝ) := e.baseK' j + if j=e.h then e.adjustK else 0
def z (i : ℝ) := e.baseZ i + if i=e.h then e.adjustZ else 0
def z' (j : ℝ) := e.baseZ' j + if j=e.h then e.adjustZ else 0

/-- Angular derivatives of the direct junction matrix. -/
def slope11 := 1 + (∑ i ∈ e.A.inside, e.k i^2) +
    (∑ j ∈ e.B.corners e.h, e.k' j^2) - e.k' e.h^2
def slope12 := -((∑ i ∈ e.A.inside, e.A.axis i * e.k i) +
    (∑ j ∈ e.B.corners e.h, e.B.oppAxis j * e.k' j) - e.B.oppAxis e.h * e.k' e.h)

/-- The corner jet, its inverse first moments and the next endpoint
condition along the finite rod. All equations are in the original angular
basis. There are no postulated spin bounds. -/
structure Junction : Prop where
  time_value :
    e.A.r^2 = 1 - (e.B.jump-e.A.p*e.B.oppAxis e.h)^2/e.A.tip +
      (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)^2/(e.A.tip-i)) +
      (∑ j ∈ e.B.corners e.h, (e.A.p*e.B.oppAxis j)^2/(j+(e.A.tip-e.h))) +
      (e.A.lead.t-e.A.p*e.A.lead.a)^2/(e.A.tip*(e.A.tip-e.h))
  mixed_value :
    (∑ i ∈ e.A.inside, (e.A.time i-e.A.p*e.A.axis i)*e.k i) -
      (∑ j ∈ e.B.corners e.h, e.A.p*e.B.oppAxis j*e.k' j) =
        (e.B.jump-e.A.p*e.B.oppAxis e.h)*e.k' e.h
  jet : e.slope11 = (e.A.α^2-(e.n:ℝ)^2)/(e.A.α*e.A.r) ∧ e.slope12 = e.n/(e.A.α*e.A.r)
  inverse_mixed :
    (∑ j ∈ e.B.sites, e.B.time j*e.z' j) - e.A.jump*e.z e.h = -e.A.p
  inverse_angle :
    (∑ j ∈ e.B.sites, e.z' j^2) +
      (∑ i ∈ e.A.inside.erase e.h, e.z i^2) - e.z e.h^2 =
        -1 + (e.A.α^2-(e.n:ℝ)^2)*e.A.r/e.A.α
  next_corner : ∀ t ∈ e.A.inside, (∀ i ∈ e.A.inside, i ≤ t) → e.h < t → e.n = 0 →
    e.k t^2 = e.A.α/(e.A.δ*e.A.lapse t) ∧ e.z t^2 = e.A.α*e.A.lapse t/e.A.δ

/-- Exterior equations at a left corner. The other end can have no corners. -/
structure Cut : Prop where
  length : 0 ≤ e.h
  left : e.A.Regular e.h e.B
  far : e.B.Moments e.h e.A
  max_lapse : ∀ j ∈ e.B.corners e.h, e.B.lapse j ≤ e.A.r
  junction : e.Junction
  time_product : e.h + e.A.energy + e.B.energy = 1
  matched_spin : e.B.spin =
    e.B.jump*e.B.oppFree e.h - ∑ i ∈ e.A.sites, e.A.time i*e.A.free i

/-- The additional period and orientation conditions when both ends
contain corners. -/
structure Regular : Prop extends e.Cut where
  right : e.B.Regular e.h e.A
  orientation : e.B.r ≤ e.A.r

end Exterior

end TruthMines.Results.VacuumLens
