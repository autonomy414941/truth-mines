module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A local double-null chart in four dimensions

Source coordinates are ordered `(v, x, u)`, with two real angular coordinates
`x`, and the open face is at `v = 0`. The chart is normalized by shrinking
a rectangular neighborhood of the label and choosing an angular basis there.
All bounds below are interior bounds. No smoothness across the face is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace TruthMines.Results.WeakNullPatchEnergy

abbrev Plane := ℝ × ℝ
abbrev Event := ℝ × Plane × ℝ

def D (e : Plane) (f : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ f x e
def ex : Plane := (1, 0)
def ey : Plane := (0, 1)
def ang (x : Plane) : Event := (0, x, 0)
def U : Event := (0, 0, 1)

def disc (r : ℝ) : Set Plane := closedBall 0 r
def seg (r : ℝ) : Set ℝ := Icc (-r) r
def slab : Set Event := Ico (-1) 0 ×ˢ disc 1 ×ˢ seg 1
def capped : Set Event := Icc (-1) 0 ×ˢ disc 1 ×ˢ seg 1

/-- Coordinate coefficients and connection of
`-4a du dv + γ(dx - b dv, dx - b dv)`. The Koszul identity below
specifies every component of `Γ` on the slab. -/
structure Optical where
  a : Event → ℝ
  b : Event → Plane
  γ : Event → Plane →L[ℝ] Plane →L[ℝ] ℝ
  Γ : Event → Event →L[ℝ] Event →L[ℝ] Event

namespace Optical

def L (g : Optical) (p : Event) : Event := (1, g.b p, 0)
def screen (g : Optical) (p X : Event) : Plane := X.2.1 - X.1 • g.b p
def metric (g : Optical) (p X Y : Event) : ℝ :=
  -2 * g.a p * (X.2.2 * Y.1 + X.1 * Y.2.2) +
    g.γ p (g.screen p X) (g.screen p Y)

def dg (g : Optical) (p X Y Z : Event) : ℝ :=
  fderiv ℝ (fun z => g.metric z Y Z) p X

/-- The angular block of Γᵘ. This is half the null second fundamental form
for the affine generator `L/a = -2 grad u`. -/
def Q (g : Optical) (p : Event) (e f : Plane) : ℝ :=
  (g.Γ p (ang e) (ang f)).2.2

def size (g : Optical) (p : Event) : ℝ :=
  |g.Q p ex ex| + |g.Q p ex ey| + |g.Q p ey ey|

/-- Half the expansion, contracting with the inverse *physical* angular metric. -/
def expansion (g : Optical) (p : Event) : ℝ :=
  (g.γ p ey ey * g.Q p ex ex - 2 * g.γ p ex ey * g.Q p ex ey +
    g.γ p ex ex * g.Q p ey ey) /
  (g.γ p ex ex * g.γ p ey ey - (g.γ p ex ey) ^ 2)

structure RegularAt (g : Optical) (p : Event) : Prop where
  lapse : ContDiffAt ℝ ∞ g.a p
  shift : ContDiffAt ℝ ∞ g.b p
  gamma : ContDiffAt ℝ ∞ g.γ p
  christ : ContDiffAt ℝ ∞ g.Γ p
  symm : ∀ x y, g.γ p x y = g.γ p y x
  torsion : ∀ X Y, g.Γ p X Y = g.Γ p Y X
  koszul : ∀ X Y Z, 2 * g.metric p (g.Γ p X Y) Z =
    g.dg p X Y Z + g.dg p Y X Z - g.dg p Z X Y

def regular (g : Optical) : Prop := ∀ p ∈ slab, g.RegularAt p

/-- The null identities are recorded in coordinates, including the cancellation
of the transverse lapse derivative in the equation for `a dv/dt`. -/
structure NullAt (g : Optical) (p : Event) : Prop where
  alongL : ∀ X, (g.Γ p X (g.L p)).2.2 = 0
  alongU : ∀ X, (g.Γ p X U).1 = 0
  lapse : g.a p * (g.Γ p (g.L p) (g.L p)).1 = fderiv ℝ g.a p (g.L p)
  pregeodesic : g.Γ p U U = (g.Γ p U U).2.2 • U

def nullIdentities (g : Optical) : Prop := ∀ p ∈ slab, g.NullAt p

/-- Uniform ellipticity, normalized angular chart and tangential bounds.
There is no estimate on ∂ᵥa, ∂ᵥb or the angular derivative of Q. -/
structure BoundedAt (g : Optical) (C H : ℝ) (p : Event) : Prop where
  lower : 1 / C ≤ g.a p
  upper : g.a p ≤ C
  shift : ‖g.b p‖ ≤ C
  coercive : ∀ x, ‖x‖ ^ 2 ≤ C * g.γ p x x
  major : ∀ x, g.γ p x x ≤ C * ‖x‖ ^ 2
  xx : |g.γ p ex ex - 1| ≤ 1/1000
  xy : |g.γ p ex ey| ≤ 1/1000
  yy : |g.γ p ey ey - 1| ≤ 1/1000
  daU : |fderiv ℝ g.a p U| ≤ C
  UU : ‖g.Γ p U U‖ ≤ C
  db : ∀ x, ‖fderiv ℝ g.b p (ang x)‖ ≤ C * ‖x‖
  da : ∀ x, |fderiv ℝ g.a p (ang x)| ≤ C * ‖x‖
  UA : ∀ x, ‖g.Γ p U (ang x)‖ ≤ C * ‖x‖
  LA : ∀ x, |(g.Γ p (g.L p) (ang x)).1| ≤ C * ‖x‖
  AA : ∀ x y, ‖g.Γ p (ang x) (ang y) - g.Q p x y • U‖ ≤ C * ‖x‖ * ‖y‖
  optical : ∀ x y, |g.Q p x y| ≤ H * ‖x‖ * ‖y‖

def bounded (g : Optical) (C : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ p ∈ slab, g.BoundedAt C (h p.1) p

/-- Uniform relative continuity at u = 0. For example a bound
`|∂ᵤ Q| ≤ C(1 + |Q|)` gives this by Gronwall. -/
def crossControl (g : Optical) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r ∈ Ioc (0 : ℝ) 1, ∀ p ∈ slab, p.2.2 ∈ seg r →
    ∀ i ∈ ({ex, ey} : Set Plane), ∀ j ∈ ({ex, ey} : Set Plane),
    |g.Q p i j - g.Q (p.1, p.2.1, 0) i j| ≤ ε * (1 + g.size (p.1, p.2.1, 0))

/-- Only the initial longitudinal slice needs the trace control. In a vacuum
geometry the transport inequality is supplied by the null Raychaudhuri equation,
which bounds the derivative along `L`, not the coordinate derivative in v. -/
def focusing (g : Optical) (C : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ p ∈ slab, p.2.2 = 0 →
    |g.expansion p| ≤ h p.1 ∧
    |fderiv ℝ g.expansion p (g.L p)| ≤ C * (1 + g.size p ^ 2)

def admissible (g : Optical) : Prop :=
  g.regular ∧ g.nullIdentities ∧ g.crossControl ∧
    ∃ (C : ℝ) (h : ℝ → ℝ), 1 ≤ C ∧ (∀ v ∈ Ico (-1 : ℝ) 0, 1 ≤ h v) ∧
      ContinuousOn h (Ico (-1) 0) ∧ IntegrableOn h (Ico (-1) 0) ∧
      g.bounded C h ∧ g.focusing C h

/-- Finite total squared energy in a neighborhood of the terminal label.
The order of the two variables is `(v,x)` and the longitudinal slice is fixed. -/
def finitePatch (g : Optical) : Prop :=
  ∃ r ∈ Ioc (0 : ℝ) 1, IntegrableOn
    (fun z : ℝ × Plane => g.size (z.1, z.2, 0) ^ 2) (Ico (-r) 0 ×ˢ disc r)

end Optical

end TruthMines.Results.WeakNullPatchEnergy
