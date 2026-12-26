module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Stationary vacuum data at a spacelike value of the Killing field

Use a signed orthonormal frame in signature (-++++), parallel at the test
point. At that point only, T = s e₄. Components are covariant except for
vectors and for the explicitly raised slots. We use the Core convention
C(a,b,c,d) = g(R(a,b)c,d) and F(a,b) = g(∇ₐT,b). -/
@[expose] public noncomputable section
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.ErgoregionCurrents

abbrev I := Fin 5
abbrev Vec := I → ℝ
abbrev Two := I → Vec
abbrev Four := I → I → Two
abbrev Five := I → Four
abbrev Data := Vec × Two

def sign (i : I) : ℝ := if i = 0 then -1 else 1
def value (s : ℝ) : Vec := fun i => if i = 4 then s else 0
def skew (F : Two) : Prop := ∀ i j, F i j = -F j i

/-- Algebraic Weyl symmetries including vacuum, in components.
The curvature argument order of Coordinate.ricci is (output, input,
first direction, second direction). -/
structure Weyl (C : Four) : Prop where
  alt : ∀ i j k l, C i j k l = -C j i k l
  pair : ∀ i j k l, C i j k l = C k l i j
  cycle : ∀ i j k l, C i j k l + C j k i l + C k i j l = 0
  vac : ∀ i j, Coordinate.ricci
    (fun (_ : Unit) a b k l => sign a * C k l b a) () i j = 0

/-- Differential Bianchi and the derivatives of all the Weyl equations. -/
structure Bianchi (Y : Five) : Prop where
  slice : ∀ a, Weyl (Y a)
  cycle : ∀ a i j k l, Y a i j k l + Y i j a k l + Y j a i k l = 0

/-- Algebraic part of the Lie derivative of curvature. -/
def action (F : Two) (C : Four) : Four := fun i j k l =>
  ∑ b, sign b * (F i b * C b j k l + F j b * C i b k l +
                    F k b * C i j b l + F l b * C i j k b)

/-- The formal stationary vacuum jet test. No realizability of arbitrary
formal jets by global black holes is part of this definition. -/
structure Jet (s : ℝ) (F : Two) (C : Four) (Y : Five) : Prop where
  curvature : Weyl C
  derivative : Bianchi Y
  stationary : s • Y 4 + action F C = 0

/-- Killing transport in a normal frame. The second component is
g(R(eₐ,T)eᵢ,eⱼ), including its sign. -/
def rate (s : ℝ) (F : Two) (C : Four) (a : I) : Data :=
  (fun i => sign i * F a i, s • C a 4)

/-- A local vector current V(T,F) + A(T,F)[C]. No covariance is needed
for the formal obstruction. -/
structure Current where
  V : Data → Vec
  A : Data → Four →L[ℝ] Vec

/-- Chain rule for the covariant divergence in a frame parallel at the
point, where Y is the covariant derivative of C. -/
def Current.div (J : Current) (s : ℝ) (F : Two) (C : Four) (Y : Five) : ℝ :=
  let p := (value s, F)
  ∑ a, (fderiv ℝ J.V p (rate s F C a) a +
    (fderiv ℝ J.A p (rate s F C a)) C a + J.A p (Y a) a)

def Current.regular (J : Current) (s : ℝ) (F : Two) : Prop :=
  DifferentiableAt ℝ J.V (value s, F) ∧ DifferentiableAt ℝ J.A (value s, F)

def Current.nonnegative (J : Current) (s : ℝ) (F : Two) : Prop :=
  ∀ C Y, Jet s F C Y → 0 ≤ J.div s F C Y

end TruthMines.Results.ErgoregionCurrents
