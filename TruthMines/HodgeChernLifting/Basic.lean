module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Curved differentials, Chern periods and finite obstruction tests

The formal variable of `PowerSeries` is the deformation parameter t. The
independent polynomial variable keeps track of the holomorphic degree.
All multiplications in the source are ordered. In particular, nothing
requires the first nonvanishing curvature error to commute with the
mixed curvature.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {A B : Type*} [Ring A] [Ring B]

/-- Apply an additive map to polynomial coefficients, allowing distinct source
and target rings. In particular the map need not respect multiplication. -/
def onCoeffs (f : A →+ B) : Polynomial A →+ Polynomial B where
  toFun p := p.sum fun n a => Polynomial.monomial n (f a)
  map_zero' := Polynomial.sum_zero_index _
  map_add' p q := Polynomial.sum_add_index p q _ (by intro i; simp)
    (by intro i a b; simp only [map_add])

/-- The usual identities for a curved differential on a superalgebra.
The inner derivation has the convention `d² = [F, -]`. -/
structure IsCurved (s : A →+* A) (d : A →+ A) (F : A) : Prop where
  involutive : ∀ x, s (s x) = x
  odd : ∀ x, d (s x) = -s (d x)
  leibniz : ∀ x y, d (x * y) = d x * y + s x * d y
  square : ∀ x, d (d x) = F * x - x * F
  even : s F = F
  bianchi : d F = 0

/-- A closed even graded trace. Setting y = 1 in cyclicity forces it to
kill odd inputs in a torsion-free target. For endomorphism-valued forms
one uses the even projection of matrix trace followed by a functional
killing exact forms, not the unprojected matrix trace. -/
structure IsTrace (s : A →+* A) (d : A →+ A) (tr : A →+ B) : Prop where
  cyclic : ∀ x y, tr (x * y) = tr (y * s x)
  closed : ∀ x, tr (d x) = 0

/-- Form the differential d + u ∂, where u denotes the polynomial variable. -/
def pencil (d e : A →+ A) : Polynomial A →+ Polynomial A :=
  onCoeffs d + (AddMonoidHom.mulLeft Polynomial.X).comp (onCoeffs e)

/-- The three curvature components F₀₂ + u F₁₁ + u² F₂₀. -/
def total (f b c : A) : Polynomial A :=
  Polynomial.C f + Polynomial.X * (Polynomial.C b + Polynomial.X * Polynomial.C c)

open PowerSeries

/-- Formal curved algebra with an auxiliary differential. The additive subgroups
specify degrees (0,1) and (0,2) in the application to connections. All the
identities are on the entire algebra, before taking cohomology. -/
structure Family (R : Type*) [Ring R] where
  parity : R →+* R
  d : PowerSeries R →+ PowerSeries R
  e : PowerSeries R →+ PowerSeries R
  f : PowerSeries R
  b : PowerSeries R
  c : PowerSeries R
  one : AddSubgroup R
  two : AddSubgroup R
  dX : ∀ x, d (X * x) = X * d x
  eX : ∀ x, e (X * x) = X * e x
  curved : IsCurved (Polynomial.mapRingHom (PowerSeries.map parity))
    (pencil d e) (total f b c)
  one_odd : ∀ x ∈ one, parity x = -x
  two_even : ∀ x ∈ two, parity x = x
  f_mem : ∀ i, coeff i f ∈ two
  d_mem : ∀ x, (∀ i, coeff i x ∈ one) → ∀ i, coeff i (d x) ∈ two
  mul_mem : ∀ x ∈ one, ∀ y ∈ one, x * y ∈ two

variable {R S : Type*} [Ring R] [Ring S]

/-- A formal graded trace annihilating both differentials. The target can
be a product of scalar rings, for simultaneous testing by several traces. -/
structure PeriodTrace (L : Family R) (S : Type*) [Ring S] where
  tr : PowerSeries R →+ PowerSeries S
  trX : ∀ x, tr (X * x) = X * tr x
  traceD : IsTrace (PowerSeries.map L.parity) L.d tr
  closedE : ∀ x, tr (L.e x) = 0

namespace Family

variable (L : Family R)

/-- The (0,2) curvature after adding x to the reference connection. -/
def error (x : PowerSeries R) : PowerSeries R := L.f + L.d x + x * x

/-- An r-jet closed modulo t^(r+1), recorded by its constant term. -/
def Survives (r : ℕ) (z : R) : Prop :=
  ∃ y : PowerSeries R, (∀ i, coeff i y ∈ L.two) ∧ constantCoeff y = z ∧
    X ^ (r+1) ∣ L.d y

/-- The initial form of a boundary whose first r coefficients vanish. -/
def Boundary (r : ℕ) (z : R) : Prop :=
  ∃ x y : PowerSeries R, (∀ i, coeff i x ∈ L.one) ∧
    L.d x = X ^ r * y ∧ constantCoeff y = z

/-- Corrections of order at least r+1 preserve the prescribed r-jet. -/
def HasLift (r : ℕ) : Prop :=
  ∃ x : PowerSeries R, (∀ i, coeff i x ∈ L.one) ∧ X ^ (r+1) ∣ x ∧ L.error x = 0

end Family

namespace PeriodTrace

variable {L : Family R} (T : PeriodTrace L S)

/-- Hodge filtration condition on the traced curvature powers of the
reference connection. Only the original three curvature components enter. -/
def Periods : Prop :=
  ∀ j : ℕ, Polynomial.X ^ j ∣ onCoeffs T.tr (total L.f L.b L.c ^ j)

/-- Specialization of the trace on the central fibre. -/
def special (a : R) : S := constantCoeff (T.tr (C a))

/-- At index k < j this is the sum of the traces of all words of
length j with k mixed-curvature factors and j-k error factors.
In particular k = j-1 is linear and k = 0 is a pure error power. -/
def Vanishing (z : R) : Prop :=
  ∀ j k : ℕ, k < j →
    T.special (((Polynomial.C z + Polynomial.X * Polynomial.C (constantCoeff L.b)) ^ j).coeff k) = 0

/-- The common zero locus on surviving two-classes must consist of boundaries.
This is a test on the given finite jets, without quantification over solutions. -/
def Detects (r : ℕ) : Prop :=
  ∀ z, L.Survives r z → T.Vanishing z → L.Boundary r z

end PeriodTrace

end TruthMines.HodgeChernLifting

