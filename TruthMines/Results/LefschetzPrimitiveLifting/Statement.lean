module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Primitive lifting on the square of a Lefschetz module

The ground field has characteristic zero. We work with unital subalgebras of
linear operators, with a rational subalgebra, trace and Poincaré transpose.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv

variable {K ι U : Type*} [Field K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

/-- Multiplication of a two-factor correspondence by the sum of the two
raising classes is the anticommutator. -/
def plusAction (E : End K U) : End K (End K U) := mulLeft K E + mulRight K E

/-- Cohomological parity in weight i, i.e. degree n + i. -/
def parity (n : ℕ) (i : ℤ) : ℤ := if ((n : ℤ) + i) % 2 = 0 then 1 else -1

/-- The intersection of two correspondences in operator coordinates.
Here D is adjoint for the Poincaré form and ε is cohomological parity. -/
def intersection (ε : End K U) (D : End K (End K U)) (x y : End K U) : K :=
  trace K U (ε * x * D y)

variable [CharZero K] [Module ℚ U] [IsScalarTower ℚ K U]

/-- Resolution by integral cohomological weights. There is no choice of
geometric coordinates attached to a weight. -/
def rationalGrading (R : Subalgebra ℚ (End K U)) (h : End K U) : Prop :=
  ∃ (I : Finset ℤ) (p : ℤ → End K U),
    ∑ i ∈ I, p i = 1 ∧
    ∀ i ∈ I, p i ∈ R ∧ h * p i = (i : K) • p i ∧ p i * h = (i : K) • p i

/-- A rational algebra of even correspondences in a graded Poincaré
space of formal dimension n. The grading h is degree minus n. No
rational structure on the ambient vector space is required. -/
structure Correspondences (n : ℕ) (R : Subalgebra ℚ (End K U)) (h e ε : End K U)
    (D : End K (End K U)) : Prop where
  grading : rationalGrading R h
  raising : e ∈ R
  rational : ∀ a ∈ R, ∃ q : ℚ, trace K U a = (q : K)
  degree : ∀ (i : ℤ) (v : U), h v = (i : K) • v → ε v = parity n i • v
  form : ∃ B : LinearMap.BilinForm K U, B.Nondegenerate ∧ (∀ v w, B w v = B (ε v) w) ∧
    ∀ a : End K U, IsAdjointPair B B a (D a)
  weight : D h = -h
  ample : D e = e
  closure : ∀ a ∈ R, D a ∈ R ∧ ε*a = a*ε

/-- Equality to zero against rational intersection tests. The tested
vector may be a completely arbitrary ambient endomorphism. -/
def invisible (R : Subalgebra ℚ (End K U)) (ε : End K U) (D : End K (End K U)) :
    Submodule K (End K U) :=
  ⨅ a : R, ker (trace K U ∘ₗ mulRight K (D a) ∘ₗ mulLeft K ε)

/-- Middle correspondences killed by the sum of the two ample classes
modulo numerical equivalence. -/
def middle (R : Subalgebra ℚ (End K U)) (h e ε : End K U)
    (D : End K (End K U)) (x : End K U) : Prop :=
  x ∈ R ∧ h*x = x*h ∧ plusAction e x ∈ invisible R ε D

/-- The intersection form on the middle degree of the square, with
the Hodge sign. The inequality is over the rationals, even for a
coefficient field with no ordering. -/
def negative (n : ℕ) (ε : End K U) (D : End K (End K U)) (x : End K U) : Prop :=
  ∃ q : ℚ, q < 0 ∧ (-1 : K)^n * intersection ε D x x = (q : K)

/-- All vectors with an exactly primitive representative giving the
same intersection numbers. The representative need not be rational,
a correspondence, or even of weight zero. -/
def liftable (R : Subalgebra ℚ (End K U)) (e ε : End K U)
    (D : End K (End K U)) : Submodule K (End K U) :=
  ker (plusAction e) ⊔ invisible R ε D

/-- Repair inside rational correspondences with the weight preserved. -/
def repair (R : Subalgebra ℚ (End K U)) (h e ε : End K U) (D : End K (End K U)) : Prop :=
  ∀ x, middle R h e ε D x → ∃ y ∈ R, h*y = y*h ∧ plusAction e y = 0 ∧
    x - y ∈ invisible R ε D

/-- Either the ambient lowering is rational and every numerical middle
primitive repairs on the square, or the lowering lies outside even the
coefficient span and a rational numerical middle primitive of strictly
negative signed intersection has no ambient primitive representative. -/
def Claim.tensorGap : Prop :=
  ∀ {K ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [Nonempty ι]
    (n : ℕ) (R : Subalgebra ℚ (End K (ι → K)))
    (h e f ε : End K (ι → K)) (D : End K (End K (ι → K))),
    Correspondences n R h e ε D →
    h * e - e * h = (2 : K) • e →
    h * f - f * h = (-2 : K) • f →
    e * f - f * e = h →
    (f ∈ R ∧ repair R h e ε D) ∨
    (f ∉ Submodule.span K (R : Set (End K (ι → K))) ∧
      ∃ x, middle R h e ε D x ∧ negative n ε D x ∧ x ∉ liftable R e ε D)

end
end TruthMines.Results.LefschetzPrimitiveLifting
