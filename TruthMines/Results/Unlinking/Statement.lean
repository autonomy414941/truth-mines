module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Statements for Gaussian Polynomial Unlinking in Dimension Three

Defines evaluation of real three-variable polynomials on `EuclideanSpace ℝ (Fin 3)`,
the directional predicates `OnLine` and `Ignores`, pointwise orthogonal coordinate
unlinking `Unlinked`, and the two headline claims `Claim.unlink_nonconstant` and
`Claim.homogeneous_unlinking`.
-/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace
open ProbabilityTheory

namespace TruthMines.Results.Unlinking

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Poly := MvPolynomial (Fin 3) ℝ

def value (p : Poly) (x : V) := MvPolynomial.eval (fun i => x i) p

def OnLine (f : V → ℝ) (v : V) := ∀ z, f z = f (⟪v, z⟫ • v)

def Ignores (g : V → ℝ) (v : V) := ∀ (t : ℝ) y, g (t • v + y) = g y

/-- Unlinking in the pointwise sense, on the whole vector space. -/
def Unlinked (f g : V → ℝ) : Prop :=
  ∃ (T : V ≃ₗᵢ[ℝ] V) (S : Set (Fin 3)),
    (∀ x y : V, (∀ i ∈ S, x i = y i) → f (T x) = f (T y)) ∧
    (∀ x y : V, (∀ i ∈ Sᶜ, x i = y i) → g (T x) = g (T y))

/-! ## Claims -/

/-- Intrinsic line-versus-plane unlinking for nonconstant independent homogeneous
real polynomials of a standard three-dimensional Gaussian. -/
def Claim.unlink_nonconstant : Prop :=
  ∀ {d e : ℕ} {p q : Poly}, p.IsHomogeneous d → q.IsHomogeneous e →
    0 < d → 0 < e → p ≠ 0 → q ≠ 0 →
    IndepFun (value p) (value q) (stdGaussian V) →
    ∃ a : V, ‖a‖ = 1 ∧
      ((OnLine (value p) a ∧ Ignores (value q) a) ∨
       (OnLine (value q) a ∧ Ignores (value p) a))

/-- The homogeneous U-conjecture in three dimensions. -/
def Claim.homogeneous_unlinking : Prop :=
  ∀ {d e : ℕ} (p q : MvPolynomial (Fin 3) ℝ),
    p.IsHomogeneous d → q.IsHomogeneous e →
    IndepFun (value p) (value q) (stdGaussian (EuclideanSpace ℝ (Fin 3))) →
    Unlinked (value p) (value q)

end TruthMines.Results.Unlinking
