module

public import TruthMines.Results.HybridDensity.Statement.Character
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The Selberg class and the GL(1) twists conjecture of Conrey and Ghosh -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

/-- Coefficients at the positive integers, with Dirichlet convolution. -/
abbrev Coeff := ArithmeticFunction ℂ

/-- Coefficientwise twisting, including deletion at the ramified primes. -/
def twist (f : Coeff) (i : Twist) : Coeff :=
  ⟨fun n => f n * i.χ n, by simp⟩

def Ramanujan (f : Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ‖f n‖ ≤ C * (n : ℝ) ^ ε

/-- The logarithm is an ordinary Dirichlet series on the right of one.
No polynomiality or local degree condition is imposed. -/
def Euler (f : Coeff) : Prop :=
  f 1 = 1 ∧ ∃ (b : Coeff) (θ C : ℝ), θ < 1/2 ∧ 0 < C ∧
    (∀ n : ℕ, b n ≠ 0 → IsPrimePow n) ∧
    (∀ n : ℕ, 0 < n → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries f s = cexp (LSeries b s)

def FiniteOrder (u : ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ s, ‖u s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ k)

structure Parameter where
  w : ℝ
  μ : ℂ
  pos : 0 < w
  shift : 0 ≤ μ.re

/-- The reciprocal of the archimedean factor. Using the entire reciprocal
clears all gamma poles in the functional equation. -/
def inverse (Q : ℝ) (P : List Parameter) (s : ℂ) :=
  (Q : ℂ) ^ (-s) * (P.map fun p => (Gamma (p.w * s + p.μ))⁻¹).prod

/-- Here u(s) = (s−1)^m F(s), and ε is the unit in the equation
Λ(s) = ε overline{Λ(1−bar s)}. The equation below has both denominators
cleared and is an identity of entire functions. -/
structure Continuation (f : Coeff) where
  u : ℂ → ℂ
  m : ℕ
  Q : ℝ
  P : List Parameter
  ε : ℂ
  positive : 0 < Q
  unit : ‖ε‖ = 1
  entire : Differentiable ℂ u
  order : FiniteOrder u
  series : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s ∧ u s = (s-1)^m * LSeries f s
  equation : ∀ s : ℂ, (-s)^m * u s * conj (inverse Q P (1-conj s)) =
    ε * (s-1)^m * conj (u (1-conj s)) * inverse Q P s

/-- The four ordinary axioms. The list of gamma factors may be empty. -/
def Member (f : Coeff) : Prop :=
  Ramanujan f ∧ Euler f ∧ Nonempty (Continuation f)

/-- Primitivity refers to all factorizations in the full Selberg class. -/
def Primitive (f : Coeff) : Prop :=
  Member f ∧ f ≠ 1 ∧ ∀ g h, Member g → Member h → f = g*h → g = 1 ∨ h = 1

/-- Conrey and Ghosh, On the Selberg class of Dirichlet series, p. 3,
conjecture (3). The witness below will violate even membership. -/
def TwistsConjecture : Prop :=
  ∀ (f : Coeff) (i : Twist), Member f → Member (twist f i) →
    ∀ fs : List Coeff, fs.prod = f → (∀ g ∈ fs, Primitive g) →
      (fs.map fun g => twist g i).prod = twist f i ∧ ∀ g ∈ fs, Primitive (twist g i)

end TruthMines.Results.TwistDivisors.Selberg
