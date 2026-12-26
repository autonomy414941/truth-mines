module
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Central discs for angular and real quadratic Hecke powers

The two Dirichlet series use one generator per nonzero ideal. In the Gaussian case
take the sector [0, π/2). In the real case require a positive first embedding and
a ratio of absolute embeddings in [1, (1+√2)²). The latter corresponds to the
half-open fundamental interval of length log(1+√2). Both rings have class number one.
We require the existence of the entire continuation as part of the claim.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.AngularHecke

inductive FieldCase
  | gaussian
  | realTwo

open FieldCase

/-- One term per lattice point, zero outside the fundamental sector. -/
def term (D : FieldCase) (k : ℕ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  let x : ℝ := p.1
  let y : ℝ := p.2
  match D with
  | gaussian =>
    if 0 < x ∧ 0 ≤ y then
      Complex.exp (4 * (k : ℂ) * Complex.I * Complex.arg (x + (y : ℂ) * Complex.I)) /
        ((↑(x ^ 2 + y ^ 2) : ℂ) ^ s)
    else 0
  | realTwo =>
    let a := x + y * Real.sqrt 2
    let b := x - y * Real.sqrt 2
    let ε := 1 + Real.sqrt 2
    if 0 < a ∧ |b| ≤ a ∧ a < ε ^ 2 * |b| then
      Complex.exp (Complex.I * (k : ℂ) * Real.pi *
        (Real.log (a / |b|) : ℂ) / Real.log ε) /
        ((↑|a * b| : ℂ) ^ s)
    else 0

/-- A globally holomorphic extension of the absolutely convergent series. -/
def ExtendsSeries (D : FieldCase) (L : ℕ → ℂ → ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Differentiable ℂ (L k) ∧
    ∀ s : ℂ, 1 < s.re → HasSum (term D k s) (L k s)

/-- Integer powers strictly between real endpoints. -/
def window (X H : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter fun k => (k : ℝ) < X + H

open scoped Classical in
def count (L : ℕ → ℂ → ℂ) (X H c : ℝ) : ℕ :=
  ((window X H).filter fun k =>
    ∀ z : ℂ, ‖z‖ ≤ c / Real.log X → L k (1 / 2 + z) ≠ 0).card

def ManyDiscs (L : ℕ → ℂ → ℂ) : Prop :=
  ∃ c b X₀ : ℝ, 0 < c ∧ 0 < b ∧ 1 < X₀ ∧
    ∀ X H : ℝ, X₀ ≤ X → X ^ ((9999 : ℝ) / 10000) ≤ H → H ≤ X →
      b * H ≤ (count L X H c : ℝ)

def Claim.main : Prop :=
  ∀ D : FieldCase, ∃ L : ℕ → ℂ → ℂ, ExtendsSeries D L ∧ ManyDiscs L

end TruthMines.Results.AngularHecke
