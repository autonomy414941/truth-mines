module

public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Statement for Counting Integer Polynomials of Bounded Mahler Measure

States the subexponential counting bounds for integer polynomials of bounded
Mahler measure, both in exact degree `d` (`Claim.subexponential`) and in degree
at most `d` (`Claim.subexponential_upTo`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.MahlerCount

open Filter

/-- All integer polynomials of exact degree `d` and Mahler measure at most `T`. -/
def family (d : ℕ) (T : ℝ) : Set (Polynomial ℤ) :=
  {p | p.natDegree = d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ T}

/-- Nonzero integer polynomials of degree *at most* `d` under the same bound. -/
def upTo (d : ℕ) (T : ℝ) : Set (Polynomial ℤ) :=
  {p | p ≠ 0 ∧ p.natDegree ≤ d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ T}

/-! ## Claims -/

/-- Subexponential counting at any fixed Mahler cap.
The family consists of *all* integer polynomials of exact degree `d`. -/
def Claim.subexponential : Prop :=
  ∀ (T : ℝ), 1 ≤ T → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ d : ℕ in atTop, (family d T).Finite ∧
      ((family d T).ncard : ℝ) ≤ Real.exp (ε * d)

/-- The subexponential estimate in the degree-at-most convention. -/
def Claim.subexponential_upTo : Prop :=
  ∀ (T : ℝ), 1 ≤ T → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ d : ℕ in atTop, (upTo d T).Finite ∧
      ((upTo d T).ncard : ℝ) ≤ Real.exp (ε * d)

end TruthMines.Results.MahlerCount
