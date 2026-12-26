module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.MazurTateBirch
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoAnalyticL
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoHeckePeriods
public import TruthMines.Results.MixedOrderMazurTate.Statement

/-!
# A congruence for individual central twists in the period module

The precision uses only the Euler multipliers at the full character.
In particular, it sees cancellation between different character components.
Each term in the approximant is a lower-conductor difference moment times
Euler multipliers, with no alternating signs outside the differences.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ReciprocalEulerInversion

open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Results.MixedOrderMazurTate
open WeightTwoAnalyticL HeckePeriods MazurTate ComplexPeriodSymbols
open CongruenceSubgroup Finset
open scoped ModularForm

variable {N : ℕ} [NeZero N]

/-- The even parts of the additive central values, at divisors of M only. -/
def periods (R : Subring ℂ) (f : CuspForm (Gamma0 N) 2) (M : ℕ) : Submodule R ℂ :=
  Submodule.span R {z | ∃ (m : ℕ) (_ : m ∣ M) (_ : NeZero m) (u : (ZMod m)ˣ),
    z = ((thetaAtConductor ℂ N m (complexPeriodSymbol N f)).coeff u +
      (thetaAtConductor ℂ N m (complexPeriodSymbol N f)).coeff (-u)) / 2}

/-- Insert a character difference at every prime of the conductor. -/
def differenceMoment (R : Subring ℂ) (f : CuspForm (Gamma0 N) 2)
    (χ : ∀ q : ℕ, (ZMod q)ˣ →* Rˣ) (b : Finset ℕ) : ℂ :=
  moment (complexPeriodSymbol N f) (fun q u ↦ R.subtype (χ q u : R) - 1) b

/-- The individual Gauss-normalized central value to precision ∑ d + 2 h.
All scalar divisibilities are in R. No period normalization is required. -/
def Claim.centralValue : Prop :=
  ∀ (R : Subring ℂ) (π : R) (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)
    (s : Finset ℕ) [NeZero (conductor s)] (a : ℕ → R)
    (χ : ∀ q : ℕ, (ZMod q)ˣ →* Rˣ) (ψ : DirichletCharacter ℂ (conductor s))
    (w d : ℕ → ℕ) (h : ℕ),
    (∀ q ∈ s, Nat.Prime q) →
    (∀ q ∈ s, Nat.Coprime N q) →
    (∀ q ∈ s, ∀ (hq : 0 < q) (hc : Nat.Coprime N q),
      cuspFormHecke N q hq hc f = (a q : ℂ) • f) →
    ψ.IsPrimitive →
    (∀ q ∈ s, χ q (-1) = 1) →
    (∀ u : (ZMod (conductor s))ˣ, ψ (u : ZMod (conductor s)) =
      ∏ q ∈ s, if hq : q ∣ conductor s then R.subtype (χ q (reduceConductor hq u) : R) else 1) →
    (∀ q ∈ s, h ≤ w q) →
    (∀ q ∈ s, π ^ (2 * h) ∣ a q - 2) →
    (∀ q ∈ s, ∀ u, π ^ w q ∣ (χ q u : R) - 1) →
    (∀ q ∈ s, d q ≤ w q) →
    (∀ q ∈ s, π ^ d q ∣ euler χ a q s) →
    ∃ z ∈ periods R f (conductor s), gaussSum ψ ZMod.stdAddChar * twistedAnalyticL f ψ⁻¹ 1 -
      (∑ b ∈ s.powerset, (∏ i ∈ s \ b, euler χ a i s) • differenceMoment R f χ b) =
        (π ^ ((∑ i ∈ s, d i) + 2*h)) • z

end TruthMines.Results.ReciprocalEulerInversion
