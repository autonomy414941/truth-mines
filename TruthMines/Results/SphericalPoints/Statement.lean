module

public import TruthMines.Core.NumberTheory.Campana.Powerful
public import TruthMines.Core.NumberTheory.ABC.Effective.Statement

/-!
# Statements for Spherical Campana Points

Defines `Good`, `triples`, and `exponent` and declares the two headline claims:

* `Claim.power_saving`
* `Claim.asymptotic`
-/

@[expose] public section

open Filter Finset TruthMines.Core.NumberTheory.ABC.Effective
open TruthMines.Core.NumberTheory.Campana (Full)
open scoped Classical Topology

noncomputable section

namespace SphericalPoints

def Good (p q r : ℕ) (t : RawTriple) : Prop :=
  Admissible t ∧ Full p t.1 ∧ Full q t.2.1 ∧ Full r t.2.2

def triples (p q r : ℕ) (B : ℝ) : Finset RawTriple :=
  let v := range (⌊B⌋₊+1)
  (v ×ˢ v ×ˢ v).filter fun t => Good p q r t ∧ (t.2.2 : ℝ) ≤ B

def exponent (p q r : ℕ) : ℝ :=
  1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) - 1

end SphericalPoints

namespace TruthMines.Results.SphericalPoints

open _root_.SphericalPoints

/-- All ordered spherical signatures, with no solubility hypothesis. -/
def Claim.power_saving : Prop :=
  ∀ {p q r : ℕ}, 2 ≤ p → 2 ≤ q → 2 ≤ r → 0 < exponent p q r →
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(triples p q r B) : ℝ) - C * B^(exponent p q r)| ≤ K * B^(exponent p q r - δ)

/-- Normalized asymptotic count for every spherical Campana signature. -/
def Claim.asymptotic : Prop :=
  ∀ {p q r : ℕ}, 2 ≤ p → 2 ≤ q → 2 ≤ r → 0 < exponent p q r →
    ∃ C : ℝ, 0 < C ∧ Tendsto
      (fun B : ℝ => (#(triples p q r B) : ℝ) / B^(exponent p q r)) atTop (𝓝 C)

end TruthMines.Results.SphericalPoints

end
