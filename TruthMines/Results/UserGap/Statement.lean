module

public import TruthMines.Core.InformationTheory.BinaryAdder

/-!
# Statement: A strict entropy gap for uniquely decodable binary adder codes

States `Claim.binary_adder_gap`: for every `h ≥ 3`, there is a uniform strict
rate gap `ε > 0` below the fair-binomial entropy `H(Bin(h, 1/2))` for uniquely
decodable `h`-user binary adder codes of arbitrary length.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryAdder

/-- Shannon entropy in nats of the integer sum of `h` independent fair bits. -/
def benchmark (h : ℕ) := -∑ k : Count h, bin (1 / 2) k * log (bin (1 / 2) k)

/-- A uniform strict rate gap at each number of users, for independently
chosen messages and noiseless integer sums. Natural logarithms throughout. -/
def Claim.binary_adder_gap : Prop :=
  ∀ (h : ℕ), 3 ≤ h →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (a : Fin h → ℕ), (∀ i, 0 < a i) →
      ∀ X : (i : Fin h) → Fin (a i) → Fin n → Bool,
        Injective (fun z : (i : Fin h) → Fin (a i) ↦
          fun j : Fin n ↦ ∑ i, (X i (z i) j).toNat) →
          log (∏ i, (a i : ℝ)) ≤ n * (benchmark h - ε)

end TruthMines.Results.UserGap
