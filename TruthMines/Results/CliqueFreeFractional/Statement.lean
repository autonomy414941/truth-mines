module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
# Statement for Sublinear Fractional Coloring of Clique-Free Degenerate Graphs

States Problem 6.4 of Bradač, Fox, Steiner, Sudakov, and Zhang: for each fixed
`r ≥ 3`, every finite `K_r`-free `d`-degenerate graph has fractional chromatic
number `o(d)`.
-/

@[expose] public noncomputable section

open Finset TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

/-! ## Claims -/

/-- Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.4.
For each fixed `r`, every `Kᵣ`-free `d`-degenerate graph has fractional
chromatic number `o(d)`. The threshold can depend on `r` and `ε`. -/
def Claim.fractional_coloring.{u} : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ {ε : ℝ}, 0 < ε →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r →
      ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧ (∀ I : Finset V, ¬ G.IsIndepSet I → w I = 0) ∧
        (∀ y : V, 1 ≤ ∑ I : Finset V with y ∈ I, w I) ∧ ∑ I, w I ≤ ε * d

end TruthMines.Results.CliqueFreeFractional
