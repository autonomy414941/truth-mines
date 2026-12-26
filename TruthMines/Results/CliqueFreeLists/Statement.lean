module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Statement for List Coloring of Small Clique-Free Degenerate Graphs

States Problem 6.3 of Bradač, Fox, Steiner, Sudakov, and Zhang
(`Claim.exponential_order`) together with the stronger list-coloring theorem
(`Claim.list_coloring`).
-/

@[expose] public noncomputable section

open Finset Real TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.CliqueFreeLists

/-! ## Claims -/

/-- At each fixed target ratio `ε`, exponentially many vertices are allowed.
The exponent and degree threshold can depend on `ε` and the forbidden clique. -/
def Claim.list_coloring.{u, v} : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r → (Fintype.card V : ℝ) ≤ exp (c * d) →
      ∀ {K : Type v} (H : V → Finset K), (∀ x, ε * d ≤ (#(H x) : ℝ)) →
        ∃ g : G.Coloring K, ∀ x, g x ∈ H x

/-- Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.3. -/
def Claim.exponential_order.{u} : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r → (d : ℕ∞) < G.chromaticNumber →
      exp (c * d) < (Fintype.card V : ℝ)

end TruthMines.Results.CliqueFreeLists
