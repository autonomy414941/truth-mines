module

public import TruthMines.Results.CliqueFreeFractional.Induction
public import TruthMines.Results.CliqueFreeFractional.TriangleFree
public import TruthMines.Results.CliqueFreeFractional.Weights

/-!
# Sublinear fractional coloring of clique-free degenerate graphs
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

universe u

open TruthMines.Core.Combinatorics

theorem sublinear (r : ℕ) (hr : 3 ≤ r) : Sublinear.{u} r := by
  induction r, hr using Nat.le_induction with
  | base => exact triangle_free
  | succ r h ih => exact Sublinear.step triangle_free (by omega) ih

/-- Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.4.
For each fixed r, every Kᵣ-free d-degenerate graph has fractional
chromatic number o(d). The threshold can depend on r and ε. -/
theorem fractional_coloring_proof (r : ℕ) (hr : 3 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Degenerate G d → G.CliqueFree r →
      ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧ (∀ I : Finset V, ¬ G.IsIndepSet I → w I = 0) ∧
        (∀ y : V, 1 ≤ ∑ I : Finset V with y ∈ I, w I) ∧ ∑ I, w I ≤ ε*d := by
  obtain ⟨n,h⟩ := sublinear.{u} r hr (1/ε) (by positivity)
  refine ⟨n+1,?_⟩
  intro d hd V _ G degen free
  have pos : 0 < d := by omega
  obtain ⟨f,strict,bound⟩ := degen.rank univ
  have law := h d (by omega) (G := G) (f := f) (S := univ)
    strict (fun T _ => free T) bound
  exact law.weights (by positivity) (by apply le_of_eq; field_simp)

end TruthMines.Results.CliqueFreeFractional
