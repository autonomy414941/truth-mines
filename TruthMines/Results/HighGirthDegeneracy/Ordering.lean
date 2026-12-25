module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import TruthMines.Results.HighGirthDegeneracy.Iteration

/-!
# From degeneracy and girth to ordered predecessor sets
-/

@[expose] public noncomputable section

open Finset SimpleGraph TruthMines.Core.Combinatorics
open scoped Classical

namespace TruthMines.Results.HighGirthDegeneracy

export TruthMines.Core.Combinatorics (Degenerate)

end TruthMines.Results.HighGirthDegeneracy

namespace TruthMines.Core.Combinatorics.Degenerate

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d k q : ℕ}

theorem ordered (h : Degenerate G d)
    (girth : (↑(2 * k + 5) : ℕ∞) ≤ G.egirth)
    (color : ∀ A : OrderData V, A.Branches (k + 2) → A.Limit univ d → A.Paint univ q) :
    G.Colorable q := by
  obtain ⟨f, strict, bound⟩ := h.rank univ
  let A : OrderData V := OrderData.ofRanking G univ f
  have tree : A.Branches (k + 2) := by
    apply A.branches_of_girth (fun e => OrderData.adj_of_mem_pred_ofRanking e)
    intro v p hp
    have hh := ENat.natCast_le_natCast.mp (le_egirth.mp girth v p hp)
    omega
  have limit : A.Limit univ d := by
    intro x hx
    rw [inter_univ]
    exact bound x hx
  obtain ⟨c, hc, good⟩ := color A tree limit
  refine ⟨coloringOfRanking (fun x y he => strict x (mem_univ _) y (mem_univ _) he)
    (fun v => ⟨c v, hc v (mem_univ _)⟩) fun x y he hlt => ?_⟩
  intro ce
  exact (good x (mem_univ _) y (mem_univ _)
    (OrderData.mem_pred_ofRanking.mpr ⟨mem_univ _, he, hlt⟩)) (congrArg Fin.val ce).symm

end TruthMines.Core.Combinatorics.Degenerate

namespace TruthMines.Results.HighGirthDegeneracy.Degenerate

export TruthMines.Core.Combinatorics.Degenerate (mono rank ordered)

end TruthMines.Results.HighGirthDegeneracy.Degenerate
