module

public import TruthMines.Results.FilteredCauchy.Statement
import TruthMines.Results.FilteredCauchy.Triangular
import TruthMines.Results.FilteredCauchy.Equivalence
import TruthMines.Results.FilteredCauchy.Rows
import TruthMines.Results.FilteredCauchy.Hilbert

/-! A common triangular splitting and the one-slot criterion for Hilbert matrices. -/

public section

namespace TruthMines.Results.FilteredCauchy

open Finset


theorem split : Claim.split := by
  intro K V _ _ _ n x y w h
  refine ⟨LinearEquiv.ofBijective _ (change_bijective (V := V) h), fun _ => rfl, ?_⟩
  intro S hS v
  exact ⟨flag_iff h S hS v, system_split h S hS v⟩

theorem hilbert : Claim.hilbert := by
  intro V _ _ n s hn q hq S hS B hr v hv
  rw [hilbert_system n s q hq S B v]
  exact only_first hn S hS B v (rational_nodes n s q hq) hr hv

end TruthMines.Results.FilteredCauchy
