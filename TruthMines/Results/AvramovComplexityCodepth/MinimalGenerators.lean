module

public import TruthMines.Results.AvramovComplexityCodepth.Statement
public import TruthMines.Core.RingTheory.LocalHomological.KoszulLength
public import Mathlib.Algebra.Module.SpanRankOperations

@[expose] public noncomputable section

universe u

namespace TruthMines.Results.AvramovComplexityCodepth

open IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological

/-- The already defined maximal-ideal Koszul complex may be chosen on
exactly the embedding dimension many generators. -/
theorem exists_minimalGenerators (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∃ G : MaximalGenerators R, G.e = Module.finrank (ResidueField R) (CotangentSpace R) := by
  classical
  obtain ⟨s, hs, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (p := (maximalIdeal R : Submodule R R)) (maximalIdeal R).fg_of_isNoetherianRing
  let e : s ≃ Fin s.card := s.equivFinOfCardEq rfl
  let x : Fin s.card → R := fun i => (e.symm i).1
  have hx : Set.range x = (s : Set R) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro ha
      refine ⟨e ⟨a, ha⟩, ?_⟩
      simp [x]
  have hg : Ideal.span (Set.range x) = maximalIdeal R := by
    rw [hx]
    exact hspan
  exact ⟨⟨s.card, x, hg⟩, hs.trans (spanFinrank_maximalIdeal_eq_finrank_cotangentSpace R)⟩

end TruthMines.Results.AvramovComplexityCodepth
