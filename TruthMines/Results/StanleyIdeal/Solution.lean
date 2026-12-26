module

public import TruthMines.Results.StanleyIdeal.Statement
import TruthMines.Results.StanleyIdeal.Transfer
import TruthMines.Results.StanleyIdeal.Deficit
import TruthMines.Results.StanleyIdeal.Squarefree

/-!
# Unbounded failures of Stanley's depth inequality for ideals

For each k there is a proper nonzero squarefree monomial ideal over
the two-element field with a Koszul depth certificate of level r,
but every Stanley decomposition has a space of dimension below r - k.
See the accompanying README for the multigraded dictionary.
-/

namespace TruthMines.Results.StanleyIdeal

open Finset Core.Combinatorics

/-- D is the upward family of squarefree supports in the ideal. We
certify vanishing over F₂ in all Koszul multidegrees and bound the
free variables in arbitrary finite decompositions of all exponents. -/
public theorem exists_ideal_obstruction : Claim.exists_ideal_obstruction := by
  intro k
  obtain ⟨X, _, _, B, d, hb, hd, hq⟩ := deficits k
  obtain ⟨W, _, _, D, c, hne, hproper, hu, hr, hk, hp⟩ := transfer hb hd
  refine ⟨W, inferInstance, inferInstance, D, c + d, hne, hproper, hu, hr, hk, decomposable hu, ?_⟩
  intro P h
  obtain ⟨Q, hQ, hfree⟩ := squarefree_partition h
  obtain ⟨L, hL, he⟩ := hp Q hQ
  obtain ⟨l, hl, hshort⟩ := hq L hL
  obtain ⟨q, hq', hcard⟩ := he l hl
  obtain ⟨p, hp', hs⟩ := hfree q hq'
  have := card_le_card hs
  exact ⟨p, hp', by omega⟩

end TruthMines.Results.StanleyIdeal
