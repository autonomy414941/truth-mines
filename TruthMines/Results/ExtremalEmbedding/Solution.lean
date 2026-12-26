module

public import TruthMines.Results.ExtremalEmbedding.Statement
import TruthMines.Results.ExtremalEmbedding.Induction

/-!
# No dimension bound for extremal or maximum extensions

A negative answer to Chase, Chornomaz, Hanneke, Moran and Yehudayoff,
*Dual VC Dimension Obstructs Sample Compression by Embeddings* (COLT 2024),
Open Question 1. The input can even be intersection-closed with a full row.
-/

namespace TruthMines.Results.ExtremalEmbedding

open Finset IntersectionEmbedding

/-- For every k there is a finite intersection-closed class of VC dimension
at most three such that every extremal or maximum superclass has VC dimension
at least k. The two alternatives express equality in Pajor's and in
Sauer–Shelah's inequalities, respectively. -/
public theorem exists_unbounded_cost : Claim.exists_unbounded_cost := by
  intro k
  classical
  obtain ⟨R, X, _, hX, Z, hz, _, lower⟩ := exists_obstruction k
  let := Fintype.ofFinite X
  refine ⟨X, inferInstance, inferInstance, meets Z, meets_intersectionClosed Z,
    univ_mem_meets, hz.vcDim_le, fun D hsub h => ?_⟩
  apply lower (Function.Embedding.refl X) D
  · exact fun r => ⟨row Z r, hsub (row_mem_meets r), fun _ => mem_row⟩
  exact h.elim id fun he => le_antisymm (card_le_card_shatterer D)
    (card_shatterer_le_sum_vcDim.trans_eq he.symm)

end TruthMines.Results.ExtremalEmbedding
