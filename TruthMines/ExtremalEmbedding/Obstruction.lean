module

public import TruthMines.ExtremalEmbedding.Induction

/-!
# No dimension bound for extremal or maximum extensions

A negative answer to Chase, Chornomaz, Hanneke, Moran and Yehudayoff,
*Dual VC Dimension Obstructs Sample Compression by Embeddings* (COLT 2024),
Open Question 1. The input can even be intersection-closed with a full row.
-/

@[expose] public section

namespace TruthMines.ExtremalEmbedding

open Finset IntersectionEmbedding

/-- For every k there is a finite intersection-closed class of VC dimension
at most three such that every extremal or maximum superclass has VC dimension
at least k. The two alternatives express equality in Pajor's and in
Sauer–Shelah's inequalities, respectively. -/
theorem exists_unbounded_cost (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (C : Finset (Finset X)),
      IntersectionClosed C ∧ univ ∈ C ∧ C.vcDim ≤ 3 ∧
        ∀ D, C ⊆ D →
          (D.card = D.shatterer.card ∨ D.card = ∑ j ∈ Iic D.vcDim, (Fintype.card X).choose j) →
            k ≤ D.vcDim := by
  classical
  obtain ⟨R, X, _, hX, Z, hz, _, lower⟩ := exists_obstruction k
  let := Fintype.ofFinite X
  refine ⟨X, inferInstance, inferInstance, meets Z, meets_intersectionClosed Z,
    univ_mem_meets, hz.vcDim_le, fun D hsub h => ?_⟩
  apply lower (Function.Embedding.refl X) D
  · exact fun r => ⟨row Z r, hsub (row_mem_meets r), fun _ => mem_row⟩
  exact h.elim id fun he => le_antisymm (card_le_card_shatterer D)
    (card_shatterer_le_sum_vcDim.trans_eq he.symm)

end TruthMines.ExtremalEmbedding
