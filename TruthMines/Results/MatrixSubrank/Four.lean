module

public import TruthMines.Results.MatrixSubrank.Table

/-! Sharpness in dimension four. -/

@[expose] public section

open Finset Module
open TruthMines.Core.Algebra.PartitionRank TruthMines.Results.PartitionSubrank

namespace TruthMines.Results.MatrixSubrank
noncomputable section


private def leftIndex : Fin 9 → Fin 4 := ![0,0,0,1,1,2,2,3,3]
private def middleIndex : Fin 9 → Fin 4 := ![0,1,2,0,3,1,3,2,3]
private def rightIndex : Fin 9 → Fin 4 := ![0,1,2,3,1,3,2,3,0]

private theorem matching : ∀ i j t : Fin 9,
    (leftIndex t = leftIndex i ∧ middleIndex i = middleIndex j ∧
      rightIndex t = rightIndex j) ↔ i = t ∧ j = t := by
  decide +kernel

/-- Nine induced triangles attain the even-dimensional upper bound. -/
theorem subrank_four_proof (K : Type) [Field K] : subrank (multiplication K 4) = 9 := by
  let y : Fin 2 → Fin 9 → Entry 4 → K :=
    ![fun i => Pi.single (leftIndex i,middleIndex i) 1,
      fun i => Pi.single (middleIndex i,rightIndex i) 1]
  let L : (Entry 4 → K) →ₗ[K] (Fin 9 → K) :=
    LinearMap.pi fun i => LinearMap.proj (leftIndex i,rightIndex i)
  have he : HasUnit (multiplication K 4) 9 := by
    refine ⟨y,L,fun j => ?_⟩
    funext t
    change contract (multiplication K 4) _ (leftIndex t,rightIndex t) = _
    rw [contract_mul_proof,unitTable]
    have hj : (j = fun _ => t) ↔ j 0 = t ∧ j 1 = t :=
      ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun h => by
        funext a
        fin_cases a
        · exact h.1
        · exact h.2⟩
    simp only [hj,← matching]
    change (∑ k, ((Pi.single (leftIndex (j 0),middleIndex (j 0)) 1 : Entry 4 → K) (leftIndex t,k)) *
      (Pi.single (middleIndex (j 1),rightIndex (j 1)) 1 : Entry 4 → K) (k,rightIndex t)) = _
    simp [Pi.single_apply,ite_and,mul_ite]
    split_ifs <;> grind
  have hb : BddAbove {r | HasUnit (multiplication K 4) r} :=
    ⟨Fintype.card (Entry 4),fun _ h => unit_le (by decide : 0 < 2) h⟩
  have hl : 9 ≤ subrank (multiplication K 4) := le_csSup hb he
  have hu := (subrank_multiplication_proof K 4).2 (by decide) ⟨2,rfl⟩
  omega

end
end TruthMines.Results.MatrixSubrank
