module

public import TruthMines.Results.PrimeRank.Tensor

/-! Block diagonal integer tensors and additivity of analytic rank. -/

@[expose] public section

namespace TruthMines.Results.PrimeRank
open Finset SharpBias
noncomputable section

variable {F : Type} [Field F] {r : ℕ}

theorem block_pair (x y : Idx r → F) (a : Fin r) (o : D) :
    pair (reduce F (blocks r) (a,o)) x y =
      pair (tensor F o) (fun i => x (a,i)) (fun j => y (a,j)) := by
  simp only [pair,Fintype.sum_prod_type,reduce,blocks,tensor]
  rw [sum_eq_single a]
  · apply sum_congr rfl
    intro i _
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private def allBlocks (F : Type) [Field F] (r : ℕ) :
    {p : (Idx r → F) × (Idx r → F) // ∀ o, pair (reduce F (blocks r) o) p.1 p.2 = 0} ≃
      (Fin r → {p : (D → F) × (D → F) // ∀ o, pair (tensor F o) p.1 p.2 = 0}) where
  toFun p a := ⟨(fun i => p.val.1 (a,i),fun i => p.val.2 (a,i)), fun o =>
    (block_pair _ _ a o).symm.trans (p.property (a,o))⟩
  invFun u := ⟨(fun i => (u i.1).val.1 i.2,fun j => (u j.1).val.2 j.2), by
    rintro ⟨a,o⟩
    rw [block_pair]
    exact (u a).property o⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (F) [Fintype F] (r)

omit [Fintype F] in
theorem block_count : zeroCount (reduce F (blocks r)) = zeroCount (tensor F)^r := by
  rw [zeroCount,zeroCount,Nat.card_congr (allBlocks F r), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin]

theorem block_rank : analyticRank (reduce F (blocks r)) = r * analyticRank (tensor F) := by
  have he : bias (reduce F (blocks r)) = bias (tensor F)^r := by
    rw [bias,bias,block_count,Nat.cast_pow,div_pow,← pow_mul]
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,add_mul,mul_comm r]
  rw [analyticRank,he,Real.log_pow,analyticRank]
  ring

end
end TruthMines.Results.PrimeRank
