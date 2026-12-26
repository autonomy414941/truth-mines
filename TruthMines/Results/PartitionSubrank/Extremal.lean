module

public import TruthMines.Results.PartitionSubrank.Subrank

/-!
Sharp leading constant for completeness. The diagonal of size r^n − 1
has too few output coordinates, and its partition rank is full.
-/

@[expose] public section

open Finset
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {n N : ℕ} (K : Type) [Field K]

theorem diagonal_full_proof (hn : 0 < n) (N : ℕ) : rank (unitTable K n N) = N := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let T := unitTable K n N
  refine le_antisymm ?_ ?_
  · let P : Fin N → Piece n (Fin N) (Fin N) K := fun k =>
      ⟨⟨univ,univ_nonempty,fun x => T (fun i => x ⟨i,mem_univ _⟩) k⟩,
        fun _ o => if k = o then 1 else 0⟩
    have hp : Represents P T := fun x o => by simp [P,Piece.entry]
    simpa using rank_le hp
  by_contra! h
  obtain ⟨A,hA,P,hc,hP⟩ := attained hn T
  obtain ⟨x,j,hxj,hg⟩ := avoid (fun a => (P a).toCut) (by simpa using hc.trans_lt h)
  have hz : ∏ i, x i j = 0 := by
    simpa [contract,T,unitTable] using hP.zero x hg j
  exact (prod_ne_zero_iff.mpr fun i _ => hxj i) hz

theorem extremal_proof (hn : 0 < n) (r : ℕ) (hr : 0 < r) :
    ∃ T : Tensor n (Fin (r^n-1)) (Fin (r^n-1)) K,
      rank T + 1 = r^n ∧ ¬ Complete T (Fin r) := by
  have hp := pow_pos hr n
  refine ⟨unitTable K n (r^n-1),by rw [diagonal_full_proof K hn]; omega,?_⟩
  rintro ⟨y,hy⟩
  have hh := hy.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin] at hh
  omega

end
end TruthMines.Results.PartitionSubrank
