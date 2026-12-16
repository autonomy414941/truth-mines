import TruthMines.PartitionSubrank.Subrank

/-!
Sharp leading constant for completeness. The diagonal of size r^n − 1
has too few output coordinates, and its partition rank is full.
-/

open Finset
open TruthMines.PartitionStability

namespace TruthMines.PartitionSubrank
noncomputable section

variable {n N : ℕ} (K : Type) [Field K]

theorem diagonal_full (hn : 0 < n) (N : ℕ) : rank (unitTable K n N) = N := by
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
  let c (a : A) := (P a).toCut
  let G (a : A) (x : Fin n → Fin N → K) := (c a).eval x = 0
  obtain ⟨x,q,p,hq,hp,hx,hg⟩ := solve (fun _ _ => (1 : K)) (fun a => (c a).last) G
    (fun a x y he hz => ((c a).congr x y he).symm.trans hz)
    (fun a x => ⟨(c a).row x,fun v hv => ((c a).linear _ _).trans hv⟩)
  have hc' : (p.image Prod.snd).card < (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt (hp.trans_lt (hc.trans_lt h))
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hc'
  have hz : ∏ i, x i j = 0 := by
    simpa [contract,T,unitTable] using hP.zero x hg j
  refine (prod_ne_zero_iff.mpr fun i _ => ?_) hz
  rw [hx i j (fun hij => hj (mem_image_of_mem _ hij)),mul_one]
  exact hq i

theorem extremal (hn : 0 < n) (r : ℕ) (hr : 0 < r) :
    ∃ T : Tensor n (Fin (r^n-1)) (Fin (r^n-1)) K,
      rank T + 1 = r^n ∧ ¬ Complete T (Fin r) := by
  have hp := pow_pos hr n
  refine ⟨unitTable K n (r^n-1),by rw [diagonal_full K hn]; omega,?_⟩
  rintro ⟨y,hy⟩
  have hh := hy.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin] at hh
  omega

end
end TruthMines.PartitionSubrank
