import TruthMines.PartitionSubrank.Extraction

/-!
For a Cartesian product of choices, encode each summand by n symbols.
An unmarked slot forces agreement with the pivot. Exactly the 2^n
pivot encodings need not be paid for.
-/

open Finset
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.PartitionSubrank
noncomputable section

variable {n : ℕ} {B ι ο K : Type} [Field K]

def box (n : ℕ) (B : Type) : Pattern n (Fin n → B) (Fin n × B) where
  row j i := (i,j i)
  inj _ := fun _ _ h => congrArg Prod.fst h
  separate u j h := by
    funext i
    obtain ⟨k,hk⟩ := h ⟨i,rfl⟩
    have he : k = i := congrArg Prod.fst hk
    subst k
    exact (congrArg Prod.snd hk).symm

theorem box_count [Fintype B] (u : Fin n → B) :
    ((box n B).terms u).card + 2^n ≤ (Fintype.card B + 1)^n := by
  classical
  let L := box n B
  let S := L.terms u
  let D := ({u} : Finset (Fin n → B)) ×ˢ (univ : Finset (Finset (Fin n)))
  have hd : D.card = 2^n := by simp [D,Fintype.card_finset]
  have hs : Disjoint S D := by
    refine disjoint_left.mpr fun p hp hp' => (L.mem_terms u p |>.mp hp).1 ?_
    exact mem_singleton.mp (mem_product.mp hp').1
  let code (p : (Fin n → B) × Finset (Fin n)) (i : Fin n) : Option B :=
    if i ∈ p.2 then some (p.1 i) else none
  let decode (w : Fin n → Option B) :=
    ((fun i => (w i).getD (u i)),univ.filter fun i => (w i).isSome)
  have he (p) (hp : p ∈ S ∪ D) : decode (code p) = p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ p.2
      · simp [decode,code,hi]
      suffices hh : u i = p.1 i by simp [decode,code,hi,hh]
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨k,hk⟩ := ((L.mem_terms u p).mp hp).2 i hi
        have hki : k = i := congrArg Prod.fst hk
        subst k
        exact (congrArg Prod.snd hk).symm
      · rw [show p.1 = u from mem_singleton.mp (mem_product.mp hp).1]
    · ext i
      by_cases hi : i ∈ p.2 <;> simp [decode,code,hi]
  have hinj : Set.InjOn code ↑(S ∪ D) :=
    fun p hp q hq h => (he p hp).symm.trans ((congrArg decode h).trans (he q hq))
  have hc := card_le_univ ((S ∪ D).image code)
  rw [card_image_of_injOn hinj,card_union_of_disjoint hs,hd] at hc
  simpa [Fintype.card_fun] using hc

/-- All outputs of the specified Cartesian product of input vectors. -/
def grid [Fintype ι] (T : Tensor n ι ο K) (y : Fin n → B → ι → K) (j : Fin n → B) :=
  contract T (fun i => y i (j i))

/-- The box can carry every table of output values after postcomposition. -/
def Complete [Fintype ι] (T : Tensor n ι ο K) (B : Type) : Prop :=
  ∃ y : Fin n → B → ι → K, LinearIndependent K (grid T y)

theorem bound [Infinite K] [Fintype ι] [Fintype B] (hn : 0 < n) (T : Tensor n ι ο K)
    (h : ¬ Complete T B) : rank T + 2^n ≤ (Fintype.card B + 1)^n := by
  obtain ⟨u,hu⟩ := (box n B).deficiency hn T 1 one_ne_zero
    (fun b _ hb => h ⟨fun i j a => b ((i,j),a),hb⟩)
  exact (Nat.add_le_add_right hu _).trans (box_count u)

end
end TruthMines.PartitionSubrank
