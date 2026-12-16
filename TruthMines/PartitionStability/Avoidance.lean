import TruthMines.PartitionStability.Evaluation
import TruthMines.PartitionStability.Systems

/-! Any shorter partition decomposition forces a zero contraction
with every input vector nonzero. -/

open Finset

namespace TruthMines.PartitionStability

variable {ι ο A K : Type} [Fintype ι] [Fintype A] [Field K] {n : ℕ}

theorem avoid (c : A → Cut n ι K) (h : Fintype.card A < Fintype.card ι) :
    ∃ x : Fin n → ι → K, (∀ i, x i ≠ 0) ∧ ∀ a, (c a).eval x = 0 := by
  classical
  let G (a : A) (x : Fin n → ι → K) := (c a).eval x = 0
  obtain ⟨x,q,p,hq,hp,hx,hg⟩ := solve (fun _ _ => (1 : K)) (fun a => (c a).last) G
    (fun a x y he hz => ((c a).congr x y he).symm.trans hz)
    (fun a x => ⟨(c a).row x,fun v hv => ((c a).linear _ _).trans hv⟩)
  have hc : (p.image Prod.snd).card < (univ : Finset ι).card :=
    card_image_le.trans_lt (hp.trans_lt h)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨x,fun i hi => hq i ?_,hg⟩
  have he := hx i j (fun hij => hj (mem_image_of_mem _ hij))
  rw [hi,Pi.zero_apply,mul_one] at he
  exact he.symm

theorem lower (hn : 0 < n) [Fintype ο] (T : Tensor n ι ο K)
    (h : ∀ x : Fin n → ι → K, (∀ i, x i ≠ 0) → (∀ o, contract T x o = 0) → False) :
    Fintype.card ι ≤ rank T := by
  by_contra! hh
  obtain ⟨I,hI,P,hc,hP⟩ := attained hn T
  obtain ⟨x,hx,he⟩ := avoid (fun a => (P a).toCut) (hc.trans_lt hh)
  exact h x hx (hP.zero x he)

end TruthMines.PartitionStability
