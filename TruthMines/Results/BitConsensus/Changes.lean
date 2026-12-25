module

public import TruthMines.Results.BitConsensus.Trace

/-!
# Changes at a frequently moving address

If there is no block of m passes with a fixed bit at x, each
two consecutive blocks supply at least one change to any requested
value. The selected steps in different pairs are distinct.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

namespace Trace

def Stable (E : Trace k) (x : Bit k) (a b : ℕ) :=
  ∀ t, a ≤ t → t ≤ b → E.mem t x = E.mem a x

def flips (E : Trace k) (x : Bit k) (v : Bool) (a b : ℕ) :=
  (Ico a b).filter (fun t => E.mem t x ≠ v ∧ E.mem (t+1) x = v)

@[simp] theorem mem_flips :
    t ∈ E.flips x v a b ↔ a ≤ t ∧ t < b ∧ E.mem t x ≠ v ∧ E.mem (t+1) x = v := by
  simp [flips,and_assoc]

theorem Law.flip (h : E.Law) (hf : t ∈ E.flips x v a b) :
    E.writes t = true ∧ E.loc t = x ∧ E.value t = v := by
  obtain ⟨_,_,ne,eq⟩ := mem_flips.mp hf
  obtain ⟨hw,hl,hv⟩ := h.change (show E.mem t x ≠ E.mem (t+1) x from
    fun e => ne (e.trans eq))
  exact ⟨hw,hl,hv.symm.trans eq⟩

theorem Stable.sub (h : E.Stable x a b) (lo : a ≤ s) (hi : t ≤ b) :
    E.Stable x s t := fun _ hs ht =>
  (h _ (lo.trans hs) (ht.trans hi)).trans (h _ lo ((hs.trans ht).trans hi)).symm

theorem occurs (h : ¬ E.Stable x a b) (v : Bool) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ E.mem t x = v := by
  by_contra absent
  have ne : ∀ t, a ≤ t → t ≤ b → E.mem t x ≠ v :=
    fun t lo hi eq => absent ⟨t,lo,hi,eq⟩
  apply h
  intro t lo hi
  exact (Bool.eq_not_of_ne (ne t lo hi)).trans
    (Bool.eq_not_of_ne (ne a le_rfl (lo.trans hi))).symm

theorem crosses (le : a ≤ b) (ne : E.mem a x ≠ v) (eq : E.mem b x = v) :
    ∃ t, t ∈ E.flips x v a b := by
  induction b,le using Nat.le_induction with
  | base => exact (ne eq).elim
  | succ b hb ih =>
    by_cases e : E.mem b x = v
    · obtain ⟨t,ht⟩ := ih e
      obtain ⟨lo,hi,h⟩ := mem_flips.mp ht
      exact ⟨t,mem_flips.mpr ⟨lo,by omega,h⟩⟩
    exact ⟨b,mem_flips.mpr ⟨hb,by omega,e,eq⟩⟩

variable {m : ℕ} {p : ℕ → ℕ → Prop}

theorem many_flips (v : Bool) (seq : Series p ((m+m)*l) a b)
    (vary : ∀ s t, a ≤ s → t ≤ b → Series p m s t → ¬ E.Stable x s t) :
    l ≤ (E.flips x v a b).card := by
  induction l generalizing b with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    rw [Nat.mul_succ] at seq
    obtain ⟨c,left,right⟩ := seq.split
    obtain ⟨d,fst,snd⟩ := right.split
    have le := ih left (fun s t lo hi => vary s t lo (hi.trans right.order))
    obtain ⟨s,cs,sd,hs⟩ := occurs (vary c d left.order snd.order fst) (!v)
    obtain ⟨u,du,ub,hu⟩ := occurs (vary d b (left.order.trans fst.order) le_rfl snd) v
    obtain ⟨t,ht⟩ := crosses (sd.trans du) (show E.mem s x ≠ v by simp [hs]) hu
    obtain ⟨st,tu,hf⟩ := mem_flips.mp ht
    have hn : t ∉ E.flips x v a c :=
      fun h => (not_lt.mpr (cs.trans st)) (mem_flips.mp h).2.1
    have sub : insert t (E.flips x v a c) ⊆ E.flips x v a b := by
      intro r hr
      rcases mem_insert.mp hr with rfl|e
      · exact mem_flips.mpr ⟨left.order.trans (cs.trans st),tu.trans_le ub,hf⟩
      obtain ⟨lo,hi,hf⟩ := mem_flips.mp e
      exact mem_flips.mpr ⟨lo,hi.trans_le right.order,hf⟩
    have := card_le_card sub
    rw [card_insert_of_notMem hn] at this
    omega

end Trace

end TruthMines.Results.BitConsensus
