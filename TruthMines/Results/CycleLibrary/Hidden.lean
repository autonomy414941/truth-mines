module

public import TruthMines.Results.CycleLibrary.Charges

/-!
# The split distinguishes only point labels
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}

theorem indistinct [Fintype P] {B : Page → Page → ℕ → Prop} (inv : Allowance S B)
    {U : Finset P} (ht : Budget x k) (hm : x.mem = y.mem) (h : B z z' m)
    (hs : ∀ p ∈ U, x.pc p = y.pc p) (ha : m < U.card) (hw : W ⊆ A) (hu : U ⊆ W) :
    ¬Dist A W (put x i z) (put y i z') := by
  induction k using Nat.strong_induction_on generalizing x y U z z' m with
  | h k ih =>
    intro bad
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le m).trans_lt ha)
    have matchp := hs p hp
    cases ex : x.pc p with
    | done d =>
      exact bad [] [] (.nil _) (.nil _) p (hu hp) d ex (matchp.symm.trans ex)
    | ask g f =>
      have ey := matchp.symm.trans ex
      have adv := bad.next (hw (hu hp)) (hw (hu hp))
      by_cases hg : Touch i g
      · obtain ⟨o,rfl⟩ := hg
        obtain ⟨l,hl,hb,drop⟩ := inv h o
        rw [put_moved ex,put_moved ey] at adv
        obtain ⟨r,er,hr⟩ := ht.shrink ex (0,(act S o z).2)
        by_cases eq : (act S o z).2 = (act S o z').2
        · refine ih _ er hr (y := change y p (f (0,(act S o z').2))) (U := U)
            hm hb ?_ (hl.trans_lt ha) hu adv
          intro q hq
          by_cases e : q = p
          · subst q; simp only [change,update_self,eq]
          · simp only [change,update_of_ne e,hs q hq]
        · refine ih _ er hr (y := change y p (f (0,(act S o z').2))) (U := U.erase p)
            hm hb ?_ ?_ ((erase_subset ..).trans hu) adv
          · intro q hq
            obtain ⟨hne,hA⟩ := mem_erase.mp hq
            simp only [change,update_of_ne hne,hs q hA]
          · rw [card_erase_of_mem hp]; have := drop eq; omega
      · obtain ⟨r,er,hr⟩ := ht.step ex
        rw [put_other ex hg,put_other ey hg] at adv
        refine ih _ er hr (y := y.move p) (U := U) ?_ h ?_ ha hu adv
        · rw [moved ex,moved ey,hm]
        · intro q hq
          by_cases e : q = p
          · subst q; rw [moved ex,moved ey]; simp only [update_self,hm]
          · rw [other e,other e,hs q hq]

theorem hidden {b : ℕ} (hb : 0 < b) {y : OpeningPlay S I R V} {f : Name → Pt}
    (h : ∀ a, Sound b (live y i a ∅ ∅) k ∧ Early b (live y i a ∅ ∅) (f a))
    (a t : Name) (eq : a.x = t.x) : f a = f t := by
  let e := Test.standard hb 0
  have hx : (request y e).Bound k := (h a).1.queries [] (.nil _) e
  obtain ⟨l,hl⟩ := budget hx
  have small : (tabs ∅ ∅).card < e.watchers.card := by
    refine lt_of_le_of_lt (card_le_univ _) ?_
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool]
    exact e.enough
  by_contra ne
  exact indistinct (i := i) (charges S) hl rfl (.pair _ _ eq _ _)
    (fun _ _ => rfl) small e.crowd.inside Subset.rfl ((h a).2.dist (h t).2 ne e)

theorem labels {b : ℕ} (hb : 0 < b) {x : OpeningPlay S I R V}
    (hs : Sound b x k) (hx : Mixed b x) :
    ∃ (y : OpeningPlay S I R V) (i : I) (g : Pt → Pt), Varies g ∧
      ∀ a, Sound b (live y i a ∅ ∅) k ∧ Early b (live y i a ∅ ∅) (g a.x) := by
  obtain ⟨_,_,hs,h⟩ := last_split hb hs hx
  obtain ⟨y,i,f,⟨a,t,ne⟩,hf⟩ := packet hb h hs
  have he (r : Name) : f (markName r.x) = f r := hidden hb hf _ _ rfl
  refine ⟨y,i,f ∘ markName,⟨a.x,t.x,?_⟩,fun r => ?_⟩
  · simpa only [comp_apply,he] using ne
  · simpa only [comp_apply,he] using hf r

end TruthMines.Results.CycleLibrary
