module

public import TruthMines.Results.Nonrobust.Local

/-!
# Two possible starts with too few informative replies
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

variable {K : Kind} {I R V : Type} {x y : Run K I R V} {i j : I} {p q : Actor}
  {n : ℕ} {a b : Actor} {m s : Marks} {c : Book}
variable {A : Finset Actor} {z z' : State}

/-- A simulation invariant with a decreasing allowance for unequal replies. -/
def Budgeted (K : Kind) (B : State → State → ℕ → Prop) : Prop :=
  ∀ ⦃z z' n⦄, B z z' n → ∀ o : Op, ∃ l ≤ n,
    B (applyOp K o z).1 (applyOp K o z').1 l ∧
    ((applyOp K o z).2 ≠ (applyOp K o z').2 → l < n)

theorem silent {B : State → State → ℕ → Prop} (inv : Budgeted K B)
    {k : ℕ} (ht : Fuel x k) (hm : x.mem = y.mem) (h : B z z' n)
    (hs : ∀ p ∈ A, x.pc p = y.pc p) (ha : n < A.card) :
    ¬Apart (put x i z) (put y i z') := by
  induction k using Nat.strong_induction_on generalizing x y A z z' n with
  | h k ih =>
    intro bad
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le n).trans_lt ha)
    have matchp := hs p hp
    cases ex : x.pc p with
    | done d =>
      exact bad d ⟨[],p,ex⟩ ⟨[],p,matchp.symm.trans ex⟩
    | ask g f =>
      have ey := matchp.symm.trans ex
      obtain ⟨m,hmk,ht'⟩ := ht.step ex
      have adv := bad.next p p
      by_cases hg : g.Here i
      · obtain ⟨o,rfl⟩ := hg
        obtain ⟨l,hl,hb,drop⟩ := inv h o
        rw [put_moved ex,put_moved ey] at adv
        let X := {x with pc := update x.pc p (f (applyOp K o z).2)}
        let Y := {y with pc := update y.pc p (f (applyOp K o z').2)}
        obtain ⟨r,er,hr⟩ := ht
        have hpp := hr p
        rw [ex] at hpp
        obtain ⟨v,hv,tail⟩ := hpp
        let r' := update r p v
        have smaller : ∑ q, r' q < k := by
          rw [← er]
          apply sum_lt_sum
          · intro q _
            by_cases e : q = p
            · subst q; simpa [r'] using hv.le
            · exact le_of_eq (update_of_ne e _ _)
          · exact ⟨p,mem_univ _,by simpa [r'] using hv⟩
        have fuelX : Fuel X (∑ q, r' q) := by
          refine ⟨r',rfl,fun q => ?_⟩
          by_cases e : q = p
          · subst q; simpa only [X,r',update_self] using tail (applyOp K o z).2
          · simpa only [X,r',update_of_ne e] using hr q
        by_cases eq : (applyOp K o z).2 = (applyOp K o z').2
        · refine ih _ smaller (y := Y) fuelX hm hb (A := A) ?_ (hl.trans_lt ha) adv
          intro q hq
          by_cases e : q = p
          · subst q; simp only [X,Y,update_self,eq]
          · simp only [X,Y,update_of_ne e,hs q hq]
        · refine ih _ smaller (y := Y) fuelX hm hb (A := A.erase p) ?_ ?_ adv
          · intro q hq
            obtain ⟨hne,hA⟩ := mem_erase.mp hq
            simp only [X,Y,update_of_ne hne,hs q hA]
          · rw [card_erase_of_mem hp]; have := drop eq; omega
      · rw [put_other ex hg,put_other ey hg] at adv
        refine ih _ hmk (y := y.move p) ht' ?_ h (A := A) ?_ ha adv
        · rw [moved ex,moved ey,hm]
        · intro q hq
          by_cases e : q = p
          · subst q; rw [moved ex,moved ey]; simp only [update_self,hm]
          · rw [other e,other e,hs q hq]

theorem silent_all {B : State → State → ℕ → Prop} (inv : Budgeted K B) {k : ℕ}
    (ht : x.Bound k) (h : B z z' n) (ha : n < Fintype.card Actor) :
    ¬Apart (put x i z) (put x i z') := by
  obtain ⟨_,hf⟩ := fuel ht
  exact silent inv hf rfl h (A := univ) (fun _ _ => rfl) (by rwa [card_univ])

end TruthMines.Results.Nonrobust
