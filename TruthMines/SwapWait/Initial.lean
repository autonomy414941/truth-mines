module

public import TruthMines.SwapWait.Decode
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Initial boxes of proposals
-/

@[expose] public section

namespace TruthMines.SwapWait

open Finset Function
open SetAgreement (Box Chain unitTerm boundary)
open SetAgreement.Space (Ch On pt bind twice cancel cancel_left cancel_right
  pt_bind add_bind zero_bind sum_bind sum_eval bind_bind)

variable {X Y Z : Type}

variable {P A S D W : Type} [Fintype P] [DecidableEq P] [DecidableEq A]
  {k : ℕ}

variable {M : Protocol P A S D W} {i j : P} {U T : View P A S D W}
  {F : Frame X (History P A S D W)} {x : X}

variable [DecidableEq D]

def boxes (M : Protocol P A S D W) : Frame (Box P D) (History P A S D W) where
  dim := Box.dim
  good := Box.full
  view B := {x | ∃ u, (∀ i, u i ∈ B i) ∧ x = M.init u}
  bd B := ∑ a ∈ Box.cuts B, pt (Box.cut B a)
  faces B hb := by
    refine On.sum fun a ha => .atom ⟨hb.cut ha,Box.dim_cut ha,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨u,fun i => ?_,rfl⟩
    have e := hu i
    by_cases h : i = a.1
    · subst i; rw [Box.cut,update_self] at e; exact (mem_erase.mp e).2
    simpa [Box.cut,h] using e
  square B _ := by
    funext f
    simpa only [sum_bind,pt_bind,sum_eval,pt,Pi.zero_apply] using Box.cuts_twice B f
  zero B _ := by
    rw [sum_eval]
    simpa [unitTerm,aug,pt] using Box.cuts_unit B (∅ : Finset ℕ)

theorem sound (M : Protocol P A S D W) : Sound (boxes M) M := by
  intro B hb
  change Box.full B at hb
  choose u hu using (fun i => hb i (mem_univ i))
  refine ⟨⟨M.init u,u,hu,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩; exact .init v
  let I := univ.filter (fun i => 1 < (B i).card)
  have size : I.card ≤ Box.dim B := by
    have he := sum_filter (s := univ) (fun i => 1 < (B i).card) (fun _ => (1 : ℕ))
    rw [sum_const_nat (m := 1) (fun _ _ => rfl),Nat.mul_one] at he
    unfold I Box.dim SetAgreement.weight
    rw [he]
    refine sum_le_sum fun i _ => ?_
    split <;> omega
  refine ⟨I,∅,?_,?_,?_⟩
  · change I.card + (∅ : Finset A).card ≤ 2 * Box.dim B
    rw [card_empty]; omega
  · intro i hi
    have le : ¬ 1 < (B i).card := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have pos := card_pos.mpr (hb i (mem_univ i))
    obtain ⟨d,hd⟩ := card_eq_one.mp (show (B i).card = 1 by omega)
    refine ⟨M.start i d,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact congrArg (M.start i) (mem_singleton.mp (hd ▸ hv i))
  rintro a _ _ ⟨_,_,rfl⟩ _ ⟨_,_,rfl⟩
  rfl

end TruthMines.SwapWait
