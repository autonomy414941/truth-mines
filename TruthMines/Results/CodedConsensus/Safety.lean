module

public import TruthMines.Results.CodedConsensus.Lock
public import TruthMines.Results.CodedConsensus.Encoding

/-!
# Every return establishes a lock

When the final flag test succeeds the reader's collected word is
within n bits of the bank. Even charging every process as potentially
stale gives the required bound of 2n.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

theorem newly_done (hd : (c.step C a j).pc i = .done v) (hn : c.pc i ≠ .done v) :
    c.pc i = .confirm v ∧ c.dirty i = false ∧ (c.step C a j).data = c.data := by
  by_cases e : i = j
  · subst j
    unfold step at hd ⊢
    split at hd <;> rename_i hp
    · simp [announce,set] at hd
    · simp [notify,set] at hd
    · simp [clear,set] at hd
    · simp [set] at hd
    · split at hd <;> simp [set] at hd
    · rename_i u
      rw [set_self] at hd
      rcases C.plan_cases u (c.pick C (a i) u) with ⟨_,H⟩ | ⟨x,_,H⟩ <;>
        rw [H] at hd <;> contradiction
    · simp [store,set] at hd
    · rw [set_self] at hd
      cases h : c.dirty i with
      | true => simp [h] at hd
      | false =>
        simp [h] at hd
        subst v
        exact ⟨hp,rfl,rfl⟩
    exact (hn hd).elim
  rw [other _ _ _ e] at hd
  exact (hn hd).elim

theorem locked (C : Code n X) (a : Input n) (w : List (Fin n))
    (h : (play C a w).pc i = .done v) : (play C a w).Locked C a v := by
  induction w using List.reverseRecOn with
  | nil => simp [play,init] at h
  | append_singleton w j ih =>
    rw [append] at h ⊢
    have acc := accurate C a w
    by_cases hn : (play C a w).pc i = .done v
    · exact (ih hn).step acc j
    obtain ⟨hp,hf,he⟩ := newly_done h hn
    refine ⟨keep ((announced C a w).confirm i _ hp) _ _ _,?_⟩
    have near := acc.bound hf
    rw [hp,Phase.slip,gap_comm] at near
    rw [he]
    have size : (((play C a w).step C a j).risks C a v).card ≤ n :=
      (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega

end Config

theorem Code.safe (C : Code n X) (hn : 0 < n) : C.protocol.Safe := by
  intro a w
  by_cases h : ∃ i d, (play C a w).pc i = .done d
  · obtain ⟨i,d,hi⟩ := h
    refine ⟨d,?_⟩
    intro u v hw j e he
    rw [returns_iff] at he
    have hh := Config.suffix he v
    rw [← hw] at hh
    exact ⟨(Config.locked _ _ _ hh).unique (Config.locked _ _ _ hi),
      Config.participant _ _ _ (Config.locked _ _ _ he).valid⟩
  refine ⟨⟨0,hn⟩,?_⟩
  intro u v hw j e he
  rw [returns_iff] at he
  exact (h ⟨j,e,hw.symm ▸ Config.suffix he v⟩).elim

end TruthMines.Results.CodedConsensus
