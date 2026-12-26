module

public import TruthMines.Results.CycleLibrary.Packet

/-!
# An allowance for the replies which can depend on keys
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def Allowance (S : Set ℕ) (B : Page → Page → ℕ → Prop) : Prop :=
  ∀ ⦃z z' n⦄, B z z' n → ∀ o : Job, ∃ l ≤ n,
    B (act S o z).1 (act S o z').1 l ∧
    ((act S o z).2 ≠ (act S o z').2 → l < n)

def Free (c : Book) (s : Trials) (r : Pt × Hue × Bool) :=
  if r.2.2 then ¬Reserved c (copy r.1 r.2.1) else ¬Spent s r.1 r.2.1

def tabs (c : Book) (s : Trials) := univ.filter (Free c s)

inductive Similar : Page → Page → ℕ → Prop
  | dead : Similar .dead .dead 0
  | pair (a b : Name) (h : a.x = b.x) (c : Book) (s : Trials) :
      Similar (.live a Set.univ c s) (.live b Set.univ c s) (tabs c s).card

theorem charges (S : Set ℕ) : Allowance S Similar := by
  intro z z' m h o
  cases h with
  | dead => exact ⟨0,le_rfl,by rw [act_dead]; exact .dead,fun e => (e rfl).elim⟩
  | pair a b h c s =>
    cases o with
    | mark t =>
      simp only [act,Set.mem_univ,ite_true,failed]
      exact ⟨0,Nat.zero_le _,.dead,fun e => (e rfl).elim⟩
    | reserve r t =>
      by_cases hr : Reserved c r
      · simp only [act,ite_eq_left hr,failed]
        exact ⟨0,Nat.zero_le _,.dead,fun e => (e rfl).elim⟩
      simp only [act,ite_eq_right hr]
      have sub : tabs (insert (r,t) c) s ⊆ tabs c s := by
        rintro ⟨l,j,_|_⟩ hj <;> simp [tabs,Free] at * <;> tauto
      refine ⟨_,card_le_card sub,.pair _ _ h _ _,fun ne => ?_⟩
      cases he : patch r with
      | none => exact (ne (by simp [offer,he,h])).elim
      | some l =>
        obtain ⟨j,rfl⟩ := copy_of_patch he
        apply card_lt_card
        refine ⟨sub,fun hn => ?_⟩
        have := hn (x := (l,j,true)) (by simp [tabs,Free,hr])
        simp [tabs,Free] at this
    | trial l j d k =>
      by_cases hr : Spent s l j
      · simp only [act,ite_eq_left hr,failed]
        exact ⟨0,Nat.zero_le _,.dead,fun e => (e rfl).elim⟩
      simp only [act,ite_eq_right hr]
      have sub : tabs c (insert ((l,j),d,k) s) ⊆ tabs c s := by
        rintro ⟨l',j',_|_⟩ hj <;> simp [tabs,Free] at * <;> tauto
      refine ⟨_,card_le_card sub,.pair _ _ h _ _,fun _ => card_lt_card ⟨sub,fun hn => ?_⟩⟩
      have := hn (x := (l,j,false)) (by simp [tabs,Free,hr])
      simp [tabs,Free] at this

end TruthMines.Results.CycleLibrary
