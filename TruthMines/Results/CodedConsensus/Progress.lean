module

public import TruthMines.Results.CodedConsensus.Solo
public import TruthMines.Results.CodedConsensus.Encoding

/-!
# Solo termination from an arbitrary interrupted phase
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

theorem finish_store (C : Code n X) (a : Input n) {x : X} (hp : c.pc i = .store v x) :
    c.Finishes C a i := by
  apply before
  simp only [step,hp]
  exact restart _ _ (js := univ.toList) (by simp [store,set])

theorem finish_confirm (C : Code n X) (a : Input n) (hp : c.pc i = .confirm v) :
    c.Finishes C a i := by
  apply before
  simp only [step,hp]
  split
  · exact restart _ _ (set_self ..)
  exact done (set_self ..)

theorem finish_consult (C : Code n X) (a : Input n) {u : Bits X} (hp : c.pc i = .consult u) :
    c.Finishes C a i := by
  apply before
  simp only [step,hp]
  rcases C.plan_cases u (c.pick C (a i) u) with ⟨_,he⟩ | ⟨x,_,he⟩
  · rw [he]; exact finish_confirm _ _ (set_self ..)
  rw [he]; exact finish_store _ _ (set_self ..)

theorem finish (c : Config n X) (C : Code n X) (a : Input n) (i : Fin n) :
    c.Finishes C a i := by
  cases h : c.pc i with
  | start =>
    apply before
    simp only [step,h]
    exact restart _ _ (js := []) (by simp [announce,set])
  | notify js => exact restart C a h
  | scan xs u =>
    apply read_all h
    intro b _ _ _ hb
    apply before
    simp only [step,hb]
    split
    · exact restart _ _ (set_self ..)
    exact finish_consult _ _ (set_self ..)
  | consult u => exact finish_consult _ _ h
  | store d x => exact finish_store _ _ h
  | confirm d => exact finish_confirm _ _ h
  | done d => exact done h

end Config

theorem Code.progress (C : Code n X) : C.protocol.ObstructionFree := by
  intro a w i
  obtain ⟨t,d,h⟩ := (play C a w).finish C a i
  refine ⟨t,d,?_⟩
  rw [returns_iff,play,List.foldl_append]
  exact h

end TruthMines.Results.CodedConsensus
