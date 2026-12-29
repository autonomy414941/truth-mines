module

public import TruthMines.Results.CodedConsensus.Algorithm

/-!
# Correspondence with ordinary one-bit operations
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

omit [Fintype X] in
theorem data_write (c : Config n X) (x : X) (b : Bool) :
    update c.encode.mem (dataAt x) b =
      Sum.elim (update c.data x b) (Sum.elim c.present c.dirty) := by
  funext z
  rw [update_apply]
  rcases z with y | (d | i)
  · by_cases h : y = x <;> simp [encode,dataAt,h]
  · simp [encode,dataAt]
  simp [encode,dataAt]

omit [Fintype X] in
theorem present_write (c : Config n X) (d : Fin n) (b : Bool) :
    update c.encode.mem (presentAt d) b =
      Sum.elim c.data (Sum.elim (update c.present d b) c.dirty) := by
  funext z
  rcases z with x | (e | j)
  · rw [update_of_ne (by intro h; cases h)]; rfl
  · by_cases h : e = d
    · subst e; unfold presentAt; rw [update_self]; symm; apply update_self
    rw [update_of_ne (by intro he; cases he; exact h rfl)]
    exact (update_of_ne h _ _).symm
  · rw [update_of_ne (by intro h; cases h)]; rfl

omit [Fintype X] in
theorem dirty_write (c : Config n X) (i : Fin n) (b : Bool) :
    update c.encode.mem (dirtyAt i) b =
      Sum.elim c.data (Sum.elim c.present (update c.dirty i b)) := by
  funext z
  rcases z with x | (d | j)
  · rw [update_of_ne (by intro h; cases h)]; rfl
  · rw [update_of_ne (by intro h; cases h)]; rfl
  · by_cases h : j = i
    · subst j; unfold dirtyAt; rw [update_self]; symm; apply update_self
    rw [update_of_ne (by intro he; cases he; exact h rfl)]
    exact (update_of_ne h _ _).symm

theorem step_encode (c : Config n X) (C : Code n X) (a : Input n) (i : Fin n) :
    C.protocol.step a c.encode i = (c.step C a i).encode := by
  have hp : c.encode.pc = c.pc := rfl
  unfold step
  split <;> rename_i h <;>
    simp only [Protocol.step,hp,Code.protocol,h,data_write,present_write,dirty_write] <;> rfl

end Config

theorem run_encode (C : Code n X) (a : Input n) (w : List (Fin n)) :
    C.protocol.run a w = (play C a w).encode := by
  induction w using List.reverseRecOn with
  | nil =>
    simp only [Protocol.run,play,List.foldl_nil,Config.encode,Config.init,Code.protocol]
    congr 1
    funext x
    rcases x with _ | (_ | _) <;> rfl
  | append_singleton w i ih =>
    rw [append,← Config.step_encode,← ih]
    simp [Protocol.run,List.foldl_append]

theorem returns_iff (C : Code n X) (a : Input n) (w : List (Fin n)) (i v : Fin n) :
    C.protocol.Returns a w i v ↔ (play C a w).pc i = .done v := by
  rw [Protocol.Returns,run_encode]
  change C.protocol.next i _ ((play C a w).pc i) = .done v ↔ _
  cases (play C a w).pc i <;> simp [Code.protocol] <;> split <;> simp_all

end TruthMines.Results.CodedConsensus
