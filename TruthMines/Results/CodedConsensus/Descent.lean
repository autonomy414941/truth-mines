module

public import TruthMines.Results.CodedConsensus.Algorithm

/-!
# A potential for solo repairs

At the start of a fresh scan use the distance to the word the reader
would select if undisturbed. Repairing a mismatch strictly decreases
this potential. A switch of words can only shorten the distance.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

noncomputable def choice (c : Config n X) (C : Code n X) (d : Fin n) :=
  c.pick C d c.data

noncomputable def work (c : Config n X) (C : Code n X) (d : Fin n) :=
  gap c.data (C.word (c.choice C d))

variable {d : Fin n} {b : Config n X}

omit [DecidableEq X] in
theorem choice_spec (c : Config n X) (C : Code n X) (d : Fin n) :
    c.choice C d = d ∨ (c.present (c.choice C d) = true ∧ c.work C d ≤ 3*n) := by
  unfold work choice pick Code.target
  split
  · rename_i h
    rcases C.selected d c.data with hd | hs
    · exact .inl hd
    exact .inr ⟨h,hs⟩
  exact .inl rfl

theorem stay (hp : b.present = c.present) (h : gap b.data (C.word (c.choice C d)) ≤ 3*n) :
    b.choice C d = c.choice C d := by
  change b.pick C d b.data = _
  rw [pick,Code.target,C.unique d h,hp]
  rcases c.choice_spec C d with he | ⟨he,_⟩
  · simp [he]
  simp [he]

omit [DecidableEq X] in
theorem same_work (C : Code n X) (d : Fin n) (hd : b.data = c.data)
    (hp : b.present = c.present) : b.work C d = c.work C d := by
  simp only [work,choice,pick,hd,hp]

theorem decrease {x : X} (hp : b.present = c.present)
    (hd : b.data = update c.data x (C.word (c.choice C d) x))
    (hx : c.data x ≠ C.word (c.choice C d) x) :
    b.work C d < c.work C d := by
  have H : gap b.data (C.word (c.choice C d)) < c.work C d := by
    rw [hd]; exact gap_correct hx
  by_cases same : b.choice C d = c.choice C d
  · unfold work; rw [same]; exact H
  have far := lt_of_not_ge (mt (stay hp) same)
  rcases b.choice_spec C d with he | ⟨_,he⟩
  · rcases c.choice_spec C d with h | ⟨_,h⟩
    · exact (same (he.trans h.symm)).elim
    omega
  omega

end Config

end TruthMines.Results.CodedConsensus
