module

public import TruthMines.Results.CodedConsensus.Descent

/-!
# Uninterrupted rounds

Notifications drain in list order. A fresh solo scan reads the exact
word, and its own flag stays clear up to the confirmation or repair.
-/

@[expose] public section

namespace TruthMines.Results.CodedConsensus

open Finset Function

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]

variable {C : Code n X} {a : Input n} {c : Config n X} {i j v : Fin n}

namespace Config

def Finishes (c : Config n X) (C : Code n X) (a : Input n) (i : Fin n) : Prop :=
  ∃ (t : ℕ) (d : Fin n),
    ((List.replicate t i).foldl (fun b j => b.step C a j) c).pc i = .done d

theorem done (h : c.pc i = .done v) : c.Finishes C a i :=
  ⟨0,v,h⟩

theorem before (h : (c.step C a i).Finishes C a i) : c.Finishes C a i := by
  obtain ⟨t,d,hd⟩ := h
  exact ⟨t+1,d,by simpa [List.replicate_succ] using hd⟩

variable {xs : List X} {u : Bits X} {js : List (Fin n)}

theorem send_all (h : c.pc i = .notify js)
    (after : ∀ b : Config n X, b.data = c.data → b.present = c.present →
      b.pc i = .notify [] → b.Finishes C a i) : c.Finishes C a i := by
  induction js generalizing c with
  | nil => exact after c rfl rfl h
  | cons j js ih =>
    apply before
    rw [step,h]
    exact ih (by simp [notify,set]) after

/-- Buffer at the end of the remaining solo reads. -/
def collect (m : Bits X) (u : Bits X) (xs : List X) : Bits X :=
  fun x => if x ∈ xs then m x else u x

omit [Fintype X] in
theorem collect_cons (m u : Bits X) (x : X) (xs : List X) :
    collect m (update u x (m x)) xs = collect m u (x :: xs) := by
  funext y
  by_cases h : y = x <;> simp [collect,h]

theorem read_all (h : c.pc i = .scan xs u)
    (after : ∀ b : Config n X, b.data = c.data → b.present = c.present →
      b.dirty i = c.dirty i → b.pc i = .scan [] (collect c.data u xs) →
      b.Finishes C a i) : c.Finishes C a i := by
  induction xs generalizing c u with
  | nil =>
    apply after c rfl rfl rfl
    simpa [collect]
  | cons x xs ih =>
    apply before
    rw [step,h]
    apply ih (set_self ..)
    intro b hd hp hf hb
    apply after b hd hp hf
    rw [← collect_cons c.data u x xs]
    exact hb

theorem one_round (h : c.pc i = .notify [])
    (later : ∀ b : Config n X, b.work C (a i) < c.work C (a i) →
      ∀ l, b.pc i = .notify l → b.Finishes C a i) : c.Finishes C a i := by
  apply before
  rw [step,h]
  apply read_all (xs := univ.toList) (u := fun _ => false) (by simp [clear,set])
  intro b hd hp hf hb
  have clean : b.dirty i = false := by simpa [clear] using hf
  have eq : collect (c.clear i).data (fun _ => false) univ.toList = b.data := by
    funext x; simp [collect,hd]
  rw [eq] at hb
  apply before
  simp [step,hb,clean]
  apply before
  rw [step,set_self]
  let e := b.choice C (a i)
  let p := b.set i (.consult b.data)
  change (p.set i (C.plan b.data e)).Finishes C a i
  rcases C.plan_cases b.data e with ⟨_,he⟩ | ⟨x,hx,he⟩
  · rw [he]
    apply before
    rw [step,set_self]
    apply done (v := e)
    simp [p,set,clean]
  rw [he]
  apply before
  rw [step,set_self]
  refine later _ ?_ univ.toList (by simp [store,set])
  rw [← same_work C (a i) (b := b) (c := c) hd hp]
  exact decrease rfl rfl hx

theorem restart (C : Code n X) (a : Input n) (h : c.pc i = .notify js) :
    c.Finishes C a i := by
  induction he : c.work C (a i) using Nat.strong_induction_on generalizing c js with
  | h k ih =>
    apply send_all h
    intro b hd hp hb
    apply one_round hb
    intro d lt ls hh
    rw [same_work C (a i) hd hp,he] at lt
    exact ih _ lt hh rfl

end Config

end TruthMines.Results.CodedConsensus
