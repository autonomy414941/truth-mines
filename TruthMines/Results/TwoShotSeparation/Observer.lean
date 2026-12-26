module

public import TruthMines.Results.TwoShotSeparation.Restrict

/-!
# A single published first reply can already exclude a contest
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type} {T : Object} {x : Contest P T} {f : Rule P T}
    {p q : P} {b : Bool} {s : T.State} {v : T.Reply}

def nextState (x : Contest P T) (p : P) (s : T.State) := (T.run (x.first p) s).1

def returned (x : Contest P T) (p : P) (s : T.State) := (T.run (x.first p) s).2

def View (x : Contest P T) (p : P) (b : Bool) (s : T.State) (v : T.Reply) : Prop :=
  ∃ (F : Set P) (r : Replies P T), p ∈ F ∧ r p = v ∧
    ∀ q z need, x.Hist r q z need b F ∅ s

theorem View.alone (x : Contest P T) (p : P) :
    View x p (x.team p) (nextState x p x.start) (returned x p x.start) :=
  ⟨insert p ∅,fun _ => _,by simp,rfl,fun _ _ _ => .first .nil p (by simp) (fun _ => rfl) rfl⟩

theorem View.late (x : Contest P T) (hne : p ≠ q) :
    View x p (x.team q) (nextState x p (nextState x q x.start))
      (returned x p (nextState x q x.start)) := by
  let r : Replies P T := update (fun _ => returned x q x.start) p
    (returned x p (nextState x q x.start))
  refine ⟨insert p (insert q ∅),r,by simp,by simp [r],?_⟩
  intro _ _ _
  refine .first (.first .nil q (by simp) (fun _ => rfl) ?_) p (by simp [hne]) (by simp) ?_
  · simp [r,hne.symm,returned]
  · simp [r,returned,nextState]

theorem View.early (x : Contest P T) (hne : p ≠ q) :
    View x p (x.team p) (nextState x q (nextState x p x.start))
      (returned x p x.start) := by
  let r : Replies P T := update (fun _ => returned x p x.start) q
    (returned x q (nextState x p x.start))
  refine ⟨insert q (insert p ∅),r,by simp,by simp [r,hne],?_⟩
  intro _ _ _
  refine .first (.first .nil p (by simp) (fun _ => rfl) ?_) q (by simp [hne.symm]) (by simp) ?_
  · simp [r,hne,returned]
  · simp [r,returned,nextState]

theorem View.canSee (h : View x p b s v) (q : Queries P T) (r : Replies P T) (hr : r p = v) :
    x.CanSee {i | i ∈ [p]} r q (Before [p]) p (T.probe s (q p)).2 b := by
  obtain ⟨F,u,hp,he,h⟩ := h
  let z := fun (_ : P) => (T.probe s (q p)).2
  have req (j : P) (hj : Before [p] j p) : j ∈ F := by
    obtain ⟨l,m,e,_⟩ := hj
    have hm : j ∈ [p] := by rw [e]; simp
    rwa [List.mem_singleton.mp hm]
  exact ⟨F,insert p ∅,_,u,q,z,.second (h _ _ _) p hp (by simp) req rfl,
    by simpa using hp,by simp,by simp,by simpa using he.trans hr.symm,fun _ _ => rfl,rfl⟩

theorem distinguish (h : Passes x f) {c : Bool} {s' : T.State} {r : Replies P T}
    (hne : b ≠ c) (hu : View x p b s (r p)) (hv : View x p c s' (r p)) :
    (T.probe s (f.pick [p] r p)).2 ≠ (T.probe s' (f.pick [p] r p)).2 := by
  intro he
  have hh := hu.canSee (f.pick [p] r) r rfl
  rw [he] at hh
  exact hne (h.early [p] (by simp) r p _ b c hh (hv.canSee _ r rfl))

theorem separated (h : Passes x f) (ht : x.team p ≠ x.team q) :
    returned x p x.start ≠ returned x p (nextState x q x.start) ∨
    (nextState x p x.start ≠ nextState x p (nextState x q x.start) ∧
     nextState x q (nextState x p x.start) ≠ nextState x p (nextState x q x.start)) := by
  have hp := ne_of_apply_ne _ ht
  by_cases hr : returned x p x.start = returned x p (nextState x q x.start)
  · right
    have hl := View.late x hp
    rw [← hr] at hl
    have h₁ := distinguish (r := fun _ => returned x p x.start) h ht (View.alone x p) hl
    have h₂ := distinguish (r := fun _ => returned x p x.start) h ht (View.early x hp) hl
    exact ⟨fun e => h₁ (by rw [e]),fun e => h₂ (by rw [e])⟩
  · exact .inl hr

end TruthMines.Results.TwoShotSeparation
