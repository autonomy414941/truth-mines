module

public import TruthMines.TwoShot.Location
public import TruthMines.TwoShot.Test

/-!
# Stopping a background computation at its next access to one distinguished object
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {i : K.Id} {p j : P} {n : ℕ}

namespace Call

def Here (i : K.Id) (c : Call P K) : Prop := ∃ a, c = .use i a

noncomputable def query (i : K.Id) (c : Call P K) : Option (K.obj i).Op :=
  if h : c.Here i then some h.choose else none

@[simp] theorem use_here (a : (K.obj i).Op) : (use (P := P) i a).Here i :=
  ⟨a,rfl⟩

@[simp] theorem use_query (a : (K.obj i).Op) : (use (P := P) i a).query i = some a := by
  let h := use_here (P := P) a
  rw [query, dite_eq_left h]
  have e := h.choose_spec
  exact congrArg some (eq_of_heq ((Call.use.inj e).2.symm))

theorem cost_here (a : (K.obj i).Op) : (use (P := P) i a).cost i = 1 := by
  simp [cost]

end Call

namespace Tree

variable {t : Tree P K Bool}

def Gate (i : K.Id) : Tree P K Bool → Prop
  | .done _ => True
  | .ask c _ => c.Here i

noncomputable def choiceAt (i : K.Id) : Tree P K Bool → Option (K.obj i).Op
  | .done _ => none
  | .ask c _ => c.query i

/-- Apply an arbitrary binary label to the second call, or to a pass. -/
noncomputable def stop (i : K.Id) (f : Option (K.obj i).Op → Bool) :
    Tree P K Bool → Tree P K Bool
  | .done _ => .done (f none)
  | .ask c g => if c.Here i then .done (f (c.query i)) else
      .ask c (fun r => (g r).stop i f)

theorem stop_done (h : t.Gate i) (f : Option (K.obj i).Op → Bool) :
    t.stop i f = .done (f (t.choiceAt i)) := by
  cases t with
  | done => rfl
  | ask c g => exact ite_eq_left (show c.Here i from h)

theorem Short.stopAt (ht : t.Short n) (i : K.Id) (f : Option (K.obj i).Op → Bool) :
    (t.stop i f).Short n := by
  induction t generalizing n with
  | done => exact trivial
  | ask c g ih =>
    rw [stop]
    split
    · exact trivial
    · obtain ⟨k,hk,h⟩ := ht
      exact ⟨k,hk,fun r => ih r (h r)⟩

theorem Limit.stopAt {a : K.Id} (ht : t.Limit a n)
    (i : K.Id) (f : Option (K.obj i).Op → Bool) : (t.stop i f).Limit a n := by
  induction t generalizing n with
  | done => exact trivial
  | ask c g ih =>
    rw [stop]
    split
    · exact trivial
    · obtain ⟨k,hk,h⟩ := ht
      exact ⟨k,hk,fun r => ih r (h r)⟩

end Tree

namespace Config

variable {x : Config P K Bool}

noncomputable def pause (x : Config P K Bool) (i : K.Id) (p : P) :=
  if (x.pc p).Gate i then x else x.move p

noncomputable def drive (x : Config P K Bool) (i : K.Id) (l : List P) :=
  l.foldl (fun u => u.pause i) x

noncomputable def crop (x : Config P K Bool) (i : K.Id)
    (f : P → Option (K.obj i).Op → Bool) : Config P K Bool :=
  ⟨x.mem, fun p => (x.pc p).stop i (f p)⟩

variable (x i p) in
theorem pause_crop (f : P → Option (K.obj i).Op → Bool) :
    (x.pause i p).crop i f = (x.crop i f).move p := by
  by_cases h : (x.pc p).Gate i
  · rw [pause,ite_eq_left h,frozen (show (x.crop i f).pc p = _ from Tree.stop_done h (f p))]
  cases e : x.pc p with
  | done => exact (h (by rw [e]; exact trivial)).elim
  | ask c k =>
    rw [pause,ite_eq_right h,moved e]
    rw [e] at h
    have hc : ¬ c.Here i := h
    have he : (x.crop i f).pc p = .ask c fun r => (k r).stop i (f p) := by
      simp only [crop,e,Tree.stop,ite_eq_right hc]
    rw [moved he]
    simp only [crop,Config.mk.injEq,true_and]
    funext j
    by_cases hj : j = p
    · subst j; simp
    · simp [hj]

theorem drive_nil (x : Config P K Bool) (i : K.Id) : x.drive i [] = x := rfl
theorem drive_cons (x : Config P K Bool) (i : K.Id) (p : P) (l : List P) :
    x.drive i (p :: l) = (x.pause i p).drive i l := rfl
theorem drive_append (x : Config P K Bool) (i : K.Id) (l r : List P) :
    x.drive i (l ++ r) = (x.drive i l).drive i r := List.foldl_append

theorem drive_crop (x : Config P K Bool) (i : K.Id)
    (f : P → Option (K.obj i).Op → Bool) (l : List P) :
    (x.drive i l).crop i f = (x.crop i f).run l := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih => rw [run_cons,drive_cons,ih,pause_crop]

theorem pause_other (h : j ≠ p) : (x.pause i p).pc j = x.pc j := by
  unfold pause
  split
  · rfl
  · exact other h

theorem drive_other {l : List P} (h : p ∉ l) : (x.drive i l).pc p = x.pc p := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at h
    rw [drive_cons,ih h.2,pause_other h.1]

theorem drive_gate (h : (x.pc p).Gate i) (l : List P) : (x.drive i l).pc p = x.pc p := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    have e : (x.pause i j).pc p = x.pc p := by
      by_cases hj : j = p
      · subst j; rw [pause, ite_eq_left h]
      · exact pause_other (Ne.symm hj)
    rw [drive_cons,ih (e.symm ▸ h),e]

theorem drive_bound (h : x.Bound n) (i : K.Id) (l : List P) : (x.drive i l).Bound n := by
  induction l generalizing x with
  | nil => exact h
  | cons j l ih =>
    rw [drive_cons]
    apply ih
    rw [pause]
    split
    · exact h
    · exact h.next _

theorem drive_limit (h : (x.pc p).Limit i n) (l : List P) :
    ((x.drive i l).pc p).Limit i n := by
  induction l generalizing x with
  | nil => exact h
  | cons j l ih =>
    rw [drive_cons]
    apply ih
    by_cases hj : j = p
    · subst j; rw [pause]
      split
      · exact h
      · cases e : x.pc p with
        | done => rw [frozen e]; exact h
        | ask => rw [e] at h; rw [moved e]; simp only [update_self]; exact h.tail _
    · rwa [pause_other (Ne.symm hj)]

theorem gate_solo (h : x.Bound n) (p : P) (i : K.Id) :
    ((x.drive i (List.replicate n p)).pc p).Gate i := by
  let f : P → Option (K.obj i).Op → Bool := fun _ _ => false
  obtain ⟨d,h'⟩ := solo (x.crop i f) p ((h p).stopAt i (f p))
  rw [← drive_crop] at h'
  simp only [crop] at h'
  cases e : (x.drive i (List.replicate n p)).pc p with
  | done => exact trivial
  | ask c g =>
    rw [e,Tree.stop] at h'
    split at h'
    · assumption
    · contradiction

end Config

end TruthMines.TwoShot
