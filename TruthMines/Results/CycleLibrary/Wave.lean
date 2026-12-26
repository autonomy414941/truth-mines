module

public import TruthMines.Results.CycleLibrary.Matching

/-!
# Following a common execution to the first reservations
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V D : Type} {S : Set ℕ} {x y : Run Reader S I R V D} {i : I} {p q : Reader}
  {A : Finset Reader} {H : Pt → Run Reader S I R V D → Prop} {s : Trials} {k w : Keys}
  {m : ℕ}

/-- The observation to preserve can change between stages of the test. -/
structure Contrast (A : Finset Reader) (H : Pt → Run Reader S I R V D → Prop) : Prop where
  step : ∀ l x, H l x → ∀ p ∈ A, H l (x.move p)
  apart : ∃ l v, ∀ x y, H l x → H v y → x.mem = y.mem →
    ∀ p q : Reader, (∀ j, j ≠ p → j ≠ q → x.pc j = y.pc j) → False

structure Wave (H : Pt → Run Reader S I R V D → Prop) (x : Run Reader S I R V D)
    (i : I) (s : Trials) (k : Keys) : Prop where
  dead : get x i = .dead
  blank : Blank s k
  has : ∀ l w, Agrees s k w → H l (live x i ⟨l,w⟩ ∅ s)

def Poised (x : Run Reader S I R V D) (i : I) (p : Reader) :=
  ∃ r t f, x.pc p = .ask (.use i (.job (.reserve r t))) f

theorem Wave.step (h : Wave H x i s k) (hc : Contrast A H) (hp : p ∈ A)
    {o : Request Reader S I R V} {f : o.Result → Words Reader S I R V D}
    (he : x.pc p = .ask o f) (hn : ¬Poised x i p) :
    ∃ s' k', Wave H (x.move p) i s' k' := by
  have hd : put x i .dead = x := h.dead ▸ put_get x i
  have hs (l w) (ha : Agrees s k w) :=
    hc.step _ _ (h.has l w ha) p hp
  by_cases touch : Touch i o
  · obtain ⟨o,rfl⟩ := touch
    have kill (e : ∀ b, act S o (.live b Set.univ ∅ s) = failed) : False := by
      obtain ⟨l,v,hv⟩ := hc.apart
      have hh (u) : H u (put (change x p (f (0,false,∅))) i .dead) := by
        have := hs u k (agrees _ _)
        rw [live,put_moved he,e] at this; exact this
      exact hv _ _ (hh l) (hh v) rfl p p (fun _ _ _ => rfl)
    cases o with
    | mark => exact (kill (by simp [act])).elim
    | reserve => exact (hn ⟨_,_,_,he⟩).elim
    | trial a j d g =>
      by_cases hj : Spent s a j
      · exact (kill (by simp [act,hj])).elim
      obtain ⟨k',eq,hb,hw⟩ := wrong (h.blank a) j d g
      have e := put_moved he .dead
      rw [hd] at e
      rw [e,act_dead]
      refine ⟨add s a j d g,k',get_put ..,?_,?_⟩
      · intro r
        by_cases er : r = a
        · subst r; exact hb
        · exact (h.blank r).elsewhere er (eq r er)
      · intro l w ha
        have := hs l w (hw w ha).1
        rw [live,put_moved he] at this
        simp only [act,ite_eq_right hj,(hw w ha).2] at this
        rw [live,put_put]; exact this
  · have e := put_other he touch .dead
    rw [hd] at e
    refine ⟨s,k,?_,h.blank,fun l w ha => ?_⟩
    · exact (congrArg (fun y => get y i) e).trans (get_put ..)
    · have := hs l w ha
      rw [live,put_other he touch] at this; exact this

def Stopped (x : Run Reader S I R V D) (A : Finset Reader) :=
  ∃ p ∈ A, ∃ d, x.pc p = .done d

theorem Wave.drive (h : Wave H x i s k) (hc : Contrast A H) (hx : x.Bound m) :
    ∃ y s' k', Wave H y i s' k' ∧ y.Bound m ∧
      (Stopped y A ∨ ∀ p ∈ A, Poised y i p) := by
  obtain ⟨j,hj⟩ := budget hx
  induction j using Nat.strong_induction_on generalizing x s k with
  | h j ih =>
    by_cases stop : Stopped x A
    · exact ⟨_,_,_,h,hx,.inl stop⟩
    by_cases ready : ∀ p ∈ A, Poised x i p
    · exact ⟨_,_,_,h,hx,.inr ready⟩
    push Not at ready
    obtain ⟨p,hp,hn⟩ := ready
    cases ex : x.pc p with
    | done => exact (stop ⟨p,hp,_,ex⟩).elim
    | ask =>
      obtain ⟨_,_,ht⟩ := h.step hc hp ex hn
      obtain ⟨l,hl,hb⟩ := hj.step ex
      exact ih _ hl ht (hx.next _) hb

end TruthMines.Results.CycleLibrary
