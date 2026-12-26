module

public import TruthMines.Results.TwoShot.Play

/-!
# Assembling the complete execution of the contest
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

structure Session (L : Log P T) (A : Atlas P T) (dec : Decode P T)
    (a b : P → ℕ) (out : P → Bool) where
  r : Replies P T
  q : Queries P T
  v : P → Option T.Reply
  f : P → ℕ
  i : P → ℕ
  j : P → ℕ
  s : P → ℕ
  e : P → ℕ
  need : P → P → Prop
  t : P → ℕ
  u : P → ℕ
  trace : ∀ p, Trace L A dec p (a p) (b p) (out p) (r p) (q p) (v p)
    (f p) (i p) (j p) (s p) (e p)
  covered : ∀ p k z, L.At p k (.use () z) → k = f p ∨ k = s p
  posted : Released L A r q need i j t u

variable {A : Atlas P T} {dec : Decode P T} {out : P → Bool}

theorem session_of_play [Fintype P] (hL : Start L)
    (h : All L (playTags A.actors) (play A dec) a b out) : Nonempty (Session L A dec a b out) := by
  choose r q v f i j s e tr using fun p => play_trace (h.run p trivial)
  have hc : All L (planTags A.actors) (fun p => plan A p (r p)) i j q := by
    refine ⟨fun p _ => (tr p).middle,?_⟩
    intro p k c hk z hz hp
    obtain ⟨_,g,l⟩ := h.cover _ _ _ hk z hz (.inr (.inl hp))
    rcases (tr p).cover k c hk g l _ hz with hh | ⟨rfl,_⟩
    · exact ⟨trivial,hh.1,hh.2.1⟩
    · exact (no_object _ hp).elim
  obtain ⟨need,t,u,post⟩ := plan_spec hL hc
  refine ⟨r,q,v,f,i,j,s,e,need,t,u,tr,?_,post⟩
  intro p k z hk
  obtain ⟨_,g,l⟩ := h.cover _ _ _ hk .object rfl (.inl rfl)
  rcases (tr p).cover k _ hk g l .object rfl with hh | hh
  · exact (no_object _ hh.2.2).elim
  · exact hh.2

namespace Session
variable (E : Session L A dec a b out)

theorem timing (p : P) :
    a p ≤ E.f p ∧ E.f p < E.t p ∧ E.t p < E.u p ∧ E.u p < E.s p ∧
      E.s p < E.e p ∧ E.e p < L.len := by
  have := (E.trace p).times
  have := E.posted.times p
  omega

theorem distinct (p q : P) : E.f p ≠ E.s q := by
  intro he
  have hp := (E.trace p).one
  rw [he] at hp
  obtain rfl : p = q := (hp.unique (E.trace q).two).1
  have := E.timing p
  omega

theorem f_inj : Injective E.f := by
  intro p q he
  have hp := (E.trace p).one
  rw [he] at hp
  exact (hp.unique (E.trace q).one).1

theorem s_inj : Injective E.s := by
  intro p q he
  have hp := (E.trace p).two
  rw [he] at hp
  exact (hp.unique (E.trace q).two).1

end Session

def earlier (f : P → ℕ) (k : ℕ) : Set P := {p | f p < k}

theorem advance {f : P → ℕ} {k : ℕ} (h : ∀ p, f p ≠ k) : earlier f (k+1) = earlier f k := by
  ext p
  have := h p
  simp only [earlier,Set.mem_ofPred_eq]
  omega

theorem extend_earlier {f : P → ℕ} (h : Injective f) (p : P) :
    earlier f (f p + 1) = insert p (earlier f (f p)) := by
  ext i
  simp only [earlier,Set.mem_insert_iff,Set.mem_ofPred_eq]
  rw [← h.eq_iff (a := i) (b := p)]
  omega

end Wire

end TruthMines.Results.TwoShot
