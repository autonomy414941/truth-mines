module

public import TruthMines.TwoShot.Tape

/-!
# Disjoint parts of a protocol on a common tape
-/

@[expose] public section

namespace TruthMines.TwoShot

open Function

open scoped Classical

variable {P : Type} {K : Kit} {D E : Type} {α : Type}

namespace Tree

def Uses (tag : Call P K → Option α) (R : α → Prop) : Tree P K D → Prop
  | .done _ => True
  | .ask c f => (∀ a, tag c = some a → R a) ∧ ∀ r, (f r).Uses tag R

structure Cost (tag : Call P K → Option α) (R : α → Prop)
    (n k : ℕ) (x : Tree P K D) : Prop where
  short : x.Short n
  shots : ∀ i, x.Limit i k
  uses : x.Uses tag R

variable {x : Tree P K D} {tag : Call P K → Option α}
    {R S : α → Prop} {n m k j : ℕ}

theorem Uses.weaken (h : x.Uses tag R) (sub : ∀ a, R a → S a) : x.Uses tag S := by
  induction x with
  | done => exact trivial
  | ask c f ih => exact ⟨fun a e => sub _ (h.1 _ e),fun r => ih r (h.2 _)⟩

theorem Cost.mono (h : Cost tag R n k x) (sub : ∀ a, R a → S a)
    (hn : n ≤ m) (hk : k ≤ j) : Cost tag S m j x :=
  ⟨h.short.mono hn,fun i => (h.shots i).mono hk,h.uses.weaken sub⟩

theorem Cost.ret (d : D) : Cost (P := P) (K := K) tag R n k (.done d) :=
  ⟨trivial,fun _ => trivial,trivial⟩

theorem Cost.ask {c : Call P K} {f : c.Result → Tree P K D}
    (ht : ∀ a, tag c = some a → R a)
    (hc : ∀ i, j + c.cost i ≤ k) (hle : m < n)
    (hf : ∀ r, Cost tag R m j (f r)) : Cost tag R n k (.ask c f) :=
  ⟨⟨m,hle,fun r => (hf r).short⟩,fun i => ⟨j,hc i,fun r => (hf r).shots i⟩,
    ht,fun r => (hf r).uses⟩

theorem Short.bind {g : D → Tree P K E} (h : x.Short n) (hg : ∀ d, (g d).Short m) :
    (x.bind g).Short (n+m) := by
  induction x generalizing n with
  | done d => exact (hg d).mono (by omega)
  | ask c f ih =>
    obtain ⟨a,ha,hf⟩ := h
    exact ⟨a+m,by omega,fun r => ih r (hf r)⟩

theorem Limit.bind {g : D → Tree P K E} {i : K.Id} (h : x.Limit i n)
    (hg : ∀ d, (g d).Limit i m) : (x.bind g).Limit i (n+m) := by
  induction x generalizing n with
  | done d => exact (hg d).mono (by omega)
  | ask c f ih =>
    obtain ⟨a,ha,hf⟩ := h
    exact ⟨a+m,by omega,fun r => ih r (hf r)⟩

theorem Uses.bind {g : D → Tree P K E} (h : x.Uses tag R)
    (hg : ∀ d, (g d).Uses tag R) : (x.bind g).Uses tag R := by
  induction x with
  | done d => exact hg d
  | ask c f ih => exact ⟨h.1,fun r => ih r (h.2 _)⟩

theorem Cost.bind {g : D → Tree P K E} (h : Cost tag R n k x)
    (hg : ∀ d, Cost tag S m j (g d)) :
    Cost tag (fun a => R a ∨ S a) (n+m) (k+j) (x.bind g) :=
  ⟨h.short.bind (fun d => (hg d).short),fun i => (h.shots i).bind (fun d => (hg d).shots i),
   (h.uses.weaken (S := fun a => R a ∨ S a) (fun _ => Or.inl)).bind
      (fun d => (hg d).uses.weaken (fun _ => Or.inr))⟩

end Tree

namespace Tape

variable {L : Tape P K} {p : P} {x : Tree P K D} {a b : ℕ} {d : D}
  {tag : Call P K → Option α} {R S : α → Prop}

/-- This interval contains all of the process's events carrying these tags. -/
def Own (L : Tape P K) (p : P) (tag : Call P K → Option α) (R : α → Prop)
    (a b : ℕ) : Prop :=
  ∀ t c, L.At p t c → ∀ j, tag c = some j → R j → a ≤ t ∧ t < b

theorem Did.uses (h : L.Did p x a b d) (hu : x.Uses tag R)
    {t : ℕ} {c : Call P K} (ht : L.At p t c) (hl : a ≤ t) (hr : t < b)
    {j : α} (e : tag c = some j) : R j := by
  induction h with
  | done _ _ h => exact (h t hl hr c ht).elim
  | @ask a b s u f d h' hs q _ ih =>
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · exact (q _ hl hlt _ ht).elim
    · obtain rfl : c = u := (Prod.mk.inj (Option.some.inj (ht.2.symm.trans hs.2))).2
      exact hu.1 _ e
    · exact ih (hu.2 _) hgt hr

structure Part (L : Tape P K) (p : P) (tag : Call P K → Option α) (R : α → Prop)
    (x : Tree P K D) (a b : ℕ) (d : D) : Prop where
  did : L.Did p x a b d
  own : L.Own p tag R a b

theorem Part.split {g : D → Tree P K E} {e : E}
    (h : L.Part p tag (fun j => R j ∨ S j) (x.bind g) a b e)
    (hx : x.Uses tag R) (hg : ∀ d, (g d).Uses tag S)
    (disj : ∀ j, R j → S j → False) :
    ∃ d k, L.Part p tag R x a k d ∧ L.Part p tag S (g d) k b e := by
  obtain ⟨d,k,h₁,h₂⟩ := h.did.split
  refine ⟨d,k,⟨h₁,?_⟩,h₂,?_⟩
  · intro t c ht j e hr
    obtain ⟨hl,hu⟩ := h.own t c ht j e (.inl hr)
    refine ⟨hl,lt_of_not_ge fun hk => ?_⟩
    exact disj j hr (h₂.uses (hg d) ht hk hu e)
  · intro t c ht j e hs
    obtain ⟨hl,hu⟩ := h.own t c ht j e (.inr hs)
    refine ⟨le_of_not_gt fun hk => ?_,hu⟩
    exact disj j (h₁.uses hx ht hl hk e) hs

theorem At.unique {t : ℕ} {q : P} {c d : Call P K}
    (h : L.At p t c) (h' : L.At q t d) : p = q ∧ c = d :=
  Prod.mk.inj (Option.some.inj (h.2.symm.trans h'.2))

end Tape

end TruthMines.TwoShot
