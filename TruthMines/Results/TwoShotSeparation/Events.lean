module

public import TruthMines.Results.TwoShotSeparation.Layer

/-!
# Reading the gate, slot and register events on one level
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c : P} {l : List P} {a b : P → ℕ} {v out : P → Bool}

namespace Layer
variable (E : Layer L c l a b v out) {p q i : P} {k : ℕ}

theorem hit {x : Cmd P} (h : L.At p k x) (ht : tag x = some c) :
    p ∈ c :: l ∧ Hit c p l (v p) (E.side p) (E.g p) (E.f p) (E.u p) (E.s p) k x := by
  obtain ⟨hp,ha,hb⟩ := E.covers p k x h ht
  exact ⟨hp,(E.tr p hp).only k x h ha hb ht⟩

theorem action {z : Op} (h : L.At p k (act c z)) :
    p ∈ c :: l ∧ ((k = E.f p ∧ z = .mark (team c p)) ∨
      (k = E.s p ∧ z = .probe (E.side p))) := by
  obtain ⟨hp,hh⟩ := E.hit h rfl
  refine ⟨hp,?_⟩
  generalize he : act c z = x at hh
  cases hh with
  | pub => contradiction
  | mark => exact .inl ⟨rfl,eq_of_heq (Call.use.inj he).2⟩
  | play => cases (Call.use.inj he).1
  | probe => exact .inr ⟨rfl,eq_of_heq (Call.use.inj he).2⟩

theorem voted {d : Bool} (h : L.At p k (vote c i d)) :
    p ∈ c :: l ∧ i ∈ l ∧ (p = c ∨ p = i) ∧ k = E.u p i ∧ d = team c p := by
  obtain ⟨hp,hh⟩ := E.hit h rfl
  generalize he : vote c i d = x at hh
  cases hh with
  | pub => contradiction
  | mark | probe => cases (Call.use.inj he).1
  | play j hj ht =>
    have e : (c,i) = (c,j) := Sum.inr.inj (Call.use.inj he).1
    obtain rfl : i = j := (Prod.mk.inj e).2
    exact ⟨hp,hj,ht,rfl,eq_of_heq (Call.use.inj he).2⟩

theorem written {d t : Bool} (h : L.At p k (put c t d)) :
    p ∈ c :: l ∧ k = E.g p ∧ t = team c p ∧ d = v p := by
  obtain ⟨hp,hh⟩ := E.hit h rfl
  generalize he : put c t d = x at hh
  cases hh with
  | pub => exact ⟨hp,rfl,(Prod.mk.inj (Call.write.inj he).1).2,(Call.write.inj he).2⟩
  | _ => contradiction

theorem before (hp : p ∈ c :: l) : E.g p < E.f p ∧ E.f p < E.s p ∧ E.s p < E.e p ∧
    E.e p < L.len := by
  have := (E.tr p hp).times
  omega

theorem unique_mark (hp : p ∈ c :: l) (hq : q ∈ c :: l) (he : E.f p = E.f q) : p = q := by
  have h := (E.tr p hp).mark
  rw [he] at h
  exact (h.unique (E.tr q hq).mark).1

theorem apart (hp : p ∈ c :: l) (hq : q ∈ c :: l) : E.f p ≠ E.s q := by
  intro he
  have h := (E.tr p hp).mark
  rw [he] at h
  obtain rfl : p = q := (h.unique (E.tr q hq).probe).1
  exact (E.before hp).2.1.ne he

end Layer

end Bank

end TruthMines.Results.TwoShotSeparation
