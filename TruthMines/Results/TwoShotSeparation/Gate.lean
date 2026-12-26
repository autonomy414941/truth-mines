module

public import TruthMines.Results.TwoShotSeparation.Sides

/-!
# The first mark determines the response to every probe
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

def Spoiled (k : ℕ) := ∃ i ∈ c :: l, E.s i < k ∧ E.side i = false

def Holds (w : P) (k : ℕ) : Stage → Prop
  | .empty => ∀ i ∈ c :: l, k ≤ E.f i
  | .one t => t = team c w ∧ ∀ i ∈ c :: l, E.f i < k → i = w
  | .two t h => t = team c w ∧ (∃ i j, ∀ r ∈ c :: l, E.f r < k → r = i ∨ r = j) ∧
      (h = true → E.Spoiled k)
  | .many t => t = team c w

variable {E} {w : P} {x : Stage}

theorem Holds.mark (h : E.Holds w (E.f p) x) (hw : w ∈ c :: l)
    (first : ∀ q ∈ c :: l, E.f w ≤ E.f q) (hp : p ∈ c :: l) :
    E.Holds w (E.f p + 1) (gateStep (.mark (team c p)) x).1 := by
  cases x with
  | empty =>
    have e := E.unique_mark hp hw (le_antisymm (h w hw) (first p hp))
    refine ⟨congrArg (team c) e,?_⟩
    intro q hq hq'
    exact (E.unique_mark hq hp (le_antisymm (by omega) (h q hq))).trans e
  | one =>
    refine ⟨h.1,⟨w,p,?_⟩,by simp⟩
    intro q hq hq'
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq') with d | d
    · exact .inl (h.2 q hq d)
    · exact .inr (E.unique_mark hq hp d)
  | two => exact h.1
  | many => exact h

theorem Holds.more (h : E.Holds w k x) (hn : ∀ i ∈ c :: l, E.f i ≠ k) :
    E.Holds w (k+1) x := by
  have prev (i : P) (hi : i ∈ c :: l) (ht : E.f i < k+1) : E.f i < k :=
    lt_of_le_of_ne (Nat.le_of_lt_succ ht) (hn i hi)
  cases x with
  | empty =>
    intro i hi
    have := hn i hi
    have := h i hi
    omega
  | one =>
    exact ⟨h.1,fun i hi ht => h.2 i hi (prev i hi ht)⟩
  | two =>
    obtain ⟨t,⟨i,j,hij⟩,hs⟩ := h
    refine ⟨t,⟨i,j,fun r hr ht => hij r hr (prev r hr ht)⟩,?_⟩
    intro hh
    obtain ⟨p,hp,ht,he⟩ := hs hh
    exact ⟨p,hp,by omega,he⟩
  | many => exact h

theorem Holds.probe (h : E.Holds w (E.s p) x) (hp : p ∈ c :: l) :
    E.Holds w (E.s p + 1) (gateStep (.probe (E.side p)) x).1 := by
  have H := h.more (fun _ hi => E.apart hi hp)
  cases x with
  | empty | one | many => exact H
  | two t he =>
    cases hs : E.side p with
    | true => exact H
    | false => exact ⟨H.1,H.2.1,fun _ => ⟨p,hp,by omega,hs⟩⟩

theorem invariant (E : Layer L c l a b v out) (st : Start L) (hw : w ∈ c :: l)
    (first : ∀ q ∈ c :: l, E.f w ≤ E.f q) (hk : k ≤ L.len) :
    E.Holds w k (stage L c k) := by
  induction k with
  | zero =>
    rw [st.1]
    exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    specialize ih (by omega)
    by_cases h : ∃ p z, L.At p k (act c z)
    · obtain ⟨p,z,he⟩ := h
      rw [act_step he]
      obtain ⟨hp,hh⟩ := E.action he
      rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.mark hw first hp
      · exact ih.probe hp
    · have eq : stage L c (k+1) = stage L c k := unchanged (Sum.inl c) hk
        (fun p z ht => h ⟨p,z,ht⟩)
      rw [eq]
      exact ih.more (fun i hi he => h ⟨i,_,he ▸ (E.tr i hi).mark⟩)

theorem Holds.correct (h : E.Holds w (E.s p) x) (st : Start L)
    (hc : c ∉ l) (hp : p ∈ c :: l) : (gateStep (.probe (E.side p)) x).2 = team c w := by
  have hf := (E.before hp).2.1
  cases x with
  | empty => exact (hf.not_ge (h p hp)).elim
  | one t =>
    have ep := h.2 p hp hf
    exact (E.alone st hc hp (fun i hi he => (h.2 i hi he).trans ep.symm)).trans
      (congrArg (team c) ep)
  | many => exact h
  | two t he =>
    obtain ⟨ht,⟨i,j,few⟩,hs⟩ := h
    cases side : E.side p with
    | false => exact ht
    | true =>
      cases he with
      | false => exact ht
      | true =>
        obtain ⟨q,hq,hq',hf⟩ := hs rfl
        exact (E.no_spoil st hc hp hq side hf hq' few).elim

end Layer

end Bank

end TruthMines.Results.TwoShotSeparation
