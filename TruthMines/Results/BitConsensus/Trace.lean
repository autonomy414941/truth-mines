module

public import TruthMines.Results.BitConsensus.Series

/-!
# Facts about a run needed for safety

A replacement carries evidence from repeated identical collects.
Its target is the first position of disagreement with the majority of
the collected bits and one private vote. The vote is either the input
or the most recent return value of a swap.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

def positions (w : Word k) (v : Bool) : Finset (Bit k) :=
  univ.filter (fun x => w x = v)

@[simp] theorem mem_positions {w : Word k} : x ∈ positions w v ↔ w x = v := by
  simp [positions]

structure Trace (k : ℕ) where
  input : Input k
  who : Schedule k
  mem : ℕ → Word k
  writes : ℕ → Bool
  loc : ℕ → Bit k
  value : ℕ → Bool

namespace Trace

variable (E : Trace k)

def old (t : ℕ) := E.mem t (E.loc t)

def Quiet (i : Worker k) (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s < b → E.writes s = true → E.who s ≠ i

def By (P : Finset (Worker k)) (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s < b → E.writes s = true → E.who s ∈ P

def Origin (i : Worker k) (z : Bool) (a t : ℕ) : Prop :=
  (E.Quiet i 0 t ∧ z = E.input i) ∨
  ∃ g, g < a ∧ E.writes g = true ∧ E.who g = i ∧ E.Quiet i (g+1) t ∧ z = E.old g

def Read (w : Word k) (a b : ℕ) : Prop :=
  ∀ x, ∃ t, a ≤ t ∧ t ≤ b ∧ E.mem t x = w x

def Certified (i : Worker k) (z : Bool) (w : Word k) (t : ℕ) : Prop :=
  ∃ a b, E.Origin i z a t ∧ b ≤ t ∧ Series (E.Read w) (rounds k) a b

def Observed (v : Bool) (B : Finset (Bit k)) (a b : ℕ) : Prop :=
  ∀ x ∉ B, ∃ t, a ≤ t ∧ t ≤ b ∧ E.mem t x = v

def All (v : Bool) (B : Finset (Bit k)) (a : ℕ) : Prop :=
  ∀ x ∉ B, E.mem a x = v

/-- All information here will be derived from the individual steps
of the protocol. No simultaneous read of two bits is assumed. -/
structure Law : Prop where
  tick : ∀ t, E.mem (t+1) =
    if E.writes t then update (E.mem t) (E.loc t) (E.value t) else E.mem t
  evidence : ∀ t, E.writes t = true → ∃ z w,
    E.Certified (E.who t) z w t ∧
    k ≤ (positions w (E.value t)).card ∧
    (z ≠ E.value t → k < (positions w (E.value t)).card) ∧
    ∀ x, x < E.loc t → w x = E.value t

variable {E} {P : Finset (Worker k)}

theorem By.sub (h : E.By P a b) (ha : a ≤ s) (hb : t ≤ b) :
    E.By P s t := fun _ h₁ h₂ => h _ (ha.trans h₁) (h₂.trans_le hb)

theorem Origin.quiet (h : E.Origin i z a t) : E.Quiet i a t := by
  intro u hu ht hw
  rcases h with h | ⟨g,hg,_,_,hq,_⟩
  · exact h.1 u (Nat.zero_le _) ht hw
  exact hq u (by omega) ht hw

theorem Origin.later (h : E.Origin i z a t) (ha : a ≤ b) : E.Origin i z b t := by
  rcases h with h | ⟨g,hg,r⟩
  · exact .inl h
  exact .inr ⟨g,hg.trans_le ha,r⟩

theorem Law.next (h : E.Law) (hw : E.writes t = true) :
    E.mem (t+1) (E.loc t) = E.value t := by simp [h.tick,hw]

theorem Law.change (h : E.Law) (hc : E.mem t x ≠ E.mem (t+1) x) :
    E.writes t = true ∧ E.loc t = x ∧ E.mem (t+1) x = E.value t := by
  by_cases hw : E.writes t = true
  · by_cases he : x = E.loc t
    · subst x; exact ⟨hw,rfl,h.next hw⟩
    simp [h.tick,hw,he] at hc
  simp [h.tick,hw] at hc

end Trace

end TruthMines.Results.BitConsensus
