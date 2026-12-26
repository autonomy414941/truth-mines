module

public import TruthMines.Results.TwoShotSeparation.Events

/-!
# Single-step effects on the bank
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c p i j : P} {l : List P} {a b k : ℕ} {d : Bool}

theorem act_step {z : Op} (h : L.At p k (act c z)) :
    stage L c (k+1) = (gateStep z (stage L c k)).1 := by
  unfold stage
  rw [L.step k h.1,h.2]
  exact update_self _ _ _

theorem vote_step (h : L.At p k (vote c i d)) :
    slot L c i (k+1) = (pairStep d (slot L c i k)).1 := by
  unfold slot
  rw [L.step k h.1,h.2]
  exact update_self _ _ _

theorem unchanged (j : Id P) (hk : k < L.len) (h : ∀ p z, ¬L.At p k (.use j z)) :
    (L.mem (k+1)).cells j = (L.mem k).cells j := by
  rw [L.step k hk]
  cases he : L.evt k with
  | none => rfl
  | some e =>
    obtain ⟨p,x⟩ := e
    cases x with
    | read | write => rfl
    | post => simp [Call.eval]; split <;> rfl
    | use i z =>
      by_cases hj : j = i
      · subst i
        exact (h p z ⟨hk,he⟩).elim
      · simp only [Call.eval]; apply update_of_ne; exact hj

theorem slot_gap (hab : a ≤ b) (hb : b ≤ L.len)
    (h : ∀ k, a ≤ k → k < b → ∀ p z, ¬L.At p k (vote c i z)) :
    slot L c i b = slot L c i a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (unchanged (Sum.inr (c,i)) hb (h b hab (by omega))).trans
      (ih (by omega) fun k g l => h k g (by omega))

theorem stored {t : Bool} (h : L.At p k (put c t d))
    (no : ∀ s q v, L.At q s (put c t v) → v = d)
    (hkb : k < b) (hb : b ≤ L.len) : (L.mem b).regs (c,t) = d := by
  induction b,hkb using Nat.le_induction with
  | base =>
    rw [L.step _ h.1,h.2]
    exact update_self _ _ _
  | succ b _ ih =>
    rw [L.step b hb]
    specialize ih (by omega)
    cases e : L.evt b with
    | none => exact ih
    | some z =>
      obtain ⟨q,x⟩ := z
      cases x with
      | read | use => exact ih
      | post => simp [Call.eval]; split <;> exact ih
      | write u v =>
        by_cases he : (c,t) = u
        · subst u; exact (update_self _ _ _).trans (no _ q v ⟨hb,e⟩)
        · simp only [Call.eval]; refine Eq.trans ?_ ih; apply update_of_ne; exact he

end Bank

end TruthMines.Results.TwoShotSeparation
