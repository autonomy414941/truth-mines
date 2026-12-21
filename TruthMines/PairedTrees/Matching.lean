module

public import TruthMines.PairedTrees.Links

/-! Finite matchings. A configuration is an ordinary family of bijections
between opposite port classes, encoded by a single table. Missing entries
are fixed so that each family of bijections occurs exactly once. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

variable {T A X : Type} {P : T → Type} [Fintype A]
    {a : Model A P} {τ : X → A}

structure Valid (a : Model A P) (τ : X → A) (m : X → Letter T → X) : Prop where
  back (x : X) (s : Letter T) (i : P s.2) : a.sees (τ x) s i →
    m (m x s) (rev s) = x
  meets (x : X) (s : Letter T) (i : P s.2) : a.sees (τ x) s i →
    a.sees (τ (m x s)) (rev s) i
  absent (x : X) (s : Letter T) : (∀ i, ¬ a.sees (τ x) s i) → m x s = x

abbrev Matching (a : Model A P) (τ : X → A) :=
  {m : X → Letter T → X // Valid a τ m}

theorem rev_ne (s : Letter T) : rev s ≠ s := by
  rcases s with ⟨(_ | _), t⟩ <;> simp [rev]

/-- Swap two occurrences at just one letter. -/
def toggle (u : Letter T) (x y : X) (s : Letter T) : Equiv.Perm X :=
  if s = u then Equiv.swap x y else Equiv.refl X

theorem toggle_twice (u : Letter T) (x y : X) (s : Letter T) (z : X) :
    toggle u x y s (toggle u x y s z) = z := by
  unfold toggle
  split <;> simp

theorem toggle_preserves {u : Letter T} {x y : X} {p : P u.2}
    (hx : a.sees (τ x) u p) (hy : a.sees (τ y) u p)
    (s : Letter T) (z : X) (i : P s.2) (hz : a.sees (τ z) s i) :
    a.sees (τ (toggle u x y s z)) s i := by
  unfold toggle
  split
  · rename_i h
    subst s
    by_cases h₁ : z = x
    · subst z
      rw [Equiv.swap_apply_left, a.thin _ _ _ _ hz hx]
      exact hy
    by_cases h₂ : z = y
    · subst z
      rw [Equiv.swap_apply_right, a.thin _ _ _ _ hz hy]
      exact hx
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    exact hz
  · exact hz

def changeTable (a : Model A P) (τ : X → A)
    (u : Letter T) (x y : X) (m : X → Letter T → X) (z : X) (s : Letter T) : X :=
  if ∃ i, a.sees (τ z) s i then toggle u x y (rev s) (m (toggle u x y s z) s)
  else m z s

theorem changed {u : Letter T} {x y : X} {p : P u.2}
    (hx : a.sees (τ x) u p) (hy : a.sees (τ y) u p) {m : X → Letter T → X}
    (hm : Valid a τ m) : Valid a τ (changeTable a τ u x y m) := by
  constructor
  · intro z s i hz
    have hh := toggle_preserves hx hy s z i hz
    have hk := toggle_preserves hx hy (rev s) _ i (hm.meets _ _ i hh)
    rw [changeTable, changeTable, ite_eq_left (show ∃ i, a.sees (τ z) s i from ⟨i, hz⟩),
      ite_eq_left (show ∃ j, a.sees (τ (toggle u x y (rev s)
        (m (toggle u x y s z) s))) (rev s) j from ⟨i, hk⟩), toggle_twice,
      hm.back _ _ i hh, rev_rev, toggle_twice]
  · intro z s i hz
    have hh := toggle_preserves hx hy s z i hz
    rw [changeTable, ite_eq_left (show ∃ i, a.sees (τ z) s i from ⟨i, hz⟩)]
    exact toggle_preserves hx hy (rev s) _ i (hm.meets _ _ i hh)
  · intro z s hz
    simp [changeTable, hz, hm.absent z s hz]

theorem change_twice {u : Letter T} {x y : X} {p : P u.2}
    (hx : a.sees (τ x) u p) (hy : a.sees (τ y) u p) (m : X → Letter T → X) :
    changeTable a τ u x y (changeTable a τ u x y m) = m := by
  funext z s
  by_cases h : ∃ i, a.sees (τ z) s i
  · obtain ⟨i, hi⟩ := h
    have hh := toggle_preserves hx hy s z i hi
    rw [changeTable, ite_eq_left (show ∃ i, a.sees (τ z) s i from ⟨i, hi⟩),
      changeTable, ite_eq_left (show ∃ j, a.sees _ _ j from ⟨i, hh⟩),
      toggle_twice, toggle_twice]
  · simp [changeTable, h]

theorem change_hit (m : X → Letter T → X) {z : X} {s : Letter T} {i : P s.2}
    (hz : a.sees (τ z) s i) (x : X) :
    changeTable a τ (rev s) (m z s) x m z s = x := by
  simp [changeTable, toggle, show ∃ i, a.sees (τ z) s i from ⟨i, hz⟩, (rev_ne s).symm]

theorem change_other (a : Model A P) (τ : X → A) (m : X → Letter T → X)
    {s u : Letter T} {x y z : X} (h : s = u → z ≠ x ∧ z ≠ y)
    (h' : rev s = u → m z s ≠ x ∧ m z s ≠ y) :
    changeTable a τ u x y m z s = m z s := by
  have hz : toggle u x y s z = z := by
    unfold toggle
    split
    · rename_i he
      exact Equiv.swap_apply_of_ne_of_ne (h he).1 (h he).2
    · rfl
  unfold changeTable
  split
  · rw [hz]
    unfold toggle
    split
    · rename_i he
      exact Equiv.swap_apply_of_ne_of_ne (h' he).1 (h' he).2
    · rfl
  · rfl

end TruthMines.PairedTrees
