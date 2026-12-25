module

public import TruthMines.Results.OneSwap.Ranks

/-!
# Selecting the process that swaps

Expose its private rank as the first argument of the corresponding
rank predicate. All other ranks stay in their multisets.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap.Ranks.Good

variable {s u : ℕ} {a b : Ranks}

theorem private_mark (h : Good false s (u ::ₘ a) b) :
    (∃ r y z, a = y ::ₘ {z} ∧ b = {r} ∧ Three s r u y z) ∨
    (∃ r y, a = {y} ∧ b = {r} ∧ Two s r u y) ∨
    (∃ r, a = 0 ∧ b = {r} ∧ u ≤ s ∧ u < r) := by
  generalize e : u ::ₘ a = m at h
  cases h with
  | three p =>
    left
    rcases triple e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,rfl,rfl,p⟩
    · exact ⟨_,_,_,rfl,rfl,p.second⟩
    exact ⟨_,_,_,rfl,rfl,p.last⟩
  | two p =>
    right; left
    rcases pair e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl,p⟩
    exact ⟨_,_,rfl,rfl,p.flip⟩
  | one p =>
    obtain ⟨rfl,rfl⟩ := single e
    exact .inr (.inr ⟨_,rfl,rfl,p⟩)

theorem private_plain (h : Good false s a (u ::ₘ b)) :
    b = 0 ∧ ((∃ x y z, a = x ::ₘ y ::ₘ {z} ∧ Three s u x y z) ∨
      (∃ x y, a = x ::ₘ {y} ∧ Two s u x y) ∨ (∃ x, a = {x} ∧ x ≤ s ∧ x < u)) := by
  generalize e : u ::ₘ b = m at h
  cases h with
  | three p =>
    obtain ⟨rfl,rfl⟩ := single e
    exact ⟨rfl,.inl ⟨_,_,_,rfl,p⟩⟩
  | two p =>
    obtain ⟨rfl,rfl⟩ := single e
    exact ⟨rfl,.inr (.inl ⟨_,_,rfl,p⟩)⟩
  | one p =>
    obtain ⟨rfl,rfl⟩ := single e
    exact ⟨rfl,.inr (.inr ⟨_,rfl,p⟩)⟩

theorem both (h : Good true s (u ::ₘ a) b) :
    (∃ r t y, a = {y} ∧ b = r ::ₘ {t} ∧ Third s r t u y) ∨
    (∃ r t, a = 0 ∧ b = r ::ₘ {t} ∧ Second s r t u) ∨
    (∃ r t, b = r ::ₘ {t} ∧ s < r ∧ s < t) := by
  generalize e : u ::ₘ a = m at h
  cases h with
  | third p =>
    left
    rcases pair e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,_,_,rfl,rfl,p⟩
    exact ⟨_,_,_,rfl,rfl,p.flip⟩
  | second p =>
    obtain ⟨rfl,rfl⟩ := single e
    exact .inr (.inl ⟨_,_,rfl,rfl,p⟩)
  | blocked p => exact .inr (.inr ⟨_,_,rfl,p⟩)

theorem shared_mark (h : Good true s a (u ::ₘ b)) (le : u ≤ s) :
    (∃ t x y, a = x ::ₘ {y} ∧ b = {t} ∧ Third s u t x y) ∨
    (∃ t x, a = {x} ∧ b = {t} ∧ Second s u t x) := by
  generalize e : u ::ₘ b = m at h
  cases h with
  | third p =>
    rcases pair e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨_,_,_,rfl,rfl,p⟩
    exact (p.2.1.not_ge le).elim
  | second p =>
    rcases pair e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inr ⟨_,_,rfl,rfl,p⟩
    exact (p.2.1.not_ge le).elim
  | blocked p =>
    rcases pair e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (p.1.not_ge le).elim
    exact (p.2.not_ge le).elim

end TruthMines.Results.OneSwap.Ranks.Good
