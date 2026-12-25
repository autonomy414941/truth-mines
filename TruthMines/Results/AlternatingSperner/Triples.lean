module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.SplitIfs

@[expose] public noncomputable section

namespace TruthMines.Results.AlternatingSperner

/-! Work on the alternating path 1,...,2r before adjoining the apex.
Each odd letter sends an arc to its even neighbors. -/

def Arc (x y : ℕ) : Prop := x % 2 = 1 ∧ (x + 1 = y ∨ y + 1 = x)

instance (x y : ℕ) : Decidable (Arc x y) := by unfold Arc; infer_instance

abbrev Row := Fin 4 → Fin 3 → ℕ

def first : Row :=
  ![![5, 1, 3], ![6, 1, 3], ![1, 3, 4], ![3, 2, 1]]

def evenRow : Row :=
  ![![4, 2, 3], ![2, 3, 4], ![3, 4, 2], ![4, 4, 4]]

def oddRow : Row :=
  ![![5, 5, 5], ![4, 3, 5], ![5, 4, 3], ![3, 5, 4]]

def triple (x : ℕ) (u : Fin 4) (j : Fin 3) : ℕ :=
  if x = 1 then first u j
  else if x % 2 = 0 then evenRow u j + (x - 2)
  else oddRow u j + (x - 3)

private theorem row_bounds :
    (∀ i j, 1 ≤ first i j ∧ first i j ≤ 6) ∧
    (∀ i j, 2 ≤ evenRow i j ∧ evenRow i j ≤ 4) ∧
    (∀ i j, 3 ≤ oddRow i j ∧ oddRow i j ≤ 5) := by decide +kernel

theorem triple_bounds {r x : ℕ} (hr : 2 ≤ r) (hx : 1 ≤ x) (hx' : x ≤ 2 * r)
    (u : Fin 4) (j : Fin 3) : 1 ≤ triple x u j ∧ triple x u j ≤ 2 * (r + 1) := by
  have := row_bounds.1 u j
  have := row_bounds.2.1 u j
  have := row_bounds.2.2 u j
  unfold triple
  split_ifs <;> omega

theorem triple_exposed {r x : ℕ} (hr : 2 ≤ r) (he : x = 1 ∨ x = 2 * r)
    (u : Fin 4) : ∃ j, triple x u j = 1 ∨ triple x u j = 2 * (r + 1) := by
  rcases he with rfl | rfl
  · have hh : ∀ i, ∃ j, first i j = 1 := by decide +kernel
    obtain ⟨j, hj⟩ := hh u
    exact ⟨j, Or.inl (by simp [triple, hj])⟩
  · have hh : ∀ i, ∃ j, evenRow i j = 4 := by decide +kernel
    obtain ⟨j, hj⟩ := hh u
    refine ⟨j, Or.inr ?_⟩
    rw [triple, ite_eq_right (by omega), ite_eq_left (by omega), hj]
    omega

private theorem translate {x y s : ℕ} (h : Arc x y) (hs : s % 2 = 0) : Arc (x + s) (y + s) := by
  unfold Arc at *
  omega

private theorem row_order :
    (∀ i j, i < j → ∃ k, Arc (first i k) (first j k)) ∧
    (∀ i j, i < j → ∃ k, Arc (evenRow i k) (evenRow j k)) ∧
    (∀ i j, i < j → ∃ k, Arc (oddRow i k) (oddRow j k)) := by decide +kernel

theorem triple_order {x : ℕ} (hx : 1 ≤ x) {u v : Fin 4} (h : u < v) :
    ∃ j, Arc (triple x u j) (triple x v j) := by
  by_cases he : x = 1
  · simpa [triple, he] using row_order.1 u v h
  by_cases hp : x % 2 = 0
  · obtain ⟨j, hj⟩ := row_order.2.1 u v h
    exact ⟨j, by simp only [triple, he, hp, ↓reduceIte]; exact translate hj (by omega)⟩
  · obtain ⟨j, hj⟩ := row_order.2.2 u v h
    exact ⟨j, by simp only [triple, he, hp, ↓reduceIte]; exact translate hj (by omega)⟩

private theorem row_cross :
    (∀ i j, ∃ k, Arc (first i k) (evenRow j k)) ∧
    (∀ i j, ∃ k, Arc (oddRow i k) (evenRow j k)) ∧
    (∀ i j, ∃ k, Arc (oddRow i k) (evenRow j k + 2)) := by decide +kernel

/-- An old directed witness works for every pair of copy choices. -/
theorem triple_cross {x y : ℕ} (hy : 1 ≤ y) (h : Arc x y) (u v : Fin 4) :
    ∃ j, Arc (triple x u j) (triple y v j) := by
  unfold Arc at h
  have he : y % 2 = 0 := by omega
  by_cases h1 : x = 1
  · have hy' : y = 2 := by omega
    simpa [triple, h1, hy'] using row_cross.1 u v
  have h2 : y ≠ 1 := by omega
  have ho : x % 2 ≠ 0 := by omega
  simp only [triple, h1, h2, he, ho, ↓reduceIte]
  rcases h.2 with heq | heq
  · obtain ⟨j, hj⟩ := row_cross.2.2 u v
    refine ⟨j, ?_⟩
    rw [show y - 2 = 2 + (x - 3) by omega, ← Nat.add_assoc]
    exact translate hj (by omega)
  · obtain ⟨j, hj⟩ := row_cross.2.1 u v
    refine ⟨j, ?_⟩
    rw [show y - 2 = x - 3 by omega]
    exact translate hj (by omega)

end TruthMines.Results.AlternatingSperner
