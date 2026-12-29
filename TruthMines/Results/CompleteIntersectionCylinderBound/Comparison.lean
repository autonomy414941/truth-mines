module

public import TruthMines.Results.CompleteIntersectionCylinderBound.Descent
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The complete intersection dimension comparison
-/

public section

namespace TruthMines.Results.CompleteIntersectionCylinderBound

variable {c d : ℕ} {l : List ℕ}

private theorem linear_coeffs (c : ℕ) (hl : ∀ b ∈ l, b = 1) :
    hilbert c l = hilbert c [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b (by simp)
    have ht := ih fun x hx => hl x (by simp [hx])
    subst b
    funext t
    rw [hilbert_one_cons, ht]

theorem dimension_linear (c d : ℕ) (hl : ∀ b ∈ l, b = 1) :
    dimension c d l = planeDimension c d l.length := by
  unfold dimension planeDimension
  rw [linear_coeffs c hl, hilbert_nil]
  congr 1
  induction l with
  | nil => simp
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht := ih fun x hx => hl x (by simp [hx])
    subst b
    rw [List.map_cons, List.sum_cons, ht, List.length_cons,
      Nat.cast_add, Nat.cast_one, hilbert_linear_term _ (by simp), nonlinear]
    ring

theorem comparison {l : List ℕ} (hc : 2 ≤ c)
    (hb : ∀ a ∈ l, 1 ≤ a ∧ 2*a ≤ d)
    (hr : c * l.length + c + 1 < (c+d).choose c) :
    dimension c d l ≤ planeDimension c d l.length ∧
      (dimension c d l = planeDimension c d l.length →
        (∀ a ∈ l, a = 1) ∨ (c = 2 ∧ d = 4 ∧ l.length = 5)) := by
  by_cases ho : ∀ a ∈ l, a = 1
  · exact ⟨(dimension_linear c d ho).le, fun _ => Or.inl ho⟩
  obtain ⟨a, ha, hm⟩ : ∃ a, a ∈ l ∧ ∀ x ∈ l, x ≤ a := by
    cases e : l.max? with
    | none =>
      have h := List.max?_eq_none_iff.mp e
      simp [h] at ho
    | some a => exact ⟨a, List.max?_eq_some_iff.mp e⟩
  have h2 : 2 ≤ a := by
    by_contra h
    apply ho
    intro x hx
    have := hm x hx
    have := (hb x hx).1
    omega
  obtain ⟨u,rfl⟩ : ∃ u, a = u + 1 := ⟨a-1, by omega⟩
  let t := l.erase (u+1)
  have p : l.Perm ((u+1) :: t) := List.perm_cons_erase ha
  have hl : l.length = t.length+1 := p.length_eq
  have hn : l.length = (u :: t).length := hl
  have hd := (hb _ ha).2
  have ht : ∀ x ∈ t, 1 ≤ x ∧ x ≤ u+1 := by
    intro x hx
    have hx' : x ∈ l := List.mem_of_mem_erase hx
    exact ⟨(hb _ hx').1, hm x hx'⟩
  have hb' : ∀ a ∈ u :: t, 1 ≤ a ∧ 2*a ≤ d := by
    rw [List.forall_mem_cons]
    exact ⟨by omega, fun b h => hb b (List.mem_of_mem_erase h)⟩
  have hr' : c * (u :: t).length + c + 1 < (c+d).choose c := by rwa [← hn]
  have hs : (u :: t).sum < l.sum := by
    rw [p.sum_eq, List.sum_cons, List.sum_cons]
    omega
  have ih := (comparison (l := u :: t) hc hb' hr').1
  rw [dimension_perm c d p, hn]
  rcases (show 1 ≤ u by omega).eq_or_lt with hu | hu
  · subst u
    have hq := quad_drop (l := t) hc (by omega : 4 ≤ d) hr' (by
      intro b h
      have := ht b h
      omega)
    refine ⟨hq.1.trans ih, ?_⟩
    intro h
    exact Or.inr (hq.2 (le_antisymm hq.1 (ih.trans h.ge)))
  · have hlt := (higher_drop hc hu hd ht).trans_le ih
    exact ⟨hlt.le, fun h => (hlt.ne h).elim⟩
termination_by l.sum
decreasing_by exact hs

/-- The exceptional length-five list reduces, by symmetry, to six closed calculations. -/
theorem quartic_equality (hb : ∀ a ∈ l, 1 ≤ a ∧ 2 * a ≤ 4) (hl : l.length = 5) :
    dimension 2 4 l = planeDimension 2 4 l.length ↔ l.count 2 ≤ 3 := by
  have p := List.filter_append_perm (fun a : ℕ => a == 2) l
  have ha : (l.filter fun a => a == 2) = List.replicate (l.count 2) 2 := by
    rw [List.count_eq_length_filter]
    apply List.eq_replicate_of_mem
    intro b h
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  rw [ha] at p
  have hlen := p.length_eq
  rw [List.length_append, List.length_replicate,hl] at hlen
  have ht : (l.filter fun a => !(a == 2)) = List.replicate (5 - l.count 2) 1 := by
    refine List.eq_replicate_iff.mpr ⟨by omega, ?_⟩
    intro b h
    obtain ⟨hx,hb'⟩ := List.mem_filter.mp h
    have hh := hb b hx
    simp at hb'
    omega
  rw [ht] at p
  rw [dimension_perm 2 4 p.symm, hl]
  generalize hk : l.count 2 = k at *
  have hx : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end TruthMines.Results.CompleteIntersectionCylinderBound
