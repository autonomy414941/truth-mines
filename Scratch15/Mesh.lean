import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A compact threshold on each possible history of prefixes suffices for
finitely many steps attaining total mass one, even if no global bound is
known. Lists are in reverse order for elimination. -/
set_option autoImplicit false
noncomputable section

namespace Projection.Mesh

def size (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity

theorem size_anti : Antitone size := by
  intro x y h
  unfold size
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

variable (ok : List ℝ → ℕ → Prop)

inductive Built : List ℝ → Prop where
  | nil : Built []
  | cons {p : List ℝ} {k : ℕ} {x : ℝ} (hp : Built p) (hk : ok p k)
      (hx : 0 < x) (h : x ≤ size k) (hr : x + p.sum ≤ 1) : Built (x :: p)

def BranchBound : Prop := ∀ q : ℕ → List ℝ, q 0 = [] →
    (∀ i, ∃ x : ℝ, 0 < x ∧ q (i+1) = x :: q i) →
    (∀ i, (q i).sum < 1) → ∃ k : ℕ, ∀ i, ok (q i) k

theorem finite (localBound : ∀ p, ∃ k, ok p k) (tight : BranchBound ok) :
    ∃ p, Built ok p ∧ p.sum = 1 := by
  classical
  by_contra! h
  let N (p : List ℝ) := Nat.find (localBound p)
  let step (p : List ℝ) := min (size (N p)) (1 - p.sum)
  let q : ℕ → List ℝ := Nat.rec [] (fun _ p => step p :: p)
  have eq (i : ℕ) : q (i+1) = step (q i) :: q i := rfl
  have hq (i : ℕ) : Built ok (q i) ∧ (q i).sum < 1 := by
    induction i with
    | zero =>
      change Built ok [] ∧ ([] : List ℝ).sum < 1
      exact ⟨.nil, by simp⟩
    | succ i ih =>
      have hx : 0 < step (q i) := lt_min (size_pos _) (by linarith [ih.2])
      have hle : step (q i) + (q i).sum ≤ 1 :=
        le_sub_iff_add_le.mp (min_le_right _ _)
      have hh : Built ok (q (i+1)) := by
        rw [eq]
        exact .cons ih.1 (Nat.find_spec (localBound (q i))) hx (min_le_left _ _) hle
      exact ⟨hh, lt_of_le_of_ne (by rw [eq, List.sum_cons]; exact hle) (h _ hh)⟩
  obtain ⟨k,hk⟩ := tight q rfl
    (fun i => ⟨_, lt_min (size_pos (N (q i))) (sub_pos.mpr (hq i).2), eq i⟩)
    (fun i => (hq i).2)
  have growth (i : ℕ) : (i : ℝ) * size k ≤ (q i).sum := by
    induction i with
    | zero => change ((0:ℕ) : ℝ) * size k ≤ ([] : List ℝ).sum; simp
    | succ i ih =>
      have hl : step (q i) < 1 - (q i).sum := by
        have hh := (hq (i+1)).2
        rw [eq, List.sum_cons] at hh
        linarith
      have he : step (q i) = size (N (q i)) :=
        min_eq_left (le_of_lt ((min_lt_iff.mp hl).resolve_right (lt_irrefl _)))
      have hsize := size_anti (show N (q i) ≤ k from Nat.find_min' _ (hk i))
      rw [eq, List.sum_cons, he, Nat.cast_succ]
      linarith
  have hh := lt_of_le_of_lt (growth (k+1)) (hq (k+1)).2
  rw [Nat.cast_succ, size, mul_one_div, div_self (by positivity)] at hh
  exact lt_irrefl _ hh

end Projection.Mesh
