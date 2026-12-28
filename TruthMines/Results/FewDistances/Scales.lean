module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Grouping distances into scales

Choose a sublist of the positive distances with consecutive ratios
greater than B, covering the whole list by intervals [t,Bt]. Enlarging
an interval to [t,2Bt] costs at most a factor two in multiplicity.
-/

@[expose] public section

namespace TruthMines.FewDistances

open Finset
noncomputable section

/-- K will be one more than the maximum number of positive distances. -/
def base (K : ℝ) : ℝ := K ^ 6

structure Scales (K : ℝ) (D T : Finset ℝ) : Prop where
  subset : T ⊆ D
  pos : ∀ t ∈ T, 0 < t
  spaced : ∀ s ∈ T, ∀ t ∈ T, s < t → base K * s < t
  cover : ∀ x ∈ D, ∃ t ∈ T, t ≤ x ∧ x ≤ base K * t

variable {K : ℝ} {D T : Finset ℝ}

theorem two_le_base (hK : 2 ≤ K) : 2 ≤ base K := by
  calc
    (2 : ℝ) ≤ 2 ^ 6 := by norm_num
    _ ≤ K ^ 6 := by gcongr

theorem base_pos (hK : 2 ≤ K) : 0 < base K := lt_of_lt_of_le (by norm_num) (two_le_base hK)

theorem scales_exist (hK : 2 ≤ K) (hp : ∀ t ∈ D, 0 < t) : ∃ T, Scales K D T := by
  induction D using Finset.induction_on_max with
  | empty => exact ⟨∅, by constructor <;> simp⟩
  | insert x D hx ih =>
    obtain ⟨T, s⟩ := ih (fun t ht => hp t (mem_insert_of_mem ht))
    by_cases h : ∃ t ∈ T, x ≤ base K * t
    · obtain ⟨t, ht, hxt⟩ := h
      refine ⟨T, s.subset.trans (subset_insert _ _), s.pos, s.spaced, ?_⟩
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ⟨t, ht, (hx _ (s.subset ht)).le, hxt⟩
      · exact s.cover y hy
    · have hsub := insert_subset_insert x s.subset
      refine ⟨insert x T, hsub, fun t ht => hp t (hsub ht), ?_, ?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp hb with rfl | hb
        · have hat := (mem_insert.mp ha).resolve_left hab.ne
          exact lt_of_not_ge fun ha' => h ⟨a, hat, ha'⟩
        · have hat := (mem_insert.mp ha).resolve_left (hab.trans (hx b (s.subset hb))).ne
          exact s.spaced a hat b hb hab
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · refine ⟨y, mem_insert_self _ _, le_rfl, ?_⟩
          exact le_mul_of_one_le_left (hp _ (mem_insert_self _ _)).le
            (by linarith [two_le_base hK])
        · obtain ⟨t, ht, e⟩ := s.cover y hy
          exact ⟨t, mem_insert_of_mem ht, e⟩

namespace Scales

/-- A window of multiplicative width B² meets at most two scales. -/
theorem two (s : Scales K D T) (hK : 2 ≤ K) {A : Finset ℝ} (hs : A ⊆ T)
    (narrow : ∀ a ∈ A, ∀ b ∈ A, b ≤ base K ^ 2 * a) : #A ≤ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | he
  · simp
  let a := A.min' he
  have ha : a ∈ A := A.min'_mem _
  have small : #(A.erase a) ≤ 1 := by
    have no (x : ℝ) (hx : x ∈ A.erase a) (y : ℝ) (hy : y ∈ A.erase a) : ¬ x < y := by
      intro hxy
      obtain ⟨hne, hx'⟩ := mem_erase.mp hx
      have hy' := (mem_erase.mp hy).2
      have ax := s.spaced a (hs ha) x (hs hx') (lt_of_le_of_ne (A.min'_le x hx') (Ne.symm hne))
      have xy := s.spaced x (hs hx') y (hs hy') hxy
      have h := (mul_lt_mul_of_pos_left ax (base_pos hK)).trans xy
      rw [← mul_assoc, ← sq] at h
      exact h.not_ge (narrow a ha y hy')
    exact card_le_one.mpr fun x hx y hy => le_antisymm (not_lt.mp (no y hy x hx))
      (not_lt.mp (no x hx y hy))
  rw [← card_erase_add_one ha]
  omega

end Scales

/-- Distances that can arise after a small perturbation of a distance
in the t interval. -/
def near (K : ℝ) (D : Finset ℝ) (t : ℝ) := D.filter fun u => t ≤ u ∧ u ≤ 2 * base K * t

theorem Scales.total_near (s : Scales K D T) (hK : 2 ≤ K) :
    ∑ t ∈ T, #(near K D t) ≤ #D * 2 := by
  have cnt (u : ℝ) :
      #(T.filter fun t => t ≤ u ∧ u ≤ 2 * base K * t) ≤ 2 := by
    apply s.two hK (filter_subset _ _)
    intro a ha b hb
    obtain ⟨ha', _, hua⟩ := mem_filter.mp ha
    have hbu := (mem_filter.mp hb).2.1
    refine hbu.trans (hua.trans ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (two_le_base hK) (base_pos hK).le) (s.pos a ha').le
  calc
    _ = ∑ t ∈ T, ∑ u ∈ D, if t ≤ u ∧ u ≤ 2 * base K * t then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id, near]
    _ = ∑ u ∈ D, #(T.filter fun t => t ≤ u ∧ u ≤ 2 * base K * t) := by
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ _u ∈ D, 2 := sum_le_sum fun u _ => cnt u
    _ = _ := by simp

end
end TruthMines.FewDistances
