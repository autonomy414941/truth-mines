module

public import TruthMines.ErasureMAC.Center

/-!
# Unique binary optimizer up to exchange of the two letters
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureMAC

open Finset Function Real
open scoped Classical

variable {s : ℕ} {x y : ℝ}

/-- The heavier mass is exactly one half at two users. For s ≥ 3 it is
the unique solution of this equation in the open right half. -/
def Bias (s : ℕ) (x : ℝ) : Prop :=
  (s = 2 ∧ x = 1/2) ∨ (3 ≤ s ∧ 1/2 < x ∧ x < 1 ∧ gap s x = 0)

def Best (s : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (1/2:ℝ) 1 ∧ IsMaxOn (binary s) (Set.Icc (1/2) 1) x

theorem fair_pos (hs : 2 ≤ s) : 0 < binary s (1/2) := by
  have hr : 0 < erased s (1/2) := erased_pos hs (by norm_num) (by norm_num)
  have he : erased s (1/2) ≤ 1 := by unfold erased; norm_num
  have hu : (1/2:ℝ)^s < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hl : 0 < negMulLog ((1/2:ℝ)^s) := by
    rw [negMulLog_eq_neg]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) (log_neg (by positivity) hu))
  change 0 < negMulLog (erased s (1/2)) + _ + _
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  linarith [negMulLog_nonneg hr.le he]

theorem best_exists (s : ℕ) : ∃ t, Best s t :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num)) (binary_continuous s).continuousOn

theorem Best.positive (h : Best s x) (hs : 2 ≤ s) : 0 < binary s x :=
  (fair_pos hs).trans_le (h.2 (Set.left_mem_Icc.mpr (by norm_num)))

theorem Best.interior (h : Best s x) (hs : 2 ≤ s) : x < 1 := by
  refine lt_of_le_of_ne h.1.2 ?_
  rintro rfl
  have hh := h.positive hs
  simp [binary,show s ≠ 0 by omega] at hh

theorem Best.bias (h : Best s x) (hs : 2 ≤ s) : Bias s x := by
  rcases h.1.1.eq_or_lt with he|hx
  · subst x
    rcases hs.eq_or_lt with hh|hh
    · exact Or.inl ⟨hh.symm,rfl⟩
    obtain ⟨y,hy,hg⟩ := center_suboptimal hh
    exact (hg.not_ge (h.2 hy)).elim
  have hu := h.interior hs
  have hh := (h.2.isLocalMax (Icc_mem_nhds hx hu)).hasDerivAt_eq_zero (binary_deriv hs hx hu)
  have hg := (mul_eq_zero.mp hh).resolve_left (lead_pos hs hx hu).ne'
  rcases hs.eq_or_lt with h2|h3
  · subst s
    exact ((gap_two hx hu).ne hg).elim
  exact Or.inr ⟨h3,hx,hu,hg⟩

theorem Bias.unique (h : Bias s x) (h' : Bias s y) : x = y := by
  rcases h with ⟨h,rfl⟩|⟨hs,hx,hx',he⟩ <;>
    rcases h' with ⟨h',rfl⟩|⟨hs',hy,hy',he'⟩
  · rfl
  · omega
  · omega
  exact (gap_anti hs).injOn ⟨hx,hx'⟩ ⟨hy,hy'⟩ (he.trans he'.symm)

theorem Bias.best (h : Bias s x) (hs : 2 ≤ s) : Best s x := by
  obtain ⟨t,ht⟩ := best_exists s
  rwa [h.unique (ht.bias hs)]

theorem Best.equal (h : Best s x) (hs : 2 ≤ s) (hy : y ∈ Set.Icc (1/2:ℝ) 1)
    (he : binary s y = binary s x) : y = x := by
  have hh : Best s y := ⟨hy,fun z hz ↦ (h.2 hz).trans_eq he.symm⟩
  exact (hh.bias hs).unique (h.bias hs)

end TruthMines.ErasureMAC
