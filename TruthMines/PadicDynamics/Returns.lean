module

public import TruthMines.PadicDynamics.Affine

/-!
# Short transitions for affine maps

All short paths with the same initial and terminal long words split
into a shortest path and a loop. The loop may have varying length,
but any two such loops commute. Their nonempty affine compositions
therefore have the same fixed point.
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith MahlerPeriods.Digits Real
open scoped Classical

variable {K : Type} [Field K] {r t : ℤ → K} {d : ℕ → ℤ}
  {R : ℕ → ℕ → Prop} {m n i j p a b c : ℕ}

private theorem commuting (r t : ℤ → K) (h : Links d m n R)
    (ha : R i a) (hb : R j b) (hc : R p c) (hab : a ≤ b) (hac : a ≤ c) :
    part r t d (i+a) (b-a) * (1 - ratio r d (i+a) (c-a)) =
      (1 - ratio r d (i+a) (b-a)) * part r t d (i+a) (c-a) := by
  have h₁ := part_eq r t (h.overlap ha hb hab
    (show c - a < n by have := h.short hc; omega))
  have h₂ := part_eq r t (h.overlap ha hc hac
    (show b - a < n by have := h.short hb; omega))
  have he := congrArg (part r t d (i+a)) (Nat.add_comm (b-a) (c-a))
  rw [part_add, part_add, h₁, h₂] at he
  linear_combination he

variable [NumberField K] {v : Place K} {y : ℕ → K} {C : ℝ}

structure Budget (r t : ℤ → K) (d : ℕ → ℤ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  two : log 2 ≤ C
  bound : ∀ i m, height (part r t d i m) ≤ C * m ∧ height (ratio r d i m) ≤ C * m

theorem Orbit.cost (h : Orbit v r t d y) : ∃ C, Budget r t d C := by
  obtain ⟨C,hC,h₂,hb⟩ := h.budget
  exact ⟨C,hC,h₂,hb⟩

theorem Budget.le (hb : Budget r t d C) (i : ℕ) {l N : ℕ} (h : l ≤ N) :
    height (part r t d i l) ≤ C * N :=
  (hb.bound i l).1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hb.nonneg)

private theorem returning (H : Orbit v r t d y) (hc : Budget r t d C)
    (h : Links d m n R) (ha : R i a) (hmin : ∀ j b, R j b → a ≤ b) :
    ∃ B : K, height B ≤ 3 * C * n ∧ ∀ j b, R j b →
      part r t d (i+a) (b-a) = (1 - ratio r d (i+a) (b-a)) * B := by
  by_cases he : ∃ p c, R p c ∧ a < c
  · obtain ⟨p,c,hc',hac⟩ := he
    have hu : c - a ≤ n := by have := h.short hc'; omega
    let u := part r t d (i+a) (c-a)
    refine ⟨u / (1 - ratio r d (i+a) (c-a)), ?_, fun j b hb => ?_⟩
    · have h₁ := height_sub_le (1 : K) (ratio r d (i+a) (c-a))
      rw [height_one] at h₁
      have h₂ : log 2 ≤ C*n :=
        hc.two.trans (le_mul_of_one_le_right hc.nonneg
          (by exact_mod_cast (show 1 ≤ n by have := h.short ha; omega)))
      have hr := (hc.bound (i+a) (c-a)).2.trans
        (mul_le_mul_of_nonneg_left (show ((c-a : ℕ) : ℝ) ≤ n by exact_mod_cast hu) hc.nonneg)
      apply (height_div_le ..).trans
      unfold u
      linarith only [h₁,h₂,hr,hc.le (i+a) hu]
    · rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr (H.ratio_ne _ (by omega)).symm)]
      exact commuting r t h ha hb hc' (hmin j b hb) hac.le
  · refine ⟨0, by rw [height_zero]; have := hc.nonneg; positivity, fun j b hb => ?_⟩
    have hba : b ≤ a := le_of_not_gt fun h' => he ⟨j,b,hb,h'⟩
    simp [Nat.sub_eq_zero_of_le hba]

/-- Endpoints and the bound `n` determine two table entries, regardless
of the number of lengths of the transitions. -/
theorem short (H : Orbit v r t d y) (hc : Budget r t d C) (h : Links d m n R) :
    ∃ A B : K, height A ≤ C * n ∧ height B ≤ 3 * C * n ∧
      ∀ j b, R j b → ∃ k, j ≤ k ∧ k ≤ j+b ∧ part r t d j (k-j) = A ∧
        part r t d k (j+b-k) = (1 - ratio r d k (j+b-k)) * B := by
  have hc' := hc.nonneg
  by_cases he : ∃ a i, R i a
  · let a := Nat.find he
    obtain ⟨i,hi⟩ : ∃ i, R i a := Nat.find_spec he
    have hmin (j b : ℕ) (hb : R j b) : a ≤ b := Nat.find_min' he ⟨j,hb⟩
    obtain ⟨B,hB,hper⟩ := returning H hc h hi hmin
    refine ⟨_,B,hc.le i (h.short hi).le,hB,fun j b hb => ?_⟩
    have hab := hmin j b hb
    have hbm := (h.short hb).le.trans (show n ≤ m by have := h.room; omega)
    have hword := block_shift (h.first hb hi) (s := a) (t := b-a) (by omega)
    refine ⟨j+a, by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel_left]
      exact part_eq r t (block_mono (h.first hb hi) (hab.trans hbm))
    · rw [Nat.add_sub_add_left, part_eq _ _ hword, ratio_eq _ hword]
      exact hper j b hb
  · refine ⟨0,0,by rw [height_zero]; positivity,by rw [height_zero]; positivity,?_⟩
    exact fun j b hb => (he ⟨b,j,hb⟩).elim

end TruthMines.PadicDynamics
