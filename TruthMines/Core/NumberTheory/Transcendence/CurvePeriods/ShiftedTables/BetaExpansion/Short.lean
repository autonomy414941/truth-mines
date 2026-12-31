module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion.Blocks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Short transitions in a contracting base

Fix the two endpoint words of a short transition. The parts by which
a transition can exceed the shortest one commute. Their infinite
repetitions have the same value, giving two coefficients for all the
transitions between these endpoints.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion

open Core.NumberTheory Arith Core.Combinatorics.Words
open scoped Classical

variable {K : Type} [Field K] {α : K} {f : ℤ → K} {d : ℕ → ℤ}
  {R : ℕ → ℕ → Prop} {m n i j p r s t : ℕ}

private theorem commuting (α : K) (f : ℤ → K) (h : Links d m n R)
    (hr : R i r) (hs : R j s) (ht : R p t) (hrs : r ≤ s) (hrt : r ≤ t) :
    chunk α f d (i+r) (s-r) * (1 - α ^ (t-r)) =
      (1 - α ^ (s-r)) * chunk α f d (i+r) (t-r) :=
  h.commute_cocycle (chunk α f d) (fun _ k => α ^ k) (chunk_eq α f) (chunk_add α f d)
    hr hs ht hrs hrt

variable [NumberField K] {C : ℝ}

/-- Linear logarithmic height estimates for all components of the code. -/
structure Budget (α : K) (f : ℤ → K) (d : ℕ → ℤ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  two : Real.log 2 ≤ C
  base : height α ≤ C
  block : ∀ i m, height (chunk α f d i m) ≤ C * m

theorem Budget.pow (h : Budget α f d C) (ht : t ≤ n) : height (α ^ t) ≤ C * n := by
  rw [height_pow, mul_comm]
  exact mul_le_mul h.base (by exact_mod_cast ht) (Nat.cast_nonneg _) h.nonneg

theorem Budget.le (h : Budget α f d C) (i : ℕ) (ht : t ≤ n) :
    height (chunk α f d i t) ≤ C * n :=
  (h.block i t).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) h.nonneg)

theorem Budget.log (h : Budget α f d C) (hn : 0 < n) : Real.log 2 ≤ C * n :=
  h.two.trans (le_mul_of_one_le_right h.nonneg (by exact_mod_cast hn))

private theorem repeating (hb : Budget α f d C) (ha : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (h : Links d m n R) (hr : R i r) (hmin : ∀ j s, R j s → r ≤ s) :
    ∃ B : K, height B ≤ 3 * C * n ∧ ∀ j s, R j s →
      chunk α f d (i+r) (s-r) = (1 - α ^ (s-r)) * B := by
  by_cases he : ∃ p t, R p t ∧ r < t
  · obtain ⟨p,t,ht,hrt⟩ := he
    have hu : t - r ≤ n := by have := h.short ht; omega
    let a := chunk α f d (i+r) (t-r)
    refine ⟨a / (1 - α ^ (t-r)), ?_, fun j s hs => ?_⟩
    · have h₁ := height_sub_le (1 : K) (α ^ (t-r))
      rw [height_one] at h₁
      apply (height_div_le ..).trans
      unfold a
      linarith only [h₁, hb.pow hu, hb.le (i+r) hu, hb.log (Nat.zero_le _ |>.trans_lt (h.short ht))]
    · rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr (ha _ (by omega)).symm)]
      exact commuting α f h hr hs ht (hmin j s hs) hrt.le
  · refine ⟨0, by rw [height_zero]; have := hb.nonneg; positivity, fun j s hs => ?_⟩
    have hsr : s ≤ r := le_of_not_gt fun h' => he ⟨j,s,hs,h'⟩
    simp [Nat.sub_eq_zero_of_le hsr]

theorem short (hb : Budget α f d C) (ha : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (h : Links d m n R) :
    ∃ A B : K, height A ≤ 6 * C * n ∧ height B ≤ 6 * C * n ∧
      ∀ j s, R j s → chunk α f d j s = A - α ^ s * B := by
  have hc := hb.nonneg
  have hz : 0 ≤ 6 * C * n := by positivity
  by_cases he : ∃ r i, R i r
  · let r := Nat.find he
    obtain ⟨i,hi⟩ : ∃ i, R i r := Nat.find_spec he
    have hmin (j s : ℕ) (hs : R j s) : r ≤ s := Nat.find_min' he ⟨j,hs⟩
    obtain ⟨B,hB,hper⟩ := repeating hb ha h hi hmin
    have hr := h.short hi
    refine ⟨chunk α f d i r + α ^ r * B, B, ?_, by linarith only [hB,hz], fun j s hs => ?_⟩
    · apply (height_add_le ..).trans
      linarith only [hb.le i hr.le, hb.log ((Nat.zero_le _).trans_lt hr), hb.pow hr.le, hB,
        height_mul_le (α^r) B]
    have hrs := hmin j s hs
    have hsm := (h.short hs).le.trans (show n ≤ m by have := h.room; omega)
    rw [chunk_eq α f (block_mono (h.first hs hi) hsm)]
    have heq := chunk_add α f d i r (s-r)
    have hpow := pow_add α r (s-r)
    rw [Nat.add_sub_of_le hrs] at heq hpow
    rw [heq, hper j s hs, hpow]
    ring
  · exact ⟨0,0,by rwa [height_zero],by rwa [height_zero],fun j s hs => (he ⟨s,j,hs⟩).elim⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.BetaExpansion
