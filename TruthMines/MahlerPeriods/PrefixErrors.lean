module

public import TruthMines.MahlerPeriods.CommonWindows
public import TruthMines.MahlerPeriods.FiniteWords

/-!
# Uniform separation from finite words of linear complexity

The competitor is an arbitrary length-N word. The alphabet and
factor counts are tested only within that prefix.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence Filter Finset

variable {b K N : ℕ} {d : ℕ → ℤ} {x : ℝ}

/-- Hamming distance from the first N digits to a length-N word. -/
def distance (b : ℕ) (x : ℝ) (d : ℕ → ℤ) (N : ℕ) : ℕ :=
  #{i ∈ range N | digit b x i ≠ d i}

theorem PrefixBound.realize (h : PrefixBound d N K) (hb : 1 < b)
    (hd : ∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) (x : ℝ) :
    ∃ y : ℝ, LinearBound b y (K + 1) ∧ hamming b x y N = distance b x d N := by
  obtain ⟨y, hy, he⟩ := h.extend hb hd
  refine ⟨y, hy, ?_⟩
  rw [hamming, errors, Nat.Ico_zero_eq_range, distance]
  exact congrArg Finset.card (filter_congr fun i hi => by rw [he i (mem_range.mp hi)])

/-- The minimum distance to a length-N word with at most K n
length-n factors, divided by log N, tends to infinity. -/
theorem prefix_distance_growth (hb : 1 < b) (hx : Irrational x)
    (ha : IsAlgebraic Curves.periodField (x : ℂ)) (K : ℕ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ → ℤ, (∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) →
      PrefixBound d N K → C * Real.log N < (distance b x d N : ℝ) := by
  filter_upwards [hamming_growth hb hx ha (K + 1) C] with N hN d hd h
  obtain ⟨y, hy, he⟩ := PrefixBound.realize h hb hd x
  rw [← he]
  exact hN _ hy

end TruthMines.MahlerPeriods.Digits
