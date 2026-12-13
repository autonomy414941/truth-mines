module

public import TruthMines.FourierTail.Profile

/-!
# Admissible distance tails and their probability masses
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

/-- The prescribed observation distances need only decrease at least geometrically. -/
structure Grid (t : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  start : t 0 ≤ 1
  drop : ∀ i, 2 * t (i+1) ≤ t i

/-- These are cumulative probabilities at the thresholds, so they increase
with the index. The unassigned probability may stay at distance zero. -/
structure Admissible {a b : ℝ} (M : Budget a b) (d : ℕ) (t g : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ g i
  mono : Monotone g
  unit : ∀ i, g i ≤ 1
  square : ∀ N : ℕ, ∑ i ∈ range (N+1), (M.weight d (t i) * g i)^2 ≤ 1

variable {a b : ℝ} {M : Budget a b} {d : ℕ} {t g : ℕ → ℝ}

lemma Grid.decreasing (H : Grid t) : StrictAnti t :=
  strictAnti_nat_of_succ_lt (fun i => by linarith [H.pos (i+1), H.drop i])

lemma Grid.unit (H : Grid t) (i : ℕ) : t i ≤ 1 :=
  (H.decreasing.antitone (Nat.zero_le i)).trans H.start

lemma Grid.sum_le (H : Grid t) (N : ℕ) : ∑ i ∈ range N, t i ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ range N, 2 * (t i - t (i+1)) :=
      sum_le_sum fun i _ => by linarith [H.drop i]
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_range_sub']
      linarith [H.start,H.pos N]

def increment (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => g 0
  | i+1 => g (i+1) - g i

lemma cumulative (g : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1), increment g i = g N := by
  induction N with
  | zero => simp [increment]
  | succ N ih => rw [sum_range_succ,ih,increment,add_sub_cancel]

namespace Admissible

variable (A : Admissible M d t g)
include A

lemma positive (i : ℕ) : 0 ≤ increment g i := by
  cases i with
  | zero => exact A.nn 0
  | succ i => exact sub_nonneg.mpr (A.mono (Nat.le_succ i))

lemma le (i : ℕ) : increment g i ≤ g i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact sub_le_self _ (A.nn i)

lemma prefix_le (N : ℕ) : ∑ i ∈ range N, increment g i ≤ 1 := by
  cases N with
  | zero => simp
  | succ N => rw [cumulative]; exact A.unit _

end Admissible

end TruthMines.FourierTail
