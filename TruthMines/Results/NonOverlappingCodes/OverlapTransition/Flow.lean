/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Mass

/-!
# Conservation of mass after the halfway point

At any level m in the second half, each pair beyond m either
comes from the original prefix, or uses at least one later term.
After cancellation, the unused mass is an exact weighted sum of
the latter terms plus the remaining prefix pairs.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}
variable {S T : Finset ℕ}

lemma split_square (A B : ℕ → ℝ) (m : ℕ) (hh : h ≤ k) :
    crossTail A B m (Icc 1 k) (Icc 1 k) =
      crossTail A B m (Icc 1 h) (Icc 1 h) +
      crossTail A B m (Icc (h+1) k) (Icc 1 h) +
      crossTail B A m (Icc (h+1) k) (Icc 1 h) +
      crossTail A B m (Icc (h+1) k) (Icc (h+1) k) := by
  have he : Icc 1 k = Icc 1 h ∪ Icc (h+1) k := by
    ext i; simp only [mem_union,mem_Icc]; omega
  have hd : Disjoint (Icc 1 h) (Icc (h+1) k) := by
    apply disjoint_left.mpr
    simp only [mem_Icc]; intros; omega
  rw [over_comm B A m,he]
  unfold crossTail
  simp_rw [sum_union hd,sum_add_distrib]
  ring

lemma late_pairs (A B : ℕ → ℝ) (hh : h ≤ m) (hm : m ≤ h+h+1) :
    crossTail A B m (Icc (h+1) m) (Icc (h+1) m) =
      (rest A h-rest A m)*(rest B h-rest B m) := by
  rw [rest_diff A hh,rest_diff B hh,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_Icc.mp hi
  have := mem_Icc.mp hj
  exact ite_eq_left (by omega)

def flow (A B : ℕ → ℝ) (h m : ℕ) :=
  ∑ i ∈ Icc (h+1) m, A i * rest B (m-i)

lemma mixed (A B : ℕ → ℝ) (hh : h ≤ k) (hk : k ≤ h+h+1) :
    crossTail A B k (Icc (h+1) k) (Icc 1 h) =
      flow A B h k - (rest A h-rest A k)*rest B h := by
  rw [over_rows,rest_diff A hh,sum_mul,flow,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  rw [min_eq_right (by omega),mul_sub]

lemma conserve (f : Segment k A B d)
    (he : rest A h * rest B h = 0) (hh : h ≤ m) (hm : m ≤ h+h+1)
    (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    crossTail A B m (Icc 1 h) (Icc 1 h) + flow A B h m + flow B A h m = d := by
  have g : Segment m A B d :=
    ⟨f.left,f.right,f.first,fun i hi hu => f.step i hi (hu.trans hmk)⟩
  have ht := over_total g hm1
  rw [split_square A B m hh,mixed A B hh hm,mixed B A hh hm,late_pairs A B hh hm] at ht
  linarith only [ht,he]

lemma flow_ge (f : Capped h A B c d) (hh : h < i) (hi : i ≤ h+h+1) :
    A i ≤ flow A B h i := by
  have hu : A i * rest B (i-i) ≤ flow A B h i := by
    refine single_le_sum (f := fun j => A j * rest B (i-j)) ?_ (mem_Icc.mpr ⟨hh,le_rfl⟩)
    intro j hj
    have := mem_Icc.mp hj
    exact mul_nonneg (f.left _) (f.flip.rem_nonneg (by omega))
  simpa using hu

/-- At the root for the first h levels, every subsequent coefficient
through the original cutoff k is at most the initial mass d. -/
lemma late_bound (g : Segment k A B d) (f : Capped h A B c d)
    (he : rest A h * rest B h = 0) (hk : k ≤ h+h+1) (hi : h < i) (hu : i ≤ k) :
    A i + B i ≤ d := by
  have hs := conserve g he hi.le (by omega) (by omega) hu
  linarith only [hs,flow_ge f hi (by omega),flow_ge f.flip hi (by omega),
    over_nonneg (m := i) (S := Icc 1 h) (T := Icc 1 h) f.left f.right]

lemma flow_total (g : Segment k A B d) (he : rest A h * rest B h = 0)
    (hh : 1 ≤ h) (hl : h+h ≤ k) (hu : k ≤ h+h+1) :
    flow A B h k + flow B A h k = d := by
  have hs := conserve g he (by omega : h ≤ k) hu (by omega) le_rfl
  have hz : crossTail A B k (Icc 1 h) (Icc 1 h) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have := mem_Icc.mp hi
    have := mem_Icc.mp hj
    exact ite_eq_right (by omega)
  rwa [hz,zero_add] at hs

end

end TruthMines.NonOverlappingCodes.OverlapTransition
