module

public import TruthMines.Results.TriangulatedCycle.Area
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Boundary calculations on the compressed circle

In addition to orthogonal distance coordinates, use a weighted
combination of three waves as the second coordinate. The weights
are chosen together with the local bound on six determinants.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TriangulatedCycle

variable {V F : Type*} [Fintype F] {m k t d s : ℕ} {K : Filling V F m}

def tent (k d s : ℕ) : ℕ := min (min s (6*k-s)) d

private theorem tent_sum (hd : d ≤ 3*k) :
    (∑ s ∈ range (6*k), tent k d s) = d*(6*k-d) := by
  let c := 6*k-2*d
  have ha : 6*k = d + (c+d) := by unfold c; omega
  rw [ha, sum_range_add, sum_range_add]
  have hmid : (∑ s ∈ range c, tent k d (d+s)) = c*d := by
    rw [sum_const_nat (m := d), card_range]
    intro i hi
    rw [mem_range] at hi
    unfold tent
    omega
  have hout : (∑ s ∈ range d, (tent k d s + tent k d (d+(c+s)))) = d*d := by
    rw [sum_const_nat (m := d), card_range]
    intro i hi
    rw [mem_range] at hi
    unfold tent
    omega
  rw [sum_add_distrib] at hout
  rw [hmid, add_left_comm, hout, ← Nat.add_mul, Nat.mul_comm (c+d)]
  congr 1
  omega

private theorem tooth_gap (hs : s < 6*k) (hd : d ≤ 6*k) (t : ℕ) :
    tooth k (t+d) (back k t s) - tooth k (t+d) (front t s) =
      2 * (tent k (min d (6*k-d)) s : ℤ) := by
  unfold tooth back front tent wave
  split <;> omega

/-- Two perpendicular heights cover at least 18k² lattice points. -/
theorem cross_sweep (k : ℕ) : sweep k 0 (tooth k (3*k)) = 18*k^2 := by
  have hc : ∀ s ∈ range (6*k), #(ribbon k 0 (tooth k (3*k)) s) = 2*tent k (3*k) s := by
    intro i hi
    have hg := tooth_gap (mem_range.mp hi) (d := 3*k) (by omega) 0
    rw [zero_add, show min (3*k) (6*k-3*k) = 3*k by omega] at hg
    rw [ribbon, Int.card_Ico]
    omega
  rw [sweep, sum_congr rfl hc, ← mul_sum, tent_sum (by omega),
    show 6*k-3*k = 3*k by omega]
  ring

def mix {α : Type*} (a b c : α → ℤ) (x : α) : ℤ := 5*(a x + b x) + 3*c x

def opposite (k : ℕ) (H : V → ℤ) (x : V) : ℤ := 6*k-H x

theorem Trace.opposite {H : V → ℤ} (h : Trace K k 1 H (tooth k t))
    (hm : 0 < m) (ht : t ≤ 6*k) :
    Trace K k 1 (opposite k H) (tooth k (t+6*k)) where
  short := by
    intro x y he
    have := h.short he.symm
    unfold TriangulatedCycle.opposite
    omega
  rim := by
    intro i hi
    rw [TriangulatedCycle.opposite, h.rim i hi]
    have := pos_le (k := k) hm hi
    unfold tooth wave
    omega

theorem Trace.mix {A B C : V → ℤ} {a b c : ℤ → ℤ}
    (ha : Trace K k 1 A a) (hb : Trace K k 1 B b) (hc : Trace K k 1 C c) :
    Trace K k 13 (mix A B C) (mix a b c) where
  short := by
    intro x y he
    have := ha.short he
    have := hb.short he
    have := hc.short he
    unfold TriangulatedCycle.mix
    omega
  rim := by
    intro i hi
    simp only [TriangulatedCycle.mix, ha.rim i hi, hb.rim i hi, hc.rim i hi]

theorem mix_sweep (k t : ℕ) :
    sweep k t (mix (tooth k (t+k)) (tooth k (t+5*k)) (tooth k (t+3*k))) = 154*k^2 := by
  have hc : ∀ s ∈ range (6*k),
      #(ribbon k t (mix (tooth k (t+k)) (tooth k (t+5*k)) (tooth k (t+3*k))) s) =
        20*tent k k s + 6*tent k (3*k) s := by
    intro i hi
    rw [mem_range] at hi
    have h₁ := tooth_gap hi (d := k) (by omega) t
    have h₂ := tooth_gap hi (d := 5*k) (by omega) t
    have h₃ := tooth_gap hi (d := 3*k) (by omega) t
    rw [show min k (6*k-k) = k by omega] at h₁
    rw [show min (5*k) (6*k-5*k) = k by omega] at h₂
    rw [show min (3*k) (6*k-3*k) = 3*k by omega] at h₃
    rw [ribbon, Int.card_Ico]
    unfold mix
    omega
  rw [sweep, sum_congr rfl hc, sum_add_distrib, ← mul_sum, ← mul_sum,
    tent_sum (by omega), tent_sum (by omega), show 6*k-k = 5*k by omega,
    show 6*k-3*k = 3*k by omega]
  ring

end TruthMines.Results.TriangulatedCycle
