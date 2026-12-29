import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra of the moment and escape tests. This file does not formalize
the geometric PDE or the passage to a measure. -/
namespace StationaryJets
open Finset

/-- The full trace term in the symbol of the stress identity vanishes on
the null cone. The test P is the derivative of the quadratic form. -/
theorem stress {X P Q L : ℝ} (null : Q = 0) :
    (X * P) * (X * P - Q * L / 2) = (X * P)^2 := by
  rw [null]
  ring

/-- Slot exchange in an affine combination. A positive parameter cannot
belong to a form strictly smaller than the combination when all forms
are bounded by that combination. -/
theorem active {ι : Type*} [Fintype ι]
    (w h : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (a : ℝ) (mean : ∑ i, w i * h i = a)
    (above : ∀ i, h i ≤ a) (i : ι) (hi : 0 < w i) : h i = a := by
  have hp : ∀ j ∈ (univ : Finset ι), 0 ≤ w j * (a - h j) :=
    fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (above j))
  have zero : ∑ j, w j * (a - h j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, one, mean, one_mul, sub_self]
  have hle : w i * (a - h i) ≤ ∑ j, w j * (a - h j) :=
    single_le_sum hp (mem_univ i)
  rw [zero] at hle
  by_contra hne
  have hs := lt_of_le_of_ne (above i) hne
  exact (not_lt.mpr hle) (mul_pos hi (sub_pos.mpr hs))

/-- The measured derivative cannot vanish when all active derivatives
have one strict sign. Use this also on the negated family. -/
theorem strict {ι : Type*} [Fintype ι]
    (w h p : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (a : ℝ) (mean : ∑ i, w i * h i = a)
    (above : ∀ i, h i ≤ a) (sign : ∀ i, h i = a → 0 < p i) :
    0 < ∑ i, w i * p i := by
  have point (i : ι) (hi : 0 < w i) : 0 < w i * p i :=
    mul_pos hi (sign i (active w h hw one a mean above i hi))
  have nonneg (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ w i * p i := by
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact (point i h).le
  have pos : ∃ i, 0 < w i := by
    by_contra! neg
    have z : ∀ i, w i = 0 := fun i => le_antisymm (neg i) (hw i)
    simp [z] at one
  obtain ⟨i, hi⟩ := pos
  exact lt_of_lt_of_le (point i hi) (single_le_sum nonneg (mem_univ i))

/-- The derivative of normal momentum on the null stationary Kasner slab. -/
theorem kasner {z n m : ℝ} (hz : 0 < z)
    (null : n/z^4 = z^2*m^2) :
    2*n/z^5 + z*m^2 = 3*z*m^2 := by
  field_simp at null ⊢
  linarith only [null]

/-- Exponential loss in the number of untouched slots is avoided.
A fixed power of k absorbs the displacement of a fixed number of slots. -/
theorem slots {k A M : ℝ} (hk : 0 < k) (ha : 0 < A) :
    k*(k*M/(A*k)^2) = M/A^2 := by
  field_simp

end StationaryJets
