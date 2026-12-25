module

public import TruthMines.Results.IsingGap.Walsh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-site projections are diagonal on spin products. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem coeff_add (f g : Obs V) (S : Finset V) :
    coeff (f + g) S = coeff f S + coeff g S := by
  simp [coeff, add_mul, sum_add_distrib, mul_add]

theorem coeff_sub (f g : Obs V) (S : Finset V) :
    coeff (f - g) S = coeff f S - coeff g S := by
  simp [coeff, sub_mul, sum_sub_distrib, mul_sub]

theorem coeff_scale (a : ℝ) (f : Obs V) (S : Finset V) :
    coeff (a • f) S = a * coeff f S := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Obs V) (S : Finset V) :
    coeff (∑ i ∈ s, f i) S = ∑ i ∈ s, coeff (f i) S := by
  simp only [coeff, Finset.sum_apply, sum_mul, ← mul_sum]
  rw [sum_comm]

theorem coeff_spin (i : V) (f : Obs V) (S : Finset V) :
    coeff (spin i * f) S = coeff f (S ∆ {i}) := by
  simp only [coeff, word_toggle, Pi.mul_apply, mul_comm, mul_assoc]

theorem coeff_refl (i : V) (f : Obs V) (S : Finset V) :
    coeff (refl i f) S = if i ∈ S then -coeff f S else coeff f S := by
  unfold coeff
  rw [← sum_flip (fun x => refl i f x * word S x) i]
  by_cases h : i ∈ S <;> simp [h, refl, word_flip, sum_neg_distrib]

theorem coeff_part (i : V) (f : Obs V) (S : Finset V) :
    coeff (part i f) S = if i ∈ S then coeff f S else 0 := by
  have he : part i f = (2⁻¹ : ℝ) • (f - refl i f) := by
    ext x; simp only [part, refl, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [he, coeff_scale, coeff_sub, coeff_refl]
  split <;> ring

theorem coeff_avg (i : V) (f : Obs V) (S : Finset V) :
    coeff (avg i f) S = if i ∈ S then 0 else coeff f S := by
  have he : avg i f = f - part i f := by
    ext x; simp only [part, avg, Pi.sub_apply]; ring
  rw [he, coeff_sub, coeff_part]
  split <;> ring

theorem coeff_one (S : Finset V) : coeff (1 : Obs V) S = if S = ∅ then 1 else 0 := by
  rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · subst S
    simp [coeff, State]
  · have hh : part i (1 : Obs V) = 0 := by ext x; simp [part]
    have he := coeff_part i (1 : Obs V) S
    rw [hh, ite_eq_left hi] at he
    rw [← he, ite_eq_right (ne_empty_of_mem hi)]
    simp [coeff]

theorem diff_zero_constant {f : Obs V} (h : ∀ i, diff i f = 0) :
    ∀ x, f x = coeff f ∅ := by
  intro x
  rw [← expansion f x, sum_eq_single ∅]
  · simp
  · intro S _ hs
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hs
    have hh := coeff_part i f S
    rw [← spin_diff, h, mul_zero, ite_eq_left hi] at hh
    rw [← hh]; simp [coeff]
  · simp

end TruthMines.Results.IsingGap
