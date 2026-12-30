module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Forms
public import TruthMines.Core.NumberTheory.ContinuedFractions.Tails
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Lagrange's criterion

An infinite continued fraction on a bounded positive alphabet is
ultimately periodic exactly when its value satisfies a nonzero
rational polynomial of degree at most two.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ContinuedFractions

variable {b : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ}

private theorem of_integral {y : ℝ} (h : ∀ a s t : ℤ,
    (a : ℝ) + 2*s*y + t*y^2 = 0 → a = 0 ∧ s = 0 ∧ t = 0) : Nonquadratic y := by
  intro r s t he
  have hr := r.den_ne_zero
  have hs := s.den_ne_zero
  have ht := t.den_ne_zero
  obtain ⟨h₁,h₂,h₃⟩ := h (2*r.num*s.den*t.den) (s.num*r.den*t.den)
    (2*t.num*r.den*s.den) (by
      push_cast
      simp only [Rat.cast_def] at he
      field_simp at he
      linear_combination 2 * he)
  simp [hr,hs,ht] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b)
include hx

include hd

private theorem next_eq {i j : ℕ} (h : x i = x j) :
    d i = d j ∧ x (i+1) = x (j+1) := by
  have he : (d i : ℝ) + x (i+1) = d j + x (j+1) := by
    apply mul_left_cancel₀ (hx.positive i).ne'
    rw [hx.step i, h, hx.step j]
  have h₁ : (d i : ℝ) < d j + (1 : ℝ) := by
    linarith only [he, hx.positive (i+1), hx.lt_one hd (j+1)]
  have h₂ : (d j : ℝ) < d i + (1 : ℝ) := by
    linarith only [he, hx.positive (j+1), hx.lt_one hd (i+1)]
  have h' : d i = d j := by
    norm_cast at h₁ h₂
    omega
  rw [h'] at he
  exact ⟨h', add_left_cancel he⟩

theorem nonquadratic_of_not_periodic (h : ¬ UltimatelyPeriodic d) : Nonquadratic (x 0) := by
  have hi : Function.Injective x := by
    intro i j he
    have hh (k : ℕ) : x (i+k) = x (j+k) := by
      induction k with
      | zero => exact he
      | succ k ih => exact ((next_eq hx) hd ih).2
    rcases lt_trichotomy i j with hl | hl | hl
    · exact (h ⟨i,j,hl,fun k => ((next_eq hx) hd (hh k)).1⟩).elim
    · exact hl
    · exact (h ⟨j,i,hl,fun k => ((next_eq hx) hd (hh k).symm).1⟩).elim
  apply of_integral
  intro a s t he
  by_contra hn
  exact Set.infinite_range_of_injective hi ((TruthMines.Core.NumberTheory.ContinuedFractions.Expansion.finite_of_quadratic hx) hd he hn)

theorem not_periodic (h : Nonquadratic (x 0)) : ¬ UltimatelyPeriodic d := by
  rintro ⟨i,j,hij,he⟩
  have hl : TruthMines.Core.NumberTheory.ContinuedFractions.tail d i = TruthMines.Core.NumberTheory.ContinuedFractions.tail d j := funext he
  have hx' := hx.tail i
  rw [hl] at hx'
  have hv : x i = x j := congrFun (hx'.unique (hd.tail j) (hx.tail j)) 0
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  rw [add_assoc] at hv
  have hm := hx.transfer i (k+1)
  rw [← hv] at hm
  obtain ⟨_,_,hh⟩ := hx.nonquadratic h i (-(word d i (k+1) 1 0 : ℚ))
    ((word d i (k+1) 0 0 : ℚ) - word d i (k+1) 1 1) (word d i (k+1) 0 1 : ℚ)
    (by push_cast; linear_combination hm)
  rw [word_right] at hh
  exact (hd.pos i k).ne' (by exact_mod_cast hh)

end Expansion

theorem nonquadratic_iff (hd : Alphabet d b) :
    Nonquadratic (value d) ↔ ¬ UltimatelyPeriodic d := by
  obtain ⟨x,hx⟩ := hd.exists_expansion
  rw [hx.value_eq hd]
  exact ⟨(TruthMines.Core.NumberTheory.ContinuedFractions.Expansion.not_periodic hx) hd, (TruthMines.Core.NumberTheory.ContinuedFractions.Expansion.nonquadratic_of_not_periodic hx) hd⟩

end TruthMines.Core.NumberTheory.ContinuedFractions
