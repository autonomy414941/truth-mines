module

public import TruthMines.Results.PositiveTwists.Primitive

/-! # Functional equation and nonvanishing of the pole-cleared reference factors -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Native

open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {ℓ : Nat.Primes}

theorem completed_fe (hχ : χ.IsPrimitive) (s : ℂ) :
    completed χ s = χ.rootNumber * completed χ⁻¹ (1-s) := by
  by_cases hq : q = 1
  · subst q
    by_cases h0 : s = 0
    · simp [completed, h0, at_one, at_zero, rootNumber_modOne]
    by_cases h1 : s = 1
    · simp [completed, h1, at_one, at_zero, rootNumber_modOne]
    have h0' : 1-s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h1' : 1-s ≠ 1 := fun e => h0 (by linear_combination -e)
    rw [completed_eq χ h0 h1, completed_eq χ⁻¹ h0' h1', ite_eq_left rfl,
      sub_sub_cancel, normalizedCompletion_fe hχ]
    simp only [ite_true]
    ring
  rw [completed, completed, ite_eq_right hq, ite_eq_right hq, normalizedCompletion_fe hχ]

theorem right_ne (hχ : χ.IsPrimitive) (hs : 1/2 < s.re) : completed χ s ≠ 0 := by
  by_cases hq : q = 1
  · subst q
    by_cases h1 : s = 1
    · simp [completed, h1, at_one]
    have h0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; norm_num at hs
    rw [completed_eq _ h0 h1, ite_eq_left rfl]
    exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))) (native_ne _ hs (.inr h1))
  rw [completed, ite_eq_right hq]
  exact native_ne _ hs (.inl (nontriv hχ hq))

theorem completed_ne (hχ : χ.IsPrimitive) (hs : s.re ≠ 1/2) : completed χ s ≠ 0 := by
  rcases lt_or_gt_of_ne hs with h|h
  · have hn : χ.rootNumber ≠ 0 :=
      norm_pos_iff.mp ((norm_rootNumber _ hχ).symm ▸ zero_lt_one)
    rw [completed_fe hχ]
    exact mul_ne_zero hn (right_ne (dual_prim hχ) (by rw [sub_re, one_re]; linarith))
  exact right_ne hχ h

def value (Q : Quadratic ℓ) (i : Idx ℓ) (s : ℂ) : ℂ :=
  match i.1 with
  | .std => completed (joint Q.χ i.2.η) s
  | .sym => completed i.2.η s
  | .alt => 1

def root (Q : Quadratic ℓ) (i : Idx ℓ) : ℂ :=
  match i.1 with
  | .std => (joint Q.χ i.2.η).rootNumber
  | .sym => i.2.η.rootNumber
  | .alt => 1

variable (Q : Quadratic ℓ) (i : Idx ℓ)

theorem value_diff : Differentiable ℂ (value Q i) := by
  rcases i with ⟨v,w⟩
  cases v
  · exact completed_diff (joint_prim Q w)
  · exact completed_diff w.prim
  · exact differentiable_const _

theorem value_ne (hs : s.re ≠ 1/2) : value Q i s ≠ 0 := by
  rcases i with ⟨v,w⟩
  cases v
  · exact completed_ne (joint_prim Q w) hs
  · exact completed_ne w.prim hs
  · exact one_ne_zero

theorem value_fe (s : ℂ) : value Q i s = root Q i * value Q (turn i) (1-s) := by
  rcases i with ⟨v,w⟩
  cases v
  · have h := completed_fe (joint_prim Q w) s
    rw [joint_inv, Q.inv] at h
    exact h
  · exact completed_fe w.prim s
  · exact (one_mul _).symm

theorem root_unit : ‖root Q i‖ = 1 := by
  rcases i with ⟨v,w⟩
  cases v
  · exact norm_rootNumber _ (joint_prim Q w)
  · exact norm_rootNumber _ w.prim
  · exact norm_one

theorem root_conj : root Q (turn i) = conj (root Q i) := by
  rcases i with ⟨v,w⟩
  cases v
  · have h := root_sym (joint_prim Q w)
    rw [joint_inv, Q.inv] at h
    exact h
  · exact root_sym w.prim
  · exact (map_one _).symm

end Native

end TruthMines.Results.PositiveTwists
