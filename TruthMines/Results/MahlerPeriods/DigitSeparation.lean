module

public import TruthMines.Results.MahlerPeriods.DigitInequality
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Disjoint blocks in irrational curve periods

Any two nonoverlapping blocks of length n beginning in the first Cn
positions are different once n is large enough.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Core.NumberTheory.Transcendence CurvePeriods Filter Matrix

attribute [local instance] Core.NumberTheory.Arith.primes_fact

private theorem rows_mem {x : ℝ} (hp : (x : ℂ) ∈ Curves.periodField) :
    ∀ i j, rows x i j ∈ PeriodReal := by
  have hx := mem_periodReal.mpr hp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rows, hx]

theorem separated {b : ℕ} {x : ℝ} (hb : 1 < b) (hx : Irrational x)
    (hp : (x : ℂ) ∈ Curves.periodField) (C : ℕ) :
    ∀ᶠ n in atTop, ∀ i j : ℕ, i + n ≤ j → j ≤ C * n →
      block (digit b x) n i ≠ block (digit b x) n j := by
  obtain ⟨S, hS⟩ := base_primes hb
  obtain ⟨W, hW, h⟩ := RPInteger.assemblyStep IntegerTheorem.assembled S (Fin 3)
    (by decide) (rows x) (fun _ => 1)
    (linearIndependent_rows_of_det_ne_zero (A := rows x) (by simp [det_fin_three, rows]))
    (fun p => linearIndependent_rows_of_det_ne_zero (A := (1 : Matrix (Fin 3) (Fin 3)
      ℚ_[p.val.val])) (by simp)) (rows_mem hp)
    (by intros; simp [Matrix.one_apply]; split <;> simp)
    ((C : ℝ) + 1)⁻¹ (by positivity)
  have he := (eventually_all_finset W).mpr fun w hw => avoids_subspace hb hx w (hW w hw)
  filter_upwards [digit_inequality hb hS C x, he] with n hn hn' i j hij hj heq
  have hh := hn i j (by omega) hj heq
  obtain ⟨w, hw, hmem⟩ := h (triple b x i j) (triple_ne_zero hb x i j)
    (by simpa only [one_mulVec] using hh)
  exact hn' w hw i j hij hmem

end TruthMines.MahlerPeriods.Digits
