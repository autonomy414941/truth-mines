module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Normalized
public import TruthMines.Results.ContinuedFractions.Transitions
public import TruthMines.Results.ContinuedFractions.Splitting
import Mathlib.Tactic.Linarith

/-!
# Bounds for the three matrices in a transition

Each of the three corrections to the normalized reference word is
O(1/q) entrywise, with q the continuant of the common prefix.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix

inductive Part
  | fixed | first | second
  deriving DecidableEq

instance : Fintype Part := ⟨{.fixed, .first, .second}, by intro t; cases t <;> simp⟩

def Part.weight : Part → ℚ
  | .fixed => 1
  | _ => 0

theorem Part.bound (t : Part) : |t.weight| ≤ 1 := by cases t <;> simp [weight]

namespace Jump

variable {d : ℕ → ℤ} {b p H : ℕ} (J : Jump d p H)

def N := normalized d J.start J.length

def piece : Part → Mat ℚ
  | .fixed => J.run.period.fixed J.N
  | .first => J.run.period.first J.N
  | .second => J.run.period.second J.N

def c := center d J.start p

def c' := center d (J.start+J.length) p

def divisor := 1 + J.N 0 1 * J.c'

theorem full : J.run.period.full = product d J.start J.run.length := by
  rw [TracePeriod.full, J.run.full, product]

theorem den : (J.run.period.den : ℚ) = (product d J.start J.run.length).trace := by
  rw [← J.full, TracePeriod.full, liftMat_trace]
  rfl

variable (hd : Alphabet d b)
include hd

theorem divisor_ge : 1 ≤ J.divisor :=
  le_add_of_nonneg_right (mul_nonneg (hd.norm_nonneg ..) (hd.norm_nonneg ..))

theorem den_ge : q d J.start J.run.length ≤ (J.run.period.den : ℚ) := by
  rw [J.den, trace_fin_two]
  exact le_add_of_nonneg_right (hd.product_nonneg ..)

theorem inv_bound : |J.run.period.invDen| ≤ (q d J.start p)⁻¹ := by
  have he : q d J.start p ≤ q d J.start J.run.length := by
    unfold q product
    simp only [liftMat_apply]
    exact_mod_cast hd.mono J.start J.run.lower
  have h := he.trans (J.den_ge hd)
  rw [TracePeriod.invDen, abs_inv, abs_of_pos ((hd.q_pos ..).trans_le h)]
  exact inv_anti₀ (hd.q_pos ..) h

theorem error_bound (r s : Fin 2) :
    |J.run.period.errorPart J.N r s| ≤ 2 * (q d J.start p)⁻¹ := by
  rw [TracePeriod.errorPart, J.full]
  exact hd.adj_small J.run.lower J.lower (J.den_ge hd) _ _

omit hd in
private theorem estimate {t e n D z : ℚ}
    (ht : |t| ≤ z) (hz : z ≤ 1) (he : |e| ≤ 2*z) (hn : |n| ≤ 1) (hD : |D| = 1) :
    |(1-4*D*t^2)*(n-e) - n| ≤ 14*z ∧
    |e-2*D*t^2*n| ≤ 14*z ∧ |t*(n-2*e)| ≤ 14*z := by
  have hp := (abs_nonneg _).trans ht
  have he' := abs_le.mp he
  have hn' := abs_le.mp hn
  have ht' : |D*t^2| ≤ z := by
    rw [abs_mul, hD, one_mul, abs_pow, sq]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht.trans hz)).trans ht
  have h₁ : |D*t^2*(n-e)| ≤ z*3 := by
    rw [abs_mul]
    exact mul_le_mul ht' (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hp
  have h₂ : |D*t^2*n| ≤ z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans ht'
  have h₃ : |t*(n-2*e)| ≤ z*5 := by
    rw [abs_mul]
    exact mul_le_mul ht (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hp
  have := abs_le.mp h₁
  have := abs_le.mp h₂
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    h₃.trans (by linarith)⟩

theorem piece_bound (t : Part) (r s : Fin 2) :
    |J.piece t r s - t.weight * J.N r s| ≤ 14 * (q d J.start p)⁻¹ := by
  have hD : |J.run.period.full.det| = 1 := by rw [J.full, abs_det]
  have h := estimate (J.inv_bound hd) (inv_le_one_of_one_le₀ (hd.q_one ..))
    (J.error_bound hd r s) (hd.norm_abs J.start J.length r s) hD
  cases t <;> simp only [piece, Part.weight, TracePeriod.fixed, TracePeriod.first,
    TracePeriod.second, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, zero_mul,
    sub_zero, one_mul] <;> first | exact h.1 | exact h.2.1 | exact h.2.2

end Jump
end TruthMines.ContinuedFractions
