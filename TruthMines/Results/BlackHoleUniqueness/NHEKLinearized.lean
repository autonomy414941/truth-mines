module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Results.BlackHoleUniqueness.Calculus4
public import TruthMines.Results.BlackHoleUniqueness.LegendrePoly

/-!
# 4D Near-Horizon Extremal Kerr Domain, Determinant, and Horizon Locus

Basic domain inequalities, non-degenerate Lorentzian determinant identity (`det_nhekMetric4`,
`det_nhekMetric4_neg`), `Fin 4` case-splitting helper (`forall_fin4`), and two-sided horizon locus
`nhekHorizon4` for the 4D Near-Horizon Extremal Kerr limit `nhekMetric4 a₀` at scaling parameter
`s = 0` in `HorizonCurvatureAndReflection.lean`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set

namespace TruthMines.BlackHoleUniqueness

/-- Numeral-clean `Fin 4` case split substituting literal `0, 1, 2, 3` (avoiding `⟨k, _⟩`). -/
lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma one_sub_sq_pos_of_mem_nhekDomain4 {x : Vec4} (hx : x ∈ nhekDomain4) :
    0 < 1 - (x 2) ^ 2 := by
  have hlt : -1 < x 2 ∧ x 2 < 1 := abs_lt.mp hx
  nlinarith [hlt.1, hlt.2]

private lemma one_add_sq_pos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity

lemma det_nhekMetric4 (a₀ : ℝ) {x : Vec4} (hx : x ∈ nhekDomain4) :
    (nhekMetric4 a₀ x).det = -4 * a₀ ^ 8 * (1 + (x 2) ^ 2) ^ 2 := by
  have hy : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have h1 : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, nhekMetric4, Matrix.det_fin_three]
  unfold extKerrGamma0 extKerrGyy extKerrGpp
  field_simp [hy, h1]

lemma det_nhekMetric4_neg {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4) :
    (nhekMetric4 a₀ x).det < 0 := by
  rw [det_nhekMetric4 a₀ hx]
  have h1 : 0 < (1 + (x 2) ^ 2) ^ 2 := by positivity
  have ha8 : 0 < a₀ ^ 8 := by positivity
  nlinarith

/-- Two-sided degenerate Killing horizon hypersurface `{x = (v, r, y, φ) | r = 0 ∧ |y| < 1}` of
`nhekMetric4 a₀` and `distortedExtremalKerrMetric4 a₀ N q`. -/
def nhekHorizon4 : Set Vec4 :=
  {x : Vec4 | x 1 = 0 ∧ |x 2| < 1}

end TruthMines.BlackHoleUniqueness
