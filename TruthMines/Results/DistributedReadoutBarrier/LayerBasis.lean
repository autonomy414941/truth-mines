module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Coherent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! The normalized sum and difference define a transition between two-outcome measurements. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open Finset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[expose] public def had (r : ℝ) : Fin 2 → Fin 2 → E →L[ℂ] E :=
  let S := (r:ℂ) • (1 : E →L[ℂ] E)
  ![![S, S], ![S, -S]]

@[expose] public def dual (r : ℝ) (u v : E) : Fin 2 → E :=
  ![(r:ℂ) • (u+v), (r:ℂ) • (u-v)]

private theorem half (r : ℝ) (hr : r^2 = 1/2) (u : E) :
    (r:ℂ) • (r:ℂ) • (u+u) = u := by
  rw [smul_smul, ← pow_two, ← Complex.ofReal_pow, hr, ← two_smul ℂ u, smul_smul]
  push_cast
  norm_num

private theorem length (r : ℝ) (hr : r^2 = 1/2) (u v : E) :
    ∑ i, ‖dual r u v i‖^2 = ‖u‖^2 + ‖v‖^2 := by
  simp only [Fin.sum_univ_two, dual, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hr]
  linarith [parallelogram_law_with_norm ℂ u v]

private theorem transform (r : ℝ) (z : Fin 2 → E) :
    mix (had r) z = dual r (z 0) (z 1) := by
  funext i
  fin_cases i <;> simp [mix, had, Fin.sum_univ_two, dual, smul_add, sub_eq_add_neg]

public theorem had_transition (r : ℝ) (hr : r^2 = 1/2) (u v : E) :
    Transition (had r) ![u, v] (dual r u v) (‖u‖^2 + ‖v‖^2) := by
  constructor
  · intro z
    rw [transform, length r hr, Fin.sum_univ_two]
  · intro i
    rw [transform]
    fin_cases i
    · change (r:ℂ) • ((r:ℂ) • (u+v) + (r:ℂ) • (u-v)) = u
      rw [← smul_add, show u+v+(u-v) = u+u by abel]
      exact half r hr u
    · change (r:ℂ) • ((r:ℂ) • (u+v) - (r:ℂ) • (u-v)) = v
      rw [← smul_sub, show u+v-(u-v) = v+v by abel]
      exact half r hr v
  · intro j w
    fin_cases j <;>
      simp [had, Fin.sum_univ_two, dual, -Complex.coe_smul, inner_smul_left, inner_smul_right,
        inner_add_left, inner_sub_left, mul_sub]
    ring
  · simp [Fin.sum_univ_two]
  · exact length r hr u v

public theorem had_comm (r : ℝ) (B : Fin 2 → E →L[ℂ] E) (i j : Fin 2) :
    Commute (had r i j) (B j) := by
  fin_cases i <;> fin_cases j <;> simp [had, Commute, SemiconjBy]

private theorem hom (D : E →L[ℂ] E) (r : ℝ) (hr : r ^ 2 = 1/2) (u : E) :
    (⟪(r:ℂ) • u, D ((r:ℂ) • u)⟫_ℂ).re = (⟪u, D u⟫_ℂ).re / 2 := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← pow_two, ← Complex.ofReal_pow, hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

public theorem totals (r : ℝ) (hr : r^2 = 1/2) (A B : Fin 2 → E →L[ℂ] E) (u v : E) :
    total A ![u,v] + total B (dual r u v) =
      (⟪u, A 0 u⟫_ℂ).re + (⟪v, A 1 v⟫_ℂ).re +
      ((⟪u+v, B 0 (u+v)⟫_ℂ).re + (⟪u-v, B 1 (u-v)⟫_ℂ).re)/2 := by
  simp only [total, Fin.sum_univ_two, dual, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hom _ r hr, hom _ r hr]
  ring

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
