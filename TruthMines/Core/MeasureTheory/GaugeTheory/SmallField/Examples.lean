/- SPDX-License-Identifier: MIT -/
module

import TruthMines.Core.LinearAlgebra.PauliOperators
import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.WilsonNormalForm

/-!
# A noncommuting Wilson plaquette on the one-site torus

The linear curvature vanishes on this torus, but the two Pauli
directions need not commute. The checked second-order coefficient
therefore tests the ordered loop rather than an abelianized proxy.
-/

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Matrix
open scoped Matrix.Norms.L2Operator Matrix BigOperators

private abbrev Period : Fin 4 → ℕ := fun _ => 1

private def examplePlaquette : Plaquette4D Period :=
  ⟨(0, 0, 1), by decide⟩

private def colourIndex (e : Link4D Period) : Fin 4 := if e.2 = 0 then 1 else 3

private def pauliLinks (e : Link4D Period) : Matrix (Fin 2) (Fin 2) ℂ :=
  TruthMines.Core.LinearAlgebra.pauliMatrix (colourIndex e)

private theorem pauliLinks_hermitian (e : Link4D Period) : (pauliLinks e).IsHermitian :=
  TruthMines.Core.LinearAlgebra.pauliMatrix_conjTranspose (colourIndex e)

private theorem pauliLinks_traceless (e : Link4D Period) : (pauliLinks e).trace = 0 := by
  apply TruthMines.Core.LinearAlgebra.pauliMatrix_trace_of_ne_zero
  unfold colourIndex
  split <;> decide

private theorem shift_single_site (d : Fin 4) : shiftSite (0 : Site4D Period) d = 0 := by
  apply Subsingleton.elim

private theorem normalized_pauli (i : Fin 4) : ‖TruthMines.Core.LinearAlgebra.pauliMatrix i‖ = 1 := by
  have h : TruthMines.Core.LinearAlgebra.pauliMatrix i ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change TruthMines.Core.LinearAlgebra.pauliMatrix i * (TruthMines.Core.LinearAlgebra.pauliMatrix i)ᴴ = 1
    rw [TruthMines.Core.LinearAlgebra.pauliMatrix_conjTranspose, TruthMines.Core.LinearAlgebra.pauliMatrix_sq]
  exact CStarRing.norm_coe_unitary
    (⟨TruthMines.Core.LinearAlgebra.pauliMatrix i, h⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ))

private theorem example_linear : plaquetteLinearCurvature pauliLinks examplePlaquette = 0 := by
  simp [plaquetteLinearCurvature, plaquetteSkewGenerators, examplePlaquette, shift_single_site,
    Fin.sum_univ_four]

private theorem example_budget : plaquetteExpBudget pauliLinks examplePlaquette = 4 := by
  norm_num [plaquetteExpBudget, plaquetteSkewGenerators, examplePlaquette, Fin.sum_univ_four,
    pauliLinks, norm_smul, normalized_pauli]

private theorem example_commutator :
    plaquetteBCHCorrection pauliLinks examplePlaquette =
      (2 : ℂ) • (Complex.I • TruthMines.Core.LinearAlgebra.pauliMatrix 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plaquetteBCHCorrection, plaquetteSkewGenerators, examplePlaquette, shift_single_site,
      commutatorQuadraticFour, pauliLinks, colourIndex, TruthMines.Core.LinearAlgebra.pauliMatrix,
      Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.real_smul, Fin.sum_univ_two, Complex.I_mul_I]

noncomputable section

example :
    let U := exponentialGaugeConfig pauliLinks pauliLinks_hermitian pauliLinks_traceless (1 / 100)
    let W := cfc Complex.log (plaquetteHolonomy U examplePlaquette).1
    W.trace = 0 ∧
      ‖W - (1 / 100 : ℝ) ^ 2 • ((2 : ℂ) • (Complex.I • TruthMines.Core.LinearAlgebra.pauliMatrix 2))‖ ≤ 3 / 15625 := by
  have h := (wilson_small_field_normal_form (by decide : 2 ≤ 2)
    pauliLinks pauliLinks_hermitian pauliLinks_traceless (1 / 100) 1).1 examplePlaquette (by
    rw [example_budget]
    norm_num)
  refine ⟨h.2.2.1, ?_⟩
  have hb := h.2.2.2
  rw [example_linear, smul_zero, sub_zero, example_budget, example_commutator] at hb
  norm_num at hb ⊢
  exact hb

end

end TruthMines.Core.MeasureTheory.GaugeTheory
