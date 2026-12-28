-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaChambers4

/-! # Null exceptional locus in each signed determinant root chart -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ

private def rootExceptionalPolyEval4 (ε : ℝ) (u : V3) : ℝ :=
  u 0*u 1*u 2*(u 0-u 1)*(u 0-u 2)*(u 1-u 2)*
    (u 0*splitRootProduct4 u-ε)*(u 1*splitRootProduct4 u-ε)*(u 2*splitRootProduct4 u-ε)

private theorem regularRoot_of_poly_ne4 (ε : ℝ) (u : V3) (h : rootExceptionalPolyEval4 ε u ≠ 0) :
    u ∈ splitRegularRootDomain4 ε := by
  have hu0 : u 0 ≠ 0 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have hu1 : u 1 ≠ 0 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have hu2 : u 2 ≠ 0 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have h01 : u 0 ≠ u 1 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have h02 : u 0 ≠ u 2 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have h12 : u 1 ≠ u 2 := fun z => h (by simp [rootExceptionalPolyEval4,z])
  have hp : splitRootProduct4 u ≠ 0 := mul_ne_zero (mul_ne_zero hu0 hu1) hu2
  have hD (i : Fin 3) (hi : u i = splitFourthRoot4 ε u) : u i*splitRootProduct4 u-ε = 0 := by
    rw [hi,splitFourthRoot4,mul_assoc,inv_mul_cancel₀ hp,mul_one,sub_self]
  have h03 : u 0 ≠ splitFourthRoot4 ε u := fun z => h (by simp [rootExceptionalPolyEval4,hD 0 z])
  have h13 : u 1 ≠ splitFourthRoot4 ε u := fun z => h (by simp [rootExceptionalPolyEval4,hD 1 z])
  have h23 : u 2 ≠ splitFourthRoot4 ε u := fun z => h (by simp [rootExceptionalPolyEval4,hD 2 z])
  refine ⟨⟨hu0,hu1,hu2⟩,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first | exact h01 hij | exact h02 hij | exact h12 hij | exact h03 hij | exact h13 hij |
      exact h23 hij | exact h01 hij.symm | exact h02 hij.symm | exact h12 hij.symm |
      exact h03 hij.symm | exact h13 hij.symm | exact h23 hij.symm

/-- Repeated or zero roots constitute a null set on each determinant ±1 slice. -/
theorem ae_splitRegularRootDomain4 (ε : ℝ) (hε : |ε| = 1) :
    ∀ᵐ u : V3 ∂volume, u ∈ splitRegularRootDomain4 ε := by
  let x : Fin 3 → MvPolynomial (Fin 3) ℝ := MvPolynomial.X
  let c : MvPolynomial (Fin 3) ℝ := MvPolynomial.C ε
  let q := x 0*x 1*x 2
  let p := q*(x 0-x 1)*(x 0-x 2)*(x 1-x 2)*(x 0*q-c)*(x 1*q-c)*(x 2*q-c)
  have heval (u : V3) : MvPolynomial.eval u p = rootExceptionalPolyEval4 ε u := by
    simp [p,q,x,c,rootExceptionalPolyEval4,splitRootProduct4]
  have hp : p ≠ 0 := by
    intro hz
    have h := heval ![1,2,3]
    rw [hz,map_zero] at h
    rcases le_or_gt 0 ε with hpos|hneg
    · rw [abs_of_nonneg hpos] at hε
      rw [hε] at h
      norm_num [rootExceptionalPolyEval4,splitRootProduct4] at h
    · rw [abs_of_neg hneg] at hε
      have hε' : ε = -1 := by linarith
      rw [hε'] at h
      norm_num [rootExceptionalPolyEval4,splitRootProduct4] at h
  have h := TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.measure_zero_mvPolynomial_base
    (F := ℝ) (E := ℝ) volume (by simpa using continuous_id) 3 p hp
  have hAE : ∀ᵐ u : V3 ∂volume, rootExceptionalPolyEval4 ε u ≠ 0 := by
    rw [ae_iff]
    change (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) {u | ¬rootExceptionalPolyEval4 ε u ≠ 0} = 0
    simpa [heval] using h
  exact hAE.mono (regularRoot_of_poly_ne4 ε)

end TruthMines.Results.GL4BeyondEndoscopy
