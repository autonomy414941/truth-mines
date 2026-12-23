module

public import TruthMines.ThermalPressure.Measurement
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module

/-!
# Local readout of an arbitrary contraction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Measurement

private theorem parts {B : H →L[ℂ] H} (hb : IsSelfAdjoint B) (hn : ‖B‖ ≤ 1) :
    0 ≤ 1 + B ∧ 0 ≤ 1 - B := by
  have h : algebraMap ℝ (H →L[ℂ] H) ‖B‖ ≤ 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    simpa using (smul_le_smul_of_nonneg_right hn (zero_le_one : (0 : H →L[ℂ] H) ≤ 1))
  exact ⟨by rw [add_comm, ← neg_le_iff_add_nonneg]; exact (neg_le_neg h).trans hb.neg_algebraMap_norm_le_self,
    sub_nonneg.mpr (hb.le_algebraMap_norm_self.trans h)⟩

/-- Measurement of either Hermitian part, with an independent fair choice
between the two parts. -/
def single (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) : Measurement H (Fin 4) where
  op i := (1/4 : ℝ) • ![1 + (realPart A : H →L[ℂ] H), 1 - (realPart A : H →L[ℂ] H),
    1 + (imaginaryPart A : H →L[ℂ] H), 1 - (imaginaryPart A : H →L[ℂ] H)] i
  pos := by
    have hr := parts (selfAdjoint.isSelfAdjoint (x := realPart A))
      ((realPart.norm_le A).trans ha)
    have hi := parts (selfAdjoint.isSelfAdjoint (x := imaginaryPart A))
      ((imaginaryPart.norm_le A).trans ha)
    intro i
    refine smul_nonneg (by norm_num) ?_
    fin_cases i
    · exact hr.1
    · exact hr.2
    · exact hi.1
    · exact hi.2
  total := by
    rw [Fin.sum_univ_four]
    change (1/4 : ℝ) • (1 + (realPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 - (realPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 + (imaginaryPart A : H →L[ℂ] H)) +
      (1/4 : ℝ) • (1 - (imaginaryPart A : H →L[ℂ] H)) = 1
    module

/-- The outcome on a cell has modulus two. -/
def code : Fin 4 → ℂ := ![2, -2, 2 * Complex.I, -(2 * Complex.I)]

theorem norm_code (i : Fin 4) : ‖code i‖ = 2 := by
  fin_cases i <;> norm_num [code, norm_mul]

theorem single_readout (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 1) :
    (single A ha).readout code = A := by
  refine Eq.trans ?_ (realPart_add_I_smul_imaginaryPart A)
  rw [readout, Fin.sum_univ_four]
  change (2:ℂ) • ((1/4 : ℝ) • (1 + (realPart A : H →L[ℂ] H))) +
    (-2:ℂ) • ((1/4 : ℝ) • (1 - (realPart A : H →L[ℂ] H))) +
    (2 * Complex.I) • ((1/4 : ℝ) • (1 + (imaginaryPart A : H →L[ℂ] H))) +
    (-(2 * Complex.I)) • ((1/4 : ℝ) • (1 - (imaginaryPart A : H →L[ℂ] H))) = _
  simp only [← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  module

theorem commute_single {A B : H →L[ℂ] H} (ha : ‖A‖ ≤ 1)
    (hc : Commute B A) (hs : Commute B (star A)) (i : Fin 4) :
    Commute B ((single A ha).op i) := by
  have hr : Commute B (realPart A : H →L[ℂ] H) := by
    rw [realPart_apply_coe]
    exact (hc.add_right hs).smul_right _
  have hi : Commute B (imaginaryPart A : H →L[ℂ] H) := by
    rw [imaginaryPart_apply_coe]
    repeat' first
      | exact hc
      | exact hs
      | apply Commute.smul_right
      | apply Commute.sub_right
  unfold single
  refine Commute.smul_right ?_ (1/4 : ℝ)
  fin_cases i
  · exact (Commute.one_right _).add_right hr
  · exact (Commute.one_right _).sub_right hr
  · exact (Commute.one_right _).add_right hi
  · exact (Commute.one_right _).sub_right hi

end Measurement

end TruthMines.ThermalPressure
