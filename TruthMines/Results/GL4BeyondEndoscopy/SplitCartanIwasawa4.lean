-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.UnipotentTriangularConjugation4
public import TruthMines.Results.GL4BeyondEndoscopy.RealANKHaar4
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepRows

/-! # Exactly normalized real Iwasawa coordinates for the split Cartan

The compact-normalized real Haar is the ordinary determinant-density
measure multiplied by the product of four real Gamma factors. Converting
NAK to ANK cancels the inverse Borel modulus; the positive diagonal
measure retains its genuine full-sign normalization 2^4. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4 → ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

theorem realGLWeighted4_exact_Haar :
    realGLWeighted 4 = ENNReal.ofReal (2*Real.pi^4) • realGLHaar 4 := by
  have hg2 : Complex.Gammaℝ (2:ℂ) = (Real.pi:ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def]
    norm_num [Complex.Gamma_one,Complex.cpow_neg_one]
  have hg3 : Complex.Gammaℝ (3:ℂ) = (2*(Real.pi:ℂ))⁻¹ := by
    rw [show (3:ℂ) = 1+2 by norm_num,Complex.Gammaℝ_add_two (by norm_num),Complex.Gammaℝ_one]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hg4 : Complex.Gammaℝ (4:ℂ) = ((Real.pi:ℂ)^2)⁻¹ := by
    rw [show (4:ℂ) = 2+2 by norm_num,Complex.Gammaℝ_add_two (by norm_num),hg2]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hg : (∏ j : Fin 4, Complex.Gammaℝ ((j.val:ℂ)+1)).re = (2*Real.pi^4)⁻¹ := by
    have hp : (∏ j : Fin 4, Complex.Gammaℝ ((j.val:ℂ)+1)) =
        (((2*Real.pi^4)⁻¹ : ℝ):ℂ) := by
      rw [Fin.prod_univ_four]
      norm_num [Complex.Gammaℝ_one,hg2,hg3,hg4]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [hp,Complex.ofReal_re]
  have h := realGLHaar_eq_entry_determinant_density 4
  rw [hg] at h
  rw [h,smul_smul,← ENNReal.ofReal_mul (by positivity),mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one,one_smul]

abbrev positiveDiagonalUnits4 (a : positiveDiagonal 4) : Fin 4 → ℝˣ := positiveDiagonalUnitsANK a

theorem positiveDiagonalGL_eq4 (a : positiveDiagonal 4) :
    positiveDiagonalGL a = Gn.diag (positiveDiagonalUnits4 a) := positiveDiagonalGL_eqANK a

theorem positiveDiagonalGL_splitTorus4 (a : positiveDiagonal 4) :
    positiveDiagonalGL a ∈ splitTorus4 := by
  refine ⟨positiveDiagonalUnits4 a,?_⟩
  apply Units.ext
  rfl

def positiveTorusDensity4 (a : positiveDiagonal 4) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin 4, (a.val i)⁻¹)

theorem measurable_positiveTorusDensity4 : Measurable positiveTorusDensity4 :=
  measurable_positiveTorusDensityANK

theorem continuous_positiveDiagonalGL4 : Continuous (fun a : positiveDiagonal 4 => positiveDiagonalGL a) :=
  continuous_positiveDiagonalGL_ANK

theorem continuous_rootGL4 : Continuous (fun u : UpperCoordinates 4 => (rootChart 4 u).val) :=
  continuous_rootGL_ANK

/-- Exact actual ANK nonnegative integration, with native N coordinates,
probability K and the full signed diagonal calibration. -/
theorem realGLWeighted4_AN_lintegral (F : RealGL4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F g ∂realGLWeighted 4) =
      ENNReal.ofReal (2*Real.pi^4)*16 *
        (∫⁻ a, positiveTorusDensity4 a * (∫⁻ u : UpperCoordinates 4, ∫⁻ k : orthInGL 4,
          F (positiveDiagonalGL a * (rootChart 4 u).val * k.val) ∂realCompactHaar 4)
          ∂positiveDiagonalLebesgue 4) := by
  rw [realGLWeighted4_exact_Haar,lintegral_smul_measure,smul_eq_mul,realGLHaar_ANK_lintegral F hF]
  norm_num
  simp only [←mul_assoc,positiveTorusDensity4,positiveTorusDensityANK]

end TruthMines.Results.GL4BeyondEndoscopy
