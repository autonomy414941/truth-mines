-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanQuotient4
public import TruthMines.Results.GL4BeyondEndoscopy.PositiveTorusShell4

/-! # The actual split-Cartan Weil quotient in native NK coordinates

The shell-membership cutoff with calibrated mass 16 cancels the
positive-diagonal full-sign factor 16 in the true ambient Iwasawa Haar.
Unit radial shell mass leaves exactly 2π⁴ in front of the ordinary
unipotent entry Lebesgue and compact probability Haar. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "N4" => UpperCoordinates 4
local notation "K4" => orthInGL 4

/-- The normalized split quotient represented by the actual Iwasawa shell. -/
theorem splitTorusQuotientMeasure4_eq_positiveShell :
    splitTorusQuotientMeasure4 = (16 : ℝ≥0∞)⁻¹ •
      ((realGLWeighted 4).restrict (splitIwasawaShellCoordinate4 ⁻¹' splitShell4)).map
        (inverseCoset splitTorus4) := by
  have h := realQuotientMeasureAbelian4_eq_shellMembership4 splitTorus4 isClosed_splitTorus4
    splitTorus_comm4 splitShell4 isCompact_splitShell4 splitShell4_interior_nonempty
    16 (by norm_num) Set.univ MeasurableSet.univ (by simp) (by simp)
    splitIwasawaShellCoordinate4 measurable_splitIwasawaShellCoordinate4
    (fun u g _ => splitIwasawaShellCoordinate4_mem u g)
  change splitTorusQuotientMeasure4 = _ at h
  simpa using h

def splitNKMap4 (p : N4 × K4) : RealGL4 ⧸ splitTorus4 :=
  inverseCoset splitTorus4 ((rootChart 4 p.1).val*p.2.val)

theorem measurable_splitNKMap4 : Measurable splitNKMap4 :=
  (measurable_inverseCoset splitTorus4).comp
    ((continuous_rootGL4.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).measurable

private theorem positive_shell_AN4 (a : positiveDiagonal 4) (u : N4) (k : K4) :
    positiveDiagonalGL a*(rootChart 4 u).val*k.val ∈
      splitIwasawaShellCoordinate4 ⁻¹' splitShell4 ↔ a ∈ positiveTorusShell4 := by
  change (∀ i : Fin 4,
    |(positiveDiagonalGL (positiveIwasawaCoordinate4 (positiveDiagonalGL a*(rootChart 4 u).val*k.val))).val i i| ∈
      Icc (1:ℝ) (Real.exp 1)) ↔ _
  rw [positiveIwasawaCoordinate4_AN]
  change (∀ i : Fin 4, |(Matrix.diagonal a.val) i i| ∈ Icc (1:ℝ) (Real.exp 1)) ↔ _
  simp only [Matrix.diagonal_apply_eq,positiveTorusShell4,Set.mem_ofPred_eq]
  have hp (i : Fin 4) : |a.val i| = a.val i := abs_of_pos (a.property i)
  simp_rw [hp]

private theorem splitNKMap4_coset (a : positiveDiagonal 4) (u : N4) (k : K4) :
    inverseCoset splitTorus4 (positiveDiagonalGL a*(rootChart 4 u).val*k.val) = splitNKMap4 (u,k) := by
  let a' : splitTorus4 := ⟨positiveDiagonalGL a,positiveDiagonalGL_splitTorus4 a⟩
  rw [mul_assoc]
  exact inverseCoset_subgroup_mul splitTorus4 a' ((rootChart 4 u).val*k.val)

/-- Exact genuine split-Cartan quotient measure on ordinary unipotent
coordinates and the actual compact subgroup. -/
theorem splitTorusQuotientMeasure4_eq_NK :
    splitTorusQuotientMeasure4 = ENNReal.ofReal (2*Real.pi^4) •
      ((volume : Measure N4).prod (realCompactHaar 4)).map splitNKMap4 := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let C : Set RealGL4 := splitIwasawaShellCoordinate4 ⁻¹' splitShell4
  have hC : MeasurableSet C := measurable_splitIwasawaShellCoordinate4 isCompact_splitShell4.measurableSet
  apply Measure.ext_of_lintegral
  intro F hF
  let G (g : RealGL4) := C.indicator (fun g => F (inverseCoset splitTorus4 g)) g
  have hG : Measurable G := (hF.comp (measurable_inverseCoset splitTorus4)).indicator hC
  let M : ℝ≥0∞ := ∫⁻ p : N4 × K4, F (splitNKMap4 p) ∂(volume : Measure N4).prod (realCompactHaar 4)
  have hF' : Measurable (fun p : N4 × K4 => F (splitNKMap4 p)) := hF.comp measurable_splitNKMap4
  have hpoint (a : positiveDiagonal 4) (u : N4) (k : K4) :
      G (positiveDiagonalGL a*(rootChart 4 u).val*k.val) =
        if a ∈ positiveTorusShell4 then F (splitNKMap4 (u,k)) else 0 := by
    by_cases ha : a ∈ positiveTorusShell4
    · rw [show G _ = F (inverseCoset splitTorus4 (positiveDiagonalGL a*(rootChart 4 u).val*k.val)) from
        Set.indicator_of_mem ((positive_shell_AN4 a u k).mpr ha) _,
        splitNKMap4_coset a u k,ite_eq_left ha]
    · rw [show G _ = 0 from Set.indicator_of_notMem (mt (positive_shell_AN4 a u k).mp ha) _,ite_eq_right ha]
  have hinner (a : positiveDiagonal 4) :
      (∫⁻ u : N4, ∫⁻ k : K4, G (positiveDiagonalGL a*(rootChart 4 u).val*k.val) ∂realCompactHaar 4) =
      if a ∈ positiveTorusShell4 then M else 0 := by
    simp_rw [hpoint]
    by_cases ha : a ∈ positiveTorusShell4
    · simp only [ite_eq_left ha]
      exact (lintegral_prod _ hF'.aemeasurable).symm
    · simp [ha]
  have htorus :
      (∫⁻ a, positiveTorusDensity4 a * (if a ∈ positiveTorusShell4 then M else 0)
        ∂positiveDiagonalLebesgue 4) = M := by
    have he (a : positiveDiagonal 4) :
        positiveTorusDensity4 a * (if a ∈ positiveTorusShell4 then M else 0) =
          positiveTorusShell4.indicator positiveTorusDensity4 a * M := by
      by_cases h : a ∈ positiveTorusShell4
      · rw [ite_eq_left h,Set.indicator_of_mem h]
      · rw [ite_eq_right h,Set.indicator_of_notMem h,mul_zero,zero_mul]
    simp_rw [he]
    rw [lintegral_mul_const M (measurable_positiveTorusDensity4.indicator measurableSet_positiveTorusShell4),
      lintegral_indicator measurableSet_positiveTorusShell4,positiveTorusShell4_lintegral,one_mul]
  rw [splitTorusQuotientMeasure4_eq_positiveShell,lintegral_smul_measure,
    lintegral_map hF (measurable_inverseCoset splitTorus4)]
  change (16 : ℝ≥0∞)⁻¹ * (∫⁻ g in C, F (inverseCoset splitTorus4 g) ∂realGLWeighted 4) = _
  rw [← lintegral_indicator hC]
  change (16 : ℝ≥0∞)⁻¹ * (∫⁻ g, G g ∂realGLWeighted 4) = _
  rw [realGLWeighted4_AN_lintegral G hG]
  simp_rw [hinner]
  rw [htorus,lintegral_smul_measure,lintegral_map hF measurable_splitNKMap4,smul_eq_mul]
  change (16 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (2*Real.pi^4)*16*M) =
    ENNReal.ofReal (2*Real.pi^4)*M
  calc
    _ = ((16 : ℝ≥0∞)⁻¹*16)*(ENNReal.ofReal (2*Real.pi^4)*M) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]

end TruthMines.Results.GL4BeyondEndoscopy
