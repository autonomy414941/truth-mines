-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.IwasawaHaar
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealHaarDensity
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepRows

/-! # Exact ANK factorization for genuine real Haar, at every rank -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy


variable {n : ℕ}
local notation "G" => Gn n ℝ

def positiveDiagonalUnitsANK (a : positiveDiagonal n) : Fin n → ℝˣ :=
  fun i => Units.mk0 (a.val i) (a.property i).ne'

theorem positiveDiagonalGL_eqANK (a : positiveDiagonal n) :
    positiveDiagonalGL a = Gn.diag (positiveDiagonalUnitsANK a) := rfl

def positiveTorusDensityANK (a : positiveDiagonal n) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin n, (a.val i)⁻¹)

theorem measurable_positiveTorusDensityANK :
    Measurable (positiveTorusDensityANK (n := n)) :=
  (Finset.measurable_prod _ (fun i _ =>
    ((measurable_pi_apply i).comp measurable_subtype_coe).inv)).ennreal_ofReal

private theorem realIwasawaDensity_factANK (a : positiveDiagonal n) :
    realIwasawaDensity a =
      (2:ℝ≥0∞)^n * positiveTorusDensityANK a * ENNReal.ofReal (rootJacobian (positiveDiagonalUnitsANK a)) := by
  have h : ∏ i : Fin n, (2:ℝ) / a.val i = (2:ℝ)^n * ∏ i : Fin n, (a.val i)⁻¹ := by
    rw [show (fun i : Fin n => (2:ℝ)/a.val i) = fun i => 2*(a.val i)⁻¹ from funext fun _ => div_eq_mul_inv _ _,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have ha : 0≤∏ i : Fin n,(a.val i)⁻¹ := Finset.prod_nonneg fun i _=>inv_nonneg.mpr (a.property i).le
  rw [realIwasawaDensity,h,←show rootJacobian (positiveDiagonalUnitsANK a)=
      ∏ p : Unitriangular.UpperIndex n,a.val p.val.2/a.val p.val.1 from rfl,
    ENNReal.ofReal_mul (mul_nonneg (by positivity : 0≤(2:ℝ)^n) ha),ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^n),
    positiveTorusDensityANK,ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
  norm_num

theorem continuous_positiveDiagonalGL_ANK : Continuous (fun a : positiveDiagonal n => positiveDiagonalGL a) := by
  apply (realGL_chart n).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun a : positiveDiagonal n => Matrix.diagonal a.val)
  apply continuous_matrix
  intro i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    exact (continuous_apply i).comp continuous_subtype_val
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

theorem continuous_rootGL_ANK : Continuous (fun u : UpperCoordinates n => (rootChart n u).val) := by
  apply (realGL_chart n).isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun u : UpperCoordinates n => (Unitriangular.ofUpper u).toMatrix)
  apply continuous_matrix
  intro i j
  by_cases hij : i < j
  · simp only [Unitriangular.ofUpper_apply _ hij]
    exact continuous_apply _
  · by_cases he : i=j
    · subst j; simp [Unitriangular.ofUpper]; exact continuous_const
    · have hm (u : UpperCoordinates n) : (Unitriangular.ofUpper u).toMatrix i j = 0 := by
        simp [Unitriangular.ofUpper,hij,he]
      simp_rw [hm]
      exact continuous_const

private theorem iwasawa_NA_to_AN_factorANK (F : G → ℝ≥0∞) (hF : Measurable F)
    (a : positiveDiagonal n) :
    realIwasawaDensity a * (∫⁻ u : UpperCoordinates n, ∫⁻ k : orthInGL n,
      F ((rootChart n u).val*positiveDiagonalGL a*k.val) ∂realCompactHaar n) =
      (2:ℝ≥0∞)^n * (positiveTorusDensityANK a * ∫⁻ u : UpperCoordinates n, ∫⁻ k : orthInGL n,
        F (positiveDiagonalGL a*(rootChart n u).val*k.val) ∂realCompactHaar n) := by
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  let d := positiveDiagonalUnitsANK a
  let J := rootJacobian d
  have hJ : 0 < J := Finset.prod_pos fun p _ => div_pos (a.property p.val.2) (a.property p.val.1)
  let Kfun (p : UpperCoordinates n × orthInGL n) := F (positiveDiagonalGL a*(rootChart n p.1).val*p.2.val)
  have hG : Measurable Kfun := hF.comp
    ((continuous_const.mul (continuous_rootGL_ANK.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  let Q (u : UpperCoordinates n) := ∫⁻ k : orthInGL n, Kfun (u,k) ∂realCompactHaar n
  have hQ : Measurable Q := hG.lintegral_prod_right'
  have hr (u : UpperCoordinates n) (k : orthInGL n) :
      F ((rootChart n u).val*positiveDiagonalGL a*k.val) = Kfun (rescaleEntries d u,k) := by
    change _ = F (positiveDiagonalGL a*(rootChart n (rescaleEntries d u)).val*k.val)
    rw [rescaleEntries_group,positiveDiagonalGL_eqANK]
    congr 1
    change (rootChart n u).val*Gn.diag d*k.val =
      Gn.diag d*((Gn.diag d)⁻¹*(rootChart n u).val*Gn.diag d)*k.val
    group
  have hI : (∫⁻ u : UpperCoordinates n, ∫⁻ k : orthInGL n,
      F ((rootChart n u).val*positiveDiagonalGL a*k.val) ∂realCompactHaar n) =
      ∫⁻ u, Q (rescaleEntries d u) := by
    simp_rw [hr]
    rfl
  rw [hI,← lintegral_map hQ (measurable_rescaleEntries d),map_rescaleEntries d,
    lintegral_smul_measure,smul_eq_mul,abs_of_nonneg (inv_nonneg.mpr hJ.le),
    realIwasawaDensity_factANK]
  change (2:ℝ≥0∞)^n * positiveTorusDensityANK a * ENNReal.ofReal J *
    (ENNReal.ofReal J⁻¹ * ∫⁻ u, Q u) = _
  rw [mul_assoc ((2:ℝ≥0∞)^n*positiveTorusDensityANK a),← mul_assoc (ENNReal.ofReal J),
    ← ENNReal.ofReal_mul hJ.le,mul_inv_cancel₀ hJ.ne',ENNReal.ofReal_one,one_mul]
  exact mul_assoc _ _ _


/-- Actual real Haar in diagonal, ordinary upper entries and compact
coordinates. The signed-torus normalization is not arbitrary. -/
theorem realGLHaar_ANK_lintegral (F : G → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g, F g ∂realGLHaar n) =
      (2:ℝ≥0∞)^n *
        (∫⁻ a, positiveTorusDensityANK a * (∫⁻ u : UpperCoordinates n, ∫⁻ k : orthInGL n,
          F (positiveDiagonalGL a*(rootChart n u).val*k.val) ∂realCompactHaar n)
          ∂positiveDiagonalLebesgue n) := by
  rw [realGLHaar_iwasawa_lintegral n F hF]
  simp_rw [iwasawa_NA_to_AN_factorANK F hF]
  rw [lintegral_const_mul' _ _ (by finiteness)]

end TruthMines.Results.GL4BeyondEndoscopy
