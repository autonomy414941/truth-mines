-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalCompactSupport4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitPrincipalWeight4

/-! # Absolute integrability of the actual principal trace

Compact support on the center quotient yields compact support of the joint
fixed-determinant integrand.  All exchanges of the root, unipotent and
compact orthogonal integrals here are therefore genuine Bochner Fubini. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3 → ℝ
local notation "N6" => Fin 6 → ℝ
local notation "K4" => orthInGL 4
local notation "P4" => V3 × (N6 × K4)
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

def principalJointGroup4 (ε : ℝ) (hε : |ε| = 1) (p : P4) : RealGL4 :=
  if h : p.1 ∈ splitRootDomain4 then
    p.2.2.val⁻¹*splitSliceDiag4 ε hε p.1 h*upperUnitriangularGL4 p.2.1*p.2.2.val
  else 1

def principalJoint4 (f : RealGL4 → ℂ) (ε : ℝ) (hε : |ε| = 1) (p : P4) : ℂ :=
  if h : p.1 ∈ splitRootDomain4 then
    principalWeight4 p.1 • f (p.2.2.val⁻¹*splitSliceDiag4 ε hε p.1 h*
      upperUnitriangularGL4 p.2.1*p.2.2.val)
  else 0

theorem continuousOn_principalJointGroup4 (ε : ℝ) (hε : |ε| = 1) :
    ContinuousOn (principalJointGroup4 ε hε) principalParameterDomain4 := by
  apply (realGL_chart 4).isEmbedding.continuousOn_iff.mpr
  have hroot : ContinuousOn (fun p : P4 => splitRoots4 ε p.1) principalParameterDomain4 :=
    (continuousOn_splitRoots4 ε).comp continuous_fst.continuousOn (fun _ hp => hp)
  have hD : ContinuousOn (fun p : P4 => Matrix.diagonal (splitRoots4 ε p.1)) principalParameterDomain4 :=
    (continuous_id.matrix_diagonal).comp_continuousOn hroot
  have hU : Continuous (fun p : P4 => upperUnitriangularMat4 p.2.1) :=
    (realGL_chart 4).continuous.comp (continuous_upperUnitriangularGL4.comp
      (continuous_fst.comp continuous_snd))
  have hk : Continuous (fun p : P4 => p.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hJ : ContinuousOn (fun p : P4 => (p.2.2.val⁻¹).val*splitPrincipalEntryMatrix4 ε p.1 p.2.1*p.2.2.val.val)
      principalParameterDomain4 :=
    (((realGL_chart 4).continuous.comp hk.inv).continuousOn.mul
      (hD.mul hU.continuousOn)).mul ((realGL_chart 4).continuous.comp hk).continuousOn
  apply hJ.congr
  intro p hp
  change (principalJointGroup4 ε hε p).val =
    (p.2.2.val⁻¹).val*splitPrincipalEntryMatrix4 ε p.1 p.2.1*p.2.2.val.val
  have hd : p.1 ∈ splitRootDomain4 := hp
  rw [principalJointGroup4,dite_eq_left hd,← splitPrincipalEntryMatrix4_val ε hε p.1 hd p.2.1]
  simp only [Units.val_mul]
  rw [Matrix.mul_assoc (p.2.2.val⁻¹).val]

theorem continuousOn_principalJoint4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) :
    ContinuousOn (principalJoint4 f ε hε) principalParameterDomain4 := by
  have h : ContinuousOn (fun p : P4 => principalWeight4 p.1 • f (principalJointGroup4 ε hε p))
      principalParameterDomain4 :=
    (continuous_principalWeight4.comp continuous_fst).continuousOn.smul
      ((admissibleArchTest4_continuous f hf).comp_continuousOn (continuousOn_principalJointGroup4 ε hε))
  apply h.congr
  intro p hp
  have hd : p.1 ∈ splitRootDomain4 := hp
  change principalJoint4 f ε hε p = principalWeight4 p.1 • f (principalJointGroup4 ε hε p)
  rw [principalJoint4,dite_eq_left hd,principalJointGroup4,dite_eq_left hd]

theorem principalJoint4_integrable (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) :
    Integrable (principalJoint4 f ε hε)
      ((volume : Measure V3).prod ((volume : Measure N6).prod (realCompactHaar 4))) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  obtain ⟨L,hL,hLD,hLsupport⟩ := admissibleArchTest4_compact_principalParameters f hf ε hε
  have hI := ((continuousOn_principalJoint4 f hf ε hε).mono hLD).integrableOn_compact
    (μ := (volume : Measure V3).prod ((volume : Measure N6).prod (realCompactHaar 4))) hL
  have hInd : L.indicator (principalJoint4 f ε hε) = principalJoint4 f ε hε := by
    funext p
    by_cases hp : p ∈ L
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp,principalJoint4]
      split_ifs with hu
      · have hz : f (p.2.2.val⁻¹*splitSliceDiag4 ε hε p.1 hu*
          upperUnitriangularGL4 p.2.1*p.2.2.val) = 0 := by
          by_contra h
          exact hp (hLsupport p.1 hu p.2.1 p.2.2 h)
        rw [hz,smul_zero]
      · rfl
  rw [← hInd]
  exact hI.integrable_indicator hL.measurableSet

def principalRootIntegral4 (f : RealGL4 → ℂ) (ε : ℝ) (hε : |ε| = 1) (u : V3) : ℂ :=
  ∫ p : N6 × K4, principalJoint4 f ε hε (u,p) ∂(volume : Measure N6).prod (realCompactHaar 4)

theorem principalRootIntegral4_integrable (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) : Integrable (principalRootIntegral4 f ε hε) volume := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  exact (principalJoint4_integrable f hf ε hε).integral_prod_left

theorem principalRootIntegral4_outside (f : RealGL4 → ℂ) (ε : ℝ) (hε : |ε| = 1)
    (u : V3) (hu : u ∉ splitRootDomain4) : principalRootIntegral4 f ε hε u = 0 := by
  simp [principalRootIntegral4,principalJoint4,hu]

theorem principalRootIntegral4_weight (f : RealGL4 → ℂ) (ε : ℝ) (hε : |ε| = 1)
    (u : V3) (hu : u ∈ splitRootDomain4) :
    principalRootIntegral4 f ε hε u =
      principalWeight4 u •
      ∫ p : N6 × K4, f (p.2.val⁻¹*splitSliceDiag4 ε hε u hu*
        upperUnitriangularGL4 p.1*p.2.val) ∂(volume : Measure N6).prod (realCompactHaar 4) := by
  unfold principalRootIntegral4
  simp only [principalJoint4,dite_eq_left hu]
  rw [integral_smul]

/-- Genuine Fubini from the frozen K,u,n order to the actual joint root
integral, for either determinant component. -/
theorem principalSliceNested4_eq_rootIntegral (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) :
    (∫ k : K4, (∫ u : V3,
      if hu : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
        (((borelModulusSqrt4 (u 0) (u 1) (u 2) (ε*(u 0*u 1*u 2)⁻¹) /
          |u 0*u 1*u 2| : ℝ) : ℂ)) *
          ∫ n : N6, f (k.val⁻¹*splitSliceDiag4 ε hε u hu*upperUnitriangularGL4 n*k.val)
      else 0) ∂realCompactHaar 4) = ∫ u, principalRootIntegral4 f ε hε u := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let μ := realCompactHaar 4
  let E : K4 × (V3 × N6) ≃ᵐ P4 :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving E (μ.prod ((volume : Measure V3).prod (volume : Measure N6)))
      ((volume : Measure V3).prod ((volume : Measure N6).prod μ)) :=
    (measurePreserving_prodAssoc volume volume μ).comp measurePreserving_swap
  let J := principalJoint4 f ε hε
  have hI : Integrable J ((volume : Measure V3).prod ((volume : Measure N6).prod μ)) :=
    principalJoint4_integrable f hf ε hε
  have hI' : Integrable (J ∘ E) (μ.prod ((volume : Measure V3).prod (volume : Measure N6))) :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hI
  change _ = ∫ u : V3, ∫ p : N6 × K4, J (u,p) ∂(volume : Measure N6).prod μ
  rw [← integral_prod J hI,← hE.integral_comp' J]
  change _ = ∫ p : K4 × (V3 × N6), J (E p) ∂μ.prod ((volume : Measure V3).prod (volume : Measure N6))
  have hProd := integral_prod (J ∘ E) hI'
  change (∫ p : K4 × (V3 × N6), J (E p) ∂μ.prod ((volume : Measure V3).prod (volume : Measure N6))) =
    ∫ k : K4, (∫ p : V3 × N6, J (p.1,p.2,k) ∂(volume : Measure V3).prod (volume : Measure N6)) ∂μ at hProd
  rw [hProd]
  apply integral_congr_ae
  filter_upwards [hI'.prod_right_ae] with k hk
  have hk' : Integrable (fun p : V3 × N6 => J (p.1,p.2,k))
      ((volume : Measure V3).prod (volume : Measure N6)) := hk
  change _ = ∫ p : V3 × N6, J (p.1,p.2,k) ∂(volume : Measure V3).prod (volume : Measure N6)
  rw [integral_prod _ hk']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    change (if h : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0 then
      ((borelModulusSqrt4 (u 0) (u 1) (u 2) (ε*(u 0*u 1*u 2)⁻¹) / |u 0*u 1*u 2| : ℝ) : ℂ) *
        ∫ n : N6, f (k.val⁻¹*splitSliceDiag4 ε hε u h*upperUnitriangularGL4 n*k.val)
      else 0) = ∫ n : N6, J (u,n,k)
    by_cases h : u 0 ≠ 0 ∧ u 1 ≠ 0 ∧ u 2 ≠ 0
    · have hu : u ∈ splitRootDomain4 := h
      rw [dite_eq_left h]
      change _ = ∫ n : N6, principalJoint4 f ε hε (u,n,k)
      simp only [principalJoint4,dite_eq_left hu,Complex.real_smul]
      rw [integral_const_mul]
      rw [show borelModulusSqrt4 (u 0) (u 1) (u 2) (ε*(u 0*u 1*u 2)⁻¹) /
        |u 0*u 1*u 2| = principalWeight4 u from splitPrincipalWeight4_eq ε hε u hu]
    · have hu : u ∉ splitRootDomain4 := h
      rw [dite_eq_right h]
      simp [J,principalJoint4,hu]

end TruthMines.Results.GL4BeyondEndoscopy
