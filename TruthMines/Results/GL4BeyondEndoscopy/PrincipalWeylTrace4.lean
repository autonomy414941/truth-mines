-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalJointIntegral4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitRootRegularAE4

/-! # The exact real split Weyl integration identity

Every regular signed root ordering maps bijectively onto the full split
coefficient chamber.  The compact support argument proves integrability of
the principal test in joint coordinates, and the exact Vieta/upper-root
Jacobians yield the full Weyl multiplicity 24. -/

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

private theorem splitRootUnitVector4_eq_sliceDiag (ε : ℝ) (hε : |ε| = 1)
    (u : V3) (hu : u ∈ splitRootDomain4) :
    splitTorusHom4 (splitRootUnitVector4 ε
      (abs_ne_zero.mp (by rw [hε]; norm_num)) u hu) = splitSliceDiag4 ε hε u hu := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem splitRootJacobian4_pos (ε : ℝ) (u : V3) (hu : u ∈ splitRegularRootDomain4 ε) :
    0 < unipotentRootJacobian4 (splitRoots4 ε u) := by
  rw [splitRootJacobian4_eq ε u hu.1]
  have hD := splitVieta4_regular_discriminant ε u hu
  rw [splitVieta4_discriminant ε u hu.1] at hD
  apply div_pos (abs_pos.mpr (fun h => hD (by rw [h]; norm_num)))
  exact mul_pos (mul_pos (pow_pos (abs_pos.mpr hu.1.1) _) (pow_pos (abs_pos.mpr hu.1.2.1) _))
    (abs_pos.mpr hu.1.2.2)

/-- The actual Jacobian times the true split orbital equals the weighted
principal joint integral, with the calibrated Haar constant. -/
theorem measurableSet_splitQuarticPoint4 (ε : ℝ) (hε : ε≠0) :
    MeasurableSet {b | IsSplitQuarticPoint b ε} := by
  let σ : Equiv.Perm (Fin 4) := 1
  rw [← splitVieta4_image_chamber ε hε σ,← Set.range_domRestrict]
  exact (measurableEmbedding_of_fderivWithin (isOpen_splitRootChamber4 ε σ).measurableSet
    (fun u hu => (splitVieta4_hasFDerivAt ε u hu.1).hasFDerivWithinAt)
    (splitVieta4_injOn_chamber ε σ)).measurableSet_range

theorem splitVieta4_orbital_weight (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) (u : V3) (hu : u ∈ splitRegularRootDomain4 ε) :
    |(splitVietaDerivative4 ε u).det| • realOrbitalAtCoeff4 f (splitVieta4 ε u) ε =
      (2*Real.pi^4 : ℝ) • principalRootIntegral4 f ε hε u := by
  have hε' : ε ≠ 0 := abs_ne_zero.mp (by rw [hε]; norm_num)
  let t := splitRootUnitVector4 ε hε' u hu.1
  have ht : Function.Injective (fun i => (t i:ℝ)) := hu.2
  obtain ⟨_,_,hs,_,_⟩ := clause3_quarticSignature_partition f (splitVieta4 ε u) ε
      (splitVieta4_regular_discriminant ε u hu) hε'
  rw [(hs (splitTorusElement4 t) (splitRootUnitVector4_charpoly ε hε' u hu.1)).2,
    splitTorusOrbital4_eq_principalNK f (admissibleArchTest4_continuous f hf).measurable t ht,
    splitVieta4_abs_det_eq_weight ε u hu.1,principalRootIntegral4_weight f ε hε u hu.1,smul_smul,smul_smul]
  have hj : unipotentRootJacobian4 (splitRoots4 ε u) ≠ 0 := (splitRootJacobian4_pos ε u hu).ne'
  have hdiag : splitTorusHom4 t = splitSliceDiag4 ε hε u hu.1 :=
    splitRootUnitVector4_eq_sliceDiag ε hε u hu.1
  have he : (fun p : N6 × K4 => f (splitPrincipalNK4 t p)) =
      fun p => f (p.2.val⁻¹*splitSliceDiag4 ε hε u hu.1*upperUnitriangularGL4 p.1*p.2.val) := by
    funext p
    simp only [splitPrincipalNK4,hdiag]
  rw [he]
  congr 1
  change principalWeight4 u*unipotentRootJacobian4 (splitRoots4 ε u)*
      (2*Real.pi^4*(unipotentRootJacobian4 (splitRoots4 ε u))⁻¹) = _
  field_simp [hj]

/-- Each one of the twenty-four ordered slices contributes the same
integral over the full split coefficient chamber. -/
theorem principalWeyl_chamber4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) (σ : Equiv.Perm (Fin 4)) :
    (∫ u in splitRootChamber4 ε σ, (2*Real.pi^4 : ℝ) • principalRootIntegral4 f ε hε u) =
      ∫ b : V3, if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f b ε else 0 := by
  let C := splitRootChamber4 ε σ
  have hC : MeasurableSet C := (isOpen_splitRootChamber4 ε σ).measurableSet
  have hε' : ε ≠ 0 := abs_ne_zero.mp (by rw [hε]; norm_num)
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure V3) hC
    (fun u hu => (splitVieta4_hasFDerivAt ε u hu.1).hasFDerivWithinAt)
    (splitVieta4_injOn_chamber ε σ) (fun b => realOrbitalAtCoeff4 f b ε)
  rw [splitVieta4_image_chamber ε hε' σ] at h
  calc
    _ = ∫ u in C, |(splitVietaDerivative4 ε u).det| • realOrbitalAtCoeff4 f (splitVieta4 ε u) ε := by
      apply setIntegral_congr_fun hC
      intro u hu
      exact (splitVieta4_orbital_weight f hf ε hε u
        (splitRootChamber4_regular ε σ hu)).symm
    _ = ∫ b in {b | IsSplitQuarticPoint b ε}, realOrbitalAtCoeff4 f b ε := h.symm
    _ = _ := by
      have hm := measurableSet_splitQuarticPoint4 ε hε'
      rw [← integral_indicator hm]
      rfl

/-- Full real Weyl multiplicity, not a quotient normalization assumption. -/
theorem principalWeyl_fullSlice4 (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f)
    (ε : ℝ) (hε : |ε| = 1) :
    (2*Real.pi^4 : ℝ) • (∫ u, principalRootIntegral4 f ε hε u) =
      (24 : ℂ) *
        ∫ b : V3, if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f b ε else 0 := by
  let G (u : V3) := (2*Real.pi^4 : ℝ) • principalRootIntegral4 f ε hε u
  have hG : Integrable G volume := by
    change Integrable ((2*Real.pi^4 : ℝ) • principalRootIntegral4 f ε hε) volume
    exact (principalRootIntegral4_integrable f hf ε hε).smul (2*Real.pi^4 : ℝ)
  have hAE : ∀ᵐ u : V3 ∂volume, u ∈ ⋃ σ : Equiv.Perm (Fin 4), splitRootChamber4 ε σ := by
    rw [← splitRegularRootDomain4_eq_iUnion ε]
    exact ae_splitRegularRootDomain4 ε hε
  have hM : MeasurableSet (⋃ σ : Equiv.Perm (Fin 4), splitRootChamber4 ε σ) :=
    MeasurableSet.iUnion fun σ => (isOpen_splitRootChamber4 ε σ).measurableSet
  rw [← integral_smul]
  change (∫ u, G u) = _
  calc
    _ = ∫ u in ⋃ σ : Equiv.Perm (Fin 4), splitRootChamber4 ε σ, G u := by
      rw [← integral_indicator hM]
      apply integral_congr_ae
      filter_upwards [hAE] with u hu
      exact (Set.indicator_of_mem hu _).symm
    _ = ∑ σ : Equiv.Perm (Fin 4), ∫ u in splitRootChamber4 ε σ, G u :=
      integral_iUnion_fintype (fun σ => (isOpen_splitRootChamber4 ε σ).measurableSet)
        (pairwise_disjoint_splitRootChamber4 ε) (fun _ => hG.integrableOn)
    _ = _ := by
      simp only [G,principalWeyl_chamber4 f hf ε hε,Finset.sum_const,Finset.card_univ,
        Fintype.card_perm,Fintype.card_fin]
      norm_num

/-- The second exact real trace identity in the frozen GL4 claim. -/
theorem archPrincipalSeriesTrace4_eq_splitOrbital (f : RealGL4 → ℂ) (hf : IsAdmissibleArchTest4 f) :
    archPrincipalSeriesTrace4 f =
      (24 : ℂ) * ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
        ∫ b : V3, if IsSplitQuarticPoint b ε then realOrbitalAtCoeff4 f b ε else 0 := by
  unfold archPrincipalSeriesTrace4
  rw [Finset.mul_sum,Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro ε _
  have hε : |(ε:ℝ)| = 1 := by
    rcases Finset.mem_insert.mp ε.2 with h|h
    · simp [h]
    · simp [Finset.mem_singleton.mp h]
  rw [principalSliceNested4_eq_rootIntegral f hf ε.1 hε]
  simpa only [Complex.real_smul] using principalWeyl_fullSlice4 f hf ε.1 hε

end TruthMines.Results.GL4BeyondEndoscopy
