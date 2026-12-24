/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalPetersson
public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.RowAction
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Inverse-transpose and Petersson measure on the genuine norm-one quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem map_involutive_group_haar (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃ₜ* G)
    (h : Function.Involutive e) : μ.map e = μ := by
  have he : Measurable e := e.continuous.measurable
  let ν := μ.map e
  have hinv : ν.map e = μ := by
    rw [show ν = μ.map e from rfl, Measure.map_map he he,
      show e ∘ e = id from funext h, Measure.map_id]
  have hh := haarScalarFactor_map ν μ e
  simp only [hinv] at hh
  have H := haarScalarFactor_eq_mul μ ν μ
  rw [haarScalarFactor_self] at H
  change haarScalarFactor μ ν = haarScalarFactor ν μ at hh
  rw [hh] at H
  have hc : haarScalarFactor ν μ = 1 := by
    apply NNReal.eq
    have hsq := congrArg NNReal.toReal H
    simp only [NNReal.coe_one, NNReal.coe_mul] at hsq
    change (haarScalarFactor ν μ : ℝ) = 1
    exact mul_self_inj_of_nonneg (haarScalarFactor ν μ).coe_nonneg zero_le_one |>.mp (by simpa using hsq.symm)
  simpa only [hc,one_smul] using isMulLeftInvariant_eq_smul ν μ

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
/-- The canonical inverse-transpose is continuous in the adelic unit-group topology. -/
theorem continuous_adelic_tinv :
    Continuous (Gn.tinv : AdelicGL n K ≃* AdelicGL n K) := by
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun g : AdelicGL n K => (g⁻¹).val.transpose)
    have h : Continuous (fun g : AdelicGL n K => (g⁻¹).val) := Units.continuous_coe_inv
    exact continuous_matrix fun i j => (continuous_apply i).comp ((continuous_apply j).comp h)
  · change Continuous (fun g : AdelicGL n K => g.val.transpose)
    have h : Continuous (fun g : AdelicGL n K => g.val) := Units.continuous_val
    exact continuous_matrix fun i j => (continuous_apply i).comp ((continuous_apply j).comp h)

/-- Determinant modulus one is stable under the genuine inverse-transpose. -/
def normOneInverseTranspose (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    normOneGL n K ≃ₜ* normOneGL n K where
  toFun g := ⟨Gn.tinv g.val, by
    change determinantModulus n K (Gn.tinv g.val) = 1
    rw [determinantModulus_tinv, show determinantModulus n K g.val = 1 from g.property, inv_one]⟩
  invFun g := ⟨Gn.tinv g.val, by
    change determinantModulus n K (Gn.tinv g.val) = 1
    rw [determinantModulus_tinv, show determinantModulus n K g.val = 1 from g.property, inv_one]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Subtype.ext (map_mul Gn.tinv _ _)
  continuous_toFun := (continuous_adelic_tinv.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_adelic_tinv.comp continuous_subtype_val).subtype_mk _

theorem measurePreserving_normOneInverseTranspose (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] :
    MeasurePreserving (normOneInverseTranspose n K) μ μ :=
  ⟨(normOneInverseTranspose n K).continuous.measurable,
    map_involutive_group_haar μ _ (fun _ => rfl)⟩

@[simp] theorem tinv_rationalGL (γ : GeneralLinearGroup (Fin n) K) :
    Gn.tinv (rationalGL n K γ) = rationalGL n K (Gn.tinv γ) := rfl

@[simp] theorem rationalNormOneGL_apply_coe (γ : GeneralLinearGroup (Fin n) K) :
    (rationalNormOneGL n K γ).val = rationalGL n K γ := rfl

@[simp] theorem normOneInverseTranspose_val (g : normOneGL n K) :
    (normOneInverseTranspose n K g).val = Gn.tinv g.val := rfl

@[simp] theorem normOneInverseTranspose_rational (γ : GeneralLinearGroup (Fin n) K) :
    normOneInverseTranspose n K (rationalNormOneGL n K γ) =
      rationalNormOneGL n K (Gn.tinv γ) := rfl

@[simp] theorem normOneInverseTranspose_involutive (g : normOneGL n K) :
    normOneInverseTranspose n K (normOneInverseTranspose n K g) = g := rfl

theorem integral_exactDomain_cuspPair (μ : Measure (normOneGL n K))
    (f h : squareIntegrableCusp μ) :
    (∫ x in exactDomain (rationalNormOneGL n K).range,
      f.val.val x.val * star (h.val.val x.val) ∂μ) =
      ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ := by
  rw [cuspToL2_inner, normOneAutomorphicMeasure, leftQuotientMeasure]
  let F : normOneAutomorphicQuotient n K → ℂ :=
    fun q => star (descentCusp h.val q) * descentCusp f.val q
  have hF : Continuous F := (continuous_descentCusp h.val).star.mul (continuous_descentCusp f.val)
  change _ = ∫ q, F q ∂(μ.restrict _).map (inverseCoset (rationalNormOneGL n K).range)
  rw [integral_map (measurable_inverseCoset _).aemeasurable
      (f := F) hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  simp [F, descentCusp_inverseCoset, mul_comm]

theorem isFundamentalDomain_inverseTranspose_exactDomain
    (μ : Measure (normOneGL n K)) :
    IsFundamentalDomain (rationalNormOneGL n K).range
      ((normOneInverseTranspose n K) '' exactDomain (rationalNormOneGL n K).range)
      μ := by
  let φ := normOneInverseTranspose n K
  have hmeas : MeasurableSet (φ '' exactDomain (rationalNormOneGL n K).range) :=
    φ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (measurableSet_exactDomain (rationalNormOneGL n K).range)
  let eΓ : (rationalNormOneGL n K).range ≃ (rationalNormOneGL n K).range :=
    { toFun := fun u => ⟨φ u.1, by
        obtain ⟨γ, hγ⟩ := u.2
        exact ⟨Gn.tinv γ, by
          rw [← normOneInverseTranspose_rational, hγ]⟩⟩
      invFun := fun u => ⟨φ u.1, by
        obtain ⟨γ, hγ⟩ := u.2
        exact ⟨Gn.tinv γ, by
          rw [← normOneInverseTranspose_rational, hγ]⟩⟩
      left_inv := fun u => Subtype.ext (normOneInverseTranspose_involutive u.1)
      right_inv := fun u => Subtype.ext (normOneInverseTranspose_involutive u.1) }
  refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun g => ?_
  have hiff : ∀ u : (rationalNormOneGL n K).range,
      (u : normOneGL n K) * g ∈ φ '' exactDomain (rationalNormOneGL n K).range ↔
        (eΓ u : normOneGL n K) * φ g ∈ exactDomain (rationalNormOneGL n K).range := by
    intro u
    constructor
    · rintro ⟨x, hx, hEq⟩
      have hx_eq : φ ((u : normOneGL n K) * g) = x := by
        rw [← hEq, normOneInverseTranspose_involutive]
      rw [map_mul] at hx_eq
      change φ (u : normOneGL n K) * φ g ∈ exactDomain (rationalNormOneGL n K).range
      rwa [hx_eq]
    · intro hmem
      refine ⟨(eΓ u : normOneGL n K) * φ g, hmem, ?_⟩
      change φ (φ (u : normOneGL n K) * φ g) = (u : normOneGL n K) * g
      rw [map_mul, normOneInverseTranspose_involutive, normOneInverseTranspose_involutive]
  obtain ⟨u₀, hu₀, huniq⟩ := exactDomain_unique (rationalNormOneGL n K).range (φ g)
  refine ⟨eΓ.symm u₀, ?_, ?_⟩
  · change ((eΓ.symm u₀ : normOneGL n K) * g) ∈ φ '' exactDomain (rationalNormOneGL n K).range
    rw [hiff, eΓ.apply_symm_apply]
    exact hu₀
  · intro u hu
    have hu' : (u : normOneGL n K) * g ∈ φ '' exactDomain (rationalNormOneGL n K).range := hu
    apply eΓ.injective
    rw [eΓ.apply_symm_apply]
    exact huniq (eΓ u) ((hiff u).mp hu')

end TruthMines.Core.NumberTheory.Automorphic.Global
