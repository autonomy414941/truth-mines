/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombComplexIntegral
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicBoxTranslation
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicGaussianNormalization

/-!
# Harmonic-period invariance of the original complex Maxwell average

The native four-mode plus mean-zero Gaussian chart gives the
literal product of the original harmonic box and positive diagonal
Maxwell Gaussian. Large-gauge periodic integrands therefore have
an unchanged average under any constant harmonic translation.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem originalMaxwellMeasure_harmonicChart_of_modes (e₀ ξ : ℝ)
    (a : MeanZeroModeIndex L→ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
    (hQ : ∀ y, maxwellAction (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
        gaugeFixingAction ξ (WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) =
          ∑ i, a i*y i^2) :
    ∃ k : ℝ≥0∞, 0<k ∧ k<∞ ∧
      Measure.map (maxwellModeChart b).symm (originalMaxwellMeasure (L := L) e₀ ξ) =
        k • ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨c,hc,hmap⟩ := maxwellModeChart_volume b
  refine ⟨(c:ℝ≥0∞)*ENNReal.ofReal (∏ i, normalModeMass (a i)),?_ ,?_,?_⟩
  · exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')
      (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ normalModeMass_pos _)).ne')
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  let T := (maxwellModeChart b).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let E : Set (MaxwellChartSpace L) := harmonicBox L e₀ ×ˢ Set.univ
  let f (y : MeanZeroModeIndex L→ℝ) := ENNReal.ofReal (Real.exp (-∑ i, a i*y i^2))
  have hE : MeasurableSet E := (harmonicBox_measurable L e₀).prod MeasurableSet.univ
  have hD : zeroModeDomain L e₀=T ⁻¹' E := by
    ext A
    obtain ⟨z,rfl⟩ := T.symm.surjective A
    rw [Set.mem_preimage,MeasurableEquiv.apply_symm_apply]
    change maxwellModeChart b z∈zeroModeDomain L e₀ ↔ z∈E
    exact Set.ext_iff.mp (maxwellModeChart_preimage e₀ b) z
  have hf : Measurable f := by
    unfold f
    fun_prop
  have hW (A : NoncompactGaugeConfig L) : ENNReal.ofReal (freeMaxwellBoltzmannWeight L ξ A)=f (T A).2 := by
    have h := maxwellModeChart_action ξ a b hQ ((maxwellModeChart b).symm A)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [freeMaxwellBoltzmannWeight,h]
    rfl
  unfold originalMaxwellMeasure
  simp_rw [hW]
  rw [hD]
  change Measure.map T ((volume.restrict (T ⁻¹' E)).withDensity _) = _
  change Measure.map T ((volume.restrict (T ⁻¹' E)).withDensity
    ((fun z : MaxwellChartSpace L ↦ f z.2)∘T))=_
  rw [map_restrict_withDensity_equiv T volume E hE (fun z ↦ f z.2)]
  change ((Measure.map (maxwellModeChart b).symm volume).restrict E).withDensity _ = _
  rw [hmap,Measure.restrict_smul]
  change (((c:ℝ≥0∞) • (volume : Measure (MaxwellChartSpace L)).restrict E).withDensity (fun z ↦ f z.2))=_
  rw [withDensity_smul_measure]
  have heq : (volume : Measure (MaxwellChartSpace L)).restrict E =
      ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
        (volume : Measure (MeanZeroModeIndex L→ℝ)) := by
    change ((volume : Measure (Fin 4→ℝ)).prod
      (volume : Measure (MeanZeroModeIndex L→ℝ))).restrict (harmonicBox L e₀×ˢ Set.univ)=_
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [heq,← prod_withDensity_right hf]
  unfold f
  rw [diagonalModeDensity a ha,Measure.prod_smul_right,smul_smul]

theorem originalMaxwellMeasure_harmonicChart (e₀ ξ : ℝ) (_he : 0<e₀) (hξ : 0<ξ) :
    ∃ (a : MeanZeroModeIndex L→ℝ)
      (b : OrthonormalBasis (MeanZeroModeIndex L) ℝ (meanZeroLinkEuclidean L))
      (k : ℝ≥0∞), (∀ i, 0<a i) ∧ 0<k ∧ k<∞ ∧
      Measure.map (maxwellModeChart b).symm (originalMaxwellMeasure (L := L) e₀ ξ) =
        k • ((volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)).prod
          (Measure.pi fun i ↦ normalModeMeasure (a i)) := by
  obtain ⟨a,b,ha,hQ⟩ := meanZeroMaxwell_positive_modes (L := L) ξ hξ
  obtain ⟨k,hk,hkf,hmap⟩ := originalMaxwellMeasure_harmonicChart_of_modes e₀ ξ a ha b hQ
  exact ⟨a,b,k,ha,hk,hkf,hmap⟩

theorem originalMaxwell_harmonicShift_integral (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (F : NoncompactGaugeConfig L→ℂ) (hF : Continuous F) (C : ℝ) (hC : ∀ A, ‖F A‖≤C)
    (hper : ∀ μ A, F (A+harmonicEmbedding L
      (harmonicCoordShift μ (2*Real.pi/(e₀*(L μ:ℝ)))))=F A) (c : Fin 4→ℝ) :
    (∫ A, F (A+harmonicEmbedding L c) ∂originalMaxwellMeasure e₀ ξ) =
      ∫ A, F A ∂originalMaxwellMeasure e₀ ξ := by
  obtain ⟨a,b,k,ha,hk,hkf,hmap⟩ := originalMaxwellMeasure_harmonicChart (L := L) e₀ ξ he hξ
  let T := (maxwellModeChart b).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  let μ := originalMaxwellMeasure (L := L) e₀ ξ
  let ν := (volume : Measure (Fin 4→ℝ)).restrict (harmonicBox L e₀)
  let ρ := Measure.pi fun i ↦ normalModeMeasure (a i)
  have (i : MeanZeroModeIndex L) : IsProbabilityMeasure (normalModeMeasure (a i)) :=
    positiveMode_isProbability _ (ha i)
  have : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact (harmonicBox_volume_pos_finite (L := L) e₀ he).2⟩
  let P (z : MaxwellChartSpace L) := F (maxwellModeChart b z)
  let Q (z : MaxwellChartSpace L) := F (maxwellModeChart b z+harmonicEmbedding L c)
  have hP : Continuous P := hF.comp (maxwellModeChart b).continuous_of_finiteDimensional
  have hQ : Continuous Q := hF.comp ((maxwellModeChart b).continuous_of_finiteDimensional.add continuous_const)
  have hp : Integrable P (ν.prod ρ) :=
    Integrable.of_bound hP.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ ↦ hC _)
  have hq : Integrable Q (ν.prod ρ) :=
    Integrable.of_bound hQ.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ ↦ hC _)
  have heP (A : NoncompactGaugeConfig L) : P (T A)=F A := by
    change F (maxwellModeChart b ((maxwellModeChart b).symm A))=F A
    rw [LinearEquiv.apply_symm_apply]
  have heQ (A : NoncompactGaugeConfig L) : Q (T A)=F (A+harmonicEmbedding L c) := by
    change F (maxwellModeChart b ((maxwellModeChart b).symm A)+harmonicEmbedding L c)=_
    rw [LinearEquiv.apply_symm_apply]
  simp_rw [← heQ,← heP]
  rw [← integral_map_equiv T Q,← integral_map_equiv T P]
  change (∫ z, Q z ∂Measure.map (maxwellModeChart b).symm μ) = ∫ z, P z ∂Measure.map (maxwellModeChart b).symm μ
  rw [hmap,integral_smul_measure,integral_smul_measure]
  congr 1
  change (∫ z, Q z ∂ν.prod ρ)=∫ z, P z ∂ν.prod ρ
  rw [integral_prod_symm Q hq,integral_prod_symm P hp]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    let p (x : Fin 4→ℝ) := F (maxwellModeChart b (x,y))
    have hcont : Continuous p := hP.comp (continuous_id.prodMk continuous_const)
    have hper' (i : Fin 4) (x : Fin 4→ℝ) :
        p (x+harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ))))=p x := by
      unfold p
      simp only [maxwellModeChart_apply,map_add]
      rw [show harmonicEmbedding L x+harmonicEmbedding L
        (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))) +
          WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L) =
        (harmonicEmbedding L x+WithLp.ofLp (b.repr.symm (WithLp.toLp 2 y) : LinkEuclidean L)) +
          harmonicEmbedding L (harmonicCoordShift i (2*Real.pi/(e₀*(L i:ℝ)))) by abel,hper]
    have hpos (i : Fin 4) : 0<2*Real.pi/(e₀*(L i:ℝ)) :=
      div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))
    have hshift (x : Fin 4→ℝ) : Q (x,y)=p (x+c) := by
      unfold Q p
      simp only [maxwellModeChart_apply,map_add]
      congr 1
      abel
    simp_rw [hshift]
    exact harmonicBox_integral_shift _ hpos p hcont C (fun _ ↦ hC _) hper' c

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
