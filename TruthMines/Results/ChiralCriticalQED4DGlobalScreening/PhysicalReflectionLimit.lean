/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombOriginalBoxAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transfer the finite positive-regulator reflection integral to the original Coulomb measure

This is the normalized limit for bounded harmonic-invariant
observables and an actual unit-link fermion weight. The same
positive normalization applies to every external field and
observable, so it preserves the reflection inner-product estimate.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem fullRawRegulatedMaxwell_integral (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (ε e₀ : ℝ)
    (F : CoulombHalfProduct L α M → ℂ) :
    (∫ d, F d ∂fullRawRegulatedMaxwellMeasure α M hL hM b c ε e₀) =
      ∫ d in axialScalarDomain α M e₀,
        (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-
          ε*halfPairRawSquare α M d.1) : ℂ)*F d ∂fullHalfProductHaar α M b c := by
  unfold fullRawRegulatedMaxwellMeasure
  have hP := continuous_fullHalfCoulombLinks (L := L) α M hL hM
  have hR : Continuous (halfPairRawSquare (L := L) α M) := by
    unfold halfPairRawSquare halfRawSquare
    have hR : Continuous (halfRawLinks (L := L) α M) := (halfRawLinks α M).continuous_of_finiteDimensional
    fun_prop
  have hf : Measurable (fun d : CoulombHalfProduct L α M ↦ ENNReal.ofReal
      (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-ε*halfPairRawSquare α M d.1))) :=
    (Real.continuous_exp.comp (((continuous_maxwellAction (L := L)).comp hP).neg.sub
      (continuous_const.mul (hR.comp continuous_fst)))).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hf]
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun d ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul]
  · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

theorem splitField_periodicLinks (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (he : 0<e₀) (d : CoulombHalfProduct L α M) (h : NoncompactGaugeConfig L) :
    periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h) =
      transverseAngleLinks α e₀ (residualField α M hL hM ((halfProductSplit α M hL hM d).2)+h)
        (fun i ↦ e₀*(halfProductSplit α M hL hM d).1 i) := by
  obtain ⟨z,rfl⟩ := (halfProductSplit α M hL hM).symm.surjective d
  rw [LinearEquiv.apply_symm_apply,splitField_eq]
  unfold transverseAngleLinks
  congr 1
  have heq : (fun i : TransverseDirection α ↦ e₀*z.1 i/e₀)=z.1 := by
    funext i
    field_simp
  rw [heq]
  abel

/-- A single pair of positive real normalization constants works
for every external field and every bounded harmonic-invariant
observable of the actual link configuration. -/
theorem physicalRegulatedReflection_tendsto_original (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : HalfModeIndex L α M → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (hQ : ∀ y, halfRawSquare α M (halfModeChart α M b y)=∑ i, a i*y i^2)
    (ac : CrossingModeIndex L α → ℝ) (hac : ∀ i, 0<ac i)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (hQc : ∀ y, axialGradientEnergy α (crossingModeChart α c y).val=∑ i, ac i*y i^2)
    (e₀ : ℝ) (he : 0<e₀) :
    ∃ (k l : ℝ), 0<k ∧ 0<l ∧ ∀ (h : NoncompactGaugeConfig L)
      (W : (Link4D L→ℂ)→ℂ) (_hW : Continuous W) (CW : ℝ) (_hCW : 0≤CW)
      (_hWb : ∀ U∈unitLinkSpace L, ‖W U‖≤CW)
      (_hpoly : ∀ A, (fun θ ↦ W (transverseAngleLinks α e₀ A θ)) ∈ harmonicPolynomialSpace)
      (_hper : ∀ A i θ, W (transverseAngleLinks α e₀ A (θ+transverseAngleShift i (2*Real.pi/(L i.val:ℝ)))) =
        W (transverseAngleLinks α e₀ A θ))
      (O : NoncompactGaugeConfig L→ℂ) (_hO : Continuous O)
      (CO : ℝ) (_hCO : 0≤CO) (_hOb : ∀ A, ‖O A‖≤CO)
      (_hOh : ∀ A c, O (A+harmonicEmbedding L c)=O A)
      (F G : CoulombHalfData L α M→ℂ) (_hF : Continuous F) (_hG : Continuous G)
      (CF CG : ℝ) (_hCF : 0≤CF) (_hCG : 0≤CG)
      (_hFb : ∀ x, ‖F x‖≤CF) (_hGb : ∀ x, ‖G x‖≤CG)
      (_hFO : ∀ d : CoulombHalfProduct L α M, O (fullHalfCoulombLinks α M hL hM d)=F d.1.1*star (G d.1.2)),
      Tendsto (fun n : ℕ ↦
        ((k*commonHarmonicMass (L := L) α n : ℝ):ℂ)⁻¹ *
          physicalRegulatedReflection α M hL hM c
            (regulatedHalfMeasure α M hL hM b (((n+1:ℕ):ℝ)⁻¹)) e₀ h W F G)
        atTop (𝓝 ((l:ℂ)⁻¹ * ∫ B, O B.val * W (periodicLinks e₀ (B.val+h))
          ∂coulombMaxwellMeasure α M hL hM b c e₀)) := by
  obtain ⟨k,hk,hlim⟩ := fullRawRegulatedMaxwell_tendsto α M hL hM b c
  obtain ⟨l,hl,horig⟩ := coulombOriginalBoxAverage α M hL hM b c e₀ he
  refine ⟨(k:ℝ)/(Real.pi/e₀),l,div_pos (NNReal.coe_pos.mpr hk) (div_pos Real.pi_pos he),hl,?_⟩
  intro h W hW CW hCW hWb hpoly hper O hO CO hCO hOb hOh F G hF hG CF CG hCF hCG hFb hGb hFO
  let f (z : CoulombResidualSpace α M hL hM) (θ : TransverseDirection α→ℝ) :=
    O (residualField α M hL hM z)*W (transverseAngleLinks α e₀ (residualField α M hL hM z+h) θ)
  have hres := continuous_residualField (L := L) α M hL hM
  have hfc : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry transverseAngleLinks transverseHarmonicExtend
    have hh : Continuous (harmonicEmbedding L) := (harmonicEmbedding L).continuous_of_finiteDimensional
    have hangle : Continuous (fun x : CoulombResidualSpace α M hL hM × (TransverseDirection α→ℝ) ↦
      (fun μ : Fin 4 ↦ if h : μ = α then 0 else x.2 ⟨μ,h⟩/e₀)) := by
      apply continuous_pi
      intro μ
      by_cases h : μ=α
      · simp [h]
        exact continuous_const
      · simp only [dite_eq_right h]
        exact ((continuous_apply _).comp continuous_snd).div_const _
    exact (hO.comp (hres.comp continuous_fst)).mul (hW.comp ((continuous_periodicLinks e₀).comp
      (((hres.comp continuous_fst).add continuous_const).add (hh.comp hangle))))
  have hfpoly z : f z ∈ harmonicPolynomialSpace :=
    harmonicPolynomialSpace.mul_mem (harmonicPolynomial_constant _) (hpoly _)
  have hfb z θ : ‖f z θ‖≤CO*CW := by
    unfold f transverseAngleLinks
    rw [norm_mul]
    exact mul_le_mul (hOb _) (hWb _ (periodicLinks_mem_unitLinkSpace _ _)) (norm_nonneg _) hCO
  have hfp z i θ : f z (θ+transverseAngleShift i (2*Real.pi/(L i.val:ℝ)))=f z θ := by
    unfold f
    rw [hper]
  have hfphysical (d : CoulombHalfProduct L α M) :
      f ((halfProductSplit α M hL hM d).2) (fun i ↦ e₀*(halfProductSplit α M hL hM d).1 i) =
        O (fullHalfCoulombLinks α M hL hM d)*W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h)) := by
    unfold f
    rw [← splitField_periodicLinks α M hL hM e₀ he d h]
    congr 1
    obtain ⟨z,rfl⟩ := (halfProductSplit α M hL hM).symm.surjective d
    rw [LinearEquiv.apply_symm_apply,splitField_eq,hOh]
  have hlimit := hlim e₀ he f hfc hfpoly (CO*CW) (mul_nonneg hCO hCW) hfb
  have ho := horig f hfc (CO*CW) hfb hfp
  have heorig (B : twoCutCoulomb (L := L) α M) :
      f ((coulombSplitEquiv α M hL hM B).2) (fun i ↦ e₀*(coulombSplitEquiv α M hL hM B).1 i) =
        O B.val*W (periodicLinks e₀ (B.val+h)) := by
    have hh := hfphysical ((halfCoulombEquiv α M hL hM).symm B)
    change _ = _ at hh
    have hB : fullHalfCoulombLinks α M hL hM ((halfCoulombEquiv α M hL hM).symm B)=B.val := by
      change ((halfCoulombEquiv α M hL hM) ((halfCoulombEquiv α M hL hM).symm B)).val=B.val
      rw [LinearEquiv.apply_symm_apply]
    rwa [hB] at hh
  simp_rw [heorig] at ho
  have hlC : (l:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hl.ne'
  rw [← inv_mul_eq_iff_eq_mul₀ hlC] at ho
  rw [ho]
  simp_rw [hfphysical] at hlimit
  have hEq (n : ℕ) :
    physicalRegulatedReflection α M hL hM c
        (regulatedHalfMeasure α M hL hM b (((n+1:ℕ):ℝ)⁻¹)) e₀ h W F G =
      ((Real.pi/e₀:ℝ):ℂ)⁻¹ *
        ∫ d, O (fullHalfCoulombLinks α M hL hM d)*W (periodicLinks e₀ (fullHalfCoulombLinks α M hL hM d+h))
          ∂fullRawRegulatedMaxwellMeasure α M hL hM b c (((n+1:ℕ):ℝ)⁻¹) e₀ := by
    rw [physicalRegulatedReflection_integral α M hL hM a ha b hQ ac hac c hQc _
      e₀ (by positivity) he h W hW CW hCW hWb F G hF hG CF CG hCF hCG hFb hGb]
    simp_rw [← hFO]
    rw [physicalRegulatedMeasure_integral_density α M hL hM b c _ e₀ he,fullRawRegulatedMaxwell_integral]
  simp_rw [hEq]
  convert hlimit using 1
  funext n
  push_cast
  have hkC : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have heC : (e₀:ℂ)≠0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hpC : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmass : (commonHarmonicMass (L := L) α n:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (commonHarmonicMass_pos α n).ne'
  field_simp

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
