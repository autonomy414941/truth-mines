/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombHarmonicResidual
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Exact restricted Haar factor and finite residual Maxwell measure

The original Coulomb domain becomes the literal physical harmonic
box times the residual scalar domain under a native linear
equivalence. Its positive Haar scalar is the same as the scalar
for the unrestricted regulated half product.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped NNReal ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def coulombSplitEquiv (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    twoCutCoulomb (L := L) α M ≃ₗ[ℝ] CoulombSplitSpace α M hL hM :=
  (halfCoulombEquiv α M hL hM).symm.trans (halfProductSplit α M hL hM)

def coulombSplitContinuousEquiv (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    twoCutCoulomb (L := L) α M ≃L[ℝ] CoulombSplitSpace α M hL hM :=
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := twoCutCoulomb (L := L) α M)
    (F := CoulombSplitSpace α M hL hM) (coulombSplitEquiv α M hL hM)

theorem coulombSplitEquiv_symm_val (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (z : CoulombSplitSpace α M hL hM) :
    ((coulombSplitEquiv α M hL hM).symm z).val =
      fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm z) := rfl

omit [∀ μ, NeZero (L μ)] in
theorem transverseHarmonicBox_measurable (α : Fin 4) (e₀ : ℝ) :
    MeasurableSet (transverseHarmonicBox (L := L) α e₀) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ ↦ measurableSet_Ico)

theorem transverseHarmonicBox_volume_pos_finite (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) :
    0 < volume (transverseHarmonicBox (L := L) α e₀) ∧
      volume (transverseHarmonicBox (L := L) α e₀)<∞ := by
  rw [transverseHarmonicBox,volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ico,sub_zero]
  have hpos (μ : TransverseDirection α) : 0 < (2*Real.pi/(e₀*(L μ.val:ℝ))) :=
    div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hpos i).le)]
  exact ⟨ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i _ ↦ hpos i),ENNReal.ofReal_lt_top⟩

theorem coulombSplit_map_restricted (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    ∃ k : NNReal, 0<k ∧ ∀ (e₀ : ℝ), 0<e₀ →
      Measure.map (coulombSplitEquiv α M hL hM)
        ((fullHalfCoulombHaar α M hL hM b c).restrict (coulombDomain α M e₀)) =
          k • ((volume : Measure (TransverseDirection α → ℝ)).restrict (transverseHarmonicBox (L := L) α e₀)).prod
            ((residualBaseHaar α M hL hM c).restrict (residualDomain α M hL hM e₀)) := by
  obtain ⟨k,hk,hmap⟩ := halfProductHaar_split α M hL hM b c
  refine ⟨k,hk,?_⟩
  intro e₀ he
  let T := coulombSplitContinuousEquiv α M hL hM
  let E : Set (CoulombSplitSpace α M hL hM) :=
    transverseHarmonicBox (L := L) α e₀ ×ˢ residualDomain α M hL hM e₀
  let μ := fullHalfCoulombHaar α M hL hM b c
  let ν := (volume : Measure (TransverseDirection α → ℝ)).prod (residualBaseHaar α M hL hM c)
  have hE : MeasurableSet E :=
    (transverseHarmonicBox_measurable (L := L) α e₀).prod (residualDomain_measurable α M hL hM e₀)
  have hD : coulombDomain α M e₀ = T ⁻¹' E := by
    ext B
    obtain ⟨z,rfl⟩ := T.symm.surjective B
    rw [Set.mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    change ((coulombSplitEquiv α M hL hM).symm z).val ∈ zeroModeDomain L e₀ ↔ z.1 ∈ _ ∧ z.2 ∈ _
    rw [coulombSplitEquiv_symm_val]
    exact splitField_domain α M hL hM e₀ he z.1 z.2
  have hm : Measure.map T μ = k • ν := by
    change Measure.map T (Measure.map (halfCoulombEquiv α M hL hM) (fullHalfProductHaar α M b c)) = _
    have hmeas : Measurable (halfCoulombEquiv (L := L) α M hL hM) :=
      (LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := CoulombHalfProduct L α M)
        (F := twoCutCoulomb (L := L) α M) (halfCoulombEquiv α M hL hM)).continuous.measurable
    rw [Measure.map_map T.continuous.measurable hmeas]
    change Measure.map (fun z : CoulombHalfProduct L α M ↦ T (halfCoulombEquiv α M hL hM z))
      (fullHalfProductHaar α M b c) = _
    have hfunc : (fun z : CoulombHalfProduct L α M ↦ T (halfCoulombEquiv α M hL hM z)) =
        (fun z : CoulombHalfProduct L α M ↦ halfProductSplit α M hL hM z) := by
      funext z
      change halfProductSplit α M hL hM ((halfCoulombEquiv α M hL hM).symm
        ((halfCoulombEquiv α M hL hM) z))=_
      rw [LinearEquiv.symm_apply_apply]
    rw [hfunc]
    exact hmap
  change Measure.map T (μ.restrict (coulombDomain α M e₀)) =
    k • ((volume : Measure (TransverseDirection α → ℝ)).restrict (transverseHarmonicBox (L := L) α e₀)).prod
      ((residualBaseHaar α M hL hM c).restrict (residualDomain α M hL hM e₀))
  rw [Measure.prod_restrict]
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs,Measure.restrict_apply (T.continuous.measurable hs),
    hD,← Set.preimage_inter,← Measure.map_apply T.continuous.measurable (hs.inter hE)]
  rw [hm,Measure.smul_apply,Measure.smul_apply,Measure.restrict_apply hs]

def residualMaxwellMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) :
    Measure (CoulombResidualSpace α M hL hM) :=
  ((residualBaseHaar α M hL hM c).restrict (residualDomain α M hL hM e₀)).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (-maxwellAction (residualField α M hL hM z))))

theorem continuous_residualField (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (residualField (L := L) α M hL hM) := by
  let T := (twoCutCoulomb (L := L) α M).subtype.comp (halfCoulombEquiv α M hL hM).toLinearMap
  exact T.continuous_of_finiteDimensional.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The remaining Maxwell measure is really finite by factoring the
original finite positive Coulomb partition over the physical harmonic
box; no new integrability assumption is made. -/
theorem residualMaxwellMeasure_finite (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) (he : 0<e₀) :
    IsFiniteMeasure (residualMaxwellMeasure α M hL hM c e₀) := by
  obtain ⟨k,hk,hmap⟩ := coulombSplit_map_restricted α M hL hM b c
  let μ := (fullHalfCoulombHaar α M hL hM b c).restrict (coulombDomain α M e₀)
  let ν := (residualBaseHaar α M hL hM c).restrict (residualDomain α M hL hM e₀)
  let T := (coulombSplitContinuousEquiv α M hL hM).toHomeomorph.toMeasurableEquiv
  let f (z : CoulombResidualSpace α M hL hM) := ENNReal.ofReal (Real.exp (-maxwellAction (residualField α M hL hM z)))
  have hf : Measurable f := (Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).comp
    (continuous_residualField α M hL hM)).neg).measurable.ennreal_ofReal
  have h := (coulombMaxwell_lintegral_pos_finite α M e₀ 1 he one_pos (fullHalfCoulombHaar α M hL hM b c)).2
  have hi : (∫⁻ B : twoCutCoulomb (L := L) α M, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) ∂μ) =
      (k : ℝ≥0∞)*volume (transverseHarmonicBox (L := L) α e₀)*(∫⁻ z, f z ∂ν) := by
    calc
      _ = ∫⁻ w : CoulombSplitSpace α M hL hM, f w.2 ∂Measure.map T μ := by
        rw [lintegral_map_equiv]
        apply lintegral_congr
        intro B
        have hB := splitField_maxwellAction α M hL hM (T B).1 (T B).2
        rw [← coulombSplitEquiv_symm_val] at hB
        change maxwellAction ((coulombSplitEquiv α M hL hM).symm ((coulombSplitEquiv α M hL hM) B)).val = _ at hB
        rw [LinearEquiv.symm_apply_apply] at hB
        exact congrArg (fun x ↦ ENNReal.ofReal (Real.exp (-x))) hB
      _ = (k : ℝ≥0∞)* (∫⁻ w : CoulombSplitSpace α M hL hM, f w.2
          ∂((volume : Measure (TransverseDirection α → ℝ)).restrict (transverseHarmonicBox (L := L) α e₀)).prod ν) := by
        change (∫⁻ w, f w.2 ∂Measure.map (coulombSplitEquiv α M hL hM) μ) = _
        rw [show Measure.map (coulombSplitEquiv α M hL hM) μ = _ from hmap e₀ he,lintegral_smul_measure]
        rfl
      _ = _ := by
        change (k : ℝ≥0∞)*(∫⁻ w : CoulombSplitSpace α M hL hM, (f∘Prod.snd) w
          ∂((volume : Measure (TransverseDirection α → ℝ)).restrict
            (transverseHarmonicBox (L := L) α e₀)).prod ν) = _
        rw [lintegral_prod _ (hf.comp measurable_snd).aemeasurable]
        simp only [Function.comp_def]
        rw [lintegral_const,Measure.restrict_apply_univ]
        ac_rfl
  change (∫⁻ B : twoCutCoulomb (L := L) α M, ENNReal.ofReal (Real.exp (-maxwellAction B.val)) ∂μ) < ∞ at h
  rw [hi] at h
  have hvol := transverseHarmonicBox_volume_pos_finite (L := L) α e₀ he
  have hk' : (k : ℝ≥0∞)≠0 := by exact_mod_cast hk.ne'
  refine ⟨?_⟩
  unfold residualMaxwellMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change (∫⁻ z, f z ∂ν)<∞
  by_contra! hh
  rw [top_le_iff.mp hh,ENNReal.mul_top (mul_ne_zero hk' hvol.1.ne')] at h
  exact (lt_irrefl _) h

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
