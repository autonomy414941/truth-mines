/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombRegulatedLimit
import Mathlib.Tactic.FieldSimp

/-!
# Recover the original harmonic-box integral, without a Gaussian regulator

The same native Coulomb/harmonic splitting sends the original
domain-restricted Maxwell measure to the physical transverse box
and the finite residual Maxwell measure. Dilation and integer
period enlargement identify its bounded periodic integrals with
the full compact angle averages.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem coulombMaxwellMeasure_split (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    ∃ k : NNReal, 0<k ∧ ∀ (e₀ : ℝ), 0<e₀ →
      Measure.map (coulombSplitEquiv α M hL hM) (coulombMaxwellMeasure α M hL hM b c e₀) =
        k • ((volume : Measure (TransverseDirection α→ℝ)).restrict (transverseHarmonicBox (L := L) α e₀)).prod
          (residualMaxwellMeasure α M hL hM c e₀) := by
  obtain ⟨k,hk,hmap⟩ := coulombSplit_map_restricted α M hL hM b c
  refine ⟨k,hk,?_⟩
  intro e₀ he
  let T := (coulombSplitContinuousEquiv α M hL hM).toHomeomorph.toMeasurableEquiv
  let μ := (fullHalfCoulombHaar α M hL hM b c).restrict (coulombDomain α M e₀)
  let f (z : CoulombResidualSpace α M hL hM) :=
    ENNReal.ofReal (Real.exp (-maxwellAction (residualField α M hL hM z)))
  have hf : Measurable f := (Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).comp
    (continuous_residualField α M hL hM)).neg).measurable.ennreal_ofReal
  have heq (B : twoCutCoulomb (L := L) α M) :
      ENNReal.ofReal (Real.exp (-maxwellAction B.val))=f (T B).2 := by
    have hB := splitField_maxwellAction α M hL hM (T B).1 (T B).2
    rw [← coulombSplitEquiv_symm_val] at hB
    change maxwellAction ((coulombSplitEquiv α M hL hM).symm ((coulombSplitEquiv α M hL hM) B)).val = _ at hB
    rw [LinearEquiv.symm_apply_apply] at hB
    exact congrArg (fun x ↦ ENNReal.ofReal (Real.exp (-x))) hB
  unfold coulombMaxwellMeasure
  simp_rw [heq]
  have ht := map_restrict_withDensity_equiv T μ (Set.univ : Set (CoulombSplitSpace α M hL hM))
    MeasurableSet.univ (fun z ↦ f z.2)
  simp only [Set.preimage_univ,Measure.restrict_univ] at ht
  change Measure.map T (μ.withDensity ((fun z : CoulombSplitSpace α M hL hM ↦ f z.2)∘T)) = _
  rw [ht]
  change ((Measure.map (coulombSplitEquiv α M hL hM) μ).withDensity (fun z ↦ f z.2)) = _
  rw [hmap e₀ he]
  change (((k : ℝ≥0∞) • ((volume : Measure (TransverseDirection α→ℝ)).restrict
    (transverseHarmonicBox (L := L) α e₀)).prod ((residualBaseHaar α M hL hM c).restrict
      (residualDomain α M hL hM e₀))).withDensity (fun z : CoulombSplitSpace α M hL hM ↦ f z.2))=_
  rw [withDensity_smul_measure,← prod_withDensity_right hf]
  rfl

theorem transversePhysicalNormalizedAngleAverage (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (f : (TransverseDirection α→ℝ)→ℂ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖≤C)
    (hp : ∀ i x, f (x+transverseAngleShift i (2*Real.pi/(L i.val:ℝ)))=f x) :
    (∫ x, f (fun i ↦ e₀*x i) ∂Measure.pi (fun i : TransverseDirection α ↦
      normalizedInterval (2*Real.pi/(e₀*(L i.val:ℝ))))) =
      ∫ x, f x ∂fullAngleProduct (TransverseDirection α) := by
  let T (i : TransverseDirection α) := 2*Real.pi/(e₀*(L i.val:ℝ))
  let P (i : TransverseDirection α) := 2*Real.pi/(L i.val:ℝ)
  have hT (i : TransverseDirection α) : 0<T i := by
    exact div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))
  have hP (i : TransverseDirection α) : 0<P i :=
    div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))
  have heq (i : TransverseDirection α) : e₀*T i=P i := by
    unfold T P
    have hn : (L i.val:ℝ)≠0 := by exact_mod_cast NeZero.ne (L i.val)
    field_simp
  have h := normalizedBox_dilate T hT e₀ he
  simp_rw [heq] at h
  change (∫ x, f (fun i ↦ e₀*x i) ∂Measure.pi (fun i ↦ normalizedInterval (T i))) = _
  have hm : Measurable (fun x : TransverseDirection α→ℝ ↦ fun i ↦ e₀*x i) :=
    (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).measurable
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,h]
  have : Nonempty (TransverseDirection α) := ⟨⟨if α=0 then 1 else 0,by
    split_ifs with h
    · simp [h]
    · exact Ne.symm h⟩⟩
  have hm (i : TransverseDirection α) : 0<L i.val := Nat.pos_of_ne_zero (NeZero.ne _)
  have hperiod (i : TransverseDirection α) (x : TransverseDirection α→ℝ) :
      f (x+(fun j ↦ if j=i then P i else 0))=f x := hp i x
  have H := normalizedBox_eq_of_periodMultiples P hP (fun i ↦ L i.val) hm f hf C hC hperiod
  have hn (i : TransverseDirection α) : (L i.val:ℝ)*P i=2*Real.pi := by
    unfold P
    have hn : (L i.val:ℝ)≠0 := by exact_mod_cast NeZero.ne (L i.val)
    field_simp
  simp_rw [hn,normalizedInterval_eq_fullAngleMeasure] at H
  exact H.symm

/-- The compact angular integral in the regulator limit is the
original normalized physical Coulomb harmonic average, up to an
explicit finite positive total box scalar. -/
theorem coulombOriginalBoxAverage (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) (he : 0<e₀) :
    ∃ k : ℝ, 0<k ∧ ∀
      (f : CoulombResidualSpace α M hL hM → (TransverseDirection α→ℝ)→ℂ)
      (_hf : Continuous (Function.uncurry f)) (C : ℝ) (_hC : ∀ z θ, ‖f z θ‖≤C)
      (_hp : ∀ z i x, f z (x+transverseAngleShift i (2*Real.pi/(L i.val:ℝ)))=f z x),
      (∫ B, f ((coulombSplitEquiv α M hL hM B).2)
        (fun i ↦ e₀*(coulombSplitEquiv α M hL hM B).1 i) ∂coulombMaxwellMeasure α M hL hM b c e₀) =
        (k : ℂ)*(∫ z, ∫ θ, f z θ ∂fullAngleProduct (TransverseDirection α)
          ∂residualMaxwellMeasure α M hL hM c e₀) := by
  obtain ⟨k,hk,hmap⟩ := coulombMaxwellMeasure_split α M hL hM b c
  let V := volume (transverseHarmonicBox (L := L) α e₀)
  have hV : 0<V ∧ V<∞ := transverseHarmonicBox_volume_pos_finite (L := L) α e₀ he
  refine ⟨(k:ℝ)*V.toReal,mul_pos (NNReal.coe_pos.mpr hk) (ENNReal.toReal_pos hV.1.ne' hV.2.ne),?_⟩
  intro f hf C hC hp
  let μ := residualMaxwellMeasure α M hL hM c e₀
  let T (i : TransverseDirection α) := 2*Real.pi/(e₀*(L i.val:ℝ))
  have hT (i : TransverseDirection α) : 0<T i :=
    div_pos (mul_pos two_pos Real.pi_pos) (mul_pos he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))))
  let ν := Measure.pi fun i ↦ normalizedInterval (T i)
  have (i : TransverseDirection α) : IsProbabilityMeasure (normalizedInterval (T i)) :=
    normalizedInterval_probability _ (hT i)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have : IsFiniteMeasure μ := residualMaxwellMeasure_finite α M hL hM b c e₀ he
  let S := (coulombSplitContinuousEquiv α M hL hM).toHomeomorph.toMeasurableEquiv
  let G (z : CoulombSplitSpace α M hL hM) := f z.2 (fun i ↦ e₀*z.1 i)
  have hG : Continuous G := hf.comp (continuous_snd.prodMk (continuous_pi fun i ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst)))
  have hGi : Integrable G (ν.prod μ) :=
    Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ hC _ _)
  change (∫ B, G (S B) ∂coulombMaxwellMeasure α M hL hM b c e₀)=_
  rw [← integral_map_equiv S G]
  change (∫ w, G w ∂Measure.map (coulombSplitEquiv α M hL hM) (coulombMaxwellMeasure α M hL hM b c e₀))=_
  rw [hmap e₀ he]
  have hbox : (volume : Measure (TransverseDirection α→ℝ)).restrict (transverseHarmonicBox (L := L) α e₀) =
      V • ν := normalizedBox_mass T hT
  rw [hbox,Measure.prod_smul_left]
  change (∫ w,G w ∂((k : ℝ≥0∞) • V • (ν.prod μ)))=_
  rw [smul_smul,integral_smul_measure,ENNReal.toReal_mul,ENNReal.coe_toReal,Complex.real_smul]
  congr 1
  rw [integral_prod_symm G hGi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦
    transversePhysicalNormalizedAngleAverage α e₀ he (f z) (hf.comp (continuous_const.prodMk continuous_id))
      C (hC z) (hp z)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
