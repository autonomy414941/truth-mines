/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalRegulatedDensity
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicGaussianNormalization
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Exact transport of the full regulated Maxwell measure

The raw half-square factor is orthogonal to the common transverse
harmonic field on the mean-zero complement. Consequently the
unrestricted regulated measure splits into the ordinary Gaussian
probability law of that harmonic field, a strictly positive finite
mass constant, and the residual Maxwell measure with a vanishing
positive regulator.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem map_restrict_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (μ : Measure X) (D : Set Y) (hD : MeasurableSet D) (f : Y → ℝ≥0∞) :
    Measure.map T ((μ.restrict (T ⁻¹' D)).withDensity (f ∘ T)) =
      ((Measure.map T μ).restrict D).withDensity f := by
  ext s hs
  rw [Measure.map_apply T.measurable hs,withDensity_apply _ (T.measurable hs),withDensity_apply _ hs,
    Measure.restrict_restrict (T.measurable hs),Measure.restrict_restrict hs,
    ← Set.preimage_inter]
  rw [← lintegral_indicator (T.measurable (hs.inter hD)),← lintegral_indicator (hs.inter hD),
    lintegral_map_equiv]
  apply lintegral_congr
  intro x
  by_cases h : T x∈s∩D
  · have hx : x∈T ⁻¹' (s∩D) := h
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem h]
    rfl
  · have hx : x∉T ⁻¹' (s∩D) := h
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem h]

def coulombMaxwellMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) :
    Measure (twoCutCoulomb (L := L) α M) :=
  ((fullHalfCoulombHaar α M hL hM b c).restrict (coulombDomain α M e₀)).withDensity
    (fun B ↦ ENNReal.ofReal (Real.exp (-maxwellAction B.val)))

def fullRawRegulatedMaxwellMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α))
    (ε e₀ : ℝ) : Measure (CoulombHalfProduct L α M) :=
  ((fullHalfProductHaar α M b c).restrict (axialScalarDomain α M e₀)).withDensity fun d ↦
    ENNReal.ofReal (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-
      ε*halfPairRawSquare α M d.1))

def commonHarmonicQuadraticCoefficient (α : Fin 4) : TransverseDirection α→ℝ :=
  fun _ ↦ Fintype.card (Site4D L)

theorem commonHarmonicQuadraticCoefficient_pos (α : Fin 4) :
    ∀ i, 0<commonHarmonicQuadraticCoefficient (L := L) α i :=
  fun _ ↦ Nat.cast_pos.mpr Fintype.card_pos

def rawResidualSquare (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (z : CoulombResidualSpace α M hL hM) : ℝ :=
  halfPairRawSquare α M z.1.val

theorem rawResidualSquare_nonneg (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (z : CoulombResidualSpace α M hL hM) : 0≤rawResidualSquare α M hL hM z :=
  add_nonneg (halfRawSquare_nonneg _ _ _) (halfRawSquare_nonneg _ _ _)

theorem continuous_rawResidualSquare (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Continuous (rawResidualSquare (L := L) α M hL hM) := by
  unfold rawResidualSquare halfPairRawSquare halfRawSquare
  have hR : Continuous (halfRawLinks (L := L) α M) := (halfRawLinks α M).continuous_of_finiteDimensional
  fun_prop

theorem fullRawRegulatedMaxwell_split_density (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (n : ℕ) (z : CoulombSplitSpace α M hL hM) :
    Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm z))-
      (((n+1:ℕ):ℝ)⁻¹)*halfPairRawSquare α M ((halfProductSplit α M hL hM).symm z).1) =
    Real.exp (-∑ μ, spreadingModeCoefficient (commonHarmonicQuadraticCoefficient (L := L) α) n μ*z.1 μ^2) *
      (Real.exp (-maxwellAction (residualField α M hL hM z.2)) *
        Real.exp (-rawResidualSquare α M hL hM z.2/((n+1:ℕ):ℝ))) := by
  rw [splitField_maxwellAction α M hL hM z.1 z.2,← Real.exp_add,← Real.exp_add]
  congr 1
  have hz : ((halfProductSplit α M hL hM).symm z).1 =
      halfPairHarmonicEmbedding α M z.1+z.2.1.val := rfl
  rw [hz,add_comm (halfPairHarmonicEmbedding α M z.1),halfPairRawSquare_add_harmonic]
  unfold rawResidualSquare spreadingModeCoefficient commonHarmonicQuadraticCoefficient
  rw [Finset.mul_sum]
  have hsum : (∑ μ : TransverseDirection α, (Fintype.card (Site4D L):ℝ)/((n+1:ℕ):ℝ)*z.1 μ^2) =
      ((n+1:ℕ):ℝ)⁻¹*∑ μ : TransverseDirection α, (Fintype.card (Site4D L):ℝ)*z.1 μ^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

def residualRegulatedMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) (e₀ : ℝ) (n : ℕ) :
    Measure (CoulombResidualSpace α M hL hM) :=
  (residualMaxwellMeasure α M hL hM c e₀).withDensity
    fun z ↦ ENNReal.ofReal (Real.exp (-rawResidualSquare α M hL hM z/((n+1:ℕ):ℝ)))

def commonHarmonicMass (α : Fin 4) (n : ℕ) : ℝ :=
  ∏ i, normalModeMass (spreadingModeCoefficient (commonHarmonicQuadraticCoefficient (L := L) α) n i)

theorem commonHarmonicMass_pos (α : Fin 4) (n : ℕ) :
    0<commonHarmonicMass (L := L) α n := Finset.prod_pos (fun _ _ ↦ normalModeMass_pos _)

def halfProductSplitContinuousEquiv (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    CoulombHalfProduct L α M ≃L[ℝ] CoulombSplitSpace α M hL hM :=
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := CoulombHalfProduct L α M)
    (F := CoulombSplitSpace α M hL hM) (halfProductSplit α M hL hM)

/-- The same unrestricted Haar scalar is used at every regulator
strength. The physical harmonic Gaussian mass is the only varying
normalization, and is explicitly finite and positive. -/
theorem fullRawRegulatedMaxwellMeasure_transport (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    ∃ k : NNReal, 0<k ∧ ∀ (e₀ : ℝ) (n : ℕ),
      Measure.map (halfProductSplit α M hL hM)
        (fullRawRegulatedMaxwellMeasure α M hL hM b c (((n+1:ℕ):ℝ)⁻¹) e₀) =
          ((k : ℝ≥0∞)*ENNReal.ofReal (commonHarmonicMass (L := L) α n)) •
            (spreadingModeMeasure (commonHarmonicQuadraticCoefficient (L := L) α) n).prod
              (residualRegulatedMeasure α M hL hM c e₀ n) := by
  obtain ⟨k,hk,hmap⟩ := halfProductHaar_split α M hL hM b c
  refine ⟨k,hk,?_⟩
  intro e₀ n
  let T := (halfProductSplitContinuousEquiv α M hL hM).toHomeomorph.toMeasurableEquiv
  let E : Set (CoulombSplitSpace α M hL hM) :=
    Set.univ ×ˢ residualDomain α M hL hM e₀
  let μ := fullHalfProductHaar α M b c
  let ν := (residualBaseHaar α M hL hM c).restrict (residualDomain α M hL hM e₀)
  let a := commonHarmonicQuadraticCoefficient (L := L) α
  let q (x : TransverseDirection α→ℝ) := ENNReal.ofReal
    (Real.exp (-∑ i, spreadingModeCoefficient a n i*x i^2))
  let f (z : CoulombResidualSpace α M hL hM) := ENNReal.ofReal
    (Real.exp (-maxwellAction (residualField α M hL hM z)))
  let g (z : CoulombResidualSpace α M hL hM) := ENNReal.ofReal
    (Real.exp (-rawResidualSquare α M hL hM z/((n+1:ℕ):ℝ)))
  have hE : MeasurableSet E := MeasurableSet.univ.prod (residualDomain_measurable α M hL hM e₀)
  have hD : axialScalarDomain (L := L) α M e₀=T ⁻¹' E := by
    ext d
    change d.2.2 ∈ Set.Ico 0 (Real.pi/e₀) ↔
      (T d).1∈Set.univ ∧ (T d).2.2.2 ∈ Set.Ico 0 (Real.pi/e₀)
    exact ⟨fun hd ↦ ⟨Set.mem_univ _,hd⟩,fun hd ↦ hd.2⟩
  have hden (d : CoulombHalfProduct L α M) :
      ENNReal.ofReal (Real.exp (-maxwellAction (fullHalfCoulombLinks α M hL hM d)-
        (((n+1:ℕ):ℝ)⁻¹)*halfPairRawSquare α M d.1)) =
      q (T d).1 * (f (T d).2*g (T d).2) := by
    have h := fullRawRegulatedMaxwell_split_density α M hL hM n
      ((halfProductSplit α M hL hM) d)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h]
    unfold q f g
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _),ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  unfold fullRawRegulatedMaxwellMeasure
  change Measure.map T ((μ.restrict (axialScalarDomain α M e₀)).withDensity _) = _
  simp_rw [hden]
  rw [hD]
  change Measure.map T ((μ.restrict (T ⁻¹' E)).withDensity
    ((fun z : CoulombSplitSpace α M hL hM ↦ q z.1*(f z.2*g z.2)) ∘ T)) = _
  rw [map_restrict_withDensity_equiv T μ E hE (fun z ↦ q z.1*(f z.2*g z.2))]
  change ((Measure.map (halfProductSplit α M hL hM) (fullHalfProductHaar α M b c)).restrict E).withDensity _ = _
  rw [hmap,Measure.restrict_smul]
  change (((k : ℝ≥0∞) • ((volume : Measure (TransverseDirection α→ℝ)).prod
      (residualBaseHaar α M hL hM c)).restrict E).withDensity
        (fun z ↦ q z.1*(f z.2*g z.2))) = _
  rw [withDensity_smul_measure,← smul_smul]
  congr 1
  have hprod : ((volume : Measure (TransverseDirection α→ℝ)).prod
      (residualBaseHaar α M hL hM c)).restrict E = (volume : Measure (TransverseDirection α→ℝ)).prod ν := by
    unfold E ν
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hprod]
  have hq : Measurable q := by
    unfold q
    fun_prop
  have hf : Measurable f := (Real.continuous_exp.comp ((continuous_maxwellAction (L := L)).comp
    (continuous_residualField α M hL hM)).neg).measurable.ennreal_ofReal
  have hg : Measurable g := (Real.continuous_exp.comp
    ((continuous_rawResidualSquare α M hL hM).neg.div_const _)).measurable.ennreal_ofReal
  have hfg : Measurable (fun z : CoulombResidualSpace α M hL hM ↦ f z*g z) := hf.mul hg
  rw [← prod_withDensity hq hfg]
  have hdiag : (volume : Measure (TransverseDirection α→ℝ)).withDensity q =
      ENNReal.ofReal (commonHarmonicMass (L := L) α n) • spreadingModeMeasure a n :=
    diagonalModeDensity _ (spreadingModeCoefficient_pos a (commonHarmonicQuadraticCoefficient_pos (L := L) α) n)
  have : Measure.IsAddHaarMeasure (residualBaseHaar α M hL hM c) := residualBaseHaar_isAddHaar α M hL hM c
  have : SigmaFinite (residualBaseHaar α M hL hM c) := by infer_instance
  have : SFinite ν := by unfold ν; infer_instance
  have : SFinite (ν.withDensity (fun z ↦ f z*g z)) := Measure.withDensity.instSFinite
  rw [hdiag,Measure.prod_smul_left]
  have hν : ν.withDensity (fun z ↦ f z*g z) = residualRegulatedMeasure α M hL hM c e₀ n := by
    change ν.withDensity (f*g)=_
    rw [withDensity_mul ν hf hg]
    rfl
  rw [hν]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
