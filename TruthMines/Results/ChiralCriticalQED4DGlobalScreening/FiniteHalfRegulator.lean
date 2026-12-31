/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfCoulombAction
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseCrossingGaussian
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.BoundaryFourierHalfKernel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Finite regulated measure on the actual strict Coulomb half

A positive quadratic regulator on the literal half-link coordinates
makes the genuine noncompact half measure finite. Its raw squares
are the actual transverse links and strict axial links, so the
regulator will separate the global constant transverse modes in
the full two-half product. The same regulator and the same Haar
normalization are used on both halves.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev HalfLinkIndex (L : Fin 4 → ℕ) (α : Fin 4) (M : ℕ) :=
  (PosSliceTime (L α) M × TransverseLink L α) ⊕
    (PosInternalTime (L α) M × TransverseSite L α)

/-- The literal real strict-half link array. -/
def halfRawLinks (α : Fin 4) (M : ℕ) :
    CoulombHalfData L α M →ₗ[ℝ] (HalfLinkIndex L α M → ℝ) where
  toFun d := Sum.elim (fun p ↦ (d.1 p.1).val p.2) (fun p ↦ (d.2 p.1).val p.2)
  map_add' d e := by
    funext p
    cases p <;> rfl
  map_smul' r d := by
    funext p
    cases p <;> rfl

theorem halfRawLinks_injective (α : Fin 4) (M : ℕ) :
    Function.Injective (halfRawLinks (L := L) α M) := by
  intro d e he
  apply Prod.ext
  · funext t
    apply Subtype.ext
    funext p
    exact congrFun he (Sum.inl (t,p))
  · funext t
    apply Subtype.ext
    funext u
    exact congrFun he (Sum.inr (t,u))

/-- The genuine sum of squares of all strict half links. -/
def halfRawSquare (α : Fin 4) (M : ℕ) (d : CoulombHalfData L α M) : ℝ :=
  ∑ p, halfRawLinks α M d p ^ 2

theorem halfRawSquare_nonneg (α : Fin 4) (M : ℕ) (d : CoulombHalfData L α M) :
    0≤halfRawSquare α M d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

abbrev HalfModeIndex (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) (M : ℕ) :=
  Fin (Module.finrank ℝ (CoulombHalfData L α M))

/-- Convert Euclidean coordinates in any fixed finite basis to the
actual half data. -/
def halfEuclideanEquiv (α : Fin 4) (M : ℕ) :
    EuclideanSpace ℝ (HalfModeIndex L α M) ≃ₗ[ℝ] CoulombHalfData L α M :=
  (WithLp.linearEquiv 2 ℝ (HalfModeIndex L α M → ℝ)).trans
    (Module.finBasis ℝ (CoulombHalfData L α M)).equivFun.symm

def halfSquareMap (α : Fin 4) (M : ℕ) :
    EuclideanSpace ℝ (HalfModeIndex L α M) →L[ℝ] EuclideanSpace ℝ (HalfLinkIndex L α M) :=
  (((WithLp.linearEquiv 2 ℝ (HalfLinkIndex L α M → ℝ)).symm.toLinearMap).comp
    ((halfRawLinks α M).comp (halfEuclideanEquiv α M).toLinearMap)).toContinuousLinearMap

theorem halfSquareMap_injective (α : Fin 4) (M : ℕ) :
    Function.Injective (halfSquareMap (L := L) α M) :=
  (WithLp.linearEquiv 2 ℝ (HalfLinkIndex L α M → ℝ)).symm.injective.comp
    ((halfRawLinks_injective α M).comp (halfEuclideanEquiv α M).injective)

/-- Mode chart for the positive definite raw half square. -/
def halfModeChart (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ
      (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    (HalfModeIndex L α M → ℝ) ≃ₗ[ℝ] CoulombHalfData L α M :=
  ((WithLp.linearEquiv 2 ℝ (HalfModeIndex L α M → ℝ)).symm.trans
    b.repr.symm.toLinearEquiv).trans (halfEuclideanEquiv α M)

theorem halfRawSquare_positive_modes (α : Fin 4) (M : ℕ) :
    ∃ (a : HalfModeIndex L α M → ℝ)
      (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))),
      (∀ i, 0<a i) ∧
      ∀ y, halfRawSquare α M (halfModeChart α M b y)=∑ i, a i*y i^2 := by
  have h := exists_positive_norm_sq_modes (halfSquareMap (L := L) α M) (halfSquareMap_injective α M)
  have he : Module.finrank ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)) =
      Module.finrank ℝ (CoulombHalfData L α M) := finrank_euclideanSpace_fin
  obtain ⟨a,b,ha,hQ⟩ := he ▸ h
  refine ⟨a,b,ha,?_⟩
  intro y
  have h := hQ y
  rw [EuclideanSpace.real_norm_sq_eq] at h
  exact h

theorem strictHalfMaxwellAction_nonneg (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfData L α M) : 0≤strictHalfMaxwellAction α M hL hM d := by
  unfold strictHalfMaxwellAction transverseMagneticEnergy transverseDifferenceEnergy axialGradientEnergy
  positivity

instance halfDataBorel (α : Fin 4) (M : ℕ) : BorelSpace (CoulombHalfData L α M) := by
  unfold CoulombHalfData
  have : ∀ t : PosSliceTime (L α) M, BorelSpace (TransverseCoulomb L α) := fun _ ↦ inferInstance
  have : ∀ t : PosInternalTime (L α) M, BorelSpace (TransverseZeroMean L α) := fun _ ↦ inferInstance
  exact Prod.borelSpace

/-- Actual Haar measure for the selected positive regulator modes. -/
def halfModeHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    Measure (CoulombHalfData L α M) :=
  Measure.map (halfModeChart α M b) volume

instance halfModeHaar_isHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    Measure.IsAddHaarMeasure (halfModeHaar α M b) :=
  Measure.MapLinearEquiv.isAddHaarMeasure _ (halfModeChart α M b)

/-- The genuine positive regulated strict-half measure with the
unmodified half Maxwell action. -/
def regulatedHalfMeasure (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (ε : ℝ) : Measure (CoulombHalfData L α M) :=
  (halfModeHaar α M b).withDensity
    (fun d ↦ ENNReal.ofReal (Real.exp (-strictHalfMaxwellAction α M hL hM d-ε*halfRawSquare α M d)))

theorem regulatedHalfMeasure_finite (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (a : HalfModeIndex L α M → ℝ) (ha : ∀ i, 0<a i)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (hQ : ∀ y, halfRawSquare α M (halfModeChart α M b y)=∑ i, a i*y i^2)
    (ε : ℝ) (hε : 0<ε) :
    IsFiniteMeasure (regulatedHalfMeasure α M hL hM b ε) := by
  refine ⟨?_⟩
  unfold regulatedHalfMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  let T := (halfModeChart α M b).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  change (∫⁻ d, ENNReal.ofReal (Real.exp (-strictHalfMaxwellAction α M hL hM d-ε*halfRawSquare α M d))
      ∂Measure.map T volume) < ∞
  rw [lintegral_map_equiv]
  change (∫⁻ y, ENNReal.ofReal (Real.exp
    (-strictHalfMaxwellAction α M hL hM (halfModeChart α M b y)-ε*halfRawSquare α M (halfModeChart α M b y)))) < ∞
  have hbound : (∫⁻ y, ENNReal.ofReal (Real.exp
      (-strictHalfMaxwellAction α M hL hM (halfModeChart α M b y)-ε*halfRawSquare α M (halfModeChart α M b y)))) ≤
      ∫⁻ y : HalfModeIndex L α M → ℝ, ENNReal.ofReal (Real.exp (-∑ i, (ε*a i)*y i^2)) := by
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [hQ,Finset.mul_sum]
    simp only [mul_assoc]
    linarith [strictHalfMaxwellAction_nonneg α M hL hM (halfModeChart α M b y)]
  have h := gaussian_lintegral_from_modes (MeasurableEquiv.refl (HalfModeIndex L α M → ℝ))
    (MeasurePreserving.id volume) (fun i ↦ ε*a i) (fun i ↦ mul_nonneg hε.le (ha i).le)
    (fun y ↦ ∑ i, (ε*a i)*y i^2) (fun _ ↦ rfl) Set.univ MeasurableSet.univ
    (fun _ ↦ 1) measurable_const
  have (i : HalfModeIndex L α M) : IsProbabilityMeasure (normalModeMeasure (ε*a i)) :=
    positiveMode_isProbability _ (mul_pos hε (ha i))
  have hfin : (∫⁻ y : HalfModeIndex L α M → ℝ, ENNReal.ofReal (Real.exp (-∑ i, (ε*a i)*y i^2))) < ∞ := by
    simp only [mul_one,Measure.restrict_univ,lintegral_const,
      Set.preimage_univ,measure_univ] at h
    rw [h]
    exact ENNReal.ofReal_lt_top
  exact hbound.trans_lt hfin

/-- The two actual boundary spatial arrays used by the coupling
kernel. -/
def halfBoundaryTrace (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfData L α M) : Bool × TransverseLink L α → ℝ :=
  fun p ↦ (d.1 (halfBoundaryTime α M hL hM p.1)).val p.2

theorem boundaryGaussian_halfDifference (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d e : CoulombHalfData L α M) :
    boundaryDifferenceGaussian (halfBoundaryTrace α M hL hM d) (halfBoundaryTrace α M hL hM e) =
      (Real.exp (-boundaryDifferenceEnergy α M hL hM d e) : ℂ) := by
  unfold boundaryDifferenceGaussian boundaryDifferenceEnergy transverseDifferenceEnergy halfBoundaryTrace
  congr 2
  simp only [Fintype.sum_prod_type]
  rw [neg_div,neg_inj,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_div]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
