/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfHarmonicRegulatorFactor
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeMeasure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Genuine product Haar coordinates and the original harmonic domain

The actual Coulomb subspace is equipped with the transported product
of two equal half Haar measures, two crossing Haar measures, and
one scalar Lebesgue measure. The common transverse harmonic mean
split is another genuine Haar transport. All normalization factors
are strictly positive and finite.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

set_option backward.isDefEq.respectTransparency false

open Finset MeasureTheory
open scoped NNReal ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def halfPairHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    Measure (CoulombHalfPair L α M) :=
  (halfModeHaar α M b).prod (halfModeHaar α M b)

instance halfPairHaar_isAddHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    Measure.IsAddHaarMeasure (halfPairHaar α M b) := by
  unfold halfPairHaar
  have : Measure.IsAddHaarMeasure (halfModeHaar α M b) := halfModeHaar_isHaar α M b
  have : MeasurableAdd (CoulombHalfData L α M) := ⟨fun c ↦ ((continuous_const : Continuous fun _ ↦ c).add continuous_id).measurable, fun c ↦ (continuous_id.add (continuous_const : Continuous fun _ ↦ c)).measurable⟩
  have : SigmaFinite (halfModeHaar α M b) := by infer_instance
  infer_instance

def crossingPairHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (Bool → TransverseZeroMean L α) :=
  Measure.pi fun _ ↦ crossingHaar α b

instance crossingPairHaar_isAddHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (crossingPairHaar α b) := by
  unfold crossingPairHaar
  have : ∀ _j : Bool, Measure.IsAddHaarMeasure (crossingHaar α b) := fun _ ↦ crossingHaar_isHaar α b
  have : ∀ _j : Bool, MeasurableAdd (TransverseZeroMean L α) := fun _ ↦ ⟨fun c ↦ ((continuous_const : Continuous fun _ ↦ c).add continuous_id).measurable, fun c ↦ (continuous_id.add (continuous_const : Continuous fun _ ↦ c)).measurable⟩
  have : ∀ _j : Bool, SigmaFinite (crossingHaar α b) := fun _ ↦ inferInstance
  infer_instance

def fullHalfProductHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (CoulombHalfProduct L α M) :=
  (halfPairHaar α M b).prod ((crossingPairHaar α c).prod volume)

instance fullHalfProductHaar_isAddHaar (α : Fin 4) (M : ℕ)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (fullHalfProductHaar α M b c) := by
  unfold fullHalfProductHaar
  have : Measure.IsAddHaarMeasure (halfPairHaar α M b) := halfPairHaar_isAddHaar α M b
  have : Measure.IsAddHaarMeasure (crossingPairHaar α c) := crossingPairHaar_isAddHaar α c
  have : MeasurableAdd (CoulombHalfPair L α M) := ⟨fun c ↦ ((continuous_const : Continuous fun _ ↦ c).add continuous_id).measurable, fun c ↦ (continuous_id.add (continuous_const : Continuous fun _ ↦ c)).measurable⟩
  have : SigmaFinite (crossingPairHaar α c) := by infer_instance
  have : MeasurableAdd (Bool → TransverseZeroMean L α) := ⟨fun c ↦ ((continuous_const : Continuous fun _ ↦ c).add continuous_id).measurable, fun c ↦ (continuous_id.add (continuous_const : Continuous fun _ ↦ c)).measurable⟩
  have : Measure.IsAddHaarMeasure ((crossingPairHaar α c).prod (volume : Measure ℝ)) := by
    exact Measure.prod.instIsAddHaarMeasure _ _
  have : SigmaFinite ((crossingPairHaar α c).prod (volume : Measure ℝ)) := by infer_instance
  have : MeasurableAdd ((Bool → TransverseZeroMean L α) × ℝ) :=
    ⟨fun c ↦ ((continuous_const : Continuous fun _ ↦ c).add continuous_id).measurable,
      fun c ↦ (continuous_id.add (continuous_const : Continuous fun _ ↦ c)).measurable⟩
  exact Measure.prod.instIsAddHaarMeasure _ _

instance fullHalfProduct_borel (α : Fin 4) (M : ℕ) : BorelSpace (CoulombHalfProduct L α M) := by
  unfold CoulombHalfProduct
  have : ∀ j : Bool, BorelSpace (TransverseZeroMean L α) := fun _ ↦ inferInstance
  exact Prod.borelSpace

def fullHalfCoulombHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (twoCutCoulomb (L := L) α M) :=
  Measure.map (halfCoulombEquiv α M hL hM) (fullHalfProductHaar α M b c)

instance fullHalfCoulombHaar_isAddHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (fullHalfCoulombHaar α M hL hM b c) :=
  Measure.MapLinearEquiv.isAddHaarMeasure _ (halfCoulombEquiv α M hL hM)

instance halfPairBorel (α : Fin 4) (M : ℕ) : BorelSpace (CoulombHalfPair L α M) := by
  unfold CoulombHalfPair
  exact Prod.borelSpace

instance harmonicResidualBorel (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    BorelSpace ((halfPairMean (L := L) α M hL hM).ker) :=
  Subtype.borelSpace _

instance harmonicSplitBorel (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    BorelSpace ((TransverseDirection α → ℝ) × ((halfPairMean (L := L) α M hL hM).ker)) := by
  have : ∀ _ : TransverseDirection α, BorelSpace ℝ := fun _ ↦ inferInstance
  exact Prod.borelSpace

instance harmonicResidualProper (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    ProperSpace ((halfPairMean (L := L) α M hL hM).ker) :=
  FiniteDimensional.proper ℝ ((halfPairMean (L := L) α M hL hM).ker)

def harmonicResidualHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Measure ((halfPairMean (L := L) α M hL hM).ker) := by
  letI : Module.Free ℝ ((halfPairMean (L := L) α M hL hM).ker) := Module.Free.of_divisionRing ℝ ((halfPairMean (L := L) α M hL hM).ker)
  exact (Module.finBasis ℝ ((halfPairMean (L := L) α M hL hM).ker)).addHaar

instance harmonicResidualHaar_isAddHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Measure.IsAddHaarMeasure (harmonicResidualHaar (L := L) α M hL hM) := by
  unfold harmonicResidualHaar
  infer_instance

/-- The original transverse harmonic box in the physical real link
means, not the larger full-angle box. -/
def transverseHarmonicBox (α : Fin 4) (e₀ : ℝ) : Set (TransverseDirection α → ℝ) :=
  Set.pi Set.univ fun μ ↦ Set.Ico 0 (2*Real.pi/(e₀*(L μ.val:ℝ)))

theorem fullHalfCoulombLinks_domain (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (he : 0<e₀) (d : CoulombHalfPair L α M) (v : Bool → TransverseZeroMean L α) (s : ℝ) :
    fullHalfCoulombLinks α M hL hM (d,(v,s)) ∈ zeroModeDomain L e₀ ↔
      halfPairMean α M hL hM d ∈ transverseHarmonicBox (L := L) α e₀ ∧
        s ∈ Set.Ico 0 (Real.pi/e₀) := by
  unfold fullHalfCoulombLinks
  rw [sliceLinkField_zeroModeDomain α M hL hM e₀ he]
  have hs : (halvesToSliceData α M hL hM (d,(v,s))).2.2=s := rfl
  rw [hs,and_comm]
  constructor
  · rintro ⟨h,hs'⟩
    refine ⟨?_,hs'⟩
    intro μ _
    have hh := h μ.val μ.property
    change harmonicMean L (sliceLinkField α M (eraseCoulombScalar α
      (halvesToSliceData α M hL hM (d,(v,s))))) μ.val ∈ _ at hh
    have heq : harmonicMean L (sliceLinkField α M (eraseCoulombScalar α
      (halvesToSliceData α M hL hM (d,(v,s))))) μ.val =
      halfPairMean α M hL hM d μ := by
      change _ = harmonicMean L (fullHalfCoulombLinks α M hL hM (d,0)) μ.val
      unfold fullHalfCoulombLinks
      change (∑ x : Site4D L, sliceLinkField α M (eraseCoulombScalar α (halvesToSliceData α M hL hM (d,(v,s)))) (x,μ.val)) / _ =
        (∑ x : Site4D L, sliceLinkField α M (halvesToSliceData α M hL hM (d,0)) (x,μ.val)) / _
      simp [eraseCoulombScalar,sliceLinkField,halvesToSliceData,μ.property]
    rwa [heq] at hh
  · rintro ⟨h,hs'⟩
    refine ⟨?_,hs'⟩
    intro μ hμ
    let j : TransverseDirection α := ⟨μ,hμ⟩
    have hh := h j (Set.mem_univ _)
    change harmonicMean L (sliceLinkField α M (halvesToSliceData α M hL hM (d,0))) μ ∈ _ at hh
    have heq : harmonicMean L (sliceLinkField α M (eraseCoulombScalar α
      (halvesToSliceData α M hL hM (d,(v,s))))) μ =
      harmonicMean L (sliceLinkField α M (halvesToSliceData α M hL hM (d,0))) μ := by
      change (∑ x : Site4D L, sliceLinkField α M (eraseCoulombScalar α (halvesToSliceData α M hL hM (d,(v,s)))) (x,μ)) / _ =
        (∑ x : Site4D L, sliceLinkField α M (halvesToSliceData α M hL hM (d,0)) (x,μ)) / _
      simp [eraseCoulombScalar,sliceLinkField,halvesToSliceData,hμ]
    rwa [heq]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
