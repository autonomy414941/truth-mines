/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfHarmonicRegulatorFactor
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeMeasure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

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
  infer_instance

def crossingPairHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (Bool → TransverseZeroMean L α) :=
  Measure.pi fun _ ↦ crossingHaar α b

instance crossingPairHaar_isAddHaar (α : Fin 4)
    (b : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (crossingPairHaar α b) := by
  unfold crossingPairHaar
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
  infer_instance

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

def harmonicResidualHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Measure ((halfPairMean (L := L) α M hL hM).ker) :=
  (Module.finBasis ℝ ((halfPairMean (L := L) α M hL hM).ker)).addHaar

instance harmonicResidualHaar_isAddHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    Measure.IsAddHaarMeasure (harmonicResidualHaar (L := L) α M hL hM) := by
  unfold harmonicResidualHaar
  infer_instance

/-- The Haar factor for the common transverse harmonic splitting
is finite and strictly positive. -/
theorem halfPairHaar_split (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M))) :
    ∃ c : NNReal, 0<c ∧
      Measure.map (halfPairMeanEquiv α M hL hM) (halfPairHaar α M b) =
        c • (volume : Measure (TransverseDirection α → ℝ)).prod (harmonicResidualHaar α M hL hM) := by
  let μ := Measure.map (halfPairMeanEquiv α M hL hM) (halfPairHaar α M b)
  let ν := (volume : Measure (TransverseDirection α → ℝ)).prod (harmonicResidualHaar α M hL hM)
  have : Measure.IsAddHaarMeasure μ :=
    Measure.MapLinearEquiv.isAddHaarMeasure _ (halfPairMeanEquiv α M hL hM)
  have : Measure.IsAddHaarMeasure ν := by dsimp [ν]; infer_instance
  exact ⟨Measure.addHaarScalarFactor μ ν,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν,
    Measure.isAddLeftInvariant_eq_smul μ ν⟩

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
  congr 1
  constructor
  · intro h μ _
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
  · intro h μ hμ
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
