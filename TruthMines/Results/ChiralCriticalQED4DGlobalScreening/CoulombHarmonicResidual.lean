/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombFiniteMass
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Harmonic splitting of the entire actual Coulomb product

Both the original box integral and the Gaussian regulated integral
use this same linear map and same Haar comparison factor. The
Maxwell action itself is exactly independent of the extracted
common transverse harmonic variable.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev CoulombResidualSpace (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :=
  (halfPairMean (L := L) α M hL hM).ker × ((Bool → TransverseZeroMean L α) × ℝ)

abbrev CoulombSplitSpace (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :=
  (TransverseDirection α → ℝ) × CoulombResidualSpace α M hL hM

def halfProductSplit (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    CoulombHalfProduct L α M ≃ₗ[ℝ] CoulombSplitSpace α M hL hM where
  toFun d := ((halfPairMeanEquiv α M hL hM d.1).1,
    ((halfPairMeanEquiv α M hL hM d.1).2,d.2))
  invFun z := ((halfPairMeanEquiv α M hL hM).symm (z.1,z.2.1),z.2.2)
  left_inv d := by
    apply Prod.ext
    · exact LinearEquiv.symm_apply_apply _ _
    · rfl
  right_inv z := by
    have h := LinearEquiv.apply_symm_apply (halfPairMeanEquiv α M hL hM) (z.1,z.2.1)
    apply Prod.ext
    · exact congrArg Prod.fst h
    · exact Prod.ext (congrArg Prod.snd h) rfl
  map_add' d e := by
    have h := map_add (halfPairMeanEquiv α M hL hM) d.1 e.1
    exact Prod.ext (congrArg Prod.fst h) (Prod.ext (congrArg Prod.snd h) rfl)
  map_smul' r d := by
    have h := map_smul (halfPairMeanEquiv α M hL hM) r d.1
    exact Prod.ext (congrArg Prod.fst h) (Prod.ext (congrArg Prod.snd h) rfl)

def residualBaseHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure (CoulombResidualSpace α M hL hM) :=
  (harmonicResidualHaar α M hL hM).prod ((crossingPairHaar α c).prod volume)

instance residualBaseHaar_isAddHaar (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    Measure.IsAddHaarMeasure (residualBaseHaar α M hL hM c) := by
  unfold residualBaseHaar
  infer_instance

theorem halfProductHaar_split (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (b : OrthonormalBasis (HalfModeIndex L α M) ℝ (EuclideanSpace ℝ (HalfModeIndex L α M)))
    (c : OrthonormalBasis (CrossingModeIndex L α) ℝ (transverseEuclideanZeroMean L α)) :
    ∃ k : NNReal, 0<k ∧
      Measure.map (halfProductSplit α M hL hM) (fullHalfProductHaar α M b c) =
        k • (volume : Measure (TransverseDirection α → ℝ)).prod (residualBaseHaar α M hL hM c) := by
  let μ := Measure.map (halfProductSplit α M hL hM) (fullHalfProductHaar α M b c)
  let ν := (volume : Measure (TransverseDirection α → ℝ)).prod (residualBaseHaar α M hL hM c)
  have : Measure.IsAddHaarMeasure μ :=
    Measure.MapLinearEquiv.isAddHaarMeasure _ (halfProductSplit α M hL hM)
  have : Measure.IsAddHaarMeasure ν := by dsimp [ν]; infer_instance
  exact ⟨Measure.addHaarScalarFactor μ ν,Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν,
    Measure.isAddLeftInvariant_eq_smul μ ν⟩

def residualField (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (z : CoulombResidualSpace α M hL hM) : NoncompactGaugeConfig L :=
  fullHalfCoulombLinks α M hL hM (z.1.val,z.2)

theorem splitField_eq (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : TransverseDirection α → ℝ) (z : CoulombResidualSpace α M hL hM) :
    fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm (c,z)) =
      residualField α M hL hM z + harmonicEmbedding L (transverseHarmonicExtend α c) := by
  change fullHalfCoulombLinks α M hL hM (halfPairHarmonicEmbedding α M c+z.1.val,z.2)=_
  rw [add_comm,fullHalfCoulombLinks_add_pairHarmonic]
  rfl

theorem splitField_curvature (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : TransverseDirection α → ℝ) (z : CoulombResidualSpace α M hL hM)
    (μ ν : Fin 4) (x : Site4D L) :
    fieldStrength (fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm (c,z))) μ ν x =
      fieldStrength (residualField α M hL hM z) μ ν x := by
  rw [splitField_eq,fieldStrength_add]
  change _ + fieldStrength (fun p : Link4D L ↦ transverseHarmonicExtend α c p.2) μ ν x = _
  rw [fieldStrength_harmonic,add_zero]

theorem splitField_maxwellAction (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : TransverseDirection α → ℝ) (z : CoulombResidualSpace α M hL hM) :
    maxwellAction (fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm (c,z))) =
      maxwellAction (residualField α M hL hM z) := by
  unfold maxwellAction
  simp_rw [splitField_curvature]

/-- The independent residual domain keeps only the axial scalar
box; all relative and mean-zero fields remain unbounded. -/
def residualDomain (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (e₀ : ℝ) :
    Set (CoulombResidualSpace α M hL hM) :=
  {z | z.2.2 ∈ Set.Ico 0 (Real.pi/e₀)}

theorem residualDomain_measurable (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) (e₀ : ℝ) :
    MeasurableSet (residualDomain (L := L) α M hL hM e₀) :=
  measurableSet_Ico.preimage (measurable_snd.comp measurable_snd)

theorem splitField_domain (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (e₀ : ℝ) (he : 0<e₀) (c : TransverseDirection α → ℝ) (z : CoulombResidualSpace α M hL hM) :
    fullHalfCoulombLinks α M hL hM ((halfProductSplit α M hL hM).symm (c,z)) ∈ zeroModeDomain L e₀ ↔
      c ∈ transverseHarmonicBox (L := L) α e₀ ∧ z ∈ residualDomain α M hL hM e₀ := by
  change fullHalfCoulombLinks α M hL hM
      ((halfPairMeanEquiv α M hL hM).symm (c,z.1),z.2) ∈ zeroModeDomain L e₀ ↔ _
  rw [fullHalfCoulombLinks_domain α M hL hM e₀ he]
  have h : halfPairMean α M hL hM ((halfPairMeanEquiv α M hL hM).symm (c,z.1))=c :=
    congrArg Prod.fst (LinearEquiv.apply_symm_apply (halfPairMeanEquiv α M hL hM) (c,z.1))
  rw [h]
  rfl

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
