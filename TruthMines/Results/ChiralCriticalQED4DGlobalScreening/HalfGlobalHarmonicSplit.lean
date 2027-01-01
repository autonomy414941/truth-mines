/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.ActualHalfAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split off the common transverse harmonic variable from the two halves

The common harmonic variable is the actual full-lattice transverse
mean. Subtract its constant value from both strict half fields,
leaving the relative harmonic component and all nonconstant modes.
This is a linear splitting of the literal half configuration space.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev CoulombHalfPair (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) (M : ℕ) :=
  CoulombHalfData L α M × CoulombHalfData L α M

/-- Transverse constant field in one spatial slice. -/
def transverseHarmonicSlice (α : Fin 4) :
    (TransverseDirection α → ℝ) →ₗ[ℝ] TransverseCoulomb L α where
  toFun c := ⟨fun p ↦ c p.2,by
    funext u
    change ∑ μ : TransverseDirection α, (c μ-c μ)=0
    simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def halfHarmonicEmbedding (α : Fin 4) (M : ℕ) :
    (TransverseDirection α → ℝ) →ₗ[ℝ] CoulombHalfData L α M where
  toFun c := (fun _ ↦ transverseHarmonicSlice α c,0)
  map_add' c d := by
    apply Prod.ext
    · funext t; exact map_add _ _ _
    · simp
  map_smul' r c := by
    apply Prod.ext
    · funext t; exact map_smul _ _ _
    · simp

def halfPairHarmonicEmbedding (α : Fin 4) (M : ℕ) :
    (TransverseDirection α → ℝ) →ₗ[ℝ] CoulombHalfPair L α M where
  toFun c := (halfHarmonicEmbedding α M c,halfHarmonicEmbedding α M c)
  map_add' c d := by exact Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r c := by exact Prod.ext (map_smul _ _ _) (map_smul _ _ _)

/-- The full four-component harmonic field extending a transverse
harmonic value by zero in the split axis. -/
def transverseHarmonicExtend (α : Fin 4) (c : TransverseDirection α → ℝ) : Fin 4 → ℝ :=
  fun μ ↦ if h : μ=α then 0 else c ⟨μ,h⟩

theorem fullHalfCoulombLinks_harmonicEmbedding (α : Fin 4) (M : ℕ)
    (hL : L α=2*M) (hM : 2≤M) (c : TransverseDirection α → ℝ) :
    fullHalfCoulombLinks α M hL hM (halfPairHarmonicEmbedding α M c,0) =
      harmonicEmbedding L (transverseHarmonicExtend α c) := by
  funext p
  unfold fullHalfCoulombLinks sliceLinkField
  by_cases h : p.2=α
  · rw [dite_eq_left h]
    simp [halvesToSliceData,halfPairHarmonicEmbedding,halfHarmonicEmbedding,
      harmonicEmbedding,transverseHarmonicExtend,h]
    have ht := (axialSliceTimeEquiv α M hL hM).symm (p.1 α)
    generalize (axialSliceTimeEquiv α M hL hM).symm (p.1 α) = t at *
    rcases t with (t|t)|t <;> rfl
  · rw [dite_eq_right h]
    unfold halvesToSliceData harmonicEmbedding transverseHarmonicExtend
    simp only [LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right h]
    generalize (halfSliceTimeEquiv α M hL hM).symm (p.1 α) = t
    cases t <;> rfl

private def pairToCoulomb (α : Fin 4) (M : ℕ) :
    CoulombHalfPair L α M →ₗ[ℝ] CoulombHalfProduct L α M where
  toFun d := (d,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def halfPairMean (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    CoulombHalfPair L α M →ₗ[ℝ] (TransverseDirection α → ℝ) where
  toFun d μ := harmonicMean L (fullHalfCoulombLinks α M hL hM (d,0)) μ.val
  map_add' d e := by
    let T := (harmonicMean L).comp ((twoCutCoulomb (L := L) α M).subtype.comp
      ((halfCoulombEquiv α M hL hM).toLinearMap.comp (pairToCoulomb α M)))
    funext μ
    exact congrFun (T.map_add d e) μ.val
  map_smul' r d := by
    let T := (harmonicMean L).comp ((twoCutCoulomb (L := L) α M).subtype.comp
      ((halfCoulombEquiv α M hL hM).toLinearMap.comp (pairToCoulomb α M)))
    funext μ
    exact congrFun (T.map_smul r d) μ.val

theorem halfPairMean_embedding (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (c : TransverseDirection α → ℝ) :
    halfPairMean α M hL hM (halfPairHarmonicEmbedding α M c) = c := by
  funext μ
  change harmonicMean L (fullHalfCoulombLinks α M hL hM (halfPairHarmonicEmbedding α M c,0)) μ.val = _
  rw [fullHalfCoulombLinks_harmonicEmbedding α M hL hM c,harmonicMean_embedding]
  simp [transverseHarmonicExtend,μ.property]

/-- Exact affine-free splitting by the full transverse constant
mode and its mean-zero complement. -/
def halfPairMeanEquiv (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M) :
    CoulombHalfPair L α M ≃ₗ[ℝ] (TransverseDirection α → ℝ) × (halfPairMean α M hL hM).ker where
  toFun d := (halfPairMean α M hL hM d,
    ⟨d-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM d),by
      change halfPairMean α M hL hM (d-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM d))=0
      rw [map_sub,halfPairMean_embedding,sub_self]⟩)
  invFun z := halfPairHarmonicEmbedding α M z.1+z.2.val
  left_inv d := by dsimp; abel
  right_inv z := by
    have h : halfPairMean α M hL hM z.2.val=0 := z.2.property
    apply Prod.ext
    · change halfPairMean α M hL hM (halfPairHarmonicEmbedding α M z.1+z.2.val)=z.1
      rw [map_add,halfPairMean_embedding,h,add_zero]
    · apply Subtype.ext
      change halfPairHarmonicEmbedding α M z.1+z.2.val-
        halfPairHarmonicEmbedding α M (halfPairMean α M hL hM
          (halfPairHarmonicEmbedding α M z.1+z.2.val))=z.2.val
      rw [map_add,halfPairMean_embedding,h,add_zero]
      abel
  map_add' d e := by
    apply Prod.ext
    · exact map_add _ _ _
    · apply Subtype.ext
      change d+e-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM (d+e)) =
        d-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM d)+
        (e-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM e))
      rw [map_add,map_add]
      abel
  map_smul' r d := by
    apply Prod.ext
    · exact map_smul _ _ _
    · apply Subtype.ext
      change r • d-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM (r • d)) =
        r • (d-halfPairHarmonicEmbedding α M (halfPairMean α M hL hM d))
      rw [map_smul,map_smul,smul_sub]

/-- The literal full field changes by a constant harmonic field
when adding the same harmonic value to the two halves. -/
theorem fullHalfCoulombLinks_add_pairHarmonic (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfPair L α M) (v : Bool → TransverseZeroMean L α) (s : ℝ)
    (c : TransverseDirection α → ℝ) :
    fullHalfCoulombLinks α M hL hM (d+halfPairHarmonicEmbedding α M c,(v,s)) =
      fullHalfCoulombLinks α M hL hM (d,(v,s))+
        harmonicEmbedding L (transverseHarmonicExtend α c) := by
  let T := (twoCutCoulomb (L := L) α M).subtype.comp (halfCoulombEquiv α M hL hM).toLinearMap
  have h : (d+halfPairHarmonicEmbedding α M c,(v,s)) =
      ((d,(v,s)) : CoulombHalfProduct L α M) + (halfPairHarmonicEmbedding α M c,0) := by
    simp
  rw [h]
  change T (_+_) = _
  rw [T.map_add]
  change fullHalfCoulombLinks α M hL hM (d,(v,s)) +
      fullHalfCoulombLinks α M hL hM (halfPairHarmonicEmbedding α M c,0)=_
  rw [fullHalfCoulombLinks_harmonicEmbedding]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
