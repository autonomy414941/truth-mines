/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfGlobalHarmonicSplit
import Mathlib.Tactic.Ring

/-!
# Exact global harmonic factor of the raw half regulator

Only the spatial link arrays are shifted by a common transverse
harmonic field. Orthogonality to that constant field follows from
the true full-lattice mean-zero condition, giving an exact sum of
the nonconstant regulator and the common quadratic mode.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def halfPairRawSquare (α : Fin 4) (M : ℕ) (d : CoulombHalfPair L α M) : ℝ :=
  halfRawSquare α M d.1 + halfRawSquare α M d.2

private def halfAxialRawSquare (α : Fin 4) (M : ℕ) (d : CoulombHalfData L α M) : ℝ :=
  ∑ t, ∑ u : TransverseSite L α, (d.2 t).val u ^ 2

private theorem halfRawSquare_parts (α : Fin 4) (M : ℕ) (d : CoulombHalfData L α M) :
    halfRawSquare α M d =
      (∑ t, ∑ u : TransverseSite L α, ∑ μ : TransverseDirection α, (d.1 t).val (u,μ)^2) +
        halfAxialRawSquare α M d := by
  simp [halfRawSquare,halfRawLinks,Fintype.sum_sum_type,Fintype.sum_prod_type,halfAxialRawSquare]

theorem halfPairRawSquare_spatial (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfPair L α M) (v : Bool → TransverseZeroMean L α) (s : ℝ) :
    halfPairRawSquare α M d =
      (∑ x : Site4D L, ∑ μ : TransverseDirection α,
        fullHalfCoulombLinks α M hL hM (d,(v,s)) (x,μ.val)^2) +
        halfAxialRawSquare α M d.1+halfAxialRawSquare α M d.2 := by
  unfold halfPairRawSquare
  rw [halfRawSquare_parts,halfRawSquare_parts]
  let q := halvesToSliceData α M hL hM (d,(v,s))
  have he : (∑ x : Site4D L, ∑ μ : TransverseDirection α,
        fullHalfCoulombLinks α M hL hM (d,(v,s)) (x,μ.val)^2) =
      (∑ t, ∑ u : TransverseSite L α, ∑ μ : TransverseDirection α, (d.1.1 t).val (u,μ)^2)+
      (∑ t, ∑ u : TransverseSite L α, ∑ μ : TransverseDirection α, (d.2.1 t).val (u,μ)^2) := by
    rw [← Equiv.sum_comp (axisSliceEquiv α).symm
      (fun x : Site4D L ↦ ∑ μ : TransverseDirection α,
        fullHalfCoulombLinks α M hL hM (d,(v,s)) (x,μ.val)^2),Fintype.sum_prod_type]
    change (∑ t : ZMod (L α), ∑ u, ∑ μ : TransverseDirection α,
      sliceLinkField α M q ((axisSliceEquiv α).symm (t,u),μ.val)^2)=_
    simp_rw [sliceLinkField_transverse]
    rw [← Equiv.sum_comp (halfSliceTimeEquiv α M hL hM)
      (fun t ↦ ∑ u : TransverseSite L α, ∑ μ : TransverseDirection α, (q.1 t).val (u,μ)^2),
      Fintype.sum_sum_type]
    simp [q,halfSliceTimeEquiv_inl,halfSliceTimeEquiv_inr,halvesToSliceData_spatial_pos,halvesToSliceData_spatial_neg]
  rw [he]
  ring

theorem fullHalfCoulombLinks_transverseSum (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : CoulombHalfPair L α M) (v : Bool → TransverseZeroMean L α) (s : ℝ)
    (μ : TransverseDirection α) :
    (∑ x : Site4D L, fullHalfCoulombLinks α M hL hM (d,(v,s)) (x,μ.val)) =
      (Fintype.card (Site4D L) : ℝ)*halfPairMean α M hL hM d μ := by
  let q := halvesToSliceData α M hL hM (d,(v,s))
  let q0 := halvesToSliceData α M hL hM (d,0)
  have he (x : Site4D L) :
      fullHalfCoulombLinks α M hL hM (d,(v,s)) (x,μ.val) =
        fullHalfCoulombLinks α M hL hM (d,0) (x,μ.val) := by
    simp [fullHalfCoulombLinks,sliceLinkField,halvesToSliceData,μ.property]
  simp_rw [he]
  change _ = _ * ((∑ x : Site4D L, fullHalfCoulombLinks α M hL hM (d,0) (x,μ.val))/
    (Fintype.card (Site4D L) : ℝ))
  have hn : (Fintype.card (Site4D L) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Exact positive factor of the common harmonic mode. The
coefficient is literally the number of lattice sites, not an
unspecified normalization. -/
theorem halfPairRawSquare_add_harmonic (α : Fin 4) (M : ℕ) (hL : L α=2*M) (hM : 2≤M)
    (d : (halfPairMean (L := L) α M hL hM).ker) (c : TransverseDirection α → ℝ) :
    halfPairRawSquare α M (d.val+halfPairHarmonicEmbedding α M c) =
      halfPairRawSquare α M d.val +(Fintype.card (Site4D L):ℝ)*∑ μ, c μ^2 := by
  rw [halfPairRawSquare_spatial α M hL hM _ 0 0,halfPairRawSquare_spatial α M hL hM d.val 0 0]
  simp_rw [fullHalfCoulombLinks_add_pairHarmonic α M hL hM d.val 0 0 c]
  have he (x : Site4D L) (μ : TransverseDirection α) :
      (fullHalfCoulombLinks α M hL hM (d.val,(0,0))+
        harmonicEmbedding L (transverseHarmonicExtend α c)) (x,μ.val)^2 =
      fullHalfCoulombLinks α M hL hM (d.val,(0,0)) (x,μ.val)^2+
        (2*c μ)*fullHalfCoulombLinks α M hL hM (d.val,(0,0)) (x,μ.val)+c μ^2 := by
    simp [harmonicEmbedding,transverseHarmonicExtend,μ.property]
    ring
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x μ ↦ (2*c μ)*fullHalfCoulombLinks α M hL hM (d.val,(0,0)) (x,μ.val))]
  simp_rw [← Finset.mul_sum,fullHalfCoulombLinks_transverseSum α M hL hM d.val 0 0]
  have hd : halfPairMean α M hL hM d.val=0 := d.property
  simp only [hd,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  have hconst : (∑ _x : Site4D L, ∑ μ : TransverseDirection α, c μ^2) =
      (Fintype.card (Site4D L) : ℝ)*∑ μ, c μ^2 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hconst]
  have hax₁ : halfAxialRawSquare α M (d.val+halfPairHarmonicEmbedding α M c).1 =
      halfAxialRawSquare α M d.val.1 := by
    unfold halfAxialRawSquare
    simp [halfPairHarmonicEmbedding,halfHarmonicEmbedding]
  have hax₂ : halfAxialRawSquare α M (d.val+halfPairHarmonicEmbedding α M c).2 =
      halfAxialRawSquare α M d.val.2 := by
    unfold halfAxialRawSquare
    simp [halfPairHarmonicEmbedding,halfHarmonicEmbedding]
  rw [hax₁,hax₂]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
