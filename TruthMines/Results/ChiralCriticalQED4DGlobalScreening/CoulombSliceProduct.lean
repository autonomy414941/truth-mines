/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TransverseSliceFields
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CoulombGaugeEquivalence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Independent actual Coulomb slice coordinates

The Coulomb subspace is the product of one transverse
divergence-free field per slice, one mean-zero axial field per
slice, and a single common scalar on the two cuts. This is an
actual linear equivalence derived from the native site and link
coordinates and the exact mean constraint.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev CoulombSliceData (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (α : Fin 4) :=
  (ZMod (L α) → TransverseCoulomb L α) × ((ZMod (L α) → TransverseZeroMean L α) × ℝ)

/-- Reassemble all actual links from the independent slice
coordinates and the common scalar pulse. -/
def sliceLinkField (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    NoncompactGaugeConfig L := fun p ↦
  if h : p.2 = α then
    (d.2.1 (p.1 α)).val ((axisSliceEquiv α p.1).2) + d.2.2 * twoCutPulse α M p.1
  else (d.1 (p.1 α)).val ((axisSliceEquiv α p.1).2,⟨p.2,h⟩)

theorem sliceLinkField_axial (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) (u : TransverseSite L α) :
    sliceLinkField α M d ((axisSliceEquiv α).symm (t,u),α) =
      (d.2.1 t).val u + d.2.2 * twoCutPulse α M ((axisSliceEquiv α).symm (t,u)) := by
  simp [sliceLinkField, axisSliceEquiv_axis]

theorem spatialSlice_sliceLinkField (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α)
    (t : ZMod (L α)) :
    spatialSlice α t (sliceLinkField α M d) = (d.1 t).val := by
  funext p
  simp [spatialSlice, sliceLinkField, p.2.property, axisSliceEquiv_axis]

theorem sliceLinkField_spatialDivergence (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    spatialDivergence α (sliceLinkField α M d) = 0 := by
  funext x
  obtain ⟨⟨t,u⟩,rfl⟩ := (axisSliceEquiv α).symm.surjective x
  rw [← transverseDivergence_spatialSlice, spatialSlice_sliceLinkField]
  exact congrFun (d.1 t).property u

theorem sliceLinkField_sliceAverage (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    sliceAverage α (directionComponent α (sliceLinkField α M d)) = d.2.2 • twoCutPulse α M := by
  funext x
  obtain ⟨⟨t,u⟩,rfl⟩ := (axisSliceEquiv α).symm.surjective x
  rw [sliceAverage_transverseMean]
  change (∑ z : TransverseSite L α, sliceLinkField α M d ((axisSliceEquiv α).symm (t,z),α)) /
      (Fintype.card (TransverseSite L α) : ℝ) =
    d.2.2 * twoCutPulse α M ((axisSliceEquiv α).symm (t,u))
  simp_rw [sliceLinkField_axial]
  have hh (z : TransverseSite L α) : twoCutPulse α M ((axisSliceEquiv α).symm (t,z)) =
    twoCutPulse α M ((axisSliceEquiv α).symm (t,u)) := by
    simp [twoCutPulse, axisSliceEquiv_axis]
  simp_rw [hh]
  rw [Finset.sum_add_distrib]
  have hzero : (∑ z, (d.2.1 t).val z) = 0 := (d.2.1 t).property
  rw [hzero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem sliceLinkField_axialSum (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    siteSum L (directionComponent α (sliceLinkField α M d)) =
      d.2.2 * siteSum L (twoCutPulse α M) := by
  rw [← siteSum_sliceAverage α, sliceLinkField_sliceAverage, map_smul, smul_eq_mul]

theorem sliceLinkField_mem (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    sliceLinkField α M d ∈ twoCutCoulomb α M := by
  apply (mem_twoCutCoulomb_iff α M _).mpr
  refine ⟨sliceLinkField_spatialDivergence α M d, ?_⟩
  rw [sliceLinkField_sliceAverage]
  change d.2.2 • twoCutPulse α M =
    (siteSum L (directionComponent α (sliceLinkField α M d)) / siteSum L (twoCutPulse α M)) •
      twoCutPulse α M
  rw [sliceLinkField_axialSum, mul_div_cancel_right₀ _ (twoCutPulse_pos_sum α M).ne']

/-- Actual linear map from the slice-product data. -/
def sliceDataToCoulomb (α : Fin 4) (M : ℕ) :
    CoulombSliceData L α →ₗ[ℝ] twoCutCoulomb (L := L) α M where
  toFun d := ⟨sliceLinkField α M d,sliceLinkField_mem α M d⟩
  map_add' d e := by
    apply Subtype.ext
    funext p
    change sliceLinkField α M (d+e) p = sliceLinkField α M d p + sliceLinkField α M e p
    by_cases hp : p.2 = α
    · simp only [sliceLinkField, hp, dite_true, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Submodule.coe_add, add_mul]
      ring
    · simp [sliceLinkField,hp]
  map_smul' r d := by
    apply Subtype.ext
    funext p
    change sliceLinkField α M (r • d) p = r * sliceLinkField α M d p
    by_cases hp : p.2 = α
    · simp only [sliceLinkField,hp,dite_true]
      change r * (d.2.1 (p.1 α)).val ((axisSliceEquiv α p.1).2) +
        (r*d.2.2) * twoCutPulse α M p.1 =
        r * ((d.2.1 (p.1 α)).val ((axisSliceEquiv α p.1).2) + d.2.2 * twoCutPulse α M p.1)
      ring
    · simp [sliceLinkField,hp]

/-- Exact scalar coordinate of a Coulomb field, equal on both cuts. -/
def coulombScalar (α : Fin 4) (M : ℕ) (B : twoCutCoulomb (L := L) α M) : ℝ :=
  siteSum L (directionComponent α B.val) / siteSum L (twoCutPulse α M)

theorem coulombScalar_sliceDataToCoulomb (α : Fin 4) (M : ℕ) (d : CoulombSliceData L α) :
    coulombScalar α M (sliceDataToCoulomb α M d) = d.2.2 := by
  change siteSum L (directionComponent α (sliceLinkField α M d)) /
    siteSum L (twoCutPulse α M) = _
  rw [sliceLinkField_axialSum, mul_div_cancel_right₀ _ (twoCutPulse_pos_sum α M).ne']

theorem coulombAxialDeviation_meanZero (α : Fin 4) (M : ℕ)
    (B : twoCutCoulomb (L := L) α M) (t : ZMod (L α)) :
    (fun u : TransverseSite L α ↦ B.val ((axisSliceEquiv α).symm (t,u),α) -
      coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t,u))) ∈
      TransverseZeroMean L α := by
  obtain ⟨_, hB⟩ := (mem_twoCutCoulomb_iff α M B.val).mp B.property
  have hh := congrFun hB ((axisSliceEquiv α).symm (t,0))
  rw [sliceAverage_transverseMean] at hh
  change (∑ u : TransverseSite L α, B.val ((axisSliceEquiv α).symm (t,u),α)) /
      (Fintype.card (TransverseSite L α) : ℝ) =
    coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t,0)) at hh
  have hS : (Fintype.card (TransverseSite L α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs := (div_eq_iff hS).mp hh
  change (∑ u : TransverseSite L α, (B.val ((axisSliceEquiv α).symm (t,u),α) -
      coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t,u)))) = 0
  rw [Finset.sum_sub_distrib, hs]
  have hp (u : TransverseSite L α) : twoCutPulse α M ((axisSliceEquiv α).symm (t,u)) =
      twoCutPulse α M ((axisSliceEquiv α).symm (t,0)) := by
    simp [twoCutPulse,axisSliceEquiv_axis]
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Recover the two arrays and the scalar from the actual Coulomb
field; all mean-zero and divergence-free memberships are proved. -/
def coulombSliceDataOf (α : Fin 4) (M : ℕ) (B : twoCutCoulomb (L := L) α M) :
    CoulombSliceData L α :=
  (fun t ↦ ⟨spatialSlice α t B.val, by
    have hB := ((mem_twoCutCoulomb_iff α M B.val).mp B.property).1
    change transverseDivergence α (spatialSlice α t B.val) = 0
    funext u
    rw [transverseDivergence_spatialSlice,hB]
    rfl⟩,
    (fun t ↦ ⟨fun u ↦ B.val ((axisSliceEquiv α).symm (t,u),α) -
      coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t,u)),
      coulombAxialDeviation_meanZero α M B t⟩,coulombScalar α M B))

theorem coulombSliceDataOf_leftInverse (α : Fin 4) (M : ℕ) :
    Function.LeftInverse (coulombSliceDataOf (L := L) α M) (sliceDataToCoulomb α M) := by
  intro d
  apply Prod.ext
  · funext t
    apply Subtype.ext
    exact spatialSlice_sliceLinkField α M d t
  · apply Prod.ext
    · funext t
      apply Subtype.ext
      funext u
      change sliceLinkField α M d ((axisSliceEquiv α).symm (t,u),α) -
        coulombScalar α M (sliceDataToCoulomb α M d) * twoCutPulse α M ((axisSliceEquiv α).symm (t,u)) =
          (d.2.1 t).val u
      rw [sliceLinkField_axial, coulombScalar_sliceDataToCoulomb, add_sub_cancel_right]
    · exact coulombScalar_sliceDataToCoulomb α M d

theorem coulombSliceDataOf_rightInverse (α : Fin 4) (M : ℕ) :
    Function.RightInverse (coulombSliceDataOf (L := L) α M) (sliceDataToCoulomb α M) := by
  intro B
  apply Subtype.ext
  funext p
  -- Work with an independent direction to avoid dependent-pair rewriting.
  rcases p with ⟨x,μ⟩
  change sliceLinkField α M (coulombSliceDataOf α M B) (x,μ) = B.val (x,μ)
  rw [← (axisSliceEquiv α).symm_apply_apply x]
  let t' := (axisSliceEquiv α x).1
  let u' := (axisSliceEquiv α x).2
  change sliceLinkField α M (coulombSliceDataOf α M B) ((axisSliceEquiv α).symm (t',u'),μ) =
    B.val ((axisSliceEquiv α).symm (t',u'),μ)
  by_cases hμ : μ = α
  · subst μ
    rw [sliceLinkField_axial]
    change B.val ((axisSliceEquiv α).symm (t',u'),α) -
      coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t',u')) +
      coulombScalar α M B * twoCutPulse α M ((axisSliceEquiv α).symm (t',u')) = _
    ring
  · have h := spatialSlice_sliceLinkField α M (coulombSliceDataOf α M B) t'
    exact congrFun h (u',⟨μ,hμ⟩)

/-- Native linear product decomposition of the actual two-cut
Coulomb subspace. -/
def coulombSliceEquiv (α : Fin 4) (M : ℕ) :
    CoulombSliceData L α ≃ₗ[ℝ] twoCutCoulomb (L := L) α M :=
  LinearEquiv.ofBijective (sliceDataToCoulomb α M)
    ⟨(coulombSliceDataOf_leftInverse α M).injective,
      (coulombSliceDataOf_rightInverse α M).surjective⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
