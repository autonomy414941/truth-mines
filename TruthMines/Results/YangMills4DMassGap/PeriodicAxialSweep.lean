/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
public import TruthMines.Results.YangMills4DMassGap.GeneralAxialSweep

/-!
# Triangular plaquettes on the periodic four-dimensional torus

The arbitrary-dimensional construction in GeneralAxialSweep specializes
definitionally to the existing native four-dimensional sites and plaquettes.
The native axial tree and its original all-positive-side cardinality theorem
are retained.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]


abbrev backShift (x : Site4D L) (i : Fin 4) : Site4D L :=
  GeneralAxialSweep.backShift L x i

omit [∀ i,NeZero (L i)] in
theorem shift_backShift (x : Site4D L) (i : Fin 4) :
    shiftSite (backShift L x i) i = x :=
  GeneralAxialSweep.shift_backShift L x i

omit [∀ i,NeZero (L i)] in
theorem backShift_shift (x : Site4D L) (i : Fin 4) :
    backShift L (shiftSite x i) i = x :=
  GeneralAxialSweep.backShift_shift L x i

abbrev windingLink (i : Fin 4) : Link4D L := GeneralAxialSweep.windingLink L i
abbrev windingLinks : Finset (Link4D L) := GeneralAxialSweep.windingLinks L
abbrev sweptLinks : Finset (Link4D L) := GeneralAxialSweep.sweptLinks L

/-- The general-dimensional tree is the originally defined native 4D tree. -/
theorem general_tree_eq_native : GeneralAxialSweep.maximalAxialCombTree L =
    maximalAxialCombTree L := rfl

omit [∀ i,NeZero (L i)] in
theorem card_windingLinks : (windingLinks L).card=4 :=
  GeneralAxialSweep.card_windingLinks L

private theorem winding_not_tree (i : Fin 4) :
    windingLink L i ∉ maximalAxialCombTree L := by
  intro h
  have hr := (isRankedForest_maximalAxialCombTree L).rank_lt _ h
  change axialSiteRank (backShift L 0 i) < axialSiteRank (shiftSite (backShift L 0 i) i) at hr
  rw [shift_backShift] at hr
  simp [axialSiteRank] at hr

private theorem windingLinks_subset_free :
    windingLinks L ⊆ univ \ maximalAxialCombTree L := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_sdiff.mpr ⟨mem_univ _, winding_not_tree L i⟩

theorem card_freeLinks :
    (univ \ maximalAxialCombTree L : Finset (Link4D L)).card =
      3 * Fintype.card (Site4D L) + 1 := by
  have hc : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
    Fintype.card_fin, card_maximalAxialCombTree L]
  omega

theorem card_sweptLinks : (sweptLinks L).card =
    3 * Fintype.card (Site4D L) - 3 := by
  change ((univ \ maximalAxialCombTree L) \ windingLinks L).card = _
  rw [card_sdiff_of_subset (windingLinks_subset_free L),
    card_freeLinks L, card_windingLinks L]
  omega

theorem card_uniformSites (n : ℕ) [NeZero n] :
    Fintype.card (Site4D (fun _ => n)) = n^4 := by
  simp [Site4D, Fintype.card_pi, ZMod.card]


abbrev relevantAxes (x : Site4D L) (i : Fin 4) : Finset (Fin 4) :=
  GeneralAxialSweep.relevantAxes L x i
abbrev highestAxis (x : Site4D L) (i : Fin 4) : Fin 4 :=
  GeneralAxialSweep.highestAxis L x i
abbrev depthBound : ℕ := GeneralAxialSweep.depthBound L
abbrev band (e : Link4D L) : ℕ := GeneralAxialSweep.band L e
abbrev priority (e : Link4D L) : ℕ := GeneralAxialSweep.priority L e

theorem exists_sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : Link4D L)
    (he : e ∈ sweptLinks L) :
    ∃ p : Plaquette4D L, ∃ s : Fin 4,
      plaquetteEdge p s = e ∧ ∀ t : Fin 4, t ≠ s →
        plaquetteEdge p t ∉ sweptLinks L ∨ priority L (plaquetteEdge p t) < priority L e :=
  GeneralAxialSweep.exists_sweepPlaquette L hL e he

/-- A chosen plaquette for each swept link. -/
def sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) : Plaquette4D L :=
  (exists_sweepPlaquette L hL e.val e.property).choose

/-- Its distinguished signed occurrence. -/
def sweepSlot (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) : Fin 4 :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose

theorem sweepSlot_eq (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) :
    plaquetteEdge (sweepPlaquette L hL e) (sweepSlot L hL e) = e.val :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose_spec.1

theorem sweepSlot_lower (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) (t : Fin 4)
    (ht : t ≠ sweepSlot L hL e) :
    plaquetteEdge (sweepPlaquette L hL e) t ∉ sweptLinks L ∨
      priority L (plaquetteEdge (sweepPlaquette L hL e) t) < priority L e.val :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose_spec.2 t ht

theorem sweepPlaquette_injective (hL : ∀ i, 2 ≤ L i) :
    Function.Injective (sweepPlaquette L hL) := by
  intro e f h
  by_cases hs : sweepSlot L hL e = sweepSlot L hL f
  · apply Subtype.ext
    rw [← sweepSlot_eq L hL e, ← sweepSlot_eq L hL f, h, hs]
  · have he := sweepSlot_lower L hL e (sweepSlot L hL f) (Ne.symm hs)
    rw [h, sweepSlot_eq L hL f] at he
    have hf := sweepSlot_lower L hL f (sweepSlot L hL e) hs
    rw [← h, sweepSlot_eq L hL e] at hf
    exact False.elim ((not_lt_of_ge (he.resolve_left (fun hh => hh f.property)).le)
      (hf.resolve_left (fun hh => hh e.property)))

/-- Exactly 3|Λ|−3 distinct plaquettes are selected by the triangular sweep. -/
theorem card_sweepPlaquettes (hL : ∀ i, 2 ≤ L i) :
    (univ.image (sweepPlaquette L hL)).card = 3 * Fintype.card (Site4D L) - 3 := by
  rw [card_image_of_injective _ (sweepPlaquette_injective L hL), card_univ,
    Fintype.card_coe, card_sweptLinks L]

end TruthMines.Results.YangMills4DMassGap.AxialSweep
