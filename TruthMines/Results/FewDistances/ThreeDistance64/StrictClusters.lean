module

public import TruthMines.Results.FewDistances.ThreeDistance64.EquilateralPacking
public import TruthMines.Results.FewDistances.ThreeDistance64.SourcePentad

/-! # The exact outer groups, sites and exterior of the strict configuration -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E]

/-- The remaining case of the ratio reduction. -/
structure StrictConfiguration (S : Finset E) (b c : ℝ) : Prop where
  middle : 2 < b
  top : 2*b < c
  palette : ∀ x ∈ S, ∀ y ∈ S, InPalette b c ‖x-y‖

/-- The finite partition at the indicated distance threshold. -/
noncomputable def distanceCells (S : Finset E) (r : ℝ) : Finset (Finset E) :=
  carrierCells S (fun x y => ‖x-y‖ ≤ r)

theorem StrictConfiguration.restrict {S U : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hU : U ⊆ S) : StrictConfiguration U b c :=
  ⟨h.middle,h.top,fun x hx y hy => h.palette x (hU hx) y (hU hy)⟩

theorem StrictConfiguration.threshold_equivalence {S : Finset E} {b c r : ℝ}
    (h : StrictConfiguration S b c) (hr : 0 ≤ r) :
    EquivalenceOnFinset S (fun x y => ‖x-y‖ ≤ r) where
  refl_mem := fun _ _ => by simpa using hr
  symm_mem := fun _ _ _ _ hx => by simpa only [norm_sub_rev] using hx
  trans_mem := by
    intro x hx y hy z hz hxy hyz
    exact (strict_palette_on_set (S := (S : Set E)) h.middle h.top h.palette hx hy hz).trans
      (max_le hxy hyz)

theorem StrictConfiguration.group_diameter {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G ∈ distanceCells S b) :
    ∀ x ∈ G, ∀ y ∈ G, ‖x-y‖ ≤ b := by
  intro x hx y hy
  exact carrierCell_same_rel (h.threshold_equivalence (show 0 ≤ b by linarith [h.middle])) hG hx hy

theorem StrictConfiguration.group_cross {S G H : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G ∈ distanceCells S b) (hH : H ∈ distanceCells S b)
    (hGH : G ≠ H) (x : E) (hx : x ∈ G) (y : E) (hy : y ∈ H) :
    ‖x-y‖ = c := by
  have hR := h.threshold_equivalence (show 0 ≤ b by linarith [h.middle])
  exact different_groups_length (by linarith [h.middle])
    (h.palette x (carrierCell_subset hG hx) y (carrierCell_subset hH hy))
    (lt_of_not_ge (carrierCell_different_not_rel hR hG hH hGH hx hy))

theorem StrictConfiguration.exterior_distance {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G ∈ distanceCells S b)
    {x y : E} (hx : x ∈ G) (hy : y ∈ S) (hyg : y ∉ G) : ‖x-y‖ = c := by
  have hr := h.threshold_equivalence (show 0 ≤ b by linarith [h.middle])
  apply different_groups_length (by linarith [h.middle]) (h.palette x (carrierCell_subset hG hx) y hy)
  apply lt_of_not_ge
  intro hxy
  obtain ⟨a,ha,rfl⟩ := mem_carrierCells.mp hG
  have hax := mem_carrierCell.mp hx
  exact hyg (mem_carrierCell.mpr ⟨hy,hr.trans_mem a ha x hax.1 y hy hax.2 hxy⟩)

theorem distanceCell_nonempty {S H : Finset E} {r : ℝ}
    (hH : H ∈ distanceCells S r) (hr : 0 ≤ r) : H.Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_carrierCells.mp hH
  exact ⟨x,mem_carrierCell.mpr ⟨hx,by simpa using hr⟩⟩

/-- A strict outer group with an overfull site or too many sites contains a source pentad at a scale of the
same palette, with all the outside points at the top-scale distance. -/
theorem StrictConfiguration.source_pentad_of_site_overflow {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hG : G ∈ distanceCells S b) (hn : (∃ I ∈ distanceCells G 1, 5 ≤ I.card) ∨ 5 ≤ (distanceCells G 1).card) :
    ∃ P ⊆ G, P.card = 5 ∧ ∃ d : ℝ, (d = 1 ∨ d = b) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ‖x-y‖ = d := by
  have hGsub := carrierCell_subset hG
  have hp := h.restrict hGsub
  have hR := hp.threshold_equivalence (show (0 : ℝ) ≤ 1 by norm_num)
  apply exists_source_pentad_of_overflow G (distanceCells G 1) (by linarith [h.middle]) hn
  · exact fun I hI => distanceCell_nonempty hI (by norm_num)
  · exact fun I hI => carrierCell_subset hI
  · intro I hI x hx y hy hxy
    exact same_site_length h.middle h.top (hp.palette x (carrierCell_subset hI hx) y (carrierCell_subset hI hy))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (carrierCell_same_rel hR hI hx hy)
  · intro I hI J hJ hIJ x hx y hy
    have hxG := carrierCell_subset hI hx
    have hyG := carrierCell_subset hJ hy
    exact different_sites_same_group_length h.middle h.top (hp.palette x hxG y hyG)
      (lt_of_not_ge (carrierCell_different_not_rel hR hI hJ hIJ hx hy)) (h.group_diameter hG x hxG y hyG)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem StrictConfiguration.group_card_le27 {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E = 3)
    (hG : G ∈ distanceCells S b) : G.card ≤ 27 := by
  have hp := h.restrict (carrierCell_subset hG)
  exact card_le27_of_medium_diameter G hdim h.middle (by linarith [h.middle,h.top])
    hp.palette (h.group_diameter hG)

/-- Taking one mark per outer group gives the eight-group bound. -/
theorem StrictConfiguration.group_count_le_eight {S : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E = 3) :
    (distanceCells S b).card ≤ 8 := by
  classical
  let C := distanceCells S b
  have hb : 0 ≤ b := by linarith [h.middle]
  have hc : 0 < c := by linarith [h.middle,h.top]
  let rep (H : Finset E) : E :=
    if hH : H ∈ C then Classical.choose (distanceCell_nonempty hH hb) else 0
  have hrep (H : Finset E) (hH : H ∈ C) : rep H ∈ H := by
    simpa [rep,hH] using Classical.choose_spec (distanceCell_nonempty hH hb)
  have hi : Set.InjOn rep (C : Set (Finset E)) := by
    intro H hH G hG he
    by_contra hHG
    have hn := h.group_cross hH hG hHG (rep H) (hrep H hH) (rep G) (hrep G hG)
    rw [he, sub_self, norm_zero] at hn
    linarith
  have heq : ∀ x ∈ C.image rep, ∀ y ∈ C.image rep, x ≠ y → ‖x-y‖ = c := by
    intro x hx y hy hxy
    obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hy
    exact h.group_cross hH hG (fun hg => hxy (congrArg rep hg)) (rep H) (hrep H hH) (rep G) (hrep G hG)
  have hl := equilateral_card_le_eight (C.image rep) hdim hc heq
  simpa only [C, Finset.card_image_of_injOn hi] using hl

end TruthMines.FewDistances.ThreeDistance64
