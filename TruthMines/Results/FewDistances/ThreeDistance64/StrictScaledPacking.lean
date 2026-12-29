module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitStrictAdapter
public import TruthMines.Results.FewDistances.ThreeDistance64.BalancedSitePacking

/-! # The normalized strict groups supply the exact balanced packing data -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable local instance : DecidableEq E := Classical.decEq E

theorem scaleMarks_injective {c : ℝ} (hc : c≠0) : Function.Injective (scaleMarks (E := E) · c) := by
  intro A B hh
  have H (A B : Finset E) (h : scaleMarks A c=scaleMarks B c) : A⊆B := by
    intro x hx
    have hm : c⁻¹ • x∈scaleMarks A c := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [h] at hm
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
    have hyx := congrArg (fun z : E => c • z) he
    simpa only [rescale_left_inverse hc] using (show c • (c⁻¹ • x)∈B from by
      rw [← hyx,rescale_left_inverse hc]; exact hy)
  exact Finset.Subset.antisymm (H A B hh) (H B A hh.symm)

theorem scaleMarks_mono {c : ℝ} : Monotone (scaleMarks (E := E) · c) :=
  fun _ _ h => Finset.image_subset_image h

theorem StrictConfiguration.scaled_sites [FiniteDimensional ℝ E]
    {S : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E=3) (hS : S.card=65) (hC : (distanceCells S b).card≤5) :
    ∃ Q,UnitSitePacking (scaleMarks S c) Q (1/c) (b/c) := by
  classical
  have hc : 0<c := by linarith only [h.middle,h.top]
  have hb : 0≤b := by linarith only [h.middle]
  have ht : b/c≤1 := (div_le_one hc).2 (by linarith only [h.top,h.middle])
  have hr : 1/c≤b/c := (div_le_div_iff_of_pos_right hc).2 (by linarith only [h.middle])
  let C := distanceCells S b
  let row (G : Finset E) := (distanceCells G 1).image (fun I => (scaleMarks G c,scaleMarks I c))
  let Q := C.biUnion row
  let SS := scaleMarks S c
  let L := scaledLabel S b c
  have hCol : SS.image L=C := scaledLabel_image S b hc.ne'
  let D : Finset ℝ := {1/c,b/c,1}
  have hU : UnitFiveColors SS L D := h.scaled_UnitFiveColors hdim hS hC
  obtain ⟨k,hk,hOne,hFull⟩ := hU.exists_unconditional_profile hdim
  have hk' : k∈C := hCol ▸ hk
  have hK : k.card=1 := by
    rwa [h.scaledColor_eq_scaled_group hk',scaleMarks_card k hc.ne'] at hOne
  have hF (G : Finset E) (hG : G∈C) (hneq : G≠k) : G.card=16 := by
    have H := hFull G (Finset.mem_erase.mpr ⟨hneq,hCol.symm ▸ hG⟩)
    rwa [h.scaledColor_eq_scaled_group hG,scaleMarks_card G hc.ne'] at H
  have hRow (q : Finset E × Finset E) (hq : q∈Q) :
      ∃ G∈C,∃ I∈distanceCells G 1,q=(scaleMarks G c,scaleMarks I c) := by
    obtain ⟨G,hG,hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨I,hI,hE⟩ := Finset.mem_image.mp hq'
    exact ⟨G,hG,I,hI,hE.symm⟩
  have hSites (G : Finset E) (hG : G∈C) : ∑ I∈distanceCells G 1,I.card=G.card :=
    carrierCells_sum_card ((h.restrict (carrierCell_subset hG)).threshold_equivalence (by norm_num))
  refine ⟨Q,div_pos one_pos hc,hr,ht,?_,?_,?_,?_,?_,?_,?_,hU.diameter,?_⟩
  · intro q hq
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    exact scaleMarks_mono (carrierCell_subset hI)
  · intro q hq
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    exact scaleMarks_mono (carrierCell_subset hG)
  · intro q hq
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    change ((scaleMarks G c).card=1 ∧ scaleMarks I c=scaleMarks G c) ∨
      ((scaleMarks G c).card=16 ∧ (scaleMarks I c).card=4)
    rw [scaleMarks_card G hc.ne',scaleMarks_card I hc.ne']
    by_cases he : G=k
    · subst G
      left
      refine ⟨hK,congrArg (fun X => scaleMarks X c) ?_⟩
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hK
      obtain ⟨y,hy⟩ := distanceCell_nonempty hI (by norm_num : (0:ℝ)≤1)
      have hh : y=x := Finset.mem_singleton.mp (hx ▸ carrierCell_subset hI hy)
      exact Finset.Subset.antisymm (carrierCell_subset hI) (fun z hz => by
        have he := Finset.mem_singleton.mp (hx ▸ hz)
        rwa [he,← hh])
    · right
      have h16 := hF G hG he
      exact ⟨h16,(h.sites_eq_four_of_group_card16 hdim hS hG h16).2 I hI⟩
  · intro q hq X hX Y hY hxy
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    have hxG := carrierCell_subset hI hx
    have hyG := carrierCell_subset hI hy
    have hEq := (h.restrict (carrierCell_subset hG)).threshold_equivalence (by norm_num : (0:ℝ)≤1)
    have hn : x≠y := fun he => hxy (congrArg (fun z : E => c⁻¹ • z) he)
    have hDist := same_site_length h.middle h.top
      (h.palette x (carrierCell_subset hG hxG) y (carrierCell_subset hG hyG))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (carrierCell_same_rel hEq hI hx hy)
    rwa [scale_distance hc,hDist]
  · intro q hq p hp hqp hG X hX Y hY
    obtain ⟨G,hG',I,hI,rfl⟩ := hRow q hq
    obtain ⟨H,hH,J,hJ,rfl⟩ := hRow p hp
    have hGH : G=H := scaleMarks_injective hc.ne' hG
    subst H
    have hIJ : I≠J := fun he => hqp (by rw [he])
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hY
    have hxG := carrierCell_subset hI hx
    have hyG := carrierCell_subset hJ hy
    have hEq := (h.restrict (carrierCell_subset hG')).threshold_equivalence (by norm_num : (0:ℝ)≤1)
    have hDist := different_sites_same_group_length h.middle h.top
      (h.palette x (carrierCell_subset hG' hxG) y (carrierCell_subset hG' hyG))
      (lt_of_not_ge (carrierCell_different_not_rel hEq hI hJ hIJ hx hy))
      (h.group_diameter hG' x hxG y hyG)
    rwa [scale_distance hc,hDist]
  · intro q hq p hp hqp x hx y hy
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    obtain ⟨H,hH,J,hJ,rfl⟩ := hRow p hp
    exact h.scaled_group_top_dist hG hH (fun he => hqp (congrArg (fun X => scaleMarks X c) he))
      x (scaleMarks_mono (carrierCell_subset hI) hx)
      y (scaleMarks_mono (carrierCell_subset hJ) hy)
  · intro q hq x hx y hy
    obtain ⟨G,hG,I,hI,rfl⟩ := hRow q hq
    exact h.scaled_group_diameter hG x hx y hy
  · have hPair : (C : Set (Finset E)).PairwiseDisjoint row := by
      intro G hG H hH hGH
      refine Finset.disjoint_left.mpr ?_
      intro q hq hr
      obtain ⟨I,hI,he⟩ := Finset.mem_image.mp hq
      obtain ⟨J,hJ,hf⟩ := Finset.mem_image.mp hr
      exact hGH (scaleMarks_injective hc.ne' (congrArg Prod.fst (he.trans hf.symm)))
    change (∑ q∈C.biUnion row,q.2.card)=SS.card
    rw [Finset.sum_biUnion hPair]
    have hSum (G : Finset E) (hG : G∈C) : (∑ q∈row G,q.2.card)=G.card := by
      unfold row
      rw [Finset.sum_image]
      · simpa only [scaleMarks_card _ hc.ne'] using hSites G hG
      · intro x hx y hy he
        exact scaleMarks_injective hc.ne' (congrArg Prod.snd he)
    rw [Finset.sum_congr rfl hSum]
    change (∑ G∈distanceCells S b,G.card)=(scaleMarks S c).card
    exact (carrierCells_sum_card (h.threshold_equivalence hb)).trans (scaleMarks_card S hc.ne').symm

/-- The strict case is incompatible with sixty-five marks as soon
as its middle scale becomes at least one third of the largest. -/
theorem StrictConfiguration.false_of_large_middle_and_card65 [FiniteDimensional ℝ E]
    {S : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E=3) (hS : S.card=65) (hC : (distanceCells S b).card≤5)
    (ht : (1:ℝ)/3≤b/c) : False := by
  obtain ⟨Q,hQ⟩ := h.scaled_sites hdim hS hC
  have H := hQ.card_le64_of_large_middle hdim ht
  rw [scaleMarks_card S (by linarith only [h.middle,h.top] : 0<c).ne',hS] at H
  omega

end TruthMines.FewDistances.ThreeDistance64
