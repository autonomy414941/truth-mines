module

public import TruthMines.Results.BinaryQFanoAlphaBounds.AnchoredStars
public import TruthMines.Results.BinaryQFanoAlphaBounds.NonSpanningAndMainBounds

set_option autoImplicit false

@[expose] public section

/-!
# Sharp section bounds and the maximum intersection of the α-points

The only external hypothesis is the finite assertion `AnchoredStars.StarBounds`.
If a design has more than 15 α-points, take a hyperplane maximizing
their number. Its α-points must span it, since otherwise one could add
another α-point and still fit in a hyperplane. This makes the sharper
spanning bound available for the Griesmer argument.
-/

namespace TruthMines.Results.BinaryQFanoAlphaBounds

open Classical AnchoredStars

theorem no_16_beta_flats_of_starBounds (cert : StarBounds) :
    ¬ ∃ 𝒦 : HyperplaneSection (Fin 6 → ZMod 2), 16 ≤ (betaFlats 𝒦).card := by
  rintro ⟨K, h⟩
  have := (sharp_section_bound cert K).1
  omega

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  (𝒟 : BinaryQFanoDesign V)

private theorem more_alpha_in_another_hyperplane (H : Submodule (ZMod 2) V)
    (hH : Module.finrank (ZMod 2) H = 6)
    (hsmall : ((alphaPoints 𝒟).filter (· ∈ H)).card < (alphaPoints 𝒟).card)
    (hproper : Submodule.span (ZMod 2)
      (focalPoints (𝒟.restrictToHyperplane H hH) : Set H) ≠ ⊤) :
    ∃ G : Submodule (ZMod 2) V, Module.finrank (ZMod 2) G = 6 ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card < ((alphaPoints 𝒟).filter (· ∈ G)).card := by
  obtain ⟨p, hp, hpH⟩ : ∃ p ∈ alphaPoints 𝒟, p ∉ H := by
    by_contra! h
    rw [Finset.filter_true_of_mem h] at hsmall
    exact (lt_irrefl _ hsmall)
  let F := Submodule.span (ZMod 2) (focalPoints (𝒟.restrictToHyperplane H hH) : Set H)
  let L := Submodule.span (ZMod 2) ({p} : Set V)
  let W := F.map H.subtype ⊔ L
  have hW : W < ⊤ := by
    have hF : Module.finrank (ZMod 2) F < Module.finrank (ZMod 2) H :=
      Submodule.finrank_lt hproper
    have hL : Module.finrank (ZMod 2) L = 1 :=
      finrank_span_singleton (Finset.mem_filter.mp hp).2.1
    have h := Submodule.finrank_sup_add_finrank_inf_eq (F.map H.subtype) L
    rw [H.finrank_map_subtype_eq, hL] at h
    apply lt_top_iff_ne_top.mpr
    intro he
    change F.map H.subtype ⊔ L = ⊤ at he
    rw [he, finrank_top, 𝒟.dim_eq_7] at h
    omega
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top hW
  refine ⟨LinearMap.ker f, ?_, Finset.card_lt_card ⟨?_, ?_⟩⟩
  · have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [𝒟.dim_eq_7] at this
    omega
  · intro x hx
    obtain ⟨hxα, hxH⟩ := Finset.mem_filter.mp hx
    have hfocus := alphaPoint_mem_focalPoints_of_mem_hyperplane 𝒟 H hH
      (Finset.mem_filter.mp hxα).2 hxH
    exact Finset.mem_filter.mpr ⟨hxα, hker (Submodule.mem_sup_left
      ⟨⟨x, hxH⟩, Submodule.subset_span hfocus, rfl⟩)⟩
  · intro hsub
    have hpL : p ∈ L := Submodule.subset_span (Set.mem_singleton p)
    exact hpH (Finset.mem_filter.mp (hsub
      (Finset.mem_filter.mpr ⟨hp, hker (Submodule.mem_sup_right hpL)⟩))).2

/-- If there are more than 15 α-points globally, each hyperplane contains at most 11. -/
theorem alpha_inter_bound_of_large (cert : StarBounds) (hlarge : 15 < (alphaPoints 𝒟).card)
    (J : Submodule (ZMod 2) V) (hJ : Module.finrank (ZMod 2) J = 6) :
    ((alphaPoints 𝒟).filter (· ∈ J)).card ≤ 11 := by
  let hyps := Finset.univ.filter (fun H : Submodule (ZMod 2) V => Module.finrank (ZMod 2) H = 6)
  have hmem : J ∈ hyps := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩
  obtain ⟨H, hH, hmax⟩ := hyps.exists_max_image
    (fun H => ((alphaPoints 𝒟).filter (· ∈ H)).card) ⟨J, hmem⟩
  refine (hmax J hmem).trans ?_
  have h6 := (Finset.mem_filter.mp hH).2
  let K := 𝒟.restrictToHyperplane H h6
  have ha : ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ (focalPoints K).card := by
    have h := card_nonFocalPoints_le_nonAlphaPoints_inter_hyperplane 𝒟 H h6
    have := card_nonAlpha_add_alpha_in_hyperplane 𝒟 H h6
    have hs := card_nonFocalPoints_add_card_focalPoints K
    change (nonFocalPoints K).card ≤ _ at h
    omega
  by_cases hspan : Submodule.span (ZMod 2) (focalPoints K : Set H) = ⊤
  · exact ha.trans (spanning_bound cert K hspan)
  · obtain ⟨G, hG, hmore⟩ := more_alpha_in_another_hyperplane 𝒟 H h6
      (lt_of_le_of_lt (ha.trans (focal_bound cert K)) hlarge) hspan
    exact False.elim (hmore.not_ge (hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)))

private theorem griesmer_spanning : griesmerThreshold7 52 = 108 := by decide

/-- Apply the uniform bound to count β-flats and the maximum-intersection
argument to count α-points. -/
theorem global_bounds_of_starBounds (cert : StarBounds) :
    (∀ H : Submodule (ZMod 2) V, Module.finrank (ZMod 2) H = 6 →
      48 ≤ ((nonAlphaPoints 𝒟).filter (· ∈ H)).card ∧
      ((alphaPoints 𝒟).filter (· ∈ H)).card ≤ 15) ∧
    108 ≤ (nonAlphaPoints 𝒟).card ∧
    (alphaPoints 𝒟).card ≤ 19 ∧
    2032 ≤ (Finset.univ.filter (fun F : Submodule (ZMod 2) V =>
      Module.finrank (ZMod 2) F = 5 ∧ ¬ IsDesignBetaFlat 𝒟 F)).card ∧
    (Finset.univ.filter (fun F : Submodule (ZMod 2) V => IsDesignBetaFlat 𝒟 F)).card ≤ 635 := by
  obtain ⟨hlocal, _, _, hnonbeta, hbeta⟩ := global_qfano_bounds_of_section_bound 𝒟 48
    (fun H hH => (sharp_section_bound cert (𝒟.restrictToHyperplane H hH)).2.1)
  by_cases h : 15 < (alphaPoints 𝒟).card
  · have hstrong := global_alpha_bounds_of_inter_bound 𝒟 52 (by
      intro H hH
      have := alpha_inter_bound_of_large 𝒟 cert h H hH
      have hs := card_nonAlpha_add_alpha_in_hyperplane 𝒟 H hH
      omega)
    rw [griesmer_spanning] at hstrong
    exact ⟨hlocal, hstrong.1, hstrong.2, hnonbeta, hbeta⟩
  · have hsub : alphaPoints 𝒟 ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
    have ht := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_eq_two_pow_finrank V, 𝒟.dim_eq_7] at ht
    exact ⟨hlocal, by unfold nonAlphaPoints; omega, by omega, hnonbeta, hbeta⟩

end TruthMines.Results.BinaryQFanoAlphaBounds
