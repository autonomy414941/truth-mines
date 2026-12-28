module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionOrientation
public import TruthMines.Results.FewDistances.ThreeDistance64.UnitSourceNorms

/-! # The first angular application uses an equilateral source pentad -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every source point has a nonzero supporting form along a chord
of targets at its common exterior distance. -/
theorem ExteriorPatch.source_support_of_equal_target_distances
    {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E} {R : ℝ}
    (F : ExteriorPatch P U D S T R) {p x y : E}
    (hx : x∈T) (hy : y∈T) (hpx : ‖p-x‖=R) (hpy : ‖p-y‖=R) :
    ∃ f : StrongDual ℝ E, ‖f‖≤1 ∧ f (x-y)=0 ∧ (∀ z∈S,f z≤f p) ∧
      0<f (p-(1/2 : ℝ) • (x+y)) := by
  obtain ⟨f,hf,haxis,hs,hm⟩ := exists_two_anchor_support (x := p) (F.target_mem x hx)
    (F.target_mem y hy) F.diameter hpx hpy
  have hb := F.diameter x (F.target_mem x hx) y (F.target_mem y hy)
  exact ⟨f,hf,haxis,hs,by linarith only [F.pos_radius,hm,hb]⟩

variable [FiniteDimensional ℝ E]

open Classical in
/-- An internal equilateral pentad gives an exact-radius source patch with
at least thirty-eight targets. Every target chord is local to
all five sources. -/
theorem StrictConfiguration.exists_source_angular_patch_of_pentad
    {S G : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E=3) (hS : S.card=65)
    (hG : G∈distanceCells S b) (hPentad : ∃ P ⊆ G, P.card = 5 ∧ ∃ d : ℝ, (d = 1 ∨ d = b) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ‖x-y‖ = d) :
    ∃ (P : Fin 3 → E) (U D : E) (r : ℝ) (lam : Fin 3 → ℝ) (α β : ℝ),
      EquilateralBipyramid P U D r ∧ BipyramidBalance P U D lam α β ∧
      Nonempty (AxialChart P U D) ∧ 2*r<c ∧ 38≤(S\G).card ∧
      ExteriorPatch P U D (S : Set E) (S\G) c ∧
      ∀ p∈bipyramidMarks P U D,∀ x∈S\G,∀ y∈S\G,
        ∃ f : StrongDual ℝ E, ‖f‖≤1 ∧ f (x-y)=0 ∧ (∀ z∈S,f z≤f p) ∧
          0<f (p-(1/2 : ℝ) • (x+y)) := by
  classical
  obtain ⟨A,r,hr,hgap,hAG,hAe,hInd⟩ := h.independent_source_pentad_of_exists hdim hS hG hPentad
  obtain ⟨e,lam,α,β,B⟩ := exists_bipyramid_balance A hdim hr hAe hInd
  let P (i : Fin 3) := A (e (.inl i))
  let U := A (e (.inr 0))
  let D := A (e (.inr 1))
  have hP (i : Fin 3) : P i∈G := hAG _
  have hU : U∈G := hAG _
  have hD : D∈G := hAG _
  have hGs := carrierCell_subset hG
  have hTs : S\G ⊆ S := Finset.sdiff_subset
  have hdiam (x : E) (hx : x∈S) (y : E) (hy : y∈S) : ‖x-y‖≤c := by
    rcases h.palette x hx y hy with a|a|a|a <;> linarith [h.middle,h.top]
  have hX (p : E) (hp : p∈G) (x : E) (hx : x∈S\G) : ‖p-x‖=c :=
    h.exterior_distance hG hp (hTs hx) (Finset.mem_sdiff.mp hx).2
  obtain ⟨B',hB',hUB'⟩ := exists_bipyramid_apex_basis A hdim hInd e 0
  let C : AxialChart P U D := axialChartOfBasis B B' hB' hUB'
  have hmarks : EquilateralBipyramid P U D r := by
    refine ⟨hr,?_,?_,?_,?_⟩
    · intro i j hh
      exact hAe _ _ (fun hi => hh (Sum.inl.inj (e.injective hi)))
    · intro i
      exact hAe _ _ (fun hi => Sum.inl_ne_inr (e.injective hi))
    · intro i
      exact hAe _ _ (fun hi => Sum.inl_ne_inr (e.injective hi))
    · exact hAe _ _ (fun hi => (by decide : (0:Fin 2)≠1) (Sum.inr.inj (e.injective hi)))
  have hExterior : ExteriorPatch P U D (S : Set E) (S\G) c := by
    refine ⟨fun _ hx => hTs hx,fun i => hGs (hP i),hGs hU,hGs hD,by linarith,
      hdiam,?_,?_,?_,span_bipyramid_apex_differences A hdim hInd e 0,
      span_bipyramid_apex_differences A hdim hInd e 1⟩
    · intro x hx y hy z hz
      exact strict_palette_on_set (S := (S : Set E)) h.middle h.top h.palette (hTs hx) (hTs hy) (hTs hz)
    · intro x hx
      rw [norm_sub_rev]
      exact hX U hU x hx
    · intro x hx
      rw [norm_sub_rev]
      exact hX D hD x hx
  refine ⟨P,U,D,r,lam,α,β,hmarks,B,⟨C⟩,hgap,?_,hExterior,?_⟩
  · have hsize := Finset.card_sdiff_add_card_eq_card hGs
    have h27 := h.group_card_le27 hdim hG
    omega
  · intro p hp x hx y hy
    have hpG : p∈G := by
      simp only [bipyramidMarks,Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with ⟨i,rfl⟩|rfl|rfl
      · exact hP i
      · exact hU
      · exact hD
    exact hExterior.source_support_of_equal_target_distances hx hy (hX p hpG x hx) (hX p hpG y hy)

end TruthMines.FewDistances.ThreeDistance64
