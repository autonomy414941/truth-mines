module

public import TruthMines.Results.FewDistances.ThreeDistance64.SourceAngularPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidRelabel
public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorSmallEps

/-! # The strict sixty-five-point candidate has four-by-four sites -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem StrictConfiguration.site_caps {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E=3) (hS : S.card=65)
    (hG : G∈distanceCells S b) :
    (distanceCells G 1).card≤4 ∧ ∀ I∈distanceCells G 1,I.card≤4 := by
  classical
  by_contra hNeg
  have ho : (∃ I∈distanceCells G 1,5≤I.card) ∨ 5≤(distanceCells G 1).card := by
    by_contra! hNone
    exact hNeg ⟨by have hn := hNone.2; omega,fun I hi => by have hh := hNone.1 I hi; omega⟩
  obtain ⟨P,U,D,r,lam,α,β,M,B,⟨C⟩,hR,h38,F,hSupport⟩ :=
    h.exists_source_angular_patch_of_pentad hdim hS hG (h.source_pentad_of_site_overflow hG ho)
  let σ := Tuple.sort lam
  let l := lam ∘ σ
  have hsort : Monotone l := Tuple.monotone_sort lam
  have h12 := hsort (by decide : (1:Fin 3)≤2)
  have h01 := hsort (by decide : (0:Fin 3)≤1)
  have hR' : 3*(r/2)<c := by linarith only [hR,M.pos]
  by_cases hε : (5:ℝ)/33≤l 0
  · have H := (F.permute_base σ).card_le25_of_large_epsilon
      (B.permute_base σ) (M.permute_base σ) (C.permute_base σ) hR' hε h01 h12
    omega
  · have hsub : bipyramidMarks P U D⊆(S : Set E) := by
      intro p hp
      rcases hp with ⟨i,rfl⟩|hp
      · exact F.base_mem i
      · rcases Set.mem_insert_iff.mp hp with hU|hD
        · simpa only [hU] using F.upper_mem
        · simpa only [Set.mem_singleton_iff.mp hD] using F.lower_mem
    have hLocal (x : E) (hx : x∈S\G) (y : E) (hy : y∈S\G) :
        LocalSilhouette (P ∘ σ) U D (y-x) :=
      (localSilhouette_of_all_exterior_supports hsub (fun p hp => hSupport p hp y hy x hx)).permute_base σ
    have H := (F.permute_base σ).card_le31_of_small_epsilon
      (B.permute_base σ) (M.permute_base σ) (C.permute_base σ) hR' h12 (le_of_not_ge hε) hLocal
    omega

theorem StrictConfiguration.group_card_le16 {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E=3) (hS : S.card=65)
    (hG : G∈distanceCells S b) : G.card≤16 := by
  have hPart := (h.restrict (carrierCell_subset hG)).threshold_equivalence (by norm_num : (0:ℝ)≤1)
  obtain ⟨hFour,hCap⟩ := h.site_caps hdim hS hG
  have H := Finset.sum_le_sum (g := fun _ => (4:ℕ)) hCap
  rw [← show G.card=(∑ I∈distanceCells G 1,I.card) from (carrierCells_sum_card hPart).symm] at H
  simp only [Finset.sum_const,smul_eq_mul] at H
  omega

/-- Equality in the product cap forces four sites of exactly four. -/
theorem StrictConfiguration.sites_eq_four_of_group_card16 {S G : Finset E} {b c : ℝ}
    (h : StrictConfiguration S b c) (hdim : Module.finrank ℝ E=3) (hS : S.card=65)
    (hG : G∈distanceCells S b) (h16 : G.card=16) :
    (distanceCells G 1).card=4 ∧ ∀ I∈distanceCells G 1,I.card=4 := by
  classical
  have hPart := (h.restrict (carrierCell_subset hG)).threshold_equivalence (by norm_num : (0:ℝ)≤1)
  let Q := distanceCells G 1
  have hSum : (∑ I∈Q,I.card)=16 := (carrierCells_sum_card hPart).trans h16
  obtain ⟨hFour,hCap⟩ := h.site_caps hdim hS hG
  have H := Finset.sum_le_sum (g := fun _ => (4:ℕ)) hCap
  change (∑ I∈Q,I.card)≤∑ _I∈Q,(4:ℕ) at H
  simp only [hSum,Finset.sum_const,smul_eq_mul] at H
  have hQ : Q.card=4 := by change Q.card≤4 at hFour; omega
  refine ⟨hQ,?_⟩
  intro I hi
  have hRem : (Q.erase I).card=3 := by
    have H : (Q.erase I).card+1=Q.card := Finset.card_erase_add_one (show I∈Q from hi)
    omega
  have hB : (∑ J∈Q.erase I,J.card)≤∑ _J∈Q.erase I,(4:ℕ) :=
    Finset.sum_le_sum (fun J hj => hCap J (Finset.mem_erase.mp hj).2)
  simp only [Finset.sum_const,smul_eq_mul,hRem] at hB
  have hDel := Finset.sum_erase_add Q (fun J : Finset E => J.card) hi
  rw [hSum] at hDel
  exact le_antisymm (hCap I hi) (by omega)

end TruthMines.FewDistances.ThreeDistance64
