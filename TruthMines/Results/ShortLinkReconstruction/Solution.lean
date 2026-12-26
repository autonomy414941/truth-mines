module

public import TruthMines.Results.ShortLinkReconstruction.Statement
import TruthMines.Results.ShortLinkReconstruction.BlueConnected
import TruthMines.Results.ShortLinkReconstruction.NoZeroCase

/-!
# Proofs for marked reconstruction from four- and six-edge links
-/

namespace TruthMines.Results.ShortLinkReconstruction

variable {U V : Type*} [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

/-- Six degree-four neighbors have distinct carrier pairs. A global two-two
split would force those pairs into a set of size at most three. -/
private theorem no_global_two_two {S : ClosedTriangulation U} {K : ClosedTriangulation V}
    (g : facetGraph S.facets ≃g facetGraph K.facets) (hFS : FourSix S) (hB : DualBipartite S)
    (hSplit : ∀ t : ↑S.facets, ∃ f ∈ livePairs g t, livePairs g t = {f, t.val \ f})
    (u : U) : False := by
  classical
  let D := ((vertexLinkFacets S u).biUnion id).filter (fun y => (incident S.facets {u,y}).card = 4)
  have hD : D.card = 6 := vertex_link_six_four S hFS u
  have hData (y : U) (hy : y ∈ D) :
      y ≠ u ∧ ({u,y} : Finset U).card = 2 ∧ ({u,y} : Finset U) ∈ faces S.facets 2 ∧
      (incident S.facets {u,y}).card = 4 := by
    obtain ⟨hyL, hc⟩ := Finset.mem_filter.mp hy
    obtain ⟨l,hl,hyl⟩ := Finset.mem_biUnion.mp hyL
    obtain ⟨t,ht,heq⟩ := Finset.mem_image.mp hl
    rw [← heq] at hyl
    obtain ⟨hyu,hyt⟩ := Finset.mem_erase.mp hyl
    have htu : u ∈ t := (Finset.mem_filter.mp ht).2 (by simp)
    have hcard : ({u,y} : Finset U).card = 2 := by simp [show u ≠ y from fun h => hyu h.symm]
    have hSub : ({u,y} : Finset U) ⊆ t := by
      intro z hz
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hz :
        z = u ∨ z = y) with rfl | rfl <;> assumption
    exact ⟨hyu,hcard,Finset.mem_biUnion.mpr
      ⟨t,(Finset.mem_filter.mp ht).1,Finset.mem_powersetCard.mpr ⟨hSub,hcard⟩⟩,hc⟩
  let f (y : U) := edgeCarrier g {u,y}
  have hFCard (y : U) (hy : y ∈ D) : (f y).card = 2 :=
    marked_four_edge_carrier g _ (hData y hy).2.2.1 (hData y hy).2.2.2
  have hMap (y : U) (t : ↑S.facets) (ht : ({u,y} : Finset U) ⊆ t.val) :
      f y ⊆ (g t).val :=
    fun v hv => (mem_edgeCarrier g _ v).mp hv t ht
  have hInj : Set.InjOn f (↑D : Set U) := by
    intro a ha b hb hEq
    obtain ⟨hau, hac, haf, hadeg⟩ := hData a ha
    obtain ⟨hbu, hbc, hbf, _⟩ := hData b hb
    obtain ⟨t,ht,hAt⟩ := Finset.mem_biUnion.mp haf
    obtain ⟨s,hs,hBs⟩ := Finset.mem_biUnion.mp hbf
    have hat := (Finset.mem_powersetCard.mp hAt).1
    have hbs := (Finset.mem_powersetCard.mp hBs).1
    let T : ↑S.facets := ⟨t,ht⟩
    let R : ↑S.facets := ⟨s,hs⟩
    have hf : f a ∈ faces K.facets 2 := Finset.mem_biUnion.mpr
      ⟨(g T).val,(g T).property,Finset.mem_powersetCard.mpr ⟨hMap a T hat,hFCard a ha⟩⟩
    have hthree : 3 ≤ (incident S.facets ({u,a} : Finset U)).card := by rw [hadeg]; decide
    have hp : ({u,a} : Finset U) = {u,b} :=
      recovered_injective S K g _ _ (f a) hac hbc hf hthree T R hat hbs
        (hMap a) (fun q hq => hEq.symm ▸ hMap b q hq)
    have hmem : a ∈ ({u,b} : Finset U) := by rw [← hp]; simp
    exact ((by simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem :
      a = u ∨ a = b)).resolve_left hau
  obtain ⟨I,hIC,hI⟩ := common_blue_image_set g hFS hB hSplit u
  have hSub : D.image f ⊆ I := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hI y (hData y hy).2.2.1 (Finset.card_pos.mp (by rw [hFCard y hy]; decide))
  have hImage : (D.image f).card = D.card := Finset.card_image_iff.mpr hInj
  have hLe := Finset.card_le_card hSub
  omega

/-- The full marked reconstruction statement for bipartite 4/6-link
sources holds against arbitrary closed triangulations in the model. -/
public theorem marked_short_link_reconstruction : Claim.marked_short_link_reconstruction := by
  intro n m S K hFS hB g
  apply marked_no_zero_reconstruction g hFS hB
  intro e he
  by_contra hz
  obtain ⟨_, _, ht⟩ := Finset.mem_biUnion.mp he
  obtain ⟨a, _, _, _⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
  exact no_global_two_two g hFS hB
    (all_tetrahedra_split_two_two g hFS e he (Finset.not_nonempty_iff_eq_empty.mp hz)) a


end TruthMines.Results.ShortLinkReconstruction
