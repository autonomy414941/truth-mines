module

public import TruthMines.Results.PlaneDiscriminants.Statement
import TruthMines.Results.PlaneDiscriminants.Ratios

/-! At most one ordered collision per nontrivial ratio. -/

public section

namespace TruthMines.Results.PlaneDiscriminants

open Finset

variable {K : Type*} [Field K]

variable [Fintype K] [DecidableEq K]

/-- The two orientations of every extra point against its representative
give distinct ratios in the field with zero and one removed. -/
theorem count_extras {n : ℕ} (hn : 0 < n)
    (E : Finset K) (r : K → K)
    (hc : ∀ x ∈ E, Collision n x (r x))
    (hmiss : ∀ x ∈ E, r x ∉ E) :
    2 * E.card + 2 ≤ Fintype.card K := by
  let F := fun x => x / r x
  let G := fun x => r x / x
  have hF : Set.InjOn F ↑E := by
    intro x hx y hy he
    exact ((hc x hx).unique hn (hc y hy) he).1
  have hG : Set.InjOn G ↑E := by
    intro x hx y hy he
    exact ((hc x hx).swap.unique hn (hc y hy).swap he).2
  have hd : Disjoint (E.image F) (E.image G) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, he⟩ := mem_image.mp hb
    have heq := ((hc y hy).swap.unique hn (hc x hx) he).1
    exact hmiss y hy (by rw [heq]; exact hx)
  let U : Finset K := univ.erase 0
  have hh : E.image F ∪ E.image G ⊆ U.erase 1 := by
    intro u hu
    have ok : u ≠ 0 ∧ u ≠ 1 := by
      rcases mem_union.mp hu with h | h
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        exact (hc x hx).ratio_allowed hn
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
        exact (hc x hx).swap.ratio_allowed hn
    exact mem_erase.mpr ⟨ok.2, mem_erase.mpr ⟨ok.1, mem_univ u⟩⟩
  have hh' := Finset.card_le_card hh
  rw [card_union_of_disjoint hd, card_image_of_injOn hF, card_image_of_injOn hG] at hh'
  have h0 : U.card + 1 = Fintype.card K := by
    rw [← card_univ]
    exact card_erase_add_one (mem_univ (0 : K))
  have h1 : (U.erase 1).card + 1 = U.card :=
    card_erase_add_one (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩)
  omega

/-- Pick one point per value. Every remaining point supplies two
ordered collisions. -/
theorem half {n : ℕ} (hn : 0 < n) :
    Fintype.card K ≤ 2 * (((univ : Finset K).erase (-1)).image (value n)).card := by
  let D : Finset K := univ.erase (-1)
  let s := D.image (value n)
  let g := Function.invFunOn (value n) (↑D : Set K)
  have hg : ∀ a ∈ s, g a ∈ D ∧ value n (g a) = a := by
    intro a ha
    exact Function.invFunOn_pos (s := (↑D : Set K)) (mem_image.mp ha)
  let R := s.image g
  have hR : R ⊆ D := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact (hg a ha).1
  let E := D \ R
  let r := fun x : K => g (value n x)
  have hr : ∀ x ∈ E, r x ∈ R := by
    intro x hx
    have hs : value n x ∈ s := mem_image_of_mem _ (mem_sdiff.mp hx).1
    exact mem_image_of_mem g hs
  have hmiss : ∀ x ∈ E, r x ∉ E := by
    intro x hx h'
    exact (mem_sdiff.mp h').2 (hr x hx)
  have hc : ∀ x ∈ E, Collision n x (r x) := by
    intro x hx
    have hd := (mem_sdiff.mp hx).1
    refine ⟨(mem_erase.mp hd).1, (mem_erase.mp (hR (hr x hx))).1, ?_, ?_⟩
    · exact fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hr x hx)
    · exact (hg _ (mem_image_of_mem _ hd)).2.symm
  have he := count_extras hn E r hc hmiss
  have hR' : R.card ≤ s.card := card_image_le
  have hcard : E.card + R.card = D.card := card_sdiff_add_card_eq_card hR
  have hu : D.card + 1 = Fintype.card K := by
    rw [← card_univ]
    exact card_erase_add_one (mem_univ (-1 : K))
  change Fintype.card K ≤ 2 * s.card
  omega

end TruthMines.Results.PlaneDiscriminants
