module

public import TruthMines.Results.GraphReconstruction.Isolation

/-!
# Agreement across card overlaps

Consider all isomorphisms between induced subgraphs obtained by omitting
at most two vertices. Record a vertex if any such map moves it while it
is present in the domain. The omitted vertices themselves do not count.
The ordinary deck suffices when enough vertices escape this set.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}

/-- Vertices moved in the domain of some isomorphism between two large
induced subgraphs. The permutation on the omitted points is immaterial. -/
def mobile (G : SimpleGraph V) : Finset V :=
  univ.filter fun z => ∃ D : Finset V, D.card ≤ 2 ∧ z ∉ D ∧
    ∃ f : Equiv.Perm V, f z ≠ z ∧ Agree G (G.comap f) Dᶜ

private theorem fixed {f : V → Equiv.Perm V} (hf : ∀ v, f v v = v)
    (h : ∀ v, ∀ x, x ≠ v → ∀ y, y ≠ v → (H.Adj (f v x) (f v y) ↔ G.Adj x y))
    (v : V) {z : V} (hz : z ∉ mobile G) : f v z = z := by
  by_contra hn
  have hzv : z ≠ v := by rintro rfl; exact hn (hf _)
  let p := (f v).trans (f z).symm
  have hp : p z ≠ z := by
    intro he
    apply hn
    exact ((f z).symm_apply_eq.mp he).trans (hf _)
  let D : Finset V := {v, (f v).symm z}
  have hcard : D.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hz' : z ∉ D := by
    simp only [D, mem_insert, mem_singleton, Equiv.eq_symm_apply]
    exact not_or.mpr ⟨hzv, hn⟩
  apply hz
  refine mem_filter.mpr ⟨mem_univ _, D, hcard, hz', p, hp, ?_⟩
  have Hx (x : V) (hx : x ∈ Dᶜ) : x ≠ v ∧ p x ≠ z := by
    simp only [mem_compl, D, mem_insert, mem_singleton, Equiv.eq_symm_apply, not_or] at hx
    exact ⟨hx.1, fun he => hx.2 (((f z).symm_apply_eq.mp he).trans (hf _))⟩
  intro x hx y hy
  have he := h z _ (Hx x hx).2 _ (Hx y hy).2
  simp only [p, Equiv.trans_apply, Equiv.apply_symm_apply] at he
  exact (h v x (Hx x hx).1 y (Hx y hy).1).symm.trans he

private theorem matched_of_few_mobile (hm : Matched G H)
    (hs : 2 * (mobile G).card + 3 ≤ Fintype.card V) : Nonempty (G ≃g H) := by
  choose f hf h using hm
  let B := mobile G
  have fix (v : V) {z : V} (hz : z ∉ B) : f v z = z := fixed hf h v hz
  obtain ⟨K, hK, W, hW, hw, hst⟩ := stabilize {G} (singleton_nonempty _) B
  have hKG := mem_singleton.mp hK
  subst K
  have hc : (B ∪ W).card + 3 ≤ (univ : Finset V).card := by
    have := card_union_le B W
    change 2 * B.card + 3 ≤ Fintype.card V at hs
    rw [card_univ]
    omega
  obtain ⟨v, _, hnv⟩ := exists_mem_notMem_of_card_lt_card
    (show (B ∪ W).card < (univ : Finset V).card by omega)
  obtain ⟨hv, hvw⟩ := not_or.mp (mt mem_union.mpr hnv)
  have last (z : V) (hz : z ≠ v) : H.Adj (f v v) (f v z) ↔ G.Adj v z := by
    have hlt : (insert z (insert v (B ∪ W))).card < (univ : Finset V).card := by
      have := card_insert_le v (B ∪ W)
      have := card_insert_le z (insert v (B ∪ W))
      omega
    obtain ⟨w, _, hnw⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_union, not_or] at hnw
    obtain ⟨hwz, hwv, hwb, hww⟩ := hnw
    rw [(hf v).trans (fix w hv).symm]
    by_cases hzb : z ∈ B
    · obtain ⟨y, he⟩ := (f w).surjective (f v z)
      have hy : y ∈ B := by
        by_contra hn
        have hyz := (f v).injective ((fix v hn).trans ((fix w hn).symm.trans he))
        exact hn (hyz.symm ▸ hzb)
      have hyw : y ≠ w := by rintro rfl; contradiction
      have heq : signature G W y = signature G W z := by
        apply signature_eq_iff.mpr
        intro a ha
        have hn := mem_compl.mp (hW ha)
        rw [← h w a (by rintro rfl; contradiction) y hyw,
          ← h v a (by rintro rfl; contradiction) z hz, he, fix v hn, fix w hn]
      rw [← he, h w v (Ne.symm hwv) y hyw]
      exact hst G (mem_singleton_self _) (Agree.refl _ _) _ hy _ hzb heq v hv
    · rw [(fix v hzb).trans (fix w hzb).symm]
      exact h w _ (Ne.symm hwv) _ (Ne.symm hwz)
  refine ⟨⟨f v, ?_⟩⟩
  intro z t
  by_cases hz : z = v
  · subst z
    by_cases ht : t = v
    · subst t; simp
    exact last _ ht
  by_cases ht : t = v
  · subst t
    rw [H.adj_comm, G.adj_comm]
    exact last _ hz
  exact h v _ hz _ ht

/-- If a strict majority of vertices stay fixed on all overlaps, with a
margin of three, the ordinary vertex deck determines the graph. -/
theorem reconstructible_of_few_mobile
    (hs : 2 * (mobile G).card + 3 ≤ Fintype.card V) : Reconstructible G := by
  intro U _ J h
  obtain ⟨e, hm⟩ := h.matched
  obtain ⟨i⟩ := matched_of_few_mobile hm hs
  exact ⟨i.trans (SimpleGraph.Iso.comap e J)⟩

end TruthMines.Results.GraphReconstruction
