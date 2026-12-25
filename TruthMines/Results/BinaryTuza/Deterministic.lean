module

public import TruthMines.Results.BinaryTuza.Exchange

/-!
# The deterministic cover

Take all singles and all spines. An uncovered triangle has two spokes in
one book. If its completing column has two available copies, a second book
must contain both of them. Two different such columns cannot use the same
second book, by a four-triangle exchange.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece

variable {α : Type} [DecidableEq α] {n : ℕ}

def Geometry.Covers (M : Geometry n α) (C : Finset α) : Prop :=
  ∀ t, M.Line t → ¬ Disjoint t C

def Piece.fixed : Piece α → Finset α
  | single t => t
  | book b => {b.base}

def core (F : Family α) := F.biUnion Piece.fixed

namespace Deterministic

variable {M : Geometry n α} {F G : Family α} {A B C : Book α}
  {U X : Finset α} {k : ℕ} {x y z w : α}

lemma free_spoke (hb : book B ∈ F) (hx : x ∈ B.support) (hn : x ∉ core F) :
    x ∈ B.spokes := by
  rcases mem_insert.mp hx with rfl | hx
  · exact (hn (mem_biUnion.mpr ⟨_, hb, mem_singleton_self _⟩)).elim
  · exact hx

/-- If dropping one page per touched element is too cheap, then some
surviving book contains two of the specified elements. -/
lemma forces_pair (hF : Optimal M detScore F) (hG : G ⊆ F) (hu : Fits M detScore U k)
    (hs : U ⊆ G.biUnion Piece.support ∪ X) (hx : Disjoint X (core F))
    (hk : (∑ g ∈ G, detScore g) + X.card < k) :
    ∃ B, book B ∈ F ∧ book B ∉ G ∧ 1 < (B.spokes ∩ X).card := by
  by_contra! h
  apply hk.not_ge
  have he : k ≤ (∑ g ∈ G, detScore g) + 1 * X.card := by
    refine hF.charge hG hu hF.sep ?_
    intro g hg hn
    have hu' : ∀ i ∈ g.support, i ∈ U → i ∈ X := by
      intro i hi hi'
      rcases mem_union.mp (hs hi') with hgi | hxi
      · obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hgi
        exact (hn ((hF.toGood.owner (hG hj) hg hj' hi) ▸ hj)).elim
      · exact hxi
    by_cases hd : Disjoint g.support U
    · exact Or.inl ((Fits.one _ (hF.valid _ hg)).sdiff hd)
    obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp hd
    have hix := hu' i hi hi'
    have hfree := disjoint_left.mp hx hix
    right
    refine ⟨⟨_, mem_inter.mpr ⟨hi, hix⟩⟩, ?_⟩
    cases g with
    | single t => exact (hfree (mem_biUnion.mpr ⟨_, hg, hi⟩)).elim
    | book B =>
      have hB : B.Valid M := hF.valid _ hg
      have his := free_spoke hg hi hfree
      obtain ⟨t, ht, htB, hit⟩ := hB.avoid (show i ≠ B.base by
        rintro rfl; exact hB.base_notMem his)
      refine (Fits.line detScore ht).mono (fun j hj => mem_sdiff.mpr ⟨htB hj, ?_⟩) le_rfl
      intro hju
      have hjx := hu' _ (htB hj) hju
      have hjs := free_spoke hg (htB hj) (disjoint_left.mp hx hjx)
      have eji := card_le_one.mp (h B hg hn) _ (mem_inter.mpr ⟨hjs, hjx⟩)
        _ (mem_inter.mpr ⟨his, hix⟩)
      exact hit (eji ▸ hj)
  simpa only [one_mul] using he

/-- An available second copy of the spine would permit two singles at
the expense of the book and at most one more page. -/
lemma no_pivot_copy (hF : Optimal M detScore F) (hb : book B ∈ F) (hz : z ∉ core F)
    (he : M.col z = M.col B.base) : False := by
  have hB : B.Valid M := hF.valid _ hb
  have hn : B.base ≠ z := by
    rintro rfl
    exact hz (mem_biUnion.mpr ⟨_, hb, mem_singleton_self _⟩)
  have ht := hB.split rfl he hn detScore 4 (fun _ => rfl)
  have hs : B.spokes ∪ {B.base, z} ⊆ ({book B} : Family α).biUnion Piece.support ∪ {z} := by
    intro i hi
    simp only [singleton_biUnion, Piece.support, Book.support, mem_union, mem_insert,
      mem_singleton] at hi ⊢
    tauto
  obtain ⟨D, -, -, hd⟩ := forces_pair hF (singleton_subset_iff.mpr hb) ht hs
    (disjoint_singleton_left.mpr hz) (by simp [detScore])
  exact hd.not_ge ((card_le_card inter_subset_right).trans (by simp))

/-- Each triangle surviving the core ends at a proper closing. -/
lemma residual (hF : Optimal M detScore F) {t : Finset α} (ht : M.Line t)
    (hd : Disjoint t (core F)) :
    ∃ z ∈ t, ∃ B, book B ∈ F ∧ B.Closes M z := by
  obtain ⟨B, hb, -, h⟩ := forces_pair hF (empty_subset _) (Fits.line detScore ht)
    (X := t) subset_union_right hd (by simp [ht.card, detScore])
  obtain ⟨x, hx, y, hy, hn⟩ := one_lt_card.mp h
  obtain ⟨hxs, hxt⟩ := mem_inter.mp hx
  obtain ⟨hys, hyt⟩ := mem_inter.mp hy
  obtain ⟨z, hz, hxyz⟩ := ht.at_two hxt hyt hn
  have hB : B.Valid M := hF.valid _ hb
  exact ⟨_, hz, B, hb, (hB.complete hxs hys hxyz).resolve_left
    (no_pivot_copy hF hb (disjoint_left.mp hd hz))⟩

/-- All available copies of one proper closing are forced into the same
book as soon as there are at least two of them. -/
lemma parallel_pair (hF : Optimal M detScore F) (ha : book A ∈ F) (hc : A.Closes M z)
    (hz : z ∉ core F) (hw : w ∉ core F) (he : M.col w = M.col z) (hne : z ≠ w) :
    ∃ B, book B ∈ F ∧ z ∈ B.spokes ∧ w ∈ B.spokes := by
  have hA : A.Valid M := hF.valid _ ha
  have ht := hA.split_closing hc he hne detScore 4 (fun _ => rfl)
  have hs : A.spokes ∪ {z, w} ⊆ ({book A} : Family α).biUnion Piece.support ∪ {z, w} :=
    union_subset_union (by rw [singleton_biUnion]; exact A.spokes_sub) Subset.rfl
  obtain ⟨B, hb, -, hd⟩ := forces_pair hF (singleton_subset_iff.mpr ha) ht hs
    (by simp [disjoint_insert_left, hz, hw]) (by
      simp only [sum_singleton, detScore]; have := card_le_two (a := z) (b := w); omega)
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hd
  refine ⟨B, hb, ?_⟩
  simp only [mem_inter, mem_insert, mem_singleton] at hi hj
  grind

/-- A book of parallel pages has room to account for only one doubled
closing. Otherwise three books of value 15 give four singles of value 16. -/
lemma two_doubled (hF : Optimal M detScore F) (ha : book A ∈ F) (hb : book B ∈ F)
    (hc : book C ∈ F) (haz : A.Closes M z) (hcx : C.Closes M x)
    (hz : z ∈ B.spokes) (hw : w ∈ B.spokes) (hx : x ∈ B.spokes) (hy : y ∈ B.spokes)
    (hzw : z ≠ w) (hxy : x ≠ y) (hew : M.col w = M.col z) (hey : M.col y = M.col x) :
    M.col z = M.col x := by
  by_contra he
  have hA : A.Valid M := hF.valid _ ha
  have hC : C.Valid M := hF.valid _ hc
  have hab : A ≠ B := by
    rintro rfl
    exact hA.closer_outside haz (A.spokes_sub hz)
  have hcb : C ≠ B := by
    rintro rfl
    exact hC.closer_outside hcx (C.spokes_sub hx)
  have hac : A ≠ C := by
    rintro rfl
    exact he (hA.unique haz hcx)
  have sep {P Q : Book α} (hp : book P ∈ F) (hq : book Q ∈ F) (ne : P ≠ Q) :
      Disjoint P.spokes Q.spokes :=
    (hF.sep hp hq (by simpa using ne)).mono P.spokes_sub Q.spokes_sub
  have hsub : ({z, w} : Finset α) ⊆ B.spokes := insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr hw⟩
  have hsub' : ({x, y} : Finset α) ⊆ B.spokes := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have hdis : Disjoint (A.spokes ∪ {z, w}) (C.spokes ∪ {x, y}) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sep ha hc hac,
      (sep ha hb hab).mono_right hsub'⟩, disjoint_union_right.mpr
      ⟨(sep hb hc hcb.symm).mono_left hsub, disjoint_left.mpr ?_⟩⟩
    intro i hi hi'
    simp only [mem_insert, mem_singleton] at hi hi'
    grind
  have ht := (hA.split_closing haz hew hzw detScore 4 (fun _ => rfl)).add
    (hC.split_closing hcx hey hxy detScore 4 (fun _ => rfl)) hdis
  let G : Family α := {book A, book B, book C}
  have hg : G ⊆ F := by simp [G, insert_subset_iff, ha, hb, hc]
  have hk : 4 + 4 + (4 + 4) ≤ G.sum detScore := by
    refine hF.exchange hg ht fun g hg' hn => ?_
    have hd {P : Book α} (hp : book P ∈ G) : Disjoint P.spokes g.support :=
      (hF.sep (hg hp) hg' (by rintro rfl; contradiction)).mono_left P.spokes_sub
    have hdb := hd (P := B) (by simp [G])
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hd (by simp [G]), hdb.mono_left hsub⟩, disjoint_union_left.mpr
      ⟨hd (by simp [G]), hdb.mono_left hsub'⟩⟩
  simp [G, sum_insert, hab, hac, hcb.symm, detScore] at hk

end Deterministic
end TruthMines.Results.BinaryTuza
