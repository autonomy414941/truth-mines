module

public import TruthMines.Results.GraphReconstruction.Prediction
public import TruthMines.Results.GraphReconstruction.Edits

/-!
# Counting exceptional fillings

Fix a rectangle and all bits off it. A graph admitting a bad edit at this
rectangle can be recovered from two maps, a small set of errors and a
small set of edits. Recording the edits before decoding is important,
since a single edited bit can influence many predicted entries.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

private theorem card_short_sets {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (ha : Fintype.card α ≤ n ^ 2) (d : ℕ) :
    Fintype.card {S : Finset α // S.card ≤ d} ≤ n ^ (3 * d) := by
  let code (S : {S : Finset α // S.card ≤ d}) (i : Fin d) := S.val.toList[i.val]?
  have hm (S : {S : Finset α // S.card ≤ d}) (a : α) :
      a ∈ S.val ↔ ∃ i, code S i = some a := by
    rw [← mem_toList, List.mem_iff_getElem?]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp hi
      rw [length_toList] at h
      exact ⟨⟨i, h.trans_le S.property⟩, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, hi⟩
  have hi : Function.Injective code := by
    intro S T he
    apply Subtype.ext
    ext a
    rw [hm, hm, he]
  apply le_trans (Fintype.card_le_of_injective code hi)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, pow_mul]
  apply Nat.pow_le_pow_left
  nlinarith [Nat.mul_le_mul_right (n ^ 2) hn]

variable {V : Type*} [Fintype V] {U W : Finset V} {G H J K : SimpleGraph V}

/-- Unordered pairs in the tested rectangle. -/
def rectangleEdges (U W : Finset V) : Finset (Sym2 V) :=
  (U ×ˢ W).image fun t => s(t.1, t.2)

omit [Fintype V] in
theorem mem_rectangleEdges {e : Sym2 V} :
    e ∈ rectangleEdges U W ↔ ∃ a ∈ U, ∃ b ∈ W, s(a, b) = e := by
  simp [rectangleEdges]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, he⟩ => ⟨a, ha, b, hb, he⟩,
    fun ⟨a, ha, b, hb, he⟩ => ⟨a, b, ⟨ha, hb⟩, he⟩⟩

theorem Wide.card_bound (hw : Wide U W) :
    Fintype.card V ^ 2 ≤ 128 * (rectangleEdges U W).card := by
  have hc : (rectangleEdges U W).card = U.card * W.card := by
    unfold rectangleEdges
    rw [← card_product, card_image_iff]
    intro t ht u hu he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (disjoint_left.mp hw.1 (mem_product.mp ht).1
        (h1.symm ▸ (mem_product.mp hu).2)).elim
  rw [hc]
  nlinarith only [Nat.mul_le_mul hw.2.1 hw.2.2]

theorem Wide.off_diag (hw : Wide U W) {a b : V} (he : s(a, b) ∈ rectangleEdges U W) :
    a ≠ b := by
  obtain ⟨x, hx, y, hy, he⟩ := mem_rectangleEdges.mp he
  have hn : x ≠ y := by rintro rfl; exact disjoint_left.mp hw.1 hx hy
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hn
  · exact hn.symm

/-- An adversary can reach a graph with a prediction on this rectangle. -/
def predictableEdit (U W : Finset V) (G : SimpleGraph V) : Prop :=
  ∃ H, editDistance G H ≤ Fintype.card V ∧ ∃ g h, Predicts H U W g h

private theorem decode {g h : V → V} (hp : Predicts H U W g h)
    (he : G.edgeFinset \ rectangleEdges U W = J.edgeFinset \ rectangleEdges U W)
    (hedit : symmDiff G.edgeFinset H.edgeFinset = symmDiff J.edgeFinset K.edgeFinset)
    (hfault : faults H U W g h = faults K U W g h) : G = J := by
  have hchange (a b : V) : (G.Adj a b ↔ J.Adj a b) ↔ (H.Adj a b ↔ K.Adj a b) := by
    have hh := Finset.ext_iff.mp hedit s(a, b)
    simp only [mem_symmDiff, mem_edgeFinset, mem_edgeSet] at hh
    tauto
  have off (a b : V) (hab : s(a, b) ∉ rectangleEdges U W) : H.Adj a b ↔ K.Adj a b := by
    rw [← hchange]
    simpa [hab] using Finset.ext_iff.mp he s(a, b)
  have onR (a : V) (ha : a ∈ U) (b : V) (hb : b ∈ W) : H.Adj a b ↔ K.Adj a b := by
    have hn : s(g a, h b) ∉ rectangleEdges U W := by
      intro hh
      obtain ⟨x, hx, y, _, heq⟩ := mem_rectangleEdges.mp hh
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp.1 a ha hx
      · exact hp.2.1 b hb hx
    have hh := Finset.ext_iff.mp hfault (a, b)
    simp only [faults, mem_filter, mem_product, ha, hb, true_and, off _ _ hn] at hh
    tauto
  apply SimpleGraph.ext
  funext a b
  apply propext
  rw [hchange]
  by_cases hab : s(a, b) ∈ rectangleEdges U W
  · obtain ⟨x, hx, y, hy, heq⟩ := mem_rectangleEdges.mp hab
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact onR _ hx _ hy
    · rw [H.adj_comm, K.adj_comm]
      exact onR _ hx _ hy
  · exact off a b hab

/-- For every fixed exterior, count all exceptional fillings together,
including all possible sets of adversarial edits. -/
theorem card_predictableEdit (hn : 2 ≤ Fintype.card V) (U W : Finset V)
    (Z : Finset (Sym2 V)) :
    (univ.filter fun G : SimpleGraph V =>
      G.edgeFinset \ rectangleEdges U W = Z ∧ predictableEdit U W G).card ≤
        Fintype.card V ^ (11 * Fintype.card V) := by
  let n := Fintype.card V
  let S := univ.filter fun G : SimpleGraph V =>
    G.edgeFinset \ rectangleEdges U W = Z ∧ predictableEdit U W G
  have hex (G : S) : ∃ H, editDistance G.val H ≤ n ∧ ∃ g h, Predicts H U W g h :=
    (mem_filter.mp G.property).2.2
  choose H hed g h hp using hex
  let E := {A : Finset (Sym2 V) // A.card ≤ n}
  let D := {A : Finset (V × V) // A.card ≤ 2 * n}
  let code (G : S) : (V → V) × (V → V) × E × D :=
    (g G, h G, ⟨symmDiff G.val.edgeFinset (H G).edgeFinset, hed G⟩,
      ⟨faults (H G) U W (g G) (h G), (hp G).2.2⟩)
  have hi : Function.Injective code := by
    intro G J he
    have hg : g G = g J := congrArg Prod.fst he
    have hh : h G = h J := congrArg (fun c => c.2.1) he
    have hz (G : S) := (mem_filter.mp G.property).2.1
    apply Subtype.ext
    apply decode (K := H J) (hp G) ((hz G).trans (hz J).symm)
    · exact congrArg (fun c => c.2.2.1.val) he
    · have hft : faults (H G) U W (g G) (h G) = faults (H J) U W (g J) (h J) :=
        congrArg (fun c => c.2.2.2.val) he
      rwa [← hg, ← hh] at hft
  have ha : Fintype.card (V × V) ≤ n ^ 2 := by rw [Fintype.card_prod, pow_two]
  have hb : Fintype.card (Sym2 V) ≤ n ^ 2 :=
    (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans ha
  have he : Fintype.card E ≤ n ^ (3 * n) := card_short_sets hn hb _
  have hd : Fintype.card D ≤ n ^ (3 * (2 * n)) := card_short_sets hn ha _
  have hc := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun] at hc
  refine hc.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul he hd))).trans ?_)
  rw [← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by unfold n; omega)

end TruthMines.Results.GraphReconstruction
