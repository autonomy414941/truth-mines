module

public import TruthMines.Results.GraphReconstruction.Plant
public import TruthMines.Results.GraphReconstruction.Edits

/-!
# Worst-case distance to vertex reconstructibility

Turn two vertices with similar neighbourhoods into false twins. Give
the twins a new signature on A and replace only the edges inside A to
make the pattern unique. This confines all changes to a small induced
subgraph together with one star on the original neighbourhood difference.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*} {A S : Finset V} {x y : V} {G J : SimpleGraph V}

private def mark (G : SimpleGraph V) (x : V) (A S : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    (if a = x ∧ b ∈ A then b ∈ S else if b = x ∧ a ∈ A then a ∈ S else G.Adj a b)
  symm := by
    constructor
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rw [G.adj_comm b a]
    by_cases ha : a = x ∧ b ∈ A
    · have hb : ¬(b = x ∧ a ∈ A) := fun hb => h.1 (ha.1.trans hb.1.symm)
      simpa only [ite_eq_left ha, ite_eq_right hb] using h.2
    · simp only [ite_eq_right ha] at *
      exact h.2
  loopless := ⟨fun _ h => h.1 rfl⟩

private def copyTo (x y b : V) : V := if b = y then x else b

private def prepare (G : SimpleGraph V) (x y : V) (A S : Finset V) : SimpleGraph V :=
  (mark G x A S).comap (copyTo x y)

private theorem prepared_other {a b : V} (ha : a ∈ A) (hx : x ∉ A) (hy : y ∉ A)
    (hb : b ≠ x) (hb' : b ≠ y) : (prepare G x y A S).Adj a b ↔ G.Adj a b := by
  have hn : a ≠ x := by rintro rfl; contradiction
  have hn' : a ≠ y := by rintro rfl; contradiction
  simp only [prepare, comap_adj, copyTo, ite_eq_right hn', ite_eq_right hb', mark, hn, hb,
    false_and, ite_false]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

private theorem prepared_outside {a : V} (ha : a ∉ insert x (insert y A)) (b : V) :
    (prepare G x y A S).Adj a b ↔ G.Adj a (copyTo x y b) := by
  simp only [mem_insert, not_or] at ha
  have he : copyTo x y a = a := ite_eq_right ha.2.1
  simp only [prepare, comap_adj, he, mark, ha.1, ha.2.2, false_and, and_false, ite_false]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

variable [Fintype V]

private theorem fresh (G : SimpleGraph V) (hs : A.card = 32 * bits (Fintype.card V)) :
    ∃ S ⊆ A, ∀ b, S ≠ signature G A b := by
  have hlt : (univ.image (signature G A)).card < A.powerset.card := by
    rw [card_powerset, hs]
    have := bits_pos (Fintype.card V)
    exact lt_of_le_of_lt (card_image_le.trans (card_univ.le.trans (le_two_pow_bits _)))
      (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨S, hS, hh⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨S, mem_powerset.mp hS, fun b he => hh (mem_image.mpr ⟨b, mem_univ _, he.symm⟩)⟩

omit [Fintype V] in
private theorem prepared_twins (hn : x ≠ y) (hx : x ∉ A) (hy : y ∉ A)
    (hs : S ⊆ A) (hf : ∀ b, S ≠ signature G A b)
    (hj : ∀ b ∉ A, ∀ z, J.Adj z b ↔ (prepare G x y A S).Adj z b) :
    MarkedTwins J A x y := by
  have he : copyTo x y x = copyTo x y y := by simp [copyTo]
  have hc : signature J A x = S := by
    ext a
    by_cases ha : a ∈ A
    · have hn' : a ≠ x := by rintro rfl; contradiction
      have hn'' : a ≠ y := by rintro rfl; contradiction
      simp only [signature, mem_filter, ha, true_and, hj x hx, prepare, comap_adj, copyTo,
        ite_eq_right hn'', ite_eq_right hn, mark, hn', ne_eq, not_false_eq_true,
        false_and, ite_false, ite_true]
    · have : a ∉ S := mt (@hs a) ha
      simp [signature, ha, this]
  refine ⟨hn, hx, hy, ?_, ?_⟩
  · intro z
    rw [hj x hx, hj y hy, prepare, comap_adj, comap_adj, he]
  · intro b hb hh
    by_contra h
    push Not at h
    apply hf b
    rw [← hc, ← hh]
    refine filter_congr fun a ha => ?_
    exact (hj _ hb a).trans (prepared_other ha hx hy h.1 h.2)

private theorem cost
    (hj : ∀ b ∉ A, ∀ z, J.Adj z b ↔ (prepare G x y A S).Adj z b) :
    editDistance G J ≤ (A.card + 2) ^ 2 + (differences G x y).card := by
  let U := insert x (insert y A)
  let C := (U ×ˢ U).image fun t => s(t.1, t.2)
  let D := (differences G x y).image fun z => s(z, y)
  have he {a b : V} (ha : a ∉ U) (hne : ¬(G.Adj a b ↔ J.Adj a b)) : s(a, b) ∈ D := by
    have han : a ∉ A := fun h => ha (mem_insert_of_mem (mem_insert_of_mem h))
    have hh : J.Adj a b ↔ G.Adj a (copyTo x y b) := by
      rw [J.adj_comm, hj _ han, (prepare G x y A S).adj_comm, prepared_outside ha]
    by_cases h : b = y
    · subst b
      rw [copyTo, ite_eq_left rfl] at hh
      exact mem_image.mpr ⟨a, mem_differences.mpr (fun he => hne (he.symm.trans hh.symm)), rfl⟩
    · rw [copyTo, ite_eq_right h] at hh
      exact (hne hh.symm).elim
  have hsub : symmDiff G.edgeFinset J.edgeFinset ⊆ C ∪ D := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      have hd : ¬(G.Adj a b ↔ J.Adj a b) := by
        simp only [mem_symmDiff, mem_edgeFinset, mem_edgeSet] at h
        tauto
      by_cases ha : a ∈ U
      · by_cases hb : b ∈ U
        · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)
        · rw [Sym2.eq_swap]
          exact mem_union_right _ (he hb (by rw [G.adj_comm, J.adj_comm]; exact hd))
      · exact mem_union_right _ (he ha hd)
  have hu : U.card ≤ A.card + 2 := by
    have := card_insert_le x (insert y A)
    have := card_insert_le y A
    unfold U
    omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ?_) card_image_le))
  rw [card_product, pow_two]
  exact Nat.mul_le_mul hu hu

private theorem repair_pair (G : SimpleGraph V) (hne : x ≠ y)
    (hn : 64 * bits (Fintype.card V) + 3 < Fintype.card V) :
    ∃ J : SimpleGraph V, Reconstructible J ∧
      editDistance G J ≤ (32 * bits (Fintype.card V) + 2) ^ 2 + (differences G x y).card := by
  have hc : 32 * bits (Fintype.card V) ≤ ({x, y} : Finset V)ᶜ.card := by
    rw [card_compl, card_pair hne]
    omega
  obtain ⟨A, ha, hs⟩ := exists_subset_card_eq hc
  have hx : x ∉ A := fun h => mem_compl.mp (ha h) (mem_insert_self _ _)
  have hy : y ∉ A := fun h => mem_compl.mp (ha h) (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨S, hS, hf⟩ := fresh G hs
  obtain ⟨J, hm, hj⟩ := Marker.plant (prepare G x y A S) hs (by omega)
  refine ⟨J, reconstructible_of_markedTwins hm (prepared_twins hne hx hy hS hf hj)
    (by omega), ?_⟩
  rw [← hs]
  exact cost hj

private theorem close_pair (hg : ¬Reconstructible G) (hn : 3 ≤ Fintype.card V) :
    ∃ x y, x ≠ y ∧ (differences G x y).card ≤ 8192 * bits (Fintype.card V) ^ 2 := by
  by_cases h : 4096 ≤ Fintype.card V
  · obtain ⟨x, y, hp, hd⟩ := close_pairs_of_not_reconstructible hg h
    let i : Fin (Fintype.card V / 2048) := ⟨0, Nat.div_pos (by omega) (by decide)⟩
    exact ⟨x i, y i, hp.2.2 i i, (hd i).le⟩
  · let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have := Nat.pow_pos (n := 2) (bits_pos (Fintype.card V))
    exact ⟨x, y, hxy, (card_le_univ _).trans (by omega)⟩

private theorem empty_graph (hn : 3 ≤ Fintype.card V) :
    Reconstructible (⊥ : SimpleGraph V) := by
  intro U _ J h
  obtain ⟨e, hm⟩ := h.matched
  have hz : J.comap e = ⊥ := by
    apply SimpleGraph.ext
    funext a b
    apply propext
    have hc : ({a, b} : Finset V).card < (univ : Finset V).card := by
      have hh := card_insert_le a ({b} : Finset V)
      rw [card_singleton] at hh
      rw [card_univ]
      omega
    obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert, mem_singleton, not_or] at hv
    obtain ⟨f, hf, he⟩ := hm v
    have hne {z : V} (hz : v ≠ z) : f.symm z ≠ v := by
      rw [Ne, Equiv.symm_apply_eq, hf]
      exact hz.symm
    simpa only [Equiv.apply_symm_apply, bot_adj] using
      he _ (hne hv.1) _ (hne hv.2)
  rw [← hz]
  exact ⟨SimpleGraph.Iso.comap e J⟩

/-- Every graph on n ≥ 3 vertices needs at most 16384 times the square
of the binary length of n in edits to become reconstructible from the
ordinary vertex deck. The bound counts unordered edge additions and removals. -/
theorem worst_case_reconstruction_distance_aux (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    ∃ J : SimpleGraph V, Reconstructible J ∧
      editDistance G J ≤ 16384 * bits (Fintype.card V) ^ 2 := by
  let L := bits (Fintype.card V)
  have hL : 0 < L := bits_pos _
  by_cases hg : Reconstructible G
  · exact ⟨G, hg, by simp [editDistance]⟩
  by_cases h : 64 * L + 3 < Fintype.card V
  · obtain ⟨x, y, hne, hd⟩ := close_pair hg hn
    obtain ⟨J, hj, he⟩ := repair_pair G hne h
    refine ⟨J, hj, he.trans ?_⟩
    calc
      _ ≤ (34 * L) ^ 2 + 8192 * L ^ 2 := Nat.add_le_add
        (Nat.pow_le_pow_left (show 32 * L + 2 ≤ 34 * L by omega) _) hd
      _ ≤ 16384 * L ^ 2 := by rw [mul_pow]; omega
  · refine ⟨⊥, empty_graph hn, ?_⟩
    calc
      _ ≤ Fintype.card (Sym2 V) := card_le_univ _
      _ ≤ Fintype.card V ^ 2 := by
        simpa only [Fintype.card_prod, pow_two] using
          Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := V))
      _ ≤ (128 * L) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 16384 * L ^ 2 := by rw [mul_pow]; rfl

end TruthMines.Results.GraphReconstruction
