import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Chordless Structure and Distinct External Neighbors of `5`-Cycles in Girth-`≥ 5` Cubic Graphs

Proves that in any finite loopless cubic graph `G` of girth at least `5` (`HasGirthAtLeast G 5`),
every closed distinct-edge trail `(v : ZMod 5 → V, cEdge : ZMod 5 → E)` of length `5`:

1. Visits five pairwise-distinct vertices (`v_inj`), so `C = univ.image v` has cardinality `5`.
2. Induces a chordless `5`-cycle: every edge with both endpoints in `C` is one of `cEdge 0..4`.
3. Has a unique external spoke `spoke i` at each `v i` (`i : ZMod 5`) whose external neighbors
   `extNbr : ZMod 5 → V` lie in `univ \ C` and are **all five pairwise distinct** (`extNbr_inj`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Data unpacked for a `5`-cycle in a girth-`≥ 5` loopless cubic graph: the `5` distinct cycle
vertices `v`, `5` cycle edges `cEdge`, `5` distinct external spokes `spoke`, and `5` **pairwise
distinct** external neighbors `extNbr` outside `C = univ.image v`. -/
structure FiveCycleData {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) where
  v : ZMod 5 → V
  cEdge : ZMod 5 → E
  spoke : ZMod 5 → E
  extNbr : ZMod 5 → V
  v_inj : Function.Injective v
  cEdge_inj : Function.Injective cEdge
  spoke_inj : Function.Injective spoke
  extNbr_inj : Function.Injective extNbr
  cEdge_ep : ∀ j : ZMod 5,
    (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
    (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)
  spoke_ep : ∀ i : ZMod 5,
    (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) ∨
    (G.dst (spoke i) = v i ∧ G.src (spoke i) = extNbr i)
  extNbr_notMem : ∀ i : ZMod 5, extNbr i ∉ Finset.univ.image v
  edge_trichotomy : ∀ e : E,
    let C := Finset.univ.image v
    let T := Finset.univ \ C
    (G.src e ∈ T ∧ G.dst e ∈ T) ∨
    (∃ j : ZMod 5, e = cEdge j) ∨
    (∃ i : ZMod 5, e = spoke i)

private lemma not_two_parallel_of_girth_five
    {V E : Type} (G : OrientedGraph V E) (hgirth5 : HasGirthAtLeast G 5)
    {x y : V} {a b : E} (hab : a ≠ b)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = x) ∨ (G.src b = x ∧ G.dst b = y)) :
    False := by
  apply hgirth5 2 (by omega) (by omega)
  let u : ZMod 2 → V := fun j => if j = 0 then x else y
  let c : ZMod 2 → E := fun j => if j = 0 then a else b
  have hz2 : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  have hc_inj : Function.Injective c := by
    intro i j hij
    rcases hz2 i with rfl | rfl <;> rcases hz2 j with rfl | rfl
    · rfl
    · exact False.elim (hab (by simpa [c] using hij))
    · exact False.elim (hab (by simpa [c] using hij.symm))
    · rfl
  refine ⟨inferInstance, u, c, hc_inj, fun j => ?_⟩
  rcases hz2 j with rfl | rfl
  · have h01 : (0 : ZMod 2) + 1 = 1 := by decide
    rw [h01]; simpa [c, u] using ha
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11]; simpa [c, u] using hb

private lemma not_triangle_of_girth_five
    {V E : Type} (G : OrientedGraph V E) (hgirth5 : HasGirthAtLeast G 5)
    {x y z : V} {a b d : E} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = z) ∨ (G.src b = z ∧ G.dst b = y))
    (hd : (G.src d = z ∧ G.dst d = x) ∨ (G.src d = x ∧ G.dst d = z)) :
    False := by
  apply hgirth5 3 (by omega) (by omega)
  let u : ZMod 3 → V := fun j => if j = 0 then x else if j = 1 then y else z
  let c : ZMod 3 → E := fun j => if j = 0 then a else if j = 1 then b else d
  have hz3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21' : (2 : ZMod 3) ≠ 1 := by decide
  have hc_inj : Function.Injective c := by
    intro i j hij
    rcases hz3 i with rfl | rfl | rfl <;> rcases hz3 j with rfl | rfl | rfl
    · rfl
    · exact False.elim (hab (by simpa [c] using hij))
    · exact False.elim (had (by simpa [c, h20, h21'] using hij))
    · exact False.elim (hab (by simpa [c] using hij.symm))
    · rfl
    · exact False.elim (hbd (by simpa [c, h20, h21'] using hij))
    · exact False.elim (had (by simpa [c, h20, h21'] using hij.symm))
    · exact False.elim (hbd (by simpa [c, h20, h21'] using hij.symm))
    · rfl
  refine ⟨inferInstance, u, c, hc_inj, fun j => ?_⟩
  rcases hz3 j with rfl | rfl | rfl
  · have h01 : (0 : ZMod 3) + 1 = 1 := by decide
    rw [h01]; simpa [c, u] using ha
  · have h11 : (1 : ZMod 3) + 1 = 2 := by decide
    rw [h11]; simpa [c, u, h20, h21'] using hb
  · have h21 : (2 : ZMod 3) + 1 = 0 := by decide
    rw [h21]; simpa [c, u, h20, h21'] using hd

private lemma not_fourCycle_of_girth_five
    {V E : Type} (G : OrientedGraph V E) (hgirth5 : HasGirthAtLeast G 5)
    {x y z w : V} {a b d f : E}
    (hab : a ≠ b) (had : a ≠ d) (haf : a ≠ f) (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = z) ∨ (G.src b = z ∧ G.dst b = y))
    (hd : (G.src d = z ∧ G.dst d = w) ∨ (G.src d = w ∧ G.dst d = z))
    (hf : (G.src f = w ∧ G.dst f = x) ∨ (G.src f = x ∧ G.dst f = w)) :
    False := by
  apply hgirth5 4 (by omega) (by omega)
  let u : ZMod 4 → V := fun j => if j = 0 then x else if j = 1 then y else if j = 2 then z else w
  let c : ZMod 4 → E := fun j => if j = 0 then a else if j = 1 then b else if j = 2 then d else f
  have hz4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hc0 : c 0 = a := rfl
  have hc1 : c 1 = b := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp [c, h10]
  have hc2 : c 2 = d := by
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    simp [c, h20, h21]
  have hc3 : c 3 = f := by
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    simp [c, h30, h31, h32]
  have hu0 : u 0 = x := rfl
  have hu1 : u 1 = y := by
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp [u, h10]
  have hu2 : u 2 = z := by
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    simp [u, h20, h21]
  have hu3 : u 3 = w := by
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    simp [u, h30, h31, h32]
  have hc_inj : Function.Injective c := by
    intro i j hij
    rcases hz4 i with rfl | rfl | rfl | rfl <;> rcases hz4 j with rfl | rfl | rfl | rfl <;>
      simp only [hc0, hc1, hc2, hc3] at hij
    · rfl
    · exact False.elim (hab hij)
    · exact False.elim (had hij)
    · exact False.elim (haf hij)
    · exact False.elim (hab hij.symm)
    · rfl
    · exact False.elim (hbd hij)
    · exact False.elim (hbf hij)
    · exact False.elim (had hij.symm)
    · exact False.elim (hbd hij.symm)
    · rfl
    · exact False.elim (hdf hij)
    · exact False.elim (haf hij.symm)
    · exact False.elim (hbf hij.symm)
    · exact False.elim (hdf hij.symm)
    · rfl
  refine ⟨inferInstance, u, c, hc_inj, fun j => ?_⟩
  rcases hz4 j with rfl | rfl | rfl | rfl
  · have h01 : (0 : ZMod 4) + 1 = 1 := by decide
    rw [h01, hc0, hu0, hu1]; exact ha
  · have h11 : (1 : ZMod 4) + 1 = 2 := by decide
    rw [h11, hc1, hu1, hu2]; exact hb
  · have h21 : (2 : ZMod 4) + 1 = 3 := by decide
    rw [h21, hc2, hu2, hu3]; exact hd
  · have h31 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [h31, hc3, hu3, hu0]; exact hf


/-- Extracts full `FiveCycleData` from any length-`5` closed distinct-edge trail in a finite
loopless cubic graph of girth at least `5`, proving in particular that all `5` external spoke
neighbors `extNbr 0..4` are pairwise distinct. -/
noncomputable def extractFiveCycleData
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hgirth5 : HasGirthAtLeast G 5)
    (v : ZMod 5 → V) (cEdge : ZMod 5 → E)
    (he_inj : Function.Injective cEdge)
    (hcycle : ∀ j : ZMod 5,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)) :
    FiveCycleData G := by
  have hv_adj_ne : ∀ j : ZMod 5, v j ≠ v (j + 1) := by
    intro j heq
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact hcubic.1 (cEdge j) (hs.trans (heq.trans hd.symm))
    · exact hcubic.1 (cEdge j) (hs.trans (heq.symm.trans hd.symm))
  have hv_two_ne : ∀ j : ZMod 5, v j ≠ v (j + 2) := by
    intro j heq
    have hne_e : cEdge j ≠ cEdge (j + 1) :=
      fun h => (by decide : ∀ x : ZMod 5, x ≠ x + 1) j (he_inj h)
    have hstep2 : j + 1 + 1 = j + 2 := by ring
    have hc2 := hcycle (j + 1)
    rw [hstep2, ← heq] at hc2
    exact not_two_parallel_of_girth_five G hgirth5 hne_e (hcycle j) hc2
  have hz5_rel : ∀ x y : ZMod 5, x ≠ y → y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 := by
    decide
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rcases hz5_rel i j hne with rfl | rfl | rfl | rfl
    · exact hv_adj_ne i hij
    · exact hv_adj_ne j hij.symm
    · exact hv_two_ne i hij
    · exact hv_two_ne j hij.symm
  let C : Finset V := Finset.univ.image v
  let T : Finset V := Finset.univ \ C
  -- Prove `C` is chordless: every edge with both endpoints in `C` is `cEdge j`!
  have hinduced : ∀ e : E, G.src e ∈ C → G.dst e ∈ C → ∃ j : ZMod 5, e = cEdge j := by
    intro e hsC hdC
    by_contra hnot
    push Not at hnot
    rcases Finset.mem_image.mp hsC with ⟨a, _, hsa⟩
    rcases Finset.mem_image.mp hdC with ⟨b, _, hdb⟩
    have hab_ne : a ≠ b := fun h => hcubic.1 e (hsa.symm.trans (h ▸ hdb))
    rcases hz5_rel a b hab_ne with rfl | rfl | rfl | rfl
    · exact not_two_parallel_of_girth_five G hgirth5 (hnot a).symm (hcycle a)
        (Or.inr ⟨hsa.symm, hdb.symm⟩)
    · exact not_two_parallel_of_girth_five G hgirth5 (hnot b).symm (hcycle b)
        (Or.inl ⟨hsa.symm, hdb.symm⟩)
    · have ha1 : a + 1 + 1 = a + 2 := by ring
      have hc1 := hcycle (a + 1); rw [ha1] at hc1
      have hne01 : cEdge a ≠ cEdge (a + 1) :=
        fun h => (by decide : ∀ x : ZMod 5, x ≠ x + 1) a (he_inj h)
      exact not_triangle_of_girth_five G hgirth5 hne01 (hnot a).symm (hnot (a + 1)).symm
        (hcycle a) hc1 (Or.inr ⟨hsa.symm, hdb.symm⟩)
    · have hb1 : b + 1 + 1 = b + 2 := by ring
      have hc1 := hcycle (b + 1); rw [hb1] at hc1
      have hne01 : cEdge b ≠ cEdge (b + 1) :=
        fun h => (by decide : ∀ x : ZMod 5, x ≠ x + 1) b (he_inj h)
      exact not_triangle_of_girth_five G hgirth5 hne01 (hnot b).symm (hnot (b + 1)).symm
        (hcycle b) hc1 (Or.inl ⟨hsa.symm, hdb.symm⟩)
  -- At each `v i`, `cEdge i` and `cEdge (i - 1)` are two distinct incident edges; pick the 3rd!
  have hcEdge_inc : ∀ i : ZMod 5,
      ({cEdge i, cEdge (i - 1)} : Finset E) ⊆ incidentEdges G (v i) := by
    intro i e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [incidentEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases he with rfl | rfl
    · rcases hcycle i with ⟨hs, _⟩ | ⟨_, hd⟩
      · exact Or.inr hs
      · exact Or.inl hd
    · have hi : i - 1 + 1 = i := by ring
      have hc := hcycle (i - 1); rw [hi] at hc
      rcases hc with ⟨_, hd⟩ | ⟨hs, _⟩
      · exact Or.inl hd
      · exact Or.inr hs
  have hex_spoke : ∀ i : ZMod 5,
      ∃ f : E, incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {f} := by
    intro i
    have hne : cEdge i ≠ cEdge (i - 1) :=
      fun h => (by decide : ∀ x : ZMod 5, x ≠ x - 1) i (he_inj h)
    have hcard1 : (incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hcEdge_inc i),
        card_incidentEdges_of_isLooplessCubic hcubic (v i), Finset.card_pair hne]
    exact Finset.card_eq_one.mp hcard1
  let spoke : ZMod 5 → E := fun i => Classical.choose (hex_spoke i)
  have hspoke_eq : ∀ i : ZMod 5,
      incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {spoke i} :=
    fun i => Classical.choose_spec (hex_spoke i)
  have hspoke_mem : ∀ i : ZMod 5,
      spoke i ∈ incidentEdges G (v i) ∧ spoke i ≠ cEdge i ∧ spoke i ≠ cEdge (i - 1) := by
    intro i
    have hm : spoke i ∈ incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} :=
      (hspoke_eq i) ▸ Finset.mem_singleton_self _
    rcases Finset.mem_sdiff.mp hm with ⟨hinc, hnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hinc, hnot.1, hnot.2⟩
  have hcEdge_inc_iff : ∀ i j : ZMod 5,
      cEdge j ∈ incidentEdges G (v i) ↔ (j = i ∨ j = i - 1) := by
    intro i j
    rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hiff_idx : (j + 1 = i) ↔ (j = i - 1) :=
      ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx, or_comm]
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx]
  have hspoke_ne_cEdge : ∀ i j : ZMod 5, spoke i ≠ cEdge j := by
    intro i j heq
    have hinc := (hspoke_mem i).1
    rw [heq, hcEdge_inc_iff] at hinc
    rcases hinc with hj | hj
    · rw [hj] at heq; exact (hspoke_mem i).2.1 heq
    · rw [hj] at heq; exact (hspoke_mem i).2.2 heq
  let extNbr : ZMod 5 → V := fun i =>
    if G.src (spoke i) = v i then G.dst (spoke i) else G.src (spoke i)
  have hspoke_ep_notMem : ∀ i : ZMod 5,
      ((G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) ∨
       (G.dst (spoke i) = v i ∧ G.src (spoke i) = extNbr i)) ∧
      extNbr i ∉ C := by
    intro i
    have hvi_C : v i ∈ C := Finset.mem_image_of_mem v (Finset.mem_univ i)
    rcases (Finset.mem_filter.mp (hspoke_mem i).1).2 with hd | hs
    · have hs_ne : G.src (spoke i) ≠ v i := fun h => hcubic.1 (spoke i) (h.trans hd.symm)
      have hext : extNbr i = G.src (spoke i) := by simp [extNbr, hs_ne]
      refine ⟨Or.inr ⟨hd, hext.symm⟩, fun hC => ?_⟩
      rw [hext] at hC
      rcases hinduced (spoke i) hC (hd.symm ▸ hvi_C) with ⟨j, hj⟩
      exact hspoke_ne_cEdge i j hj
    · have hext : extNbr i = G.dst (spoke i) := by simp [extNbr, hs]
      refine ⟨Or.inl ⟨hs, hext.symm⟩, fun hC => ?_⟩
      rw [hext] at hC
      rcases hinduced (spoke i) (hs.symm ▸ hvi_C) hC with ⟨j, hj⟩
      exact hspoke_ne_cEdge i j hj
  have hspoke_inj : Function.Injective spoke := by
    intro i₁ i₂ heq
    rcases (hspoke_ep_notMem i₁).1 with ⟨hs₁, hd₁⟩ | ⟨hd₁, hs₁⟩ <;>
    rcases (hspoke_ep_notMem i₂).1 with ⟨hs₂, hd₂⟩ | ⟨hd₂, hs₂⟩
    · exact hv_inj (hs₁.symm.trans (heq ▸ hs₂))
    · exfalso
      have : extNbr i₁ ∈ C := by
        rw [← hd₁, heq, hd₂]; exact Finset.mem_image_of_mem v (Finset.mem_univ i₂)
      exact (hspoke_ep_notMem i₁).2 this
    · exfalso
      have : extNbr i₁ ∈ C := by
        rw [← hs₁, heq, hs₂]; exact Finset.mem_image_of_mem v (Finset.mem_univ i₂)
      exact (hspoke_ep_notMem i₁).2 this
    · exact hv_inj (hd₁.symm.trans (heq ▸ hd₂))
  have hext_adj_ne : ∀ i : ZMod 5, extNbr i ≠ extNbr (i + 1) := by
    intro i heq
    have hne_i : i ≠ i + 1 := (by decide : ∀ x : ZMod 5, x ≠ x + 1) i
    have hne_sp : spoke (i + 1) ≠ spoke i := fun h => hne_i.symm (hspoke_inj h)
    have hsp1 : (G.src (spoke (i + 1)) = v (i + 1) ∧ G.dst (spoke (i + 1)) = extNbr i) ∨
        (G.src (spoke (i + 1)) = extNbr i ∧ G.dst (spoke (i + 1)) = v (i + 1)) := by
      rcases (hspoke_ep_notMem (i + 1)).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, hd.trans heq.symm⟩
      · exact Or.inr ⟨hs.trans heq.symm, hd⟩
    have hsp0 : (G.src (spoke i) = extNbr i ∧ G.dst (spoke i) = v i) ∨
        (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) := by
      rcases (hspoke_ep_notMem i).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inr ⟨hs, hd⟩
      · exact Or.inl ⟨hs, hd⟩
    exact not_triangle_of_girth_five G hgirth5
      (hspoke_ne_cEdge (i + 1) i).symm (hspoke_ne_cEdge i i).symm hne_sp
      (hcycle i) hsp1 hsp0
  have hext_two_ne : ∀ i : ZMod 5, extNbr i ≠ extNbr (i + 2) := by
    intro i heq
    have hne_e01 : cEdge i ≠ cEdge (i + 1) :=
      fun h => (by decide : ∀ x : ZMod 5, x ≠ x + 1) i (he_inj h)
    have hne_i2 : i ≠ i + 2 := (by decide : ∀ x : ZMod 5, x ≠ x + 2) i
    have hne_sp : spoke (i + 2) ≠ spoke i := fun h => hne_i2.symm (hspoke_inj h)
    have hi2 : i + 1 + 1 = i + 2 := by ring
    have hc1 := hcycle (i + 1); rw [hi2] at hc1
    have hsp2 : (G.src (spoke (i + 2)) = v (i + 2) ∧ G.dst (spoke (i + 2)) = extNbr i) ∨
        (G.src (spoke (i + 2)) = extNbr i ∧ G.dst (spoke (i + 2)) = v (i + 2)) := by
      rcases (hspoke_ep_notMem (i + 2)).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, hd.trans heq.symm⟩
      · exact Or.inr ⟨hs.trans heq.symm, hd⟩
    have hsp0 : (G.src (spoke i) = extNbr i ∧ G.dst (spoke i) = v i) ∨
        (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) := by
      rcases (hspoke_ep_notMem i).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inr ⟨hs, hd⟩
      · exact Or.inl ⟨hs, hd⟩
    exact not_fourCycle_of_girth_five G hgirth5
      hne_e01 (hspoke_ne_cEdge (i + 2) i).symm (hspoke_ne_cEdge i i).symm
      (hspoke_ne_cEdge (i + 2) (i + 1)).symm (hspoke_ne_cEdge i (i + 1)).symm hne_sp
      (hcycle i) hc1 hsp2 hsp0
  have hext_inj : Function.Injective extNbr := by
    intro i j hij
    by_contra hne
    rcases hz5_rel i j hne with rfl | rfl | rfl | rfl
    · exact hext_adj_ne i hij
    · exact hext_adj_ne j hij.symm
    · exact hext_two_ne i hij
    · exact hext_two_ne j hij.symm
  have htrich : ∀ e : E,
      (G.src e ∈ T ∧ G.dst e ∈ T) ∨
      (∃ j : ZMod 5, e = cEdge j) ∨
      (∃ i : ZMod 5, e = spoke i) := by
    intro e
    by_cases hsC : G.src e ∈ C <;> by_cases hdC : G.dst e ∈ C
    · exact Or.inr (Or.inl (hinduced e hsC hdC))
    · rcases Finset.mem_image.mp hsC with ⟨i, _, hsi⟩
      have hinc : e ∈ incidentEdges G (v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsi.symm⟩
      by_cases hce : e ∈ ({cEdge i, cEdge (i - 1)} : Finset E)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hce
        rcases hce with rfl | rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inl ⟨i - 1, rfl⟩)
      · have hm : e ∈ ({spoke i} : Finset E) := (hspoke_eq i) ▸ Finset.mem_sdiff.mpr ⟨hinc, hce⟩
        exact Or.inr (Or.inr ⟨i, Finset.mem_singleton.mp hm⟩)
    · rcases Finset.mem_image.mp hdC with ⟨i, _, hdi⟩
      have hinc : e ∈ incidentEdges G (v i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hdi.symm⟩
      by_cases hce : e ∈ ({cEdge i, cEdge (i - 1)} : Finset E)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hce
        rcases hce with rfl | rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inl ⟨i - 1, rfl⟩)
      · have hm : e ∈ ({spoke i} : Finset E) := (hspoke_eq i) ▸ Finset.mem_sdiff.mpr ⟨hinc, hce⟩
        exact Or.inr (Or.inr ⟨i, Finset.mem_singleton.mp hm⟩)
    · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsC⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hdC⟩⟩
  exact
    { v := v
      cEdge := cEdge
      spoke := spoke
      extNbr := extNbr
      v_inj := hv_inj
      cEdge_inj := he_inj
      spoke_inj := hspoke_inj
      extNbr_inj := hext_inj
      cEdge_ep := hcycle
      spoke_ep := fun i => (hspoke_ep_notMem i).1
      extNbr_notMem := fun i => (hspoke_ep_notMem i).2
      edge_trichotomy := htrich }

end TruthMines.TutteFiveFlowConjecture
