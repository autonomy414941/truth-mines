import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Chordless Structure and Spoke Decomposition of `4`-Cycles in Triangle-Free Simple Cubic Graphs

Proves that in any finite loopless cubic graph `G` of girth at least `4` (`HasGirthAtLeast G 4`),
every closed distinct-edge trail `(v : ZMod 4 → V, cEdge : ZMod 4 → E)` of length `4`:

1. Visits four pairwise-distinct vertices (`fourCycle_vertices_injective`), so `C = univ.image v`
   has cardinality `4`.
2. Induces a chordless `4`-cycle (`fourCycle_induced`): every edge with both endpoints in `C` is
   one of `cEdge 0, cEdge 1, cEdge 2, cEdge 3`.
3. Has a unique external spoke `f i` at each `v i` (`i : ZMod 4`) whose external neighbor
   `w i ∈ univ \ C` satisfies `w i ≠ w (i + 1)` (`fourCycle_spokes`), in particular `w 0 ≠ w 1`
   and `w 2 ≠ w 3`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Data unpacked for a `4`-cycle in a girth-`≥ 4` loopless cubic graph: the `4` distinct cycle
vertices `v`, `4` cycle edges `cEdge`, `4` distinct external spokes `spoke`, and `4` external
neighbors `extNbr` outside `C = univ.image v` satisfying `extNbr i ≠ extNbr (i + 1)`. -/
structure FourCycleData {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) where
  v : ZMod 4 → V
  cEdge : ZMod 4 → E
  spoke : ZMod 4 → E
  extNbr : ZMod 4 → V
  v_inj : Function.Injective v
  cEdge_inj : Function.Injective cEdge
  spoke_inj : Function.Injective spoke
  cEdge_ep : ∀ j : ZMod 4,
    (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
    (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)
  spoke_ep : ∀ i : ZMod 4,
    (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) ∨
    (G.dst (spoke i) = v i ∧ G.src (spoke i) = extNbr i)
  extNbr_notMem : ∀ i : ZMod 4, extNbr i ∉ Finset.univ.image v
  extNbr_adj_ne : ∀ i : ZMod 4, extNbr i ≠ extNbr (i + 1)
  edge_trichotomy : ∀ e : E,
    let C := Finset.univ.image v
    let T := Finset.univ \ C
    (G.src e ∈ T ∧ G.dst e ∈ T) ∨
    (∃ j : ZMod 4, e = cEdge j) ∨
    (∃ i : ZMod 4, e = spoke i)

private lemma not_two_parallel_of_girth_four
    {V E : Type} (G : OrientedGraph V E) (hgirth4 : HasGirthAtLeast G 4)
    {x y : V} {a b : E} (hab : a ≠ b)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = x) ∨ (G.src b = x ∧ G.dst b = y)) :
    False := by
  apply hgirth4 2 (by omega) (by omega)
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

private lemma not_triangle_of_girth_four
    {V E : Type} (G : OrientedGraph V E) (hgirth4 : HasGirthAtLeast G 4)
    {x y z : V} {a b d : E} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = z) ∨ (G.src b = z ∧ G.dst b = y))
    (hd : (G.src d = z ∧ G.dst d = x) ∨ (G.src d = x ∧ G.dst d = z)) :
    False := by
  apply hgirth4 3 (by omega) (by omega)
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

/-- Extracts full `FourCycleData` from any length-`4` closed distinct-edge trail in a finite
loopless cubic graph of girth at least `4`. -/
noncomputable def extractFourCycleData
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hgirth4 : HasGirthAtLeast G 4)
    (v : ZMod 4 → V) (cEdge : ZMod 4 → E)
    (he_inj : Function.Injective cEdge)
    (hcycle : ∀ j : ZMod 4,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)) :
    FourCycleData G := by
  have hv_adj_ne : ∀ j : ZMod 4, v j ≠ v (j + 1) := by
    intro j heq
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact hcubic.1 (cEdge j) (hs.trans (heq.trans hd.symm))
    · exact hcubic.1 (cEdge j) (hs.trans (heq.symm.trans hd.symm))
  have hv_opp_ne : ∀ j : ZMod 4, v j ≠ v (j + 2) := by
    intro j heq
    have hne_e : cEdge j ≠ cEdge (j + 1) :=
      fun h => (by decide : ∀ x : ZMod 4, x ≠ x + 1) j (he_inj h)
    have hstep2 : j + 1 + 1 = j + 2 := by ring
    have hc2 := hcycle (j + 1)
    rw [hstep2, ← heq] at hc2
    exact not_two_parallel_of_girth_four G hgirth4 hne_e (hcycle j) hc2
  have hz4_rel : ∀ x y : ZMod 4, x ≠ y → y = x + 1 ∨ x = y + 1 ∨ y = x + 2 := by decide
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rcases hz4_rel i j hne with rfl | rfl | rfl
    · exact hv_adj_ne i hij
    · exact hv_adj_ne j hij.symm
    · exact hv_opp_ne i hij
  let C : Finset V := Finset.univ.image v
  let T : Finset V := Finset.univ \ C
  -- Prove `C` is chordless: every edge with both endpoints in `C` is `cEdge j`!
  have hinduced : ∀ e : E, G.src e ∈ C → G.dst e ∈ C → ∃ j : ZMod 4, e = cEdge j := by
    intro e hsC hdC
    by_contra hnot
    push Not at hnot
    rcases Finset.mem_image.mp hsC with ⟨a, _, hsa⟩
    rcases Finset.mem_image.mp hdC with ⟨b, _, hdb⟩
    have hab_ne : a ≠ b := fun h => hcubic.1 e (hsa.symm.trans (h ▸ hdb))
    rcases hz4_rel a b hab_ne with rfl | rfl | rfl
    · exact not_two_parallel_of_girth_four G hgirth4 (hnot a).symm (hcycle a)
        (Or.inr ⟨hsa.symm, hdb.symm⟩)
    · exact not_two_parallel_of_girth_four G hgirth4 (hnot b).symm (hcycle b)
        (Or.inl ⟨hsa.symm, hdb.symm⟩)
    · have ha1 : a + 1 + 1 = a + 2 := by ring
      have hc1 := hcycle (a + 1); rw [ha1] at hc1
      have hne01 : cEdge a ≠ cEdge (a + 1) :=
        fun h => (by decide : ∀ x : ZMod 4, x ≠ x + 1) a (he_inj h)
      exact not_triangle_of_girth_four G hgirth4 hne01 (hnot a).symm (hnot (a + 1)).symm
        (hcycle a) hc1 (Or.inr ⟨hsa.symm, hdb.symm⟩)
  -- At each `v i`, `cEdge i` and `cEdge (i - 1)` are two distinct incident edges; pick the 3rd!
  have hcEdge_inc : ∀ i : ZMod 4,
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
  have hex_spoke : ∀ i : ZMod 4,
      ∃ f : E, incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {f} := by
    intro i
    have hne : cEdge i ≠ cEdge (i - 1) :=
      fun h => (by decide : ∀ x : ZMod 4, x ≠ x - 1) i (he_inj h)
    have hcard1 : (incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hcEdge_inc i),
        card_incidentEdges_of_isLooplessCubic hcubic (v i), Finset.card_pair hne]
    exact Finset.card_eq_one.mp hcard1
  let spoke : ZMod 4 → E := fun i => Classical.choose (hex_spoke i)
  have hspoke_eq : ∀ i : ZMod 4,
      incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {spoke i} :=
    fun i => Classical.choose_spec (hex_spoke i)
  have hspoke_mem : ∀ i : ZMod 4,
      spoke i ∈ incidentEdges G (v i) ∧ spoke i ≠ cEdge i ∧ spoke i ≠ cEdge (i - 1) := by
    intro i
    have hm : spoke i ∈ incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} :=
      (hspoke_eq i) ▸ Finset.mem_singleton_self _
    rcases Finset.mem_sdiff.mp hm with ⟨hinc, hnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hinc, hnot.1, hnot.2⟩
  -- Every `cEdge j` incident to `v i` satisfies `j = i ∨ j = i - 1`, so `spoke i ≠ cEdge j` for all `j`!
  have hcEdge_inc_iff : ∀ i j : ZMod 4,
      cEdge j ∈ incidentEdges G (v i) ↔ (j = i ∨ j = i - 1) := by
    intro i j
    rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hiff_idx : (j + 1 = i) ↔ (j = i - 1) :=
      ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx, or_comm]
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx]
  have hspoke_ne_cEdge : ∀ i j : ZMod 4, spoke i ≠ cEdge j := by
    intro i j heq
    have hinc := (hspoke_mem i).1
    rw [heq, hcEdge_inc_iff] at hinc
    rcases hinc with hj | hj
    · rw [hj] at heq; exact (hspoke_mem i).2.1 heq
    · rw [hj] at heq; exact (hspoke_mem i).2.2 heq
  let extNbr : ZMod 4 → V := fun i =>
    if G.src (spoke i) = v i then G.dst (spoke i) else G.src (spoke i)
  have hspoke_ep_notMem : ∀ i : ZMod 4,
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
  have hext_adj_ne : ∀ i : ZMod 4, extNbr i ≠ extNbr (i + 1) := by
    intro i heq
    have hne_i : i ≠ i + 1 := (by decide : ∀ x : ZMod 4, x ≠ x + 1) i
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
    exact not_triangle_of_girth_four G hgirth4
      (hspoke_ne_cEdge (i + 1) i).symm (hspoke_ne_cEdge i i).symm hne_sp
      (hcycle i) hsp1 hsp0
  have htrich : ∀ e : E,
      (G.src e ∈ T ∧ G.dst e ∈ T) ∨
      (∃ j : ZMod 4, e = cEdge j) ∨
      (∃ i : ZMod 4, e = spoke i) := by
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
      cEdge_ep := hcycle
      spoke_ep := fun i => (hspoke_ep_notMem i).1
      extNbr_notMem := fun i => (hspoke_ep_notMem i).2
      extNbr_adj_ne := hext_adj_ne
      edge_trichotomy := htrich }

end TruthMines.TutteFiveFlowConjecture
