import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Chordless Structure and Distinct External Neighbors of `6`-Cycles in Girth-`≥ 6` Cubic Graphs

Proves that in any finite loopless cubic graph `G` of girth at least `6` (`HasGirthAtLeast G 6`),
every closed distinct-edge trail `(v : ZMod 6 → V, cEdge : ZMod 6 → E)` of length `6`:

1. Visits six pairwise-distinct vertices (`v_inj`), so `C = univ.image v` has cardinality `6`.
2. Induces a chordless `6`-cycle: every edge with both endpoints in `C` is one of `cEdge 0..5`.
3. Has a unique external spoke `spoke i` at each `v i` (`i : ZMod 6`) whose external neighbors
   `extNbr : ZMod 6 → V` lie in `univ \ C` and are **all six pairwise distinct** (`extNbr_inj`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Data unpacked for a `6`-cycle in a girth-`≥ 6` loopless cubic graph: the `6` distinct cycle
vertices `v`, `6` cycle edges `cEdge`, `6` distinct external spokes `spoke`, and `6` **pairwise
distinct** external neighbors `extNbr` outside `C = univ.image v`. -/
structure SixCycleData {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) where
  v : ZMod 6 → V
  cEdge : ZMod 6 → E
  spoke : ZMod 6 → E
  extNbr : ZMod 6 → V
  v_inj : Function.Injective v
  cEdge_inj : Function.Injective cEdge
  spoke_inj : Function.Injective spoke
  extNbr_inj : Function.Injective extNbr
  cEdge_ep : ∀ j : ZMod 6,
    (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
    (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)
  spoke_ep : ∀ i : ZMod 6,
    (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) ∨
    (G.dst (spoke i) = v i ∧ G.src (spoke i) = extNbr i)
  extNbr_notMem : ∀ i : ZMod 6, extNbr i ∉ Finset.univ.image v
  edge_trichotomy : ∀ e : E,
    let C := Finset.univ.image v
    let T := Finset.univ \ C
    (G.src e ∈ T ∧ G.dst e ∈ T) ∨
    (∃ j : ZMod 6, e = cEdge j) ∨
    (∃ i : ZMod 6, e = spoke i)

private lemma not_two_parallel_of_girth_six
    {V E : Type} (G : OrientedGraph V E) (hgirth6 : HasGirthAtLeast G 6)
    {x y : V} {a b : E} (hab : a ≠ b)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = x) ∨ (G.src b = x ∧ G.dst b = y)) :
    False := by
  apply hgirth6 2 (by omega) (by omega)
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

private lemma not_triangle_of_girth_six
    {V E : Type} (G : OrientedGraph V E) (hgirth6 : HasGirthAtLeast G 6)
    {x y z : V} {a b d : E} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = z) ∨ (G.src b = z ∧ G.dst b = y))
    (hd : (G.src d = z ∧ G.dst d = x) ∨ (G.src d = x ∧ G.dst d = z)) :
    False := by
  apply hgirth6 3 (by omega) (by omega)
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

private lemma not_fourCycle_of_girth_six
    {V E : Type} (G : OrientedGraph V E) (hgirth6 : HasGirthAtLeast G 6)
    {x y z w : V} {a b d f : E}
    (hab : a ≠ b) (had : a ≠ d) (haf : a ≠ f) (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f)
    (ha : (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x))
    (hb : (G.src b = y ∧ G.dst b = z) ∨ (G.src b = z ∧ G.dst b = y))
    (hd : (G.src d = z ∧ G.dst d = w) ∨ (G.src d = w ∧ G.dst d = z))
    (hf : (G.src f = w ∧ G.dst f = x) ∨ (G.src f = x ∧ G.dst f = w)) :
    False := by
  apply hgirth6 4 (by omega) (by omega)
  let u : ZMod 4 → V := fun j => if j = 0 then x else if j = 1 then y else if j = 2 then z else w
  let c : ZMod 4 → E := fun j => if j = 0 then a else if j = 1 then b else if j = 2 then d else f
  have hz4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hc0 : c 0 = a := rfl
  have hc1 : c 1 = b := by simp [c, (by decide : (1 : ZMod 4) ≠ 0)]
  have hc2 : c 2 = d := by simp [c, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]
  have hc3 : c 3 = f := by
    simp [c, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1),
      (by decide : (3 : ZMod 4) ≠ 2)]
  have hu0 : u 0 = x := rfl
  have hu1 : u 1 = y := by simp [u, (by decide : (1 : ZMod 4) ≠ 0)]
  have hu2 : u 2 = z := by simp [u, (by decide : (2 : ZMod 4) ≠ 0), (by decide : (2 : ZMod 4) ≠ 1)]
  have hu3 : u 3 = w := by
    simp [u, (by decide : (3 : ZMod 4) ≠ 0), (by decide : (3 : ZMod 4) ≠ 1),
      (by decide : (3 : ZMod 4) ≠ 2)]
  have hc_inj : Function.Injective c := by
    intro i j hij
    rcases hz4 i with rfl | rfl | rfl | rfl <;> rcases hz4 j with rfl | rfl | rfl | rfl <;>
      simp only [hc0, hc1, hc2, hc3] at hij <;> first | rfl | exact False.elim (by tauto)
  refine ⟨inferInstance, u, c, hc_inj, fun j => ?_⟩
  rcases hz4 j with rfl | rfl | rfl | rfl
  · rw [(by decide : (0 : ZMod 4) + 1 = 1), hc0, hu0, hu1]; exact ha
  · rw [(by decide : (1 : ZMod 4) + 1 = 2), hc1, hu1, hu2]; exact hb
  · rw [(by decide : (2 : ZMod 4) + 1 = 3), hc2, hu2, hu3]; exact hd
  · rw [(by decide : (3 : ZMod 4) + 1 = 0), hc3, hu3, hu0]; exact hf

private lemma not_fiveCycle_of_girth_six
    {V E : Type} (G : OrientedGraph V E) (hgirth6 : HasGirthAtLeast G 6)
    {x₀ x₁ x₂ x₃ x₄ : V} {e₀ e₁ e₂ e₃ e₄ : E}
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h04 : e₀ ≠ e₄)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (he₀ : (G.src e₀ = x₀ ∧ G.dst e₀ = x₁) ∨ (G.src e₀ = x₁ ∧ G.dst e₀ = x₀))
    (he₁ : (G.src e₁ = x₁ ∧ G.dst e₁ = x₂) ∨ (G.src e₁ = x₂ ∧ G.dst e₁ = x₁))
    (he₂ : (G.src e₂ = x₂ ∧ G.dst e₂ = x₃) ∨ (G.src e₂ = x₃ ∧ G.dst e₂ = x₂))
    (he₃ : (G.src e₃ = x₃ ∧ G.dst e₃ = x₄) ∨ (G.src e₃ = x₄ ∧ G.dst e₃ = x₃))
    (he₄ : (G.src e₄ = x₄ ∧ G.dst e₄ = x₀) ∨ (G.src e₄ = x₀ ∧ G.dst e₄ = x₄)) :
    False := by
  apply hgirth6 5 (by omega) (by omega)
  let u : ZMod 5 → V := fun j =>
    if j = 0 then x₀ else if j = 1 then x₁ else if j = 2 then x₂ else if j = 3 then x₃ else x₄
  let c : ZMod 5 → E := fun j =>
    if j = 0 then e₀ else if j = 1 then e₁ else if j = 2 then e₂ else if j = 3 then e₃ else e₄
  have hz5 : ∀ j : ZMod 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  have hc0 : c 0 = e₀ := rfl
  have hc1 : c 1 = e₁ := by simp [c, (by decide : (1 : ZMod 5) ≠ 0)]
  have hc2 : c 2 = e₂ := by simp [c, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 1)]
  have hc3 : c 3 = e₃ := by
    simp [c, (by decide : (3 : ZMod 5) ≠ 0), (by decide : (3 : ZMod 5) ≠ 1),
      (by decide : (3 : ZMod 5) ≠ 2)]
  have hc4 : c 4 = e₄ := by
    simp [c, (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
      (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3)]
  have hu0 : u 0 = x₀ := rfl
  have hu1 : u 1 = x₁ := by simp [u, (by decide : (1 : ZMod 5) ≠ 0)]
  have hu2 : u 2 = x₂ := by simp [u, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 1)]
  have hu3 : u 3 = x₃ := by
    simp [u, (by decide : (3 : ZMod 5) ≠ 0), (by decide : (3 : ZMod 5) ≠ 1),
      (by decide : (3 : ZMod 5) ≠ 2)]
  have hu4 : u 4 = x₄ := by
    simp [u, (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
      (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3)]
  have hc_inj : Function.Injective c := by
    intro i j hij
    rcases hz5 i with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz5 j with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hc0, hc1, hc2, hc3, hc4] at hij
    · rfl
    · exact False.elim (h01 hij)
    · exact False.elim (h02 hij)
    · exact False.elim (h03 hij)
    · exact False.elim (h04 hij)
    · exact False.elim (h01 hij.symm)
    · rfl
    · exact False.elim (h12 hij)
    · exact False.elim (h13 hij)
    · exact False.elim (h14 hij)
    · exact False.elim (h02 hij.symm)
    · exact False.elim (h12 hij.symm)
    · rfl
    · exact False.elim (h23 hij)
    · exact False.elim (h24 hij)
    · exact False.elim (h03 hij.symm)
    · exact False.elim (h13 hij.symm)
    · exact False.elim (h23 hij.symm)
    · rfl
    · exact False.elim (h34 hij)
    · exact False.elim (h04 hij.symm)
    · exact False.elim (h14 hij.symm)
    · exact False.elim (h24 hij.symm)
    · exact False.elim (h34 hij.symm)
    · rfl
  refine ⟨inferInstance, u, c, hc_inj, fun j => ?_⟩
  rcases hz5 j with rfl | rfl | rfl | rfl | rfl
  · rw [(by decide : (0 : ZMod 5) + 1 = 1), hc0, hu0, hu1]; exact he₀
  · rw [(by decide : (1 : ZMod 5) + 1 = 2), hc1, hu1, hu2]; exact he₁
  · rw [(by decide : (2 : ZMod 5) + 1 = 3), hc2, hu2, hu3]; exact he₂
  · rw [(by decide : (3 : ZMod 5) + 1 = 4), hc3, hu3, hu4]; exact he₃
  · rw [(by decide : (4 : ZMod 5) + 1 = 0), hc4, hu4, hu0]; exact he₄

/-- Extracts full `SixCycleData` from any length-`6` closed distinct-edge trail in a finite
loopless cubic graph of girth at least `6`, proving in particular that all `6` external spoke
neighbors `extNbr 0..5` are pairwise distinct. -/
noncomputable def extractSixCycleData
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hgirth6 : HasGirthAtLeast G 6)
    (v : ZMod 6 → V) (cEdge : ZMod 6 → E)
    (he_inj : Function.Injective cEdge)
    (hcycle : ∀ j : ZMod 6,
      (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
      (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j)) :
    SixCycleData G := by
  have hv_adj_ne : ∀ j : ZMod 6, v j ≠ v (j + 1) := by
    intro j heq
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact hcubic.1 (cEdge j) (hs.trans (heq.trans hd.symm))
    · exact hcubic.1 (cEdge j) (hs.trans (heq.symm.trans hd.symm))
  have hv_two_ne : ∀ j : ZMod 6, v j ≠ v (j + 2) := by
    intro j heq
    have hne_e : cEdge j ≠ cEdge (j + 1) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) j (he_inj h)
    have hstep2 : j + 1 + 1 = j + 2 := by ring
    have hc2 := hcycle (j + 1)
    rw [hstep2, ← heq] at hc2
    exact not_two_parallel_of_girth_six G hgirth6 hne_e (hcycle j) hc2
  have hv_three_ne : ∀ j : ZMod 6, v j ≠ v (j + 3) := by
    intro j heq
    have hne01 : cEdge j ≠ cEdge (j + 1) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) j (he_inj h)
    have hne02 : cEdge j ≠ cEdge (j + 2) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 2) j (he_inj h)
    have hne12 : cEdge (j + 1) ≠ cEdge (j + 2) :=
      fun h => (by decide : ∀ x : ZMod 6, x + 1 ≠ x + 2) j (he_inj h)
    have hs1 : j + 1 + 1 = j + 2 := by ring
    have hs2 : j + 2 + 1 = j + 3 := by ring
    have hc1 := hcycle (j + 1); rw [hs1] at hc1
    have hc2 := hcycle (j + 2); rw [hs2, ← heq] at hc2
    exact not_triangle_of_girth_six G hgirth6 hne01 hne02 hne12 (hcycle j) hc1 hc2
  have hz6_rel : ∀ x y : ZMod 6,
      x ≠ y → y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 ∨ y = x + 3 := by
    decide
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rcases hz6_rel i j hne with rfl | rfl | rfl | rfl | rfl
    · exact hv_adj_ne i hij
    · exact hv_adj_ne j hij.symm
    · exact hv_two_ne i hij
    · exact hv_two_ne j hij.symm
    · exact hv_three_ne i hij
  let C : Finset V := Finset.univ.image v
  let T : Finset V := Finset.univ \ C
  -- Prove `C` is chordless: every edge with both endpoints in `C` is `cEdge j`!
  have hinduced : ∀ e : E, G.src e ∈ C → G.dst e ∈ C → ∃ j : ZMod 6, e = cEdge j := by
    intro e hsC hdC
    by_contra hnot
    push Not at hnot
    rcases Finset.mem_image.mp hsC with ⟨a, _, hsa⟩
    rcases Finset.mem_image.mp hdC with ⟨b, _, hdb⟩
    have hab_ne : a ≠ b := fun h => hcubic.1 e (hsa.symm.trans (h ▸ hdb))
    rcases hz6_rel a b hab_ne with rfl | rfl | rfl | rfl | rfl
    · exact not_two_parallel_of_girth_six G hgirth6 (hnot a).symm (hcycle a)
        (Or.inr ⟨hsa.symm, hdb.symm⟩)
    · exact not_two_parallel_of_girth_six G hgirth6 (hnot b).symm (hcycle b)
        (Or.inl ⟨hsa.symm, hdb.symm⟩)
    · have ha1 : a + 1 + 1 = a + 2 := by ring
      have hc1 := hcycle (a + 1); rw [ha1] at hc1
      have hne01 : cEdge a ≠ cEdge (a + 1) :=
        fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) a (he_inj h)
      exact not_triangle_of_girth_six G hgirth6 hne01 (hnot a).symm (hnot (a + 1)).symm
        (hcycle a) hc1 (Or.inr ⟨hsa.symm, hdb.symm⟩)
    · have hb1 : b + 1 + 1 = b + 2 := by ring
      have hc1 := hcycle (b + 1); rw [hb1] at hc1
      have hne01 : cEdge b ≠ cEdge (b + 1) :=
        fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) b (he_inj h)
      exact not_triangle_of_girth_six G hgirth6 hne01 (hnot b).symm (hnot (b + 1)).symm
        (hcycle b) hc1 (Or.inl ⟨hsa.symm, hdb.symm⟩)
    · have ha1 : a + 1 + 1 = a + 2 := by ring
      have ha2 : a + 2 + 1 = a + 3 := by ring
      have hc1 := hcycle (a + 1); rw [ha1] at hc1
      have hc2 := hcycle (a + 2); rw [ha2] at hc2
      have hne01 : cEdge a ≠ cEdge (a + 1) :=
        fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) a (he_inj h)
      have hne02 : cEdge a ≠ cEdge (a + 2) :=
        fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 2) a (he_inj h)
      have hne12 : cEdge (a + 1) ≠ cEdge (a + 2) :=
        fun h => (by decide : ∀ x : ZMod 6, x + 1 ≠ x + 2) a (he_inj h)
      exact not_fourCycle_of_girth_six G hgirth6
        hne01 hne02 (hnot a).symm hne12 (hnot (a + 1)).symm (hnot (a + 2)).symm
        (hcycle a) hc1 hc2 (Or.inr ⟨hsa.symm, hdb.symm⟩)
  -- At each `v i`, `cEdge i` and `cEdge (i - 1)` are two distinct incident edges; pick the 3rd!
  have hcEdge_inc : ∀ i : ZMod 6,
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
  have hex_spoke : ∀ i : ZMod 6,
      ∃ f : E, incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {f} := by
    intro i
    have hne : cEdge i ≠ cEdge (i - 1) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x - 1) i (he_inj h)
    have hcard1 : (incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (hcEdge_inc i),
        card_incidentEdges_of_isLooplessCubic hcubic (v i), Finset.card_pair hne]
    exact Finset.card_eq_one.mp hcard1
  let spoke : ZMod 6 → E := fun i => Classical.choose (hex_spoke i)
  have hspoke_eq : ∀ i : ZMod 6,
      incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} = {spoke i} :=
    fun i => Classical.choose_spec (hex_spoke i)
  have hspoke_mem : ∀ i : ZMod 6,
      spoke i ∈ incidentEdges G (v i) ∧ spoke i ≠ cEdge i ∧ spoke i ≠ cEdge (i - 1) := by
    intro i
    have hm : spoke i ∈ incidentEdges G (v i) \ {cEdge i, cEdge (i - 1)} :=
      (hspoke_eq i) ▸ Finset.mem_singleton_self _
    rcases Finset.mem_sdiff.mp hm with ⟨hinc, hnot⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hinc, hnot.1, hnot.2⟩
  have hcEdge_inc_iff : ∀ i j : ZMod 6,
      cEdge j ∈ incidentEdges G (v i) ↔ (j = i ∨ j = i - 1) := by
    intro i j
    rw [incidentEdges, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have hiff_idx : (j + 1 = i) ↔ (j = i - 1) :=
      ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
    rcases hcycle j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx, or_comm]
    · rw [hs, hd, hv_inj.eq_iff, hv_inj.eq_iff, hiff_idx]
  have hspoke_ne_cEdge : ∀ i j : ZMod 6, spoke i ≠ cEdge j := by
    intro i j heq
    have hinc := (hspoke_mem i).1
    rw [heq, hcEdge_inc_iff] at hinc
    rcases hinc with hj | hj
    · rw [hj] at heq; exact (hspoke_mem i).2.1 heq
    · rw [hj] at heq; exact (hspoke_mem i).2.2 heq
  let extNbr : ZMod 6 → V := fun i =>
    if G.src (spoke i) = v i then G.dst (spoke i) else G.src (spoke i)
  have hspoke_ep_notMem : ∀ i : ZMod 6,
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
  have hext_adj_ne : ∀ i : ZMod 6, extNbr i ≠ extNbr (i + 1) := by
    intro i heq
    have hne_sp : spoke (i + 1) ≠ spoke i :=
      fun h => ((by decide : ∀ x : ZMod 6, x ≠ x + 1) i).symm (hspoke_inj h)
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
    exact not_triangle_of_girth_six G hgirth6
      (hspoke_ne_cEdge (i + 1) i).symm (hspoke_ne_cEdge i i).symm hne_sp
      (hcycle i) hsp1 hsp0
  have hext_two_ne : ∀ i : ZMod 6, extNbr i ≠ extNbr (i + 2) := by
    intro i heq
    have hne_e01 : cEdge i ≠ cEdge (i + 1) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) i (he_inj h)
    have hne_sp : spoke (i + 2) ≠ spoke i :=
      fun h => ((by decide : ∀ x : ZMod 6, x ≠ x + 2) i).symm (hspoke_inj h)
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
    exact not_fourCycle_of_girth_six G hgirth6
      hne_e01 (hspoke_ne_cEdge (i + 2) i).symm (hspoke_ne_cEdge i i).symm
      (hspoke_ne_cEdge (i + 2) (i + 1)).symm (hspoke_ne_cEdge i (i + 1)).symm hne_sp
      (hcycle i) hc1 hsp2 hsp0
  have hext_three_ne : ∀ i : ZMod 6, extNbr i ≠ extNbr (i + 3) := by
    intro i heq
    have hne01 : cEdge i ≠ cEdge (i + 1) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 1) i (he_inj h)
    have hne02 : cEdge i ≠ cEdge (i + 2) :=
      fun h => (by decide : ∀ x : ZMod 6, x ≠ x + 2) i (he_inj h)
    have hne12 : cEdge (i + 1) ≠ cEdge (i + 2) :=
      fun h => (by decide : ∀ x : ZMod 6, x + 1 ≠ x + 2) i (he_inj h)
    have hne_sp : spoke (i + 3) ≠ spoke i :=
      fun h => ((by decide : ∀ x : ZMod 6, x ≠ x + 3) i).symm (hspoke_inj h)
    have hs1 : i + 1 + 1 = i + 2 := by ring
    have hs2 : i + 2 + 1 = i + 3 := by ring
    have hc1 := hcycle (i + 1); rw [hs1] at hc1
    have hc2 := hcycle (i + 2); rw [hs2] at hc2
    have hsp3 : (G.src (spoke (i + 3)) = v (i + 3) ∧ G.dst (spoke (i + 3)) = extNbr i) ∨
        (G.src (spoke (i + 3)) = extNbr i ∧ G.dst (spoke (i + 3)) = v (i + 3)) := by
      rcases (hspoke_ep_notMem (i + 3)).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, hd.trans heq.symm⟩
      · exact Or.inr ⟨hs.trans heq.symm, hd⟩
    have hsp0 : (G.src (spoke i) = extNbr i ∧ G.dst (spoke i) = v i) ∨
        (G.src (spoke i) = v i ∧ G.dst (spoke i) = extNbr i) := by
      rcases (hspoke_ep_notMem i).1 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inr ⟨hs, hd⟩
      · exact Or.inl ⟨hs, hd⟩
    exact not_fiveCycle_of_girth_six G hgirth6
      hne01 hne02 (hspoke_ne_cEdge (i + 3) i).symm (hspoke_ne_cEdge i i).symm
      hne12 (hspoke_ne_cEdge (i + 3) (i + 1)).symm (hspoke_ne_cEdge i (i + 1)).symm
      (hspoke_ne_cEdge (i + 3) (i + 2)).symm (hspoke_ne_cEdge i (i + 2)).symm hne_sp
      (hcycle i) hc1 hc2 hsp3 hsp0
  have hext_inj : Function.Injective extNbr := by
    intro i j hij
    by_contra hne
    rcases hz6_rel i j hne with rfl | rfl | rfl | rfl | rfl
    · exact hext_adj_ne i hij
    · exact hext_adj_ne j hij.symm
    · exact hext_two_ne i hij
    · exact hext_two_ne j hij.symm
    · exact hext_three_ne i hij
  have htrich : ∀ e : E,
      (G.src e ∈ T ∧ G.dst e ∈ T) ∨
      (∃ j : ZMod 6, e = cEdge j) ∨
      (∃ i : ZMod 6, e = spoke i) := by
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
