import TruthMines.ErdosFaberLovasz.LinearHypergraphsAndDeBruijnErdos

/-!
# Descending-Cardinality Greedy Coloring, Gap-Restricted Spectra, and Complete Two-Graphs

Constructive `n`-edge-coloring engines and closed-form coloring bounds for linear hypergraphs on
`Fin n`:

1. **Minimum-Peeling Descending-Cardinality Engine**: Any linear hypergraph `H` on `Fin n` in which
   every edge `e` meets fewer than `k` other edges of cardinality at least `|e|` admits a proper
   `k`-edge-coloring (`isEdgeColorable_of_descendingDegree_lt`).
2. **Exact Vertex-Packing Floor Bound**: Every edge `e ∈ E(H)` meets at most
   `|e| * ⌊(n - |e|) / (|e| - 1)⌋` edges of cardinality at least `|e|`.
3. **Sánchez-Arroyo Large-Edge Theorem (2008)**: Every linear hypergraph on `Fin n` (`1 ≤ n`) whose
   edges all satisfy `n < |e|²` (`|e| > √n`) is `n`-edge-colorable.
4. **Chang–Lawler Three-Plus Linear Bound (1988)**: Every linear hypergraph on `Fin n` (`3 ≤ n`)
   whose edges all have cardinality at least `3` is `⌊(3n - 7) / 2⌋`-edge-colorable, and hence
   unconditionally `n`-edge-colorable for all `1 ≤ n ≤ 8`.
5. **Wang Partial-Gap-Restricted Theorem (*Engineering* 16 (2024), Theorems 4 & 7) & Alesandroni
   Square-Spectrum Theorem (2021, Theorem 2)**: Under partial small-edge gap `L ≥ 1`, the bound
   `L · d_r(e) + 1 ≤ (L - 1) n + r²` on small edges (`r² ≤ n`) forces `χ'(H) ≤ n`, yielding
   Alesandroni's `r²`-spectrum criterion (`L = 1`) and parity-homogeneous coloring (`L = 2`).
6. **Complete Two-Graph Chromatic Index (`K_n`)**: Explicit modular constructions proving
   `χ'(K_{2t+1}) ≤ 2t + 1` and `χ'(K_{2t}) ≤ 2t - 1` (`t ≥ 1`).
-/

namespace TruthMines.ErdosFaberLovasz

open scoped BigOperators

namespace LinearHypergraph

/-! ## Descending-Cardinality Neighborhoods and Peeling Engine -/

/-- Intersecting neighbors of `e` in `H` whose cardinality is at least `|e|`. -/
def descendingNeighbors {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  H.edges.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty ∧ e.card ≤ f.card)

/-- Descending line-degree: number of intersecting edges `f ≠ e` with `|e| ≤ |f|`. -/
def descendingDegree {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) : ℕ :=
  (H.descendingNeighbors e).card

/-- Equal-cardinality intersecting neighbors of `e` in `H` (`d_r(e)` in Wang 2024). -/
def sameCardNeighbors {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  H.edges.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty ∧ f.card = e.card)

/-- Equal-cardinality line-degree `d_{|e|}(e)`. -/
def sameCardDegree {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) : ℕ :=
  (H.sameCardNeighbors e).card

/-- Strictly larger intersecting neighbors of `e` in `H`. -/
def strictLargerNeighbors {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  H.edges.filter (fun f => (e ∩ f).Nonempty ∧ e.card < f.card)

/-- Strictly larger line-degree of `e` in `H`. -/
def strictLargerDegree {n : ℕ} (H : LinearHypergraph n) (e : Finset (Fin n)) : ℕ :=
  (H.strictLargerNeighbors e).card

theorem descendingDegree_eq_same_add_strict {n : ℕ} (H : LinearHypergraph n)
    (e : Finset (Fin n)) :
    H.descendingDegree e = H.sameCardDegree e + H.strictLargerDegree e := by
  have hunion : H.descendingNeighbors e = H.sameCardNeighbors e ∪ H.strictLargerNeighbors e := by
    ext f
    simp only [descendingNeighbors, sameCardNeighbors, strictLargerNeighbors,
      Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hfH, hne, hinter, hle⟩
      rcases Nat.eq_or_lt_of_le hle with hEq | hLt
      · exact Or.inl ⟨hfH, hne, hinter, hEq.symm⟩
      · exact Or.inr ⟨hfH, hinter, hLt⟩
    · rintro (⟨hfH, hne, hinter, hEq⟩ | ⟨hfH, hinter, hLt⟩)
      · exact ⟨hfH, hne, hinter, by omega⟩
      · exact ⟨hfH, fun hEq => by subst hEq; omega, hinter, Nat.le_of_lt hLt⟩
  have hdisj : Disjoint (H.sameCardNeighbors e) (H.strictLargerNeighbors e) := by
    rw [Finset.disjoint_left]
    intro f hsame hstrict
    simp only [sameCardNeighbors, strictLargerNeighbors, Finset.mem_filter] at hsame hstrict
    omega
  unfold descendingDegree sameCardDegree strictLargerDegree
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- **Descending-Cardinality Greedy Edge-Coloring Theorem**: if `1 ≤ k` and every edge `e ∈ E(H)`
meets strictly fewer than `k` edges of cardinality at least `|e|`, then `H` is `k`-edge-colorable. -/
theorem isEdgeColorable_of_descendingDegree_lt {n k : ℕ} (hk : 1 ≤ k)
    (H : LinearHypergraph n) (hbound : ∀ e ∈ H.edges, H.descendingDegree e < k) :
    H.IsEdgeColorable k := by
  have hsub_col : ∀ m : ℕ, ∀ S : Finset (Finset (Fin n)),
      S.card = m → S ⊆ H.edges → IsEdgeColorableOn S k := by
    intro m
    induction m with
    | zero =>
      intro S hcard _
      have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hEmpty
      exact ⟨fun _ => ⟨0, hk⟩, by simp [IsProperEdgeColoringOn]⟩
    | succ m ih =>
      intro S hcard hSH
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      let cards : Finset ℕ := S.image Finset.card
      have hcardsNe : cards.Nonempty := hSne.image Finset.card
      let minCard : ℕ := cards.min' hcardsNe
      have hminMem : minCard ∈ cards := Finset.min'_mem cards hcardsNe
      rcases Finset.mem_image.mp hminMem with ⟨eMin, heMinS, heMinCard⟩
      have hle_min : ∀ f ∈ S, eMin.card ≤ f.card := by
        intro f hfS
        rw [heMinCard]
        exact Finset.min'_le cards f.card (Finset.mem_image_of_mem Finset.card hfS)
      have heraseCard : (S.erase eMin).card = m := by
        rw [Finset.card_erase_of_mem heMinS, hcard]
        rfl
      have heraseSub : S.erase eMin ⊆ H.edges :=
        Finset.Subset.trans (Finset.erase_subset eMin S) hSH
      rcases ih (S.erase eMin) heraseCard heraseSub with ⟨c, hc⟩
      have hnbrSub : edgeNeighborsIn S eMin ⊆ H.descendingNeighbors eMin := by
        intro f hf
        simp only [edgeNeighborsIn, descendingNeighbors, Finset.mem_filter] at hf ⊢
        exact ⟨hSH hf.1, hf.2.1, hf.2.2, hle_min f hf.1⟩
      let used : Finset (Fin k) := (edgeNeighborsIn S eMin).image c
      have husedLt : used.card < (Finset.univ : Finset (Fin k)).card := by
        calc
          used.card ≤ (edgeNeighborsIn S eMin).card := Finset.card_image_le
          _ ≤ H.descendingDegree eMin := Finset.card_le_card hnbrSub
          _ < k := hbound eMin (hSH heMinS)
          _ = (Finset.univ : Finset (Fin k)).card := by simp
      rcases Finset.exists_mem_notMem_of_card_lt_card husedLt with ⟨colMin, _, hnotUsed⟩
      refine ⟨fun f => if f = eMin then colMin else c f, ?_⟩
      intro u hu v hv huv hinter
      by_cases huEq : u = eMin
      · subst huEq
        have hvNe : v ≠ u := huv.symm
        have hvNbr : v ∈ edgeNeighborsIn S u := Finset.mem_filter.mpr ⟨hv, hvNe, hinter⟩
        simp only [↓reduceIte, hvNe]
        intro hEq
        exact hnotUsed (hEq ▸ Finset.mem_image_of_mem c hvNbr)
      · by_cases hvEq : v = eMin
        · subst hvEq
          have huNbr : u ∈ edgeNeighborsIn S v :=
            Finset.mem_filter.mpr ⟨hu, huEq, by rwa [Finset.inter_comm]⟩
          simp only [huEq, ↓reduceIte]
          intro hEq
          exact hnotUsed (hEq.symm ▸ Finset.mem_image_of_mem c huNbr)
        · simp only [huEq, hvEq, ↓reduceIte]
          exact hc u (Finset.mem_erase.mpr ⟨huEq, hu⟩) v (Finset.mem_erase.mpr ⟨hvEq, hv⟩)
            huv hinter
  exact hsub_col H.edges.card H.edges rfl Finset.Subset.rfl

/-! ## Vertex-Packing Floor Bound, Sánchez-Arroyo, and Chang–Lawler Bounds -/

/-- Sum of exterior sizes `|f| - 1` over all descending neighbors `f` of `e ∈ E(H)` is at most
`|e| * (n - |e|)`. -/
theorem sum_exterior_descendingNeighbors_le {n : ℕ} (H : LinearHypergraph n)
    {e : Finset (Fin n)} (he : e ∈ H.edges) :
    (∑ f ∈ H.descendingNeighbors e, (f.card - 1)) ≤ e.card * (n - e.card) := by
  have hdisj : (e : Set (Fin n)).PairwiseDisjoint
      (fun x => (H.descendingNeighbors e).filter (fun f => x ∈ f)) := by
    intro x hxe y hye hxy
    change Disjoint ((H.descendingNeighbors e).filter (fun f => x ∈ f))
      ((H.descendingNeighbors e).filter (fun f => y ∈ f))
    rw [Finset.disjoint_left]
    intro f hfx hfy
    simp only [descendingNeighbors, Finset.mem_filter] at hfx hfy
    have hsub : ({x, y} : Finset (Fin n)) ⊆ e ∩ f := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨hxe, hfx.2⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_inter.mpr ⟨hye, hfy.2⟩
    have htwo : 2 ≤ (e ∩ f).card := by
      rw [← Finset.card_pair hxy]
      exact Finset.card_le_card hsub
    have hone : (e ∩ f).card ≤ 1 := H.inter_card_le_one e he f hfx.1.1 hfx.1.2.1.symm
    omega
  have hbiUnion : e.biUnion (fun x => (H.descendingNeighbors e).filter (fun f => x ∈ f)) =
      H.descendingNeighbors e := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hf, _⟩
      exact hf
    · intro hf
      have hf' := hf
      simp only [descendingNeighbors, Finset.mem_filter] at hf'
      rcases hf'.2.2.1 with ⟨x, hx⟩
      rw [Finset.mem_inter] at hx
      exact ⟨x, hx.1, hf, hx.2⟩
  calc
    (∑ f ∈ H.descendingNeighbors e, (f.card - 1))
      = ∑ f ∈ e.biUnion (fun x => (H.descendingNeighbors e).filter (fun f => x ∈ f)),
          (f.card - 1) := by rw [hbiUnion]
    _ = ∑ x ∈ e, ∑ f ∈ (H.descendingNeighbors e).filter (fun f => x ∈ f), (f.card - 1) :=
          Finset.sum_biUnion hdisj
    _ ≤ ∑ _x ∈ e, (n - e.card) := by
      refine Finset.sum_le_sum fun x hxe => ?_
      have hsub : (H.descendingNeighbors e).filter (fun f => x ∈ f) ⊆
          H.edges.filter (fun f => f ≠ e ∧ x ∈ f) := by
        intro f hf
        simp only [descendingNeighbors, Finset.mem_filter] at hf ⊢
        exact ⟨hf.1.1, hf.1.2.1, hf.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset hsub)
        (H.exterior_sum_at_vertex_of_edge_le he hxe)
    _ = e.card * (n - e.card) := by simp

/-- **Exact Vertex-Packing Floor Bound**: every edge `e ∈ E(H)` meets at most
`|e| * ((n - |e|) / (|e| - 1))` edges of cardinality at least `|e|`. -/
theorem descendingDegree_le_card_mul_div {n : ℕ} (H : LinearHypergraph n)
    {e : Finset (Fin n)} (he : e ∈ H.edges) :
    H.descendingDegree e ≤ e.card * ((n - e.card) / (e.card - 1)) := by
  have hge2 : 2 ≤ e.card := H.card_ge_two e he
  have hcov : H.descendingNeighbors e ⊆
      e.biUnion (fun x => (H.descendingNeighbors e).filter (fun f => x ∈ f)) := by
    intro f hf
    have hf' := hf
    simp only [descendingNeighbors, Finset.mem_filter] at hf'
    rcases hf'.2.2.1 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact Finset.mem_biUnion.mpr ⟨x, hx.1, Finset.mem_filter.mpr ⟨hf, hx.2⟩⟩
  calc
    H.descendingDegree e
      ≤ (e.biUnion (fun x => (H.descendingNeighbors e).filter (fun f => x ∈ f))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ x ∈ e, ((H.descendingNeighbors e).filter (fun f => x ∈ f)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ e, ((n - e.card) / (e.card - 1)) := by
      refine Finset.sum_le_sum fun x hxe => ?_
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc
        ((H.descendingNeighbors e).filter (fun f => x ∈ f)).card * (e.card - 1)
          = ∑ _f ∈ (H.descendingNeighbors e).filter (fun f => x ∈ f), (e.card - 1) := by simp
        _ ≤ ∑ f ∈ (H.descendingNeighbors e).filter (fun f => x ∈ f), (f.card - 1) := by
          refine Finset.sum_le_sum fun f hf => ?_
          simp only [descendingNeighbors, Finset.mem_filter] at hf
          omega
        _ ≤ ∑ f ∈ H.edges.filter (fun f => f ≠ e ∧ x ∈ f), (f.card - 1) := by
          apply Finset.sum_le_sum_of_subset
          intro f hf
          simp only [descendingNeighbors, Finset.mem_filter] at hf ⊢
          exact ⟨hf.1.1, hf.1.2.1, hf.2⟩
        _ ≤ n - e.card := H.exterior_sum_at_vertex_of_edge_le he hxe
    _ = e.card * ((n - e.card) / (e.card - 1)) := by simp

/-- **Sánchez-Arroyo Large-Edge Theorem (2008)**: every linear hypergraph on `Fin n` (`1 ≤ n`) in
which every edge satisfies `n < |e|²` (`|e| > √n`) is `n`-edge-colorable. -/
theorem isEdgeColorable_of_sq_gt_order {n : ℕ} (hn : 1 ≤ n) (H : LinearHypergraph n)
    (hlarge : ∀ e ∈ H.edges, n < e.card * e.card) :
    H.IsEdgeColorable n := by
  apply H.isEdgeColorable_of_descendingDegree_lt hn
  intro e he
  have hge2 : 2 ≤ e.card := H.card_ge_two e he
  have hle_n : e.card ≤ n := by
    calc
      e.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ e)
      _ = n := by simp
  have hsq : n < e.card * e.card := hlarge e he
  set r := e.card
  set q := (n - r) / (r - 1)
  have hq_mul : q * (r - 1) ≤ n - r := Nat.div_mul_le_self (n - r) (r - 1)
  let m := r - 1
  let rem := n - r
  have hr_eq : r = m + 1 := by omega
  have hn_eq : n = m + 1 + rem := by omega
  have hq_lt_r : q < r := by
    change (n - r) / (r - 1) < r
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hrem_eq : n - r = rem := rfl
    have hm_eq : r - 1 = m := rfl
    nlinarith
  have hprod_lt : r * q < n := by
    have hqm : q * m ≤ rem := hq_mul
    nlinarith
  exact Nat.lt_of_le_of_lt (H.descendingDegree_le_card_mul_div he) hprod_lt

/-- **Chang–Lawler Three-Plus Linear Upper Bound (1988)**: every linear hypergraph on `Fin n`
(`3 ≤ n`) whose edges all have cardinality at least `3` admits a proper
`((3 * n - 7) / 2)`-edge-coloring. -/
theorem isEdgeColorable_threePlus_linear_bound {n : ℕ} (hn : 3 ≤ n)
    (H : LinearHypergraph n) (hthree : ∀ e ∈ H.edges, 3 ≤ e.card) :
    H.IsEdgeColorable ((3 * n - 7) / 2) := by
  apply H.isEdgeColorable_of_descendingDegree_lt (by omega)
  intro e he
  have hr3 : 3 ≤ e.card := hthree e he
  have hrn : e.card ≤ n := by
    calc
      e.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ e)
      _ = n := by simp
  have hmul : H.descendingDegree e * (e.card - 1) ≤ e.card * (n - e.card) := by
    calc
      H.descendingDegree e * (e.card - 1)
        = ∑ _f ∈ H.descendingNeighbors e, (e.card - 1) := by simp [descendingDegree]
      _ ≤ ∑ f ∈ H.descendingNeighbors e, (f.card - 1) := by
        refine Finset.sum_le_sum fun f hf => ?_
        simp only [descendingNeighbors, Finset.mem_filter] at hf
        omega
      _ ≤ e.card * (n - e.card) := H.sum_exterior_descendingNeighbors_le he
  have htwo_deg : 2 * H.descendingDegree e ≤ 3 * n - 9 := by
    let a := e.card - 3
    let b := n - e.card
    have hb_def : n - e.card = b := rfl
    have hr_eq : e.card = a + 3 := by omega
    have hr1_eq : e.card - 1 = a + 2 := by omega
    have h3n_eq : 3 * n - 9 = 3 * a + 3 * b := by omega
    have hkey : 2 * (e.card * (n - e.card)) ≤ (e.card - 1) * (3 * n - 9) := by
      nlinarith
    have h2 : (2 * H.descendingDegree e) * (e.card - 1) ≤ (3 * n - 9) * (e.card - 1) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  omega

/-- Every linear hypergraph on `Fin n` (`1 ≤ n ≤ 8`) whose edges all have cardinality at least `3`
is unconditionally `n`-edge-colorable. -/
theorem isEdgeColorable_threePlus_up_to_eight {n : ℕ} (hn1 : 1 ≤ n) (hn8 : n ≤ 8)
    (H : LinearHypergraph n) (hthree : ∀ e ∈ H.edges, 3 ≤ e.card) :
    H.IsEdgeColorable n := by
  by_cases hn2 : n ≤ 2
  · have hemp : H.edges = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      have hr3 : 3 ≤ e.card := hthree e he
      have hrn : e.card ≤ n := by
        calc
          e.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ e)
          _ = n := by simp
      omega
    exact ⟨fun _ => ⟨0, hn1⟩, by simp [IsProperEdgeColoringOn, hemp]⟩
  · have hn3 : 3 ≤ n := by omega
    exact H.isEdgeColorable_mono (H.isEdgeColorable_threePlus_linear_bound hn3 hthree) (by omega)

/-! ## Gap-Restricted, Square-Spectrum, and Parity-Homogeneous Hypergraphs -/

/-- A linear hypergraph `H` on `Fin n` has **partial small-edge gap `L`** (`1 ≤ L`, Wang 2024) if
whenever an edge `e` satisfies `|e|² ≤ n` and `f` is a strictly larger edge of `H`, we have
`|e| + L ≤ |f|`. -/
def HasPartialEdgeGap {n : ℕ} (H : LinearHypergraph n) (L : ℕ) : Prop :=
  1 ≤ L ∧
    ∀ e ∈ H.edges, ∀ f ∈ H.edges, e.card * e.card ≤ n → e.card < f.card → e.card + L ≤ f.card

/-- Every linear hypergraph trivially satisfies partial small-edge gap `L = 1`. -/
theorem hasPartialEdgeGap_one {n : ℕ} (H : LinearHypergraph n) :
    H.HasPartialEdgeGap 1 := by
  refine ⟨le_rfl, ?_⟩
  intro e _ f _ _ hlt
  omega

/-- Every parity-homogeneous linear hypergraph (all edge cardinalities congruent modulo `2`)
satisfies partial small-edge gap `L = 2`. -/
theorem hasPartialEdgeGap_two_of_sameParity {n : ℕ} (H : LinearHypergraph n)
    (hpar : ∀ e ∈ H.edges, ∀ f ∈ H.edges, e.card % 2 = f.card % 2) :
    H.HasPartialEdgeGap 2 := by
  refine ⟨by decide, ?_⟩
  intro e he f hf _ hlt
  have hp := hpar e he f hf
  omega

/-- **Wang Partial-Gap-Restricted Theorem (*Engineering* 16 (2024), Theorems 4 & 7)**: if `1 ≤ n`,
`H` has partial small-edge gap `L ≥ 1`, and every small edge `e ∈ E(H)` (`|e|² ≤ n`) satisfies
`L * d_{|e|}(e) + 1 ≤ (L - 1) * n + |e|²`, then `H` is `n`-edge-colorable. -/
theorem isEdgeColorable_of_partialGapRestricted {n L : ℕ} (hn : 1 ≤ n)
    (H : LinearHypergraph n) (hgap : H.HasPartialEdgeGap L)
    (hbound : ∀ e ∈ H.edges, e.card * e.card ≤ n →
      L * H.sameCardDegree e + 1 ≤ (L - 1) * n + e.card * e.card) :
    H.IsEdgeColorable n := by
  apply H.isEdgeColorable_of_descendingDegree_lt hn
  intro e he
  have hr2 : 2 ≤ e.card := H.card_ge_two e he
  have hrn : e.card ≤ n := by
    calc
      e.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ e)
      _ = n := by simp
  by_cases hsmall : e.card * e.card ≤ n
  · have hL1 : 1 ≤ L := hgap.1
    have hunion : H.descendingNeighbors e = H.sameCardNeighbors e ∪ H.strictLargerNeighbors e := by
      ext f
      simp only [descendingNeighbors, sameCardNeighbors, strictLargerNeighbors,
        Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hfH, hne, hinter, hle⟩
        rcases Nat.eq_or_lt_of_le hle with hEq | hLt
        · exact Or.inl ⟨hfH, hne, hinter, hEq.symm⟩
        · exact Or.inr ⟨hfH, hinter, hLt⟩
      · rintro (⟨hfH, hne, hinter, hEq⟩ | ⟨hfH, hinter, hLt⟩)
        · exact ⟨hfH, hne, hinter, by omega⟩
        · exact ⟨hfH, fun hEq => by subst hEq; omega, hinter, Nat.le_of_lt hLt⟩
    have hdisj : Disjoint (H.sameCardNeighbors e) (H.strictLargerNeighbors e) := by
      rw [Finset.disjoint_left]
      intro f hsame hstrict
      simp only [sameCardNeighbors, strictLargerNeighbors, Finset.mem_filter] at hsame hstrict
      omega
    have hsum_ext :
        (e.card - 1) * H.sameCardDegree e + (e.card + L - 1) * H.strictLargerDegree e ≤
          e.card * (n - e.card) := by
      have hsame_sum :
          (e.card - 1) * H.sameCardDegree e ≤
            ∑ f ∈ H.sameCardNeighbors e, (f.card - 1) := by
        calc
          (e.card - 1) * H.sameCardDegree e
            = ∑ _f ∈ H.sameCardNeighbors e, (e.card - 1) := by
                simp [sameCardDegree, Nat.mul_comm]
          _ ≤ ∑ f ∈ H.sameCardNeighbors e, (f.card - 1) := by
            refine Finset.sum_le_sum fun f hf => ?_
            simp only [sameCardNeighbors, Finset.mem_filter] at hf
            omega
      have hstrict_sum :
          (e.card + L - 1) * H.strictLargerDegree e ≤
            ∑ f ∈ H.strictLargerNeighbors e, (f.card - 1) := by
        calc
          (e.card + L - 1) * H.strictLargerDegree e
            = ∑ _f ∈ H.strictLargerNeighbors e, (e.card + L - 1) := by
                simp [strictLargerDegree, Nat.mul_comm]
          _ ≤ ∑ f ∈ H.strictLargerNeighbors e, (f.card - 1) := by
            refine Finset.sum_le_sum fun f hf => ?_
            simp only [strictLargerNeighbors, Finset.mem_filter] at hf
            have hstep := hgap.2 e he f hf.1 hsmall hf.2.2
            omega
      calc
        (e.card - 1) * H.sameCardDegree e + (e.card + L - 1) * H.strictLargerDegree e
          ≤ (∑ f ∈ H.sameCardNeighbors e, (f.card - 1)) +
              (∑ f ∈ H.strictLargerNeighbors e, (f.card - 1)) :=
            Nat.add_le_add hsame_sum hstrict_sum
        _ = ∑ f ∈ H.descendingNeighbors e, (f.card - 1) := by
            rw [hunion, Finset.sum_union hdisj]
        _ ≤ e.card * (n - e.card) := H.sum_exterior_descendingNeighbors_le he
    have hdeg_split := H.descendingDegree_eq_same_add_strict e
    have hb := hbound e he hsmall
    let r1 := e.card - 1
    let rem := n - e.card
    let l1 := L - 1
    have hr1_def : e.card - 1 = r1 := rfl
    have hrem_def : n - e.card = rem := rfl
    have hl1_def : L - 1 = l1 := rfl
    have hr_eq : e.card = r1 + 1 := by omega
    have hn_eq : n = r1 + 1 + rem := by omega
    have hL_eq : L = l1 + 1 := by omega
    have hrl_eq : e.card + L - 1 = r1 + l1 + 1 := by omega
    have hmul_lt : (e.card + L - 1) * H.descendingDegree e < (e.card + L - 1) * n := by
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  · have hlarge : n < e.card * e.card := by omega
    let m := e.card - 1
    let rem := n - e.card
    let q := (n - e.card) / (e.card - 1)
    have hm_def : e.card - 1 = m := rfl
    have hrem_def : n - e.card = rem := rfl
    have hq_mul : q * m ≤ rem := Nat.div_mul_le_self (n - e.card) (e.card - 1)
    have hr_eq : e.card = m + 1 := by omega
    have hn_eq : n = m + 1 + rem := by omega
    have hq_lt_r : q < e.card := by
      change (n - e.card) / (e.card - 1) < e.card
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    have hprod_lt : e.card * q < n := by nlinarith
    exact Nat.lt_of_le_of_lt (H.descendingDegree_le_card_mul_div he) hprod_lt

/-- **Alesandroni Equal-Size Degree Bound (2021)**: if `1 ≤ n` and every small edge `e ∈ E(H)`
(`|e|² ≤ n`) meets fewer than `|e|²` other edges of the same cardinality (`d_{|e|}(e) < |e|²`),
then `H` is `n`-edge-colorable. -/
theorem isEdgeColorable_of_sameCardDegree_lt_sq {n : ℕ} (hn : 1 ≤ n)
    (H : LinearHypergraph n)
    (hbound : ∀ e ∈ H.edges, e.card * e.card ≤ n → H.sameCardDegree e < e.card * e.card) :
    H.IsEdgeColorable n := by
  apply H.isEdgeColorable_of_partialGapRestricted hn H.hasPartialEdgeGap_one
  intro e he hsmall
  have hlt := hbound e he hsmall
  omega

/-- **Alesandroni Square-Bounded Spectrum Theorem (2021, Theorem 2)**: if `1 ≤ n` and for every
`r` with `2 ≤ r` and `r² ≤ n`, `H` contains at most `r²` edges of cardinality `r`, then `H` is
`n`-edge-colorable. -/
theorem isEdgeColorable_of_smallEdgeSpectrum_le_sq {n : ℕ} (hn : 1 ≤ n)
    (H : LinearHypergraph n)
    (hspec : ∀ r : ℕ, 2 ≤ r → r * r ≤ n →
      (H.edges.filter (fun f => f.card = r)).card ≤ r * r) :
    H.IsEdgeColorable n := by
  apply H.isEdgeColorable_of_sameCardDegree_lt_sq hn
  intro e he hsmall
  have hr2 : 2 ≤ e.card := H.card_ge_two e he
  have hsub : H.sameCardNeighbors e ⊆ (H.edges.filter (fun f => f.card = e.card)).erase e := by
    intro f hf
    simp only [sameCardNeighbors, Finset.mem_filter, Finset.mem_erase] at hf ⊢
    exact ⟨hf.2.1, hf.1, hf.2.2.2⟩
  have heMem : e ∈ H.edges.filter (fun f => f.card = e.card) :=
    Finset.mem_filter.mpr ⟨he, rfl⟩
  have hcardErase :
      ((H.edges.filter (fun f => f.card = e.card)).erase e).card <
        (H.edges.filter (fun f => f.card = e.card)).card := by
    rw [Finset.card_erase_of_mem heMem]
    have hpos : 0 < (H.edges.filter (fun f => f.card = e.card)).card :=
      Finset.card_pos.mpr ⟨e, heMem⟩
    omega
  exact Nat.lt_of_le_of_lt
    (Finset.card_le_card hsub)
    (Nat.lt_of_lt_of_le hcardErase (hspec e.card hr2 hsmall))

/-- **Parity-Homogeneous Gap-Two Theorem (Wang 2024)**: if `1 ≤ n`, all edges of `H` have the same
cardinality parity, and every small edge (`|e|² ≤ n`) satisfies `2 * d_{|e|}(e) < n + |e|²`, then
`H` is `n`-edge-colorable. -/
theorem isEdgeColorable_of_sameParityEdges {n : ℕ} (hn : 1 ≤ n)
    (H : LinearHypergraph n)
    (hpar : ∀ e ∈ H.edges, ∀ f ∈ H.edges, e.card % 2 = f.card % 2)
    (hbound : ∀ e ∈ H.edges, e.card * e.card ≤ n →
      2 * H.sameCardDegree e < n + e.card * e.card) :
    H.IsEdgeColorable n := by
  apply H.isEdgeColorable_of_partialGapRestricted hn (H.hasPartialEdgeGap_two_of_sameParity hpar)
  intro e he hsmall
  have hlt := hbound e he hsmall
  omega

end LinearHypergraph

/-! ## Complete Two-Graphs `K_n` and Exact Modular Edge-Colorings -/

/-- The **complete two-graph** `K_n` viewed as a `2`-uniform linear space on `Fin n`. -/
def completeTwoGraph (n : ℕ) : LinearHypergraph n where
  edges := (Finset.univ : Finset (Fin n)).powersetCard 2
  card_ge_two := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    omega
  inter_card_le_one := by
    intro e he f hf hef
    rw [Finset.mem_powersetCard] at he hf
    by_contra hgt
    have hge2 : 2 ≤ (e ∩ f).card := by omega
    have hEqL : e ∩ f = e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he.2]; exact hge2)
    have hEqR : e ∩ f = f :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hf.2]; exact hge2)
    exact hef (hEqL.symm.trans hEqR)

theorem completeTwoGraph_isLinearSpace (n : ℕ) : (completeTwoGraph n).IsLinearSpace := by
  intro x y hxy
  refine ⟨{x, y}, ?_, Finset.mem_insert_self x {y},
    Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
  simp [completeTwoGraph, Finset.mem_powersetCard, Finset.card_pair hxy]

/-- Every odd complete two-graph `K_{2t+1}` is `(2t + 1)`-edge-colorable via vertex-sum coloring
modulo `2t + 1`. -/
theorem completeTwoGraph_odd_isEdgeColorable (t : ℕ) :
    (completeTwoGraph (2 * t + 1)).IsEdgeColorable (2 * t + 1) := by
  let n := 2 * t + 1
  have hn : 0 < n := by omega
  refine ⟨fun e => ⟨(∑ x ∈ e, x.val) % n, Nat.mod_lt _ hn⟩, ?_⟩
  intro e he f hf hef hinter
  simp only [completeTwoGraph, Finset.mem_powersetCard] at he hf
  rcases hinter with ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  have herase_e : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx.1, he.2]
  have herase_f : (f.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx.2, hf.2]
  rcases Finset.card_eq_one.mp herase_e with ⟨y, hy⟩
  rcases Finset.card_eq_one.mp herase_f with ⟨z, hz⟩
  have hy_ne_x : y ≠ x := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
  have hz_ne_x : z ≠ x := Finset.ne_of_mem_erase (hz ▸ Finset.mem_singleton_self z)
  have he_eq : e = {x, y} := by rw [← Finset.insert_erase hx.1, hy]
  have hf_eq : f = {x, z} := by rw [← Finset.insert_erase hx.2, hz]
  have hy_ne_z : y ≠ z := fun hEq => hef (by rw [he_eq, hf_eq, hEq])
  have hsum_e : (∑ v ∈ e, v.val) = x.val + y.val := by
    rw [he_eq, Finset.sum_pair hy_ne_x.symm]
  have hsum_f : (∑ v ∈ f, v.val) = x.val + z.val := by
    rw [hf_eq, Finset.sum_pair hz_ne_x.symm]
  intro hEq
  have hv := congrArg Fin.val hEq
  dsimp at hv
  rw [hsum_e, hsum_f] at hv
  have hyv : y.val ≠ z.val := fun h => hy_ne_z (Fin.ext h)
  have hylt : y.val < n := y.isLt
  have hzlt : z.val < n := z.isLt
  have hmod : (x.val + y.val) % n ≠ (x.val + z.val) % n := by
    intro hmodEq
    by_cases hlt : y.val < z.val
    · have hdiff : (x.val + z.val) - (x.val + y.val) = z.val - y.val := by omega
      have hdiv : n ∣ (x.val + z.val) - (x.val + y.val) := by
        have h1 := Nat.div_add_mod (x.val + y.val) n
        have h2 := Nat.div_add_mod (x.val + z.val) n
        refine ⟨(x.val + z.val) / n - (x.val + y.val) / n, ?_⟩
        have hle_div : (x.val + y.val) / n ≤ (x.val + z.val) / n :=
          Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hdiff] at hdiv
      have hpos : 0 < z.val - y.val := by omega
      have hge_n : n ≤ z.val - y.val := Nat.le_of_dvd hpos hdiv
      omega
    · have hgt : z.val < y.val := by omega
      have hdiff : (x.val + y.val) - (x.val + z.val) = y.val - z.val := by omega
      have hdiv : n ∣ (x.val + y.val) - (x.val + z.val) := by
        have h1 := Nat.div_add_mod (x.val + y.val) n
        have h2 := Nat.div_add_mod (x.val + z.val) n
        refine ⟨(x.val + y.val) / n - (x.val + z.val) / n, ?_⟩
        have hle_div : (x.val + z.val) / n ≤ (x.val + y.val) / n :=
          Nat.div_le_div_right (by omega)
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hdiff] at hdiv
      have hpos : 0 < y.val - z.val := by omega
      have hge_n : n ≤ y.val - z.val := Nat.le_of_dvd hpos hdiv
      omega
  exact hmod hv

/-- Every even complete two-graph `K_{2t}` (`1 ≤ t`) is `(2t - 1)`-edge-colorable via the classical
polygon-and-apex modular construction modulo `2t - 1`. -/
theorem completeTwoGraph_even_isEdgeColorable_pred {t : ℕ} (ht : 1 ≤ t) :
    (completeTwoGraph (2 * t)).IsEdgeColorable (2 * t - 1) := by
  let m := 2 * t - 1
  have hm_pos : 0 < m := by omega
  let col : Finset (Fin (2 * t)) → Fin m := fun e =>
    if hne : e.Nonempty then
      let u := e.min' hne
      let v := e.max' hne
      if v.val = m then ⟨(2 * u.val) % m, Nat.mod_lt _ hm_pos⟩
      else ⟨(u.val + v.val) % m, Nat.mod_lt _ hm_pos⟩
    else ⟨0, hm_pos⟩
  have hpair_min_max : ∀ {a b : Fin (2 * t)}, a < b →
      ({a, b} : Finset (Fin (2 * t))).min' (by simp) = a ∧
      ({a, b} : Finset (Fin (2 * t))).max' (by simp) = b := by
    intro a b hab
    constructor
    · apply le_antisymm
      · exact Finset.min'_le _ a (by simp)
      · apply Finset.le_min'
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hz']
          exact le_of_lt hab
    · apply le_antisymm
      · apply Finset.max'_le
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact le_of_lt hab
        · rw [Finset.mem_singleton.mp hz']
      · exact Finset.le_max' _ b (by simp)
  have hmod_cancel : ∀ {s x y : ℕ}, x < m → y < m → x ≠ y → (s + x) % m ≠ (s + y) % m := by
    intro s x y hxm hym hxy hEq
    have h1 := Nat.div_add_mod (s + x) m
    have h2 := Nat.div_add_mod (s + y) m
    by_cases hlt : x < y
    · have hq_le : (s + x) / m ≤ (s + y) / m := Nat.div_le_div_right (by omega)
      have hq_lt : (s + y) / m < (s + x) / m + 1 := by
        by_contra hge
        have : m * ((s + x) / m + 1) ≤ m * ((s + y) / m) := Nat.mul_le_mul_left m (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have hq_eq : (s + y) / m = (s + x) / m := by omega
      rw [hq_eq] at h2
      omega
    · have hgt : y < x := by omega
      have hq_le : (s + y) / m ≤ (s + x) / m := Nat.div_le_div_right (by omega)
      have hq_lt : (s + x) / m < (s + y) / m + 1 := by
        by_contra hge
        have : m * ((s + y) / m + 1) ≤ m * ((s + x) / m) := Nat.mul_le_mul_left m (by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have hq_eq : (s + x) / m = (s + y) / m := by omega
      rw [hq_eq] at h1
      omega
  have hdouble_inj : ∀ {x y : ℕ}, x < m → y < m → x ≠ y → (2 * x) % m ≠ (2 * y) % m := by
    intro x y hxm hym hxy hEq
    have hx_div : (2 * x) / m ≤ 1 := by
      have : 2 * x < 2 * m := by omega
      have h1 := Nat.div_add_mod (2 * x) m
      by_contra hgt
      have : m * 2 ≤ m * ((2 * x) / m) := Nat.mul_le_mul_left m (by omega)
      omega
    have hy_div : (2 * y) / m ≤ 1 := by
      have : 2 * y < 2 * m := by omega
      have h1 := Nat.div_add_mod (2 * y) m
      by_contra hgt
      have : m * 2 ≤ m * ((2 * y) / m) := Nat.mul_le_mul_left m (by omega)
      omega
    have h1 := Nat.div_add_mod (2 * x) m
    have h2 := Nat.div_add_mod (2 * y) m
    have hm_odd : m = 2 * t - 1 := rfl
    by_cases hqx : (2 * x) / m = 0 <;> by_cases hqy : (2 * y) / m = 0
    · rw [hqx, Nat.mul_zero] at h1
      rw [hqy, Nat.mul_zero] at h2
      omega
    · have hqy1 : (2 * y) / m = 1 := le_antisymm hy_div (Nat.pos_of_ne_zero hqy)
      rw [hqx, Nat.mul_zero] at h1
      rw [hqy1, Nat.mul_one] at h2
      omega
    · have hqx1 : (2 * x) / m = 1 := le_antisymm hx_div (Nat.pos_of_ne_zero hqx)
      rw [hqx1, Nat.mul_one] at h1
      rw [hqy, Nat.mul_zero] at h2
      omega
    · have hqx1 : (2 * x) / m = 1 := le_antisymm hx_div (Nat.pos_of_ne_zero hqx)
      have hqy1 : (2 * y) / m = 1 := le_antisymm hy_div (Nat.pos_of_ne_zero hqy)
      rw [hqx1, Nat.mul_one] at h1
      rw [hqy1, Nat.mul_one] at h2
      omega
  refine ⟨col, ?_⟩
  intro e he f hf hef hinter
  simp only [completeTwoGraph, Finset.mem_powersetCard] at he hf
  rcases Finset.card_eq_two.mp he.2 with ⟨a0, b0, hab0, rfl⟩
  rcases Finset.card_eq_two.mp hf.2 with ⟨c0, d0, hcd0, rfl⟩
  have hcanon : ∀ (x y : Fin (2 * t)), x ≠ y →
      ∃ u v : Fin (2 * t), u < v ∧ ({x, y} : Finset (Fin (2 * t))) = {u, v} := by
    intro x y hxy
    rcases lt_trichotomy x y with hlt | hEq | hgt
    · exact ⟨x, y, hlt, rfl⟩
    · exact False.elim (hxy hEq)
    · exact ⟨y, x, hgt, Finset.pair_comm x y⟩
  rcases hcanon a0 b0 hab0 with ⟨u1, v1, huv1, hePair⟩
  rcases hcanon c0 d0 hcd0 with ⟨u2, v2, huv2, hfPair⟩
  rw [hePair] at hef hinter ⊢
  rw [hfPair] at hef hinter ⊢
  have hmm1 := hpair_min_max huv1
  have hmm2 := hpair_min_max huv2
  have hne1 : ({u1, v1} : Finset (Fin (2 * t))).Nonempty := by simp
  have hne2 : ({u2, v2} : Finset (Fin (2 * t))).Nonempty := by simp
  have hcol1 : col {u1, v1} =
      if v1.val = m then ⟨(2 * u1.val) % m, Nat.mod_lt _ hm_pos⟩
      else ⟨(u1.val + v1.val) % m, Nat.mod_lt _ hm_pos⟩ := by
    simp only [col, hne1, ↓reduceDIte, hmm1.1, hmm1.2]
  have hcol2 : col {u2, v2} =
      if v2.val = m then ⟨(2 * u2.val) % m, Nat.mod_lt _ hm_pos⟩
      else ⟨(u2.val + v2.val) % m, Nat.mod_lt _ hm_pos⟩ := by
    simp only [col, hne2, ↓reduceDIte, hmm2.1, hmm2.2]
  rw [hcol1, hcol2]
  have hu1_lt_m : u1.val < m := by
    have : u1.val < v1.val := huv1
    have : v1.val < 2 * t := v1.isLt
    omega
  have hu2_lt_m : u2.val < m := by
    have : u2.val < v2.val := huv2
    have : v2.val < 2 * t := v2.isLt
    omega
  rcases hinter with ⟨w, hw⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
  by_cases hv1m : v1.val = m <;> by_cases hv2m : v2.val = m
  · simp only [hv1m, hv2m, ↓reduceIte]
    have hu_ne : u1.val ≠ u2.val := by
      intro huEq
      apply hef
      rw [Fin.ext huEq, Fin.ext (hv1m.trans hv2m.symm)]
    intro hEq
    exact hdouble_inj hu1_lt_m hu2_lt_m hu_ne (congrArg Fin.val hEq)
  · simp only [hv1m, hv2m, ↓reduceIte]
    have hv2_lt_m : v2.val < m := by have := v2.isLt; omega
    have hw_ne_v1 : w ≠ v1 := by
      intro hEq
      subst hEq
      rcases hw.2 with hEq2 | hEq2
      · have := congrArg Fin.val hEq2; omega
      · have := congrArg Fin.val hEq2; omega
    have hw_eq_u1 : w = u1 := hw.1.resolve_right hw_ne_v1
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp at hval
    rcases hw.2 with hEq2 | hEq2
    · have hu_eq : u1.val = u2.val := congrArg Fin.val (hw_eq_u1.symm.trans hEq2)
      have hne_uv : u2.val ≠ v2.val := by have : u2.val < v2.val := huv2; omega
      rw [Nat.two_mul, hu_eq] at hval
      exact hmod_cancel hu2_lt_m hv2_lt_m hne_uv hval
    · have hu_eq : u1.val = v2.val := congrArg Fin.val (hw_eq_u1.symm.trans hEq2)
      have hne_vu : v2.val ≠ u2.val := by have : u2.val < v2.val := huv2; omega
      rw [Nat.two_mul, hu_eq, Nat.add_comm u2.val v2.val] at hval
      exact hmod_cancel hv2_lt_m hu2_lt_m hne_vu hval
  · simp only [hv1m, hv2m, ↓reduceIte]
    have hv1_lt_m : v1.val < m := by have := v1.isLt; omega
    have hw_ne_v2 : w ≠ v2 := by
      intro hEq
      subst hEq
      rcases hw.1 with hEq1 | hEq1
      · have := congrArg Fin.val hEq1; omega
      · have := congrArg Fin.val hEq1; omega
    have hw_eq_u2 : w = u2 := hw.2.resolve_right hw_ne_v2
    intro hEq
    have hval := (congrArg Fin.val hEq).symm
    dsimp at hval
    rcases hw.1 with hEq1 | hEq1
    · have hu_eq : u2.val = u1.val := congrArg Fin.val (hw_eq_u2.symm.trans hEq1)
      have hne_uv : u1.val ≠ v1.val := by have : u1.val < v1.val := huv1; omega
      rw [Nat.two_mul, hu_eq] at hval
      exact hmod_cancel hu1_lt_m hv1_lt_m hne_uv hval
    · have hu_eq : u2.val = v1.val := congrArg Fin.val (hw_eq_u2.symm.trans hEq1)
      have hne_vu : v1.val ≠ u1.val := by have : u1.val < v1.val := huv1; omega
      rw [Nat.two_mul, hu_eq, Nat.add_comm u1.val v1.val] at hval
      exact hmod_cancel hv1_lt_m hu1_lt_m hne_vu hval
  · simp only [hv1m, hv2m, ↓reduceIte]
    have hv1_lt_m : v1.val < m := by have := v1.isLt; omega
    have hv2_lt_m : v2.val < m := by have := v2.isLt; omega
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp at hval
    rcases hw.1 with hw1 | hw1 <;> rcases hw.2 with hw2 | hw2
    · have h12 : u1 = u2 := hw1.symm.trans hw2
      have hu_val : u1.val = u2.val := congrArg Fin.val h12
      have hne_v : v1.val ≠ v2.val := fun hvEq => hef (by rw [h12, Fin.ext hvEq])
      rw [hu_val] at hval
      exact hmod_cancel hv1_lt_m hv2_lt_m hne_v hval
    · have h12 : u1.val = v2.val := congrArg Fin.val (hw1.symm.trans hw2)
      have hne_vu : v1.val ≠ u2.val := by
        have : u2.val < v2.val := huv2
        have : u1.val < v1.val := huv1
        omega
      rw [h12, Nat.add_comm u2.val v2.val] at hval
      exact hmod_cancel hv1_lt_m hu2_lt_m hne_vu hval
    · have h12 : v1.val = u2.val := congrArg Fin.val (hw1.symm.trans hw2)
      have hne_uv : u1.val ≠ v2.val := by
        have : u1.val < v1.val := huv1
        have : u2.val < v2.val := huv2
        omega
      rw [h12, Nat.add_comm u1.val u2.val] at hval
      exact hmod_cancel hu1_lt_m hv2_lt_m hne_uv hval
    · have h12 : v1 = v2 := hw1.symm.trans hw2
      have hv_val : v1.val = v2.val := congrArg Fin.val h12
      have hne_u : u1.val ≠ u2.val := fun huEq => hef (by rw [Fin.ext huEq, h12])
      rw [hv_val, Nat.add_comm u1.val v2.val, Nat.add_comm u2.val v2.val] at hval
      exact hmod_cancel hu1_lt_m hu2_lt_m hne_u hval

end TruthMines.ErdosFaberLovasz
