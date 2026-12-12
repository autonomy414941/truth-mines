import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `C₄`-Free Neighborhood Structure, Minimum Order, and `2`-Degenerate Edge Bounds

Foundational pure-kernel infrastructure for the Erdős–Gyárfás Power-of-Two Cycle Conjecture
(Erdős Problem #64, 1995):

1. `hasFourCycle_imp_hasPowerOfTwoCycle`: constructs an explicit `SimpleGraph.Walk.IsCycle` of
   length `4 = 2 ^ 2` from any `4`-cycle witness.
2. `cFourFree_card_four_edges_le_four` and `cFourFree_card_six_edges_le_seven`: proves the exact
   Turán bounds `ex(4, C₄) ≤ 4` and `ex(6, C₄) ≤ 7` via neighborhood-matching and distance-two
   injection estimates.
3. `cFourFree_twoDegenerate_edges_le_two_mul_sub_four` and
   `cFourFree_twoDegenerate_edges_le_two_mul_sub_five`: peels `2`-degeneracy down to `4` and `6`
   vertices to prove `|E(G)| ≤ 2 |V(G)| - 4` for `|V(G)| ≥ 4` and `|E(G)| ≤ 2 |V(G)| - 5` for
   `|V(G)| ≥ 6`, strictly sharpening the generic `2`-degenerate bound `2 |V(G)| - 3` used in
   Ducoffe and Dumitru (`arXiv:2609.28594`, Lemma 3.6 and Theorem 3.3).
4. `cFourFree_minDegree_three_card_ge_ten`: proves unconditionally that every nonempty `C₄`-free
   finite simple graph with minimum degree at least `3` has at least `10` vertices.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

section Definitions

variable {V : Type*}

/-- A simple graph `G` contains a cycle whose length is a power of two (`2 ^ k` with `k ≥ 2`). -/
def HasPowerOfTwoCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (w : G.Walk v v) (k : ℕ), w.IsCycle ∧ 2 ≤ k ∧ w.length = 2 ^ k

/-- Elementary `4`-cycle witness in `G`: four vertices `a, b, c, d` with `a ≠ c`, `b ≠ d`,
and edges `a ~ b ~ c ~ d ~ a`. -/
def HasFourCycle (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- A finite simple graph `G` is `2`-degenerate if every nonempty vertex subset `S` contains a
vertex with at most `2` neighbors inside `S`. -/
def IsTwoDegenerate [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2

/-- Induced degree of `v` inside a finite vertex set `S`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Sum of induced degrees inside `S` (equal to twice the number of induced edges in `S`). -/
def twiceEdgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

end Definitions

/-! ## Explicit `Walk.IsCycle` bridge for `4`-cycles -/

theorem hasFourCycle_imp_hasPowerOfTwoCycle {V : Type*} {G : SimpleGraph V}
    (h : HasFourCycle G) : HasPowerOfTwoCycle G := by
  rcases h with ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hne_da : d ≠ a := G.ne_of_adj hda
  let w : G.Walk a a :=
    SimpleGraph.Walk.cons hab
      (SimpleGraph.Walk.cons hbc
        (SimpleGraph.Walk.cons hcd
          (SimpleGraph.Walk.cons hda SimpleGraph.Walk.nil)))
  refine ⟨a, w, 2, ?_, le_rfl, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp [w], ?_⟩
  · simp only [w, SimpleGraph.Walk.isTrail_cons, SimpleGraph.Walk.IsTrail.nil,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff]
    refine ⟨⟨⟨⟨trivial, not_false⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hne_cd h1
      · exact hac h1.symm
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
      · exact hne_bc h1
      · exact hbd h1
      · exact hbd h1
      · exact hne_ab.symm h1
    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩))
      · exact hne_ab h1
      · exact hac h1
      · exact hac h1
      · exact hne_da.symm h1
      · exact hne_ab h2.symm
      · exact hbd h2
  · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil]
    exact ⟨⟨hne_bc, hbd, hne_ab.symm⟩, ⟨hne_cd, hac.symm⟩, hne_da, not_false, trivial⟩

/-! ## Induced degree-sum and vertex-erasure identities -/

section InducedCounting

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma degIn_univ_eq_degree [Fintype V] (v : V) :
    degIn G Finset.univ v = G.degree v := by
  dsimp [degIn]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

omit [DecidableEq V] in
lemma twiceEdgesIn_univ_eq_two_mul_card_edgeFinset [Fintype V] :
    twiceEdgesIn G Finset.univ = 2 * G.edgeFinset.card := by
  dsimp [twiceEdgesIn]
  simp_rw [degIn_univ_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

omit [DecidableEq V] in
lemma notMem_filter_adj_self (S : Finset V) (v : V) :
    v ∉ S.filter (G.Adj v) := by
  intro h
  exact G.ne_of_adj (Finset.mem_filter.mp h).2 rfl

lemma filter_erase_adj_eq (S : Finset V) (v : V) :
    (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩,
    fun ⟨hu, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hu⟩, hadj⟩⟩

lemma twiceEdgesIn_erase {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) :
    twiceEdgesIn G S = twiceEdgesIn G (S.erase v₀) + 2 * degIn G S v₀ := by
  dsimp [twiceEdgesIn]
  rw [← Finset.add_sum_erase S _ hv₀]
  have hpoint : ∀ u ∈ S.erase v₀,
      degIn G S u = degIn G (S.erase v₀) u + (if G.Adj v₀ u then 1 else 0) := by
    intro u _
    dsimp [degIn]
    conv_lhs => rw [← Finset.insert_erase hv₀]
    rw [Finset.filter_insert]
    by_cases hadj : G.Adj u v₀
    · have hadj' : G.Adj v₀ u := hadj.symm
      simp only [hadj, hadj', ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
    · have hadj' : ¬ G.Adj v₀ u := fun h => hadj h.symm
      simp only [hadj, hadj', ↓reduceIte, add_zero]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  have hsum_ind : ∑ u ∈ S.erase v₀, (if G.Adj v₀ u then (1 : ℕ) else 0) = degIn G S v₀ := by
    rw [← Finset.card_filter, filter_erase_adj_eq]
    rfl
  rw [hsum_ind]
  ring

lemma twiceEdgesIn_even (S : Finset V) : Even (twiceEdgesIn G S) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp [twiceEdgesIn]⟩
  | @insert v₀ T hv₀ ih =>
    have hmem : v₀ ∈ insert v₀ T := Finset.mem_insert_self v₀ T
    have her : (insert v₀ T).erase v₀ = T := Finset.erase_insert hv₀
    rw [twiceEdgesIn_erase G hmem, her]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + degIn G (insert v₀ T) v₀, by rw [hk]; ring⟩

lemma degIn_disjoint_union {A B : Finset V} (hAB : Disjoint A B) (v : V) :
    degIn G (A ∪ B) v = degIn G A v + degIn G B v := by
  dsimp [degIn]
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hAB))

omit [DecidableEq V] in
lemma sum_degIn_comm (A B : Finset V) :
    ∑ u ∈ A, degIn G B u = ∑ z ∈ B, degIn G A z := by
  dsimp [degIn]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u z
  · have h' : G.Adj z u := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj z u := fun hzu => h hzu.symm
    simp [h, h']

lemma twiceEdgesIn_disjoint_union {A B : Finset V} (hAB : Disjoint A B) :
    twiceEdgesIn G (A ∪ B) =
      twiceEdgesIn G A + 2 * (∑ z ∈ B, degIn G A z) + twiceEdgesIn G B := by
  dsimp [twiceEdgesIn]
  rw [Finset.sum_union hAB]
  simp_rw [degIn_disjoint_union G hAB, Finset.sum_add_distrib, sum_degIn_comm G A B]
  ring

lemma degIn_le_card_sub_one {S : Finset V} {v : V} (hv : v ∈ S) :
    degIn G S v ≤ S.card - 1 := by
  dsimp [degIn]
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huS⟩
  exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_erase_of_mem hv])

/-! ## Local `C₄`-free neighborhood and distance-two bounds -/

omit [DecidableEq V] in
lemma cFourFree_degIn_neighbors_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (S : Finset V) (v₀ : V)
    {u : V} (hu : u ∈ S.filter (G.Adj v₀)) :
    degIn G (S.filter (G.Adj v₀)) u ≤ 1 := by
  dsimp [degIn]
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
  by_contra hne
  have hadj_v₀u : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
  have hw₁_N : w₁ ∈ S.filter (G.Adj v₀) := (Finset.mem_filter.mp hw₁).1
  have hadj_uw₁ : G.Adj u w₁ := (Finset.mem_filter.mp hw₁).2
  have hw₂_N : w₂ ∈ S.filter (G.Adj v₀) := (Finset.mem_filter.mp hw₂).1
  have hadj_uw₂ : G.Adj u w₂ := (Finset.mem_filter.mp hw₂).2
  have hadj_v₀w₁ : G.Adj v₀ w₁ := (Finset.mem_filter.mp hw₁_N).2
  have hadj_v₀w₂ : G.Adj v₀ w₂ := (Finset.mem_filter.mp hw₂_N).2
  exact hno4 ⟨v₀, w₁, u, w₂, G.ne_of_adj hadj_v₀u, hne,
    hadj_v₀w₁, hadj_uw₁.symm, hadj_uw₂, hadj_v₀w₂.symm⟩

omit [DecidableEq V] in
lemma cFourFree_common_neighbors_outside_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (S : Finset V) (v₀ : V)
    {z : V} (hz_ne : z ≠ v₀) :
    degIn G (S.filter (G.Adj v₀)) z ≤ 1 := by
  dsimp [degIn]
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
  by_contra hne
  have hadj_v₀u₁ : G.Adj v₀ u₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2
  have hadj_zu₁ : G.Adj z u₁ := (Finset.mem_filter.mp hu₁).2
  have hadj_v₀u₂ : G.Adj v₀ u₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2
  have hadj_zu₂ : G.Adj z u₂ := (Finset.mem_filter.mp hu₂).2
  exact hno4 ⟨v₀, u₁, z, u₂, hz_ne.symm, hne,
    hadj_v₀u₁, hadj_zu₁.symm, hadj_zu₂, hadj_v₀u₂.symm⟩

private def subNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v₀ : V) : Finset V :=
  S.filter (G.Adj v₀)

private def subNonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v₀ : V) : Finset V :=
  (S.erase v₀) \ subNeighbors G S v₀

private lemma cFourFree_neighborhood_split {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) :
    Disjoint (subNeighbors G S v₀) (subNonNeighbors G S v₀) ∧
    subNeighbors G S v₀ ∪ subNonNeighbors G S v₀ = S.erase v₀ ∧
    (subNeighbors G S v₀).card = degIn G S v₀ ∧
    (subNeighbors G S v₀).card + (subNonNeighbors G S v₀).card + 1 = S.card ∧
    twiceEdgesIn G (subNeighbors G S v₀) ≤ (subNeighbors G S v₀).card ∧
    (∑ z ∈ subNonNeighbors G S v₀, degIn G (subNeighbors G S v₀) z) ≤
      (subNonNeighbors G S v₀).card ∧
    twiceEdgesIn G S =
      2 * (subNeighbors G S v₀).card + twiceEdgesIn G (subNeighbors G S v₀) +
        2 * (∑ z ∈ subNonNeighbors G S v₀, degIn G (subNeighbors G S v₀) z) +
        twiceEdgesIn G (subNonNeighbors G S v₀) := by
  have hN_sub : subNeighbors G S v₀ ⊆ S.erase v₀ := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huS, hadj⟩
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huS⟩
  have hdisj : Disjoint (subNeighbors G S v₀) (subNonNeighbors G S v₀) := Finset.disjoint_sdiff
  have hunion : subNeighbors G S v₀ ∪ subNonNeighbors G S v₀ = S.erase v₀ :=
    Finset.union_sdiff_of_subset hN_sub
  have hd_eq : (subNeighbors G S v₀).card = degIn G S v₀ := rfl
  have hcard : (subNeighbors G S v₀).card + (subNonNeighbors G S v₀).card + 1 = S.card := by
    have h1 : (subNeighbors G S v₀ ∪ subNonNeighbors G S v₀).card =
        (subNeighbors G S v₀).card + (subNonNeighbors G S v₀).card :=
      Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem hv₀] at h1
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have hN_edges : twiceEdgesIn G (subNeighbors G S v₀) ≤ (subNeighbors G S v₀).card := by
    dsimp [twiceEdgesIn]
    have hc : (subNeighbors G S v₀).card = ∑ _u ∈ subNeighbors G S v₀, 1 := by simp
    conv_rhs => rw [hc]
    exact Finset.sum_le_sum fun u hu => cFourFree_degIn_neighbors_le_one hno4 S v₀ hu
  have hcross : (∑ z ∈ subNonNeighbors G S v₀, degIn G (subNeighbors G S v₀) z) ≤
      (subNonNeighbors G S v₀).card := by
    have hc : (subNonNeighbors G S v₀).card = ∑ _z ∈ subNonNeighbors G S v₀, 1 := by simp
    conv_rhs => rw [hc]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz_ne : z ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1
    exact cFourFree_common_neighbors_outside_le_one hno4 S v₀ hz_ne
  have htot : twiceEdgesIn G S =
      2 * (subNeighbors G S v₀).card + twiceEdgesIn G (subNeighbors G S v₀) +
        2 * (∑ z ∈ subNonNeighbors G S v₀, degIn G (subNeighbors G S v₀) z) +
        twiceEdgesIn G (subNonNeighbors G S v₀) := by
    rw [twiceEdgesIn_erase G hv₀, ← hunion, twiceEdgesIn_disjoint_union G hdisj, ← hd_eq]
    ring
  exact ⟨hdisj, hunion, hd_eq, hcard, hN_edges, hcross, htot⟩

private lemma cFourFree_twiceEdgesIn_decomp_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) {S : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S) :
    ∃ r : ℕ, degIn G S v₀ + r + 1 = S.card ∧
      twiceEdgesIn G S ≤ 3 * degIn G S v₀ + 2 * r + r * (r - 1) := by
  rcases cFourFree_neighborhood_split hno4 hv₀ with
    ⟨_, _, hd_eq, hcard, hN_edges, hcross, htot⟩
  have hR_edges : twiceEdgesIn G (subNonNeighbors G S v₀) ≤
      (subNonNeighbors G S v₀).card * ((subNonNeighbors G S v₀).card - 1) := by
    dsimp [twiceEdgesIn]
    have hc : (subNonNeighbors G S v₀).card * ((subNonNeighbors G S v₀).card - 1) =
        ∑ _z ∈ subNonNeighbors G S v₀, ((subNonNeighbors G S v₀).card - 1) := by simp
    rw [hc]
    exact Finset.sum_le_sum fun z hz => degIn_le_card_sub_one G hz
  refine ⟨(subNonNeighbors G S v₀).card, by omega, ?_⟩
  rw [hd_eq] at hN_edges htot
  linarith only [htot, hN_edges, hcross, hR_edges]

/-! ## Sharp Turán ceilings `ex(4, C₄) ≤ 4` and `ex(6, C₄) ≤ 7` and `2`-degenerate peeling -/

lemma cFourFree_twiceEdgesIn_card_four_le_eight {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) {S : Finset V} (hS : S.card = 4) :
    twiceEdgesIn G S ≤ 8 := by
  rcases twiceEdgesIn_even G S with ⟨m, hm⟩
  by_cases hall : ∀ v ∈ S, degIn G S v ≤ 2
  · have hle : twiceEdgesIn G S ≤ ∑ _v ∈ S, 2 :=
      Finset.sum_le_sum fun v hv => hall v hv
    simp only [Finset.sum_const, smul_eq_mul, hS] at hle
    exact hle
  · push Not at hall
    rcases hall with ⟨v₀, hv₀, hdeg3⟩
    rcases cFourFree_twiceEdgesIn_decomp_le hno4 hv₀ with ⟨r, hsum, hbound⟩
    have hd_eq : degIn G S v₀ = 3 := by omega
    have hr_eq : r = 0 := by omega
    rw [hd_eq, hr_eq] at hbound
    omega

lemma cFourFree_twiceEdgesIn_card_six_le_fourteen {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) {S : Finset V} (hS : S.card = 6) :
    twiceEdgesIn G S ≤ 14 := by
  rcases twiceEdgesIn_even G S with ⟨m, hm⟩
  by_cases hall : ∀ v ∈ S, degIn G S v ≤ 2
  · have hle : twiceEdgesIn G S ≤ ∑ _v ∈ S, 2 :=
      Finset.sum_le_sum fun v hv => hall v hv
    simp only [Finset.sum_const, smul_eq_mul, hS] at hle
    omega
  · push Not at hall
    rcases hall with ⟨v₀, hv₀, hdeg3⟩
    rcases cFourFree_twiceEdgesIn_decomp_le hno4 hv₀ with ⟨r, hsum, hbound⟩
    have hd_cases : degIn G S v₀ = 3 ∨ degIn G S v₀ = 4 ∨ degIn G S v₀ = 5 := by omega
    rcases hd_cases with hd3 | hd4 | hd5
    · have hr : r = 2 := by omega
      rw [hd3, hr] at hbound; omega
    · have hr : r = 1 := by omega
      rw [hd4, hr] at hbound; omega
    · have hr : r = 0 := by omega
      rw [hd5, hr] at hbound; omega

/-- **`ex(4, C₄) ≤ 4`**: every `C₄`-free `4`-vertex simple graph has at most `4` edges. -/
theorem cFourFree_card_four_edges_le_four [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hcard : Fintype.card V = 4) :
    G.edgeFinset.card ≤ 4 := by
  have h1 := cFourFree_twiceEdgesIn_card_four_le_eight hno4
    (S := Finset.univ) (by simpa using hcard)
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset] at h1
  omega

/-- **`ex(6, C₄) ≤ 7`**: every `C₄`-free `6`-vertex simple graph has at most `7` edges. -/
theorem cFourFree_card_six_edges_le_seven [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hcard : Fintype.card V = 6) :
    G.edgeFinset.card ≤ 7 := by
  have h1 := cFourFree_twiceEdgesIn_card_six_le_fourteen hno4
    (S := Finset.univ) (by simpa using hcard)
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset] at h1
  omega

lemma cFourFree_twoDegenerate_twiceEdgesIn_le_sub_eight {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hdeg : IsTwoDegenerate G) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k + 4 → twiceEdgesIn G S ≤ 4 * S.card - 8 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have h8 := cFourFree_twiceEdgesIn_card_four_le_eight hno4 hS
    omega
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hdeg S hne with ⟨v₀, hv₀, hv₀_le⟩
    have hcard_er : (S.erase v₀).card = k + 4 := by
      rw [Finset.card_erase_of_mem hv₀]; omega
    have hih := ih (S.erase v₀) hcard_er
    have her := twiceEdgesIn_erase G hv₀
    change degIn G S v₀ ≤ 2 at hv₀_le
    omega

lemma cFourFree_twoDegenerate_twiceEdgesIn_le_sub_ten {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hdeg : IsTwoDegenerate G) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k + 6 → twiceEdgesIn G S ≤ 4 * S.card - 10 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have h14 := cFourFree_twiceEdgesIn_card_six_le_fourteen hno4 hS
    omega
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hdeg S hne with ⟨v₀, hv₀, hv₀_le⟩
    have hcard_er : (S.erase v₀).card = k + 6 := by
      rw [Finset.card_erase_of_mem hv₀]; omega
    have hih := ih (S.erase v₀) hcard_er
    have her := twiceEdgesIn_erase G hv₀
    change degIn G S v₀ ≤ 2 at hv₀_le
    omega

/-- Every `C₄`-free `2`-degenerate simple graph on `n ≥ 4` vertices has at most `2n - 4` edges. -/
theorem cFourFree_twoDegenerate_edges_le_two_mul_sub_four [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hdeg : IsTwoDegenerate G) (hn : 4 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 4 := by
  have h1 := cFourFree_twoDegenerate_twiceEdgesIn_le_sub_eight hno4 hdeg
    (Fintype.card V - 4) Finset.univ (by simp; omega)
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset, Finset.card_univ] at h1
  omega

/-- **Sharpened `C₄`-Free `2`-Degenerate Edge Ceiling**:
every `C₄`-free `2`-degenerate simple graph on `n ≥ 6` vertices has at most `2n - 5` edges,
strictly improving the generic `2`-degenerate bound `2n - 3`. -/
theorem cFourFree_twoDegenerate_edges_le_two_mul_sub_five [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hdeg : IsTwoDegenerate G) (hn : 6 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 5 := by
  have h1 := cFourFree_twoDegenerate_twiceEdgesIn_le_sub_ten hno4 hdeg
    (Fintype.card V - 6) Finset.univ (by simp; omega)
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset, Finset.card_univ] at h1
  omega

/-! ## Unconditional minimum order `n ≥ 10` for `C₄`-free graphs of minimum degree `≥ 3` -/

lemma hasFourCycle_of_card_four_min_degIn_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset V} (hR : R.card = 4) (hmin : ∀ z ∈ R, 2 ≤ degIn G R z) :
    HasFourCycle G := by
  by_contra hno4
  have hmax8 := cFourFree_twiceEdgesIn_card_four_le_eight hno4 hR
  have hmin8 : 8 ≤ twiceEdgesIn G R := by
    have h8 : 8 = ∑ _z ∈ R, 2 := by simp [hR]
    rw [h8]
    exact Finset.sum_le_sum fun z hz => hmin z hz
  have hsum_eq : ∑ z ∈ R, degIn G R z = ∑ _z ∈ R, 2 := by
    simp only [Finset.sum_const, smul_eq_mul, hR]
    dsimp [twiceEdgesIn] at hmax8 hmin8
    omega
  have hall2 : ∀ z ∈ R, degIn G R z = 2 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨w, hwR, hwne⟩
    have hwgt : 2 < degIn G R w := by
      have hge := hmin w hwR; omega
    have hlt : ∑ _z ∈ R, 2 < ∑ z ∈ R, degIn G R z :=
      Finset.sum_lt_sum (fun z hz => hmin z hz) ⟨w, hwR, hwgt⟩
    omega
  rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨z₀, hz₀⟩
  let N₀ := R.filter (G.Adj z₀)
  have hN₀_card : N₀.card = 2 := hall2 z₀ hz₀
  have hz₀_not_N₀ : z₀ ∉ N₀ := notMem_filter_adj_self G R z₀
  have hins_sub : insert z₀ N₀ ⊆ R :=
    Finset.insert_subset_iff.mpr ⟨hz₀, Finset.filter_subset _ _⟩
  have hins_card : (insert z₀ N₀).card = 3 := by
    rw [Finset.card_insert_of_notMem hz₀_not_N₀, hN₀_card]
  have hsdiff_card : (R \ insert z₀ N₀).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hins_sub, hR, hins_card]
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨z₃, hz₃_eq⟩
  have hz₃_mem_sdiff : z₃ ∈ R \ insert z₀ N₀ := by rw [hz₃_eq]; exact Finset.mem_singleton_self z₃
  rcases Finset.mem_sdiff.mp hz₃_mem_sdiff with ⟨hz₃_R, hz₃_not_ins⟩
  have hz₃_ne_z₀ : z₃ ≠ z₀ := fun h => hz₃_not_ins (h ▸ Finset.mem_insert_self z₀ N₀)
  have hnot_adj_03 : ¬ G.Adj z₀ z₃ := fun h =>
    hz₃_not_ins (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz₃_R, h⟩))
  let N₃ := R.filter (G.Adj z₃)
  have hN₃_card : N₃.card = 2 := hall2 z₃ hz₃_R
  have hN₃_sub_N₀ : N₃ ⊆ N₀ := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huR, hadj3⟩
    by_contra hu_not_N₀
    have hu_ne_z₀ : u ≠ z₀ := fun h => hnot_adj_03 (h ▸ hadj3).symm
    have hu_sdiff : u ∈ R \ insert z₀ N₀ :=
      Finset.mem_sdiff.mpr ⟨huR, fun hins => by
        rcases Finset.mem_insert.mp hins with h1 | h2
        · exact hu_ne_z₀ h1
        · exact hu_not_N₀ h2⟩
    rw [hz₃_eq, Finset.mem_singleton] at hu_sdiff
    exact (G.ne_of_adj hadj3) hu_sdiff.symm
  have hN₃_eq_N₀ : N₃ = N₀ :=
    Finset.eq_of_subset_of_card_le hN₃_sub_N₀ (by rw [hN₀_card, hN₃_card])
  rcases Finset.card_eq_two.mp hN₀_card with ⟨z₁, z₂, hne12, hN₀_pair⟩
  have hz₁_N₀ : z₁ ∈ N₀ := by rw [hN₀_pair]; exact Finset.mem_insert_self _ _
  have hz₂_N₀ : z₂ ∈ N₀ := by
    rw [hN₀_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hz₁_N₃ : z₁ ∈ N₃ := by rwa [hN₃_eq_N₀]
  have hz₂_N₃ : z₂ ∈ N₃ := by rwa [hN₃_eq_N₀]
  exact hno4 ⟨z₀, z₁, z₃, z₂, hz₃_ne_z₀.symm, hne12,
    (Finset.mem_filter.mp hz₁_N₀).2,
    (Finset.mem_filter.mp hz₁_N₃).2.symm,
    (Finset.mem_filter.mp hz₂_N₃).2,
    (Finset.mem_filter.mp hz₂_N₀).2.symm⟩

/-- **Sharp Minimum Order of `C₄`-Free Graphs of Minimum Degree `≥ 3`**:
every nonempty `C₄`-free finite simple graph with minimum degree at least `3` has at least `10`
vertices (tight at the Petersen graph on `10` vertices). -/
theorem cFourFree_minDegree_three_card_ge_ten [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno4 : ¬ HasFourCycle G) (hmin : ∀ v : V, 3 ≤ G.degree v) :
    10 ≤ Fintype.card V := by
  have vertex_analysis : ∀ v₀ : V,
      (subNeighbors G Finset.univ v₀).card = G.degree v₀ ∧
      (subNeighbors G Finset.univ v₀).card +
        (subNonNeighbors G Finset.univ v₀).card + 1 = Fintype.card V ∧
      2 * G.degree v₀ ≤
        twiceEdgesIn G (subNeighbors G Finset.univ v₀) +
          (subNonNeighbors G Finset.univ v₀).card ∧
      twiceEdgesIn G (subNeighbors G Finset.univ v₀) ≤ G.degree v₀ ∧
      Even (twiceEdgesIn G (subNeighbors G Finset.univ v₀)) ∧
      (∀ z ∈ subNonNeighbors G Finset.univ v₀,
        2 ≤ degIn G (subNonNeighbors G Finset.univ v₀) z) := by
    intro v₀
    rcases cFourFree_neighborhood_split hno4 (Finset.mem_univ v₀) with
      ⟨hdisj, hunion, _, hcard, hN_edges, hcross, _⟩
    rw [Finset.card_univ] at hcard
    have hd_eq : (subNeighbors G Finset.univ v₀).card = G.degree v₀ :=
      degIn_univ_eq_degree G v₀
    have hN_out : 2 * G.degree v₀ ≤
        twiceEdgesIn G (subNeighbors G Finset.univ v₀) +
          (subNonNeighbors G Finset.univ v₀).card := by
      have h1 : ∑ u ∈ subNeighbors G Finset.univ v₀, 2 ≤
          ∑ u ∈ subNeighbors G Finset.univ v₀,
            (degIn G (subNeighbors G Finset.univ v₀) u +
              degIn G (subNonNeighbors G Finset.univ v₀) u) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [← degIn_disjoint_union G hdisj u, hunion]
        have heq := degIn_univ_eq_degree G u
        have hins : (Finset.univ : Finset V) = insert v₀ (Finset.univ.erase v₀) :=
          (Finset.insert_erase (Finset.mem_univ v₀)).symm
        dsimp [degIn] at heq ⊢
        rw [hins, Finset.filter_insert] at heq
        have hadj_uv₀ : G.Adj u v₀ := (Finset.mem_filter.mp hu).2.symm
        simp only [hadj_uv₀, ↓reduceIte] at heq
        rw [Finset.card_insert_of_notMem (by simp)] at heq
        have hge3 := hmin u
        omega
      simp only [Finset.sum_const, smul_eq_mul, hd_eq, Finset.sum_add_distrib] at h1
      rw [sum_degIn_comm G (subNeighbors G Finset.univ v₀)
        (subNonNeighbors G Finset.univ v₀)] at h1
      change G.degree v₀ * 2 ≤
        twiceEdgesIn G (subNeighbors G Finset.univ v₀) +
          ∑ z ∈ subNonNeighbors G Finset.univ v₀,
            degIn G (subNeighbors G Finset.univ v₀) z at h1
      linarith only [h1, hcross]
    have hR_min : ∀ z ∈ subNonNeighbors G Finset.univ v₀,
        2 ≤ degIn G (subNonNeighbors G Finset.univ v₀) z := by
      intro z hz
      dsimp [subNonNeighbors] at hz
      have hz_er : z ∈ (Finset.univ : Finset V).erase v₀ := (Finset.mem_sdiff.mp hz).1
      have hz_notN : z ∉ subNeighbors G Finset.univ v₀ := (Finset.mem_sdiff.mp hz).2
      have hz_ne : z ≠ v₀ := (Finset.mem_erase.mp hz_er).1
      have hnot_adj : ¬ G.Adj z v₀ := fun h =>
        hz_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h.symm⟩)
      have heq := degIn_univ_eq_degree G z
      have hins : (Finset.univ : Finset V) = insert v₀ (Finset.univ.erase v₀) :=
        (Finset.insert_erase (Finset.mem_univ v₀)).symm
      dsimp [degIn] at heq
      rw [hins, Finset.filter_insert] at heq
      simp only [hnot_adj, ↓reduceIte] at heq
      change degIn G (Finset.univ.erase v₀) z = G.degree z at heq
      rw [← hunion, degIn_disjoint_union G hdisj z] at heq
      have hle1 : degIn G (subNeighbors G Finset.univ v₀) z ≤ 1 :=
        cFourFree_common_neighbors_outside_le_one hno4 Finset.univ v₀ hz_ne
      have hge3 := hmin z
      linarith only [heq, hle1, hge3]
    rw [hd_eq] at hN_edges
    exact ⟨hd_eq, hcard, hN_out, hN_edges,
      twiceEdgesIn_even G (subNeighbors G Finset.univ v₀), hR_min⟩
  by_cases hex4 : ∃ v₀ : V, 4 ≤ G.degree v₀
  · rcases hex4 with ⟨v₀, hv₀4⟩
    rcases vertex_analysis v₀ with ⟨hd_eq, hcard, hN_out, hN_edges, ⟨t, ht⟩, hR_min⟩
    by_cases hd5 : 5 ≤ G.degree v₀
    · omega
    · have hd4 : G.degree v₀ = 4 := by omega
      by_cases ht1 : t ≤ 1
      · omega
      · have ht2 : t = 2 := by omega
        by_contra hlt10
        have hn9 : Fintype.card V = 9 := by omega
        have hR4 : (subNonNeighbors G Finset.univ v₀).card = 4 := by omega
        exact hno4 (hasFourCycle_of_card_four_min_degIn_two hR4 hR_min)
  · push Not at hex4
    have hall3 : ∀ v : V, G.degree v = 3 := fun v => by
      have a := hmin v; have b := hex4 v; omega
    have hsum_even : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      simp [hall3, mul_comm]
    rcases ‹Nonempty V› with ⟨v₀⟩
    rcases vertex_analysis v₀ with ⟨hd_eq, hcard, hN_out, hN_edges, ⟨t, ht⟩, hR_min⟩
    have hd3 : G.degree v₀ = 3 := hall3 v₀
    by_cases ht0 : t = 0
    · omega
    · have ht1 : t = 1 := by omega
      by_contra hlt10
      have hn8 : Fintype.card V = 8 := by omega
      have hR4 : (subNonNeighbors G Finset.univ v₀).card = 4 := by omega
      exact hno4 (hasFourCycle_of_card_four_min_degIn_two hR4 hR_min)

end InducedCounting

end TruthMines.ErdosGyarfasPowerTwoCycles
