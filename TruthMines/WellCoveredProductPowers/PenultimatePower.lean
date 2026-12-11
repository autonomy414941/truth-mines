import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import TruthMines.WellCoveredProductPowers.TriangleFreeProducts

/-!
# Distance Additivity, Self-Centeredness, and the Penultimate-Power Spectrum Theorem

This module establishes the metric and penultimate-power structure of Cartesian products `G □ H` of
connected finite graphs:

* `dist_boxProd`, `graphEcc_boxProd`, `graphDiam_boxProd`: shortest-path distance, eccentricity,
  and diameter additivity on `G □ H`.
* `isSelfCentered_of_penultimatePower_wellCovered` (Pham–Vu `arXiv:2610.09300`, Lemma 2.5) and
  `isSelfCentered_factors_of_hasWellCoveredPowers_boxProd` (Ma–Vu–Zhang `arXiv:2611.03956`,
  Corollary 2.9): if `G □ H` has the well-covered powers property on nontrivial connected factors,
  then both `G` and `H` are self-centered (`∀ u, graphEcc G u = graphDiam G`).
* `penultimatePower_maxIndep_card_iff` (**Penultimate-Power Exact Spectrum Theorem**): for any
  connected nontrivial finite graphs `G` and `H` of diameters `DG = graphDiam G ≥ 1` and
  `DH = graphDiam H ≥ 1`, a natural number `k` is the cardinality of a maximal independent set of
  `(G □ H)^(DG + DH - 1)` if and only if `k = min IA.card JB.card` for some maximal independent
  set `IA` of `G^(DG - 1)` and some maximal independent set `JB` of `H^(DH - 1)`.
* `isWellCovered_penultimatePower_or`: if `(G □ H)^(DG + DH - 1)` is well-covered, then at least
  one of `G^(DG - 1)` and `H^(DH - 1)` is well-covered (with independence number at most every
  maximal independent set cardinality of the other).
-/

set_option autoImplicit false

namespace TruthMines.WellCoveredProductPowers

open TruthMines.WellCoveredCartesianSquares

section BoxProdMetric

variable {V W : Type*}

/-- Lift a walk in `G` horizontally into `G □ H` at fixed second coordinate `w`. -/
def liftWalkLeft {G : SimpleGraph V} (H : SimpleGraph W) (w : W)
    {u v : V} (p : G.Walk u v) : (G □ H).Walk (u, w) (v, w) :=
  p.map ⟨fun x => (x, w), fun hadj => SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩)⟩

theorem length_liftWalkLeft {G : SimpleGraph V} (H : SimpleGraph W) (w : W)
    {u v : V} (p : G.Walk u v) :
    (liftWalkLeft H w p).length = p.length := by
  simp [liftWalkLeft]

/-- Lift a walk in `H` vertically into `G □ H` at fixed first coordinate `u`. -/
def liftWalkRight (G : SimpleGraph V) {H : SimpleGraph W} (u : V)
    {w z : W} (q : H.Walk w z) : (G □ H).Walk (u, w) (u, z) :=
  q.map ⟨fun y => (u, y), fun hadj => SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hadj, rfl⟩)⟩

theorem length_liftWalkRight (G : SimpleGraph V) {H : SimpleGraph W} (u : V)
    {w z : W} (q : H.Walk w z) :
    (liftWalkRight G u q).length = q.length := by
  simp [liftWalkRight]

/-- The Cartesian product of two connected graphs is connected. -/
theorem connected_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected) :
    (G □ H).Connected := by
  have : Nonempty V := hconnG.nonempty
  have : Nonempty W := hconnH.nonempty
  refine SimpleGraph.Connected.mk fun ⟨uA, wA⟩ ⟨uB, wB⟩ => ?_
  exact ⟨(liftWalkLeft H wA (hconnG uA uB).some).append
    (liftWalkRight G uB (hconnH wA wB).some)⟩

/-- Every walk in `G □ H` has length at least `G.dist + H.dist` of its endpoints. -/
private theorem dist_add_dist_le_walk_length {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    {p q : V × W} (w : (G □ H).Walk p q) :
    G.dist p.1 q.1 + H.dist p.2 q.2 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj rest ih =>
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hGadj, hWeq⟩ | ⟨hHadj, hVeq⟩
    · obtain ⟨pG, hpG⟩ := hconnG.exists_walk_length_eq_dist b.1 c.1
      have hstep : G.dist a.1 c.1 ≤ G.dist b.1 c.1 + 1 := by
        calc G.dist a.1 c.1 ≤ (SimpleGraph.Walk.cons hGadj pG).length := SimpleGraph.dist_le _
          _ = pG.length + 1 := SimpleGraph.Walk.length_cons _ _
          _ = G.dist b.1 c.1 + 1 := by rw [hpG]
      rw [hWeq]
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · obtain ⟨qH, hqH⟩ := hconnH.exists_walk_length_eq_dist b.2 c.2
      have hstep : H.dist a.2 c.2 ≤ H.dist b.2 c.2 + 1 := by
        calc H.dist a.2 c.2 ≤ (SimpleGraph.Walk.cons hHadj qH).length := SimpleGraph.dist_le _
          _ = qH.length + 1 := SimpleGraph.Walk.length_cons _ _
          _ = H.dist b.2 c.2 + 1 := by rw [hqH]
      rw [hVeq]
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Shortest-path distance in `G □ H` is additive across connected factors. -/
theorem dist_boxProd {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected) (uA uB : V) (wA wB : W) :
    (G □ H).dist (uA, wA) (uB, wB) = G.dist uA uB + H.dist wA wB := by
  apply le_antisymm
  · obtain ⟨pG, hpG⟩ := hconnG.exists_walk_length_eq_dist uA uB
    obtain ⟨qH, hqH⟩ := hconnH.exists_walk_length_eq_dist wA wB
    let comb := (liftWalkLeft H wA pG).append (liftWalkRight G uB qH)
    calc (G □ H).dist (uA, wA) (uB, wB) ≤ comb.length := SimpleGraph.dist_le comb
      _ = (liftWalkLeft H wA pG).length + (liftWalkRight G uB qH).length :=
        SimpleGraph.Walk.length_append _ _
      _ = G.dist uA uB + H.dist wA wB := by
        rw [length_liftWalkLeft, length_liftWalkRight, hpG, hqH]
  · obtain ⟨wProd, hwProd⟩ :=
      (connected_boxProd hconnG hconnH).exists_walk_length_eq_dist (uA, wA) (uB, wB)
    calc G.dist uA uB + H.dist wA wB ≤ wProd.length :=
        dist_add_dist_le_walk_length hconnG hconnH wProd
      _ = (G □ H).dist (uA, wA) (uB, wB) := hwProd

/-- Finite-graph vertex eccentricity `max_{v} dist(u, v)`. -/
noncomputable def graphEcc [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  Finset.univ.sup fun v => G.dist u v

/-- Finite-graph diameter `max_{u, v} dist(u, v)`. -/
noncomputable def graphDiam [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun p : V × V => G.dist p.1 p.2

/-- A finite graph is self-centered when every vertex has eccentricity equal to the diameter. -/
def IsSelfCentered [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u : V, graphEcc G u = graphDiam G

theorem dist_le_graphEcc [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.dist u v ≤ graphEcc G u :=
  Finset.le_sup (f := fun z => G.dist u z) (Finset.mem_univ v)

theorem graphEcc_le_graphDiam [Fintype V] (G : SimpleGraph V) (u : V) :
    graphEcc G u ≤ graphDiam G := by
  unfold graphEcc graphDiam
  refine Finset.sup_le fun v _ => ?_
  exact Finset.le_sup (f := fun p : V × V => G.dist p.1 p.2) (Finset.mem_univ (u, v))

theorem dist_le_graphDiam [Fintype V] (G : SimpleGraph V) (u v : V) :
    G.dist u v ≤ graphDiam G :=
  (dist_le_graphEcc G u v).trans (graphEcc_le_graphDiam G u)

theorem exists_dist_eq_graphDiam [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ u v : V, G.dist u v = graphDiam G := by
  obtain ⟨⟨u, v⟩, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun p : V × V => G.dist p.1 p.2)
  exact ⟨u, v, h.symm⟩

theorem graphDiam_pos_of_nontrivial [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    0 < graphDiam G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne : G.dist u v ≠ 0 :=
    SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huv, hconn u v⟩
  have hle := dist_le_graphDiam G u v
  omega

theorem graphDiam_eq_one_iff_eq_top [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    graphDiam G = 1 ↔ G = ⊤ := by
  constructor
  · intro hd
    ext u v
    rw [SimpleGraph.top_adj]
    constructor
    · exact G.ne_of_adj
    · intro huv
      have hpos : 0 < G.dist u v :=
        Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huv, hconn u v⟩)
      have hle : G.dist u v ≤ 1 := hd ▸ dist_le_graphDiam G u v
      exact SimpleGraph.dist_eq_one_iff_adj.mp (by omega)
  · rintro rfl
    have hpos := graphDiam_pos_of_nontrivial (G := (⊤ : SimpleGraph V)) hconn
    have hle : graphDiam (⊤ : SimpleGraph V) ≤ 1 := by
      unfold graphDiam
      refine Finset.sup_le fun ⟨u, v⟩ _ => ?_
      by_cases huv : u = v
      · simp [huv]
      · rw [SimpleGraph.dist_top_of_ne huv]
    omega

/-- Any distance power `d ≥ graphDiam G` of a connected graph `G` is complete (`= ⊤`). -/
theorem distancePower_eq_top_of_diam_le [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hd : graphDiam G ≤ d) :
    distancePower G d = ⊤ := by
  ext u v
  rw [distancePower_adj, SimpleGraph.top_adj]
  constructor
  · rintro ⟨h0, -⟩ huv
    rw [huv, SimpleGraph.dist_self] at h0
    exact lt_irrefl 0 h0
  · intro huv
    have hpos : 0 < G.dist u v :=
      Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huv, hconn u v⟩)
    exact ⟨hpos, (dist_le_graphDiam G u v).trans hd⟩

/-- Every connected well-covered graph of diameter at most `2` has the well-covered powers
property. -/
theorem hasWellCoveredPowers_of_isWellCovered_of_diam_le_two [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hwc : IsWellCovered G) (hdiam : graphDiam G ≤ 2) :
    HasWellCoveredPowers G := by
  intro d hd
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · rwa [distancePower_one]
  · rw [distancePower_eq_top_of_diam_le hconn (by omega : graphDiam G ≤ d)]
    exact isWellCovered_top

theorem graphEcc_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected) (u : V) (w : W) :
    graphEcc (G □ H) (u, w) = graphEcc G u + graphEcc H w := by
  have : Nonempty V := hconnG.nonempty
  have : Nonempty W := hconnH.nonempty
  apply le_antisymm
  · unfold graphEcc
    refine Finset.sup_le fun ⟨u', w'⟩ _ => ?_
    rw [dist_boxProd hconnG hconnH]
    exact Nat.add_le_add (dist_le_graphEcc G u u') (dist_le_graphEcc H w w')
  · obtain ⟨u', -, hu'⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun z => G.dist u z)
    obtain ⟨w', -, hw'⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun z => H.dist w z)
    calc graphEcc G u + graphEcc H w
        = G.dist u u' + H.dist w w' := by unfold graphEcc; rw [hu', hw']
      _ = (G □ H).dist (u, w) (u', w') := (dist_boxProd hconnG hconnH u u' w w').symm
      _ ≤ graphEcc (G □ H) (u, w) := dist_le_graphEcc (G □ H) (u, w) (u', w')

theorem graphDiam_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected) :
    graphDiam (G □ H) = graphDiam G + graphDiam H := by
  have : Nonempty V := hconnG.nonempty
  have : Nonempty W := hconnH.nonempty
  apply le_antisymm
  · unfold graphDiam
    refine Finset.sup_le fun ⟨⟨uA, wA⟩, ⟨uB, wB⟩⟩ _ => ?_
    rw [dist_boxProd hconnG hconnH]
    exact Nat.add_le_add (dist_le_graphDiam G uA uB) (dist_le_graphDiam H wA wB)
  · obtain ⟨uA, uB, hu⟩ := exists_dist_eq_graphDiam G
    obtain ⟨wA, wB, hw⟩ := exists_dist_eq_graphDiam H
    calc graphDiam G + graphDiam H
        = G.dist uA uB + H.dist wA wB := by rw [← hu, ← hw]
      _ = (G □ H).dist (uA, wA) (uB, wB) := (dist_boxProd hconnG hconnH uA uB wA wB).symm
      _ ≤ graphDiam (G □ H) := dist_le_graphDiam (G □ H) (uA, wA) (uB, wB)

/-- **Pham–Vu (`arXiv:2610.09300`), Lemma 2.5**:
If `G` is a connected finite graph of positive diameter `D = graphDiam G` and `G^(D - 1)` is
well-covered, then `G` is self-centered. -/
theorem isSelfCentered_of_penultimatePower_wellCovered [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hpos : 0 < graphDiam G)
    (hwc : IsWellCovered (distancePower G (graphDiam G - 1))) :
    IsSelfCentered G := by
  classical
  have : Nonempty V := hconn.nonempty
  rw [← wellCoveredIn_univ_iff] at hwc
  intro u
  by_contra hne
  have hlt : graphEcc G u < graphDiam G :=
    lt_of_le_of_ne (graphEcc_le_graphDiam G u) hne
  have hsingle_max : MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ {u} := by
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro a ha b hb hadj
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hadj
      exact (distancePower G (graphDiam G - 1)).irrefl hadj
    · intro z _ hzu
      rw [Finset.mem_singleton] at hzu
      refine ⟨u, Finset.mem_singleton_self u, ?_⟩
      rw [distancePower_adj]
      have hpos_uz : 0 < G.dist z u :=
        Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hzu, hconn z u⟩)
      have hle_uz : G.dist z u ≤ graphEcc G u := by
        rw [SimpleGraph.dist_comm]
        exact dist_le_graphEcc G u z
      exact ⟨hpos_uz, by omega⟩
  obtain ⟨x, y, hxy_dist⟩ := exists_dist_eq_graphDiam G
  have hxy_ne : x ≠ y := by
    intro hxy
    rw [hxy, SimpleGraph.dist_self] at hxy_dist
    omega
  have hpair_ind : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V),
      ¬(distancePower G (graphDiam G - 1)).Adj a b := by
    intro a ha b hb hadj
    rw [distancePower_adj] at hadj
    rcases Finset.mem_insert.mp ha with ha_eq | ha2 <;>
      rcases Finset.mem_insert.mp hb with hb_eq | hb2
    · rw [ha_eq, hb_eq, SimpleGraph.dist_self] at hadj; omega
    · rw [ha_eq, Finset.mem_singleton.mp hb2, hxy_dist] at hadj; omega
    · rw [Finset.mem_singleton.mp ha2, hb_eq, SimpleGraph.dist_comm, hxy_dist] at hadj; omega
    · rw [Finset.mem_singleton.mp ha2, Finset.mem_singleton.mp hb2,
        SimpleGraph.dist_self] at hadj; omega
  obtain ⟨M, hsubM, hM_max⟩ :=
    exists_maxIndepIn (distancePower G (graphDiam G - 1)) (Finset.subset_univ _) hpair_ind
  have heq := hwc {u} M hsingle_max hM_max
  have hcard_le := Finset.card_le_card hsubM
  rw [Finset.card_singleton] at heq
  rw [Finset.card_pair hxy_ne] at hcard_le
  omega

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Corollary 2.9**:
If `G` and `H` are nontrivial connected finite graphs and `G □ H` has the well-covered powers
property, then both `G` and `H` are self-centered. -/
theorem isSelfCentered_factors_of_hasWellCoveredPowers_boxProd [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hwcp : HasWellCoveredPowers (G □ H)) :
    IsSelfCentered G ∧ IsSelfCentered H := by
  have hposG := graphDiam_pos_of_nontrivial hconnG
  have hposH := graphDiam_pos_of_nontrivial hconnH
  have hdProd := graphDiam_boxProd hconnG hconnH
  have hpen_wc : IsWellCovered (distancePower (G □ H) (graphDiam (G □ H) - 1)) :=
    hwcp (graphDiam (G □ H) - 1) (by omega)
  have hscProd :=
    isSelfCentered_of_penultimatePower_wellCovered (connected_boxProd hconnG hconnH)
      (by omega) hpen_wc
  have : Nonempty V := hconnG.nonempty
  have : Nonempty W := hconnH.nonempty
  let u₀ : V := Classical.arbitrary V
  let w₀ : W := Classical.arbitrary W
  constructor
  · intro u
    have hsum := hscProd (u, w₀)
    rw [graphEcc_boxProd hconnG hconnH, hdProd] at hsum
    have hleG := graphEcc_le_graphDiam G u
    have hleH := graphEcc_le_graphDiam H w₀
    omega
  · intro w
    have hsum := hscProd (u₀, w)
    rw [graphEcc_boxProd hconnG hconnH, hdProd] at hsum
    have hleG := graphEcc_le_graphDiam G u₀
    have hleH := graphEcc_le_graphDiam H w
    omega

end BoxProdMetric

section PenultimateSpectrum

variable {V W : Type*}

/-- Non-adjacency of distinct vertices in the penultimate power `(G □ H)^(DG + DH - 1)` is
equivalent to distinctness and non-adjacency in both `G^(DG - 1)` and `H^(DH - 1)`. -/
theorem not_adj_penultimate_boxProd_iff [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    {p q : V × W} (hpq : p ≠ q) :
    ¬(distancePower (G □ H) (graphDiam G + graphDiam H - 1)).Adj p q ↔
      (p.1 ≠ q.1 ∧ ¬(distancePower G (graphDiam G - 1)).Adj p.1 q.1) ∧
        (p.2 ≠ q.2 ∧ ¬(distancePower H (graphDiam H - 1)).Adj p.2 q.2) := by
  have hposG := graphDiam_pos_of_nontrivial hconnG
  have hposH := graphDiam_pos_of_nontrivial hconnH
  have hconnProd := connected_boxProd hconnG hconnH
  have hdist_pos : 0 < (G □ H).dist p q :=
    Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hpq, hconnProd p q⟩)
  have hdist_eq : (G □ H).dist p q = G.dist p.1 q.1 + H.dist p.2 q.2 :=
    dist_boxProd hconnG hconnH p.1 q.1 p.2 q.2
  have hleG := dist_le_graphDiam G p.1 q.1
  have hleH := dist_le_graphDiam H p.2 q.2
  simp only [distancePower_adj]
  constructor
  · intro hnot
    have hsum_gt : graphDiam G + graphDiam H - 1 < (G □ H).dist p q := by
      by_contra hle
      exact hnot ⟨hdist_pos, Nat.not_lt.mp hle⟩
    have hdG_eq : G.dist p.1 q.1 = graphDiam G := by omega
    have hdH_eq : H.dist p.2 q.2 = graphDiam H := by omega
    have hne1 : p.1 ≠ q.1 := by
      intro h1
      rw [h1, SimpleGraph.dist_self] at hdG_eq
      omega
    have hne2 : p.2 ≠ q.2 := by
      intro h2
      rw [h2, SimpleGraph.dist_self] at hdH_eq
      omega
    exact ⟨⟨hne1, fun ⟨_, h⟩ => by omega⟩, ⟨hne2, fun ⟨_, h⟩ => by omega⟩⟩
  · rintro ⟨⟨hne1, hnotG⟩, ⟨hne2, hnotH⟩⟩ ⟨_, hleProd⟩
    have hpos1 : 0 < G.dist p.1 q.1 :=
      Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne1, hconnG _ _⟩)
    have hpos2 : 0 < H.dist p.2 q.2 :=
      Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne2, hconnH _ _⟩)
    have hgt1 : graphDiam G - 1 < G.dist p.1 q.1 := by
      by_contra hle1
      exact hnotG ⟨hpos1, Nat.not_lt.mp hle1⟩
    have hgt2 : graphDiam H - 1 < H.dist p.2 q.2 := by
      by_contra hle2
      exact hnotH ⟨hpos2, Nat.not_lt.mp hle2⟩
    omega

/-- **Penultimate-Power Exact Spectrum Theorem**:
For connected nontrivial finite graphs `G` and `H` of diameters `DG = graphDiam G` and
`DH = graphDiam H`, a natural number `k` is the cardinality of a maximal independent set of
`(G □ H)^(DG + DH - 1)` if and only if `k = min IA.card JB.card` for some maximal independent set
`IA` of `G^(DG - 1)` and some maximal independent set `JB` of `H^(DH - 1)`. -/
theorem penultimatePower_maxIndep_card_iff [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected) (k : ℕ) :
    (∃ S : Finset (V × W),
      MaxIndepIn (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) Finset.univ S ∧
        S.card = k) ↔
    (∃ (IA : Finset V) (JB : Finset W),
      MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ IA ∧
        MaxIndepIn (distancePower H (graphDiam H - 1)) Finset.univ JB ∧
        k = min IA.card JB.card) := by
  classical
  let PG := distancePower G (graphDiam G - 1)
  let PH := distancePower H (graphDiam H - 1)
  let PP := distancePower (G □ H) (graphDiam G + graphDiam H - 1)
  constructor
  · rintro ⟨S, ⟨-, hS_ind, hS_max⟩, rfl⟩
    let projG : Finset V := S.image Prod.fst
    let projH : Finset W := S.image Prod.snd
    have hinjG : Set.InjOn Prod.fst (S : Set (V × W)) := by
      intro p hp q hq hfst
      by_contra hpq
      have hnon := (not_adj_penultimate_boxProd_iff hconnG hconnH hpq).mp (hS_ind p hp q hq)
      exact hnon.1.1 hfst
    have hinjH : Set.InjOn Prod.snd (S : Set (V × W)) := by
      intro p hp q hq hsnd
      by_contra hpq
      have hnon := (not_adj_penultimate_boxProd_iff hconnG hconnH hpq).mp (hS_ind p hp q hq)
      exact hnon.2.1 hsnd
    have hcardG : projG.card = S.card := Finset.card_image_of_injOn hinjG
    have hcardH : projH.card = S.card := Finset.card_image_of_injOn hinjH
    have hindG : ∀ a ∈ projG, ∀ b ∈ projG, ¬PG.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      by_cases hpq : p = q
      · rw [hpq] at hadj; exact PG.irrefl hadj
      · exact ((not_adj_penultimate_boxProd_iff hconnG hconnH hpq).mp (hS_ind p hp q hq)).1.2 hadj
    have hindH : ∀ a ∈ projH, ∀ b ∈ projH, ¬PH.Adj a b := by
      intro a ha b hb hadj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      by_cases hpq : p = q
      · rw [hpq] at hadj; exact PH.irrefl hadj
      · exact ((not_adj_penultimate_boxProd_iff hconnG hconnH hpq).mp (hS_ind p hp q hq)).2.2 hadj
    obtain ⟨IA, hsubG, hIA_max⟩ := exists_maxIndepIn PG (Finset.subset_univ projG) hindG
    obtain ⟨JB, hsubH, hJB_max⟩ := exists_maxIndepIn PH (Finset.subset_univ projH) hindH
    have hle_IA : S.card ≤ IA.card := hcardG ▸ Finset.card_le_card hsubG
    have hle_JB : S.card ≤ JB.card := hcardH ▸ Finset.card_le_card hsubH
    have hmax_one : IA = projG ∨ JB = projH := by
      by_contra hneither
      push Not at hneither
      obtain ⟨hneG, hneH⟩ := hneither
      obtain ⟨u, huIA, hu_notG⟩ :=
        Finset.exists_of_ssubset (lt_of_le_of_ne hsubG (Ne.symm hneG))
      obtain ⟨w, hwJB, hw_notH⟩ :=
        Finset.exists_of_ssubset (lt_of_le_of_ne hsubH (Ne.symm hneH))
      have huw_notS : (u, w) ∉ S := fun h =>
        hu_notG (Finset.mem_image_of_mem Prod.fst h)
      obtain ⟨q, hqS, hadj⟩ := hS_max (u, w) (Finset.mem_univ _) huw_notS
      have hne_uw : (u, w) ≠ q := fun h => huw_notS (h ▸ hqS)
      have hqG : q.1 ∈ IA := hsubG (Finset.mem_image_of_mem Prod.fst hqS)
      have hqH : q.2 ∈ JB := hsubH (Finset.mem_image_of_mem Prod.snd hqS)
      have huq1 : u ≠ q.1 := fun h => hu_notG (h ▸ Finset.mem_image_of_mem Prod.fst hqS)
      have hwq2 : w ≠ q.2 := fun h => hw_notH (h ▸ Finset.mem_image_of_mem Prod.snd hqS)
      have hnon : ¬PP.Adj (u, w) q :=
        (not_adj_penultimate_boxProd_iff hconnG hconnH hne_uw).mpr
          ⟨⟨huq1, hIA_max.2.1 u huIA q.1 hqG⟩, ⟨hwq2, hJB_max.2.1 w hwJB q.2 hqH⟩⟩
      exact hnon hadj
    refine ⟨IA, JB, hIA_max, hJB_max, ?_⟩
    rcases hmax_one with hIA_eq | hJB_eq
    · have : IA.card = S.card := by rw [hIA_eq, hcardG]
      omega
    · have : JB.card = S.card := by rw [hJB_eq, hcardH]
      omega
  · rintro ⟨IA, JB, hIA, hJB, rfl⟩
    let m : ℕ := min IA.card JB.card
    have hmA : m ≤ IA.card := Nat.min_le_left _ _
    have hmB : m ≤ JB.card := Nat.min_le_right _ _
    let eA : IA ≃ Fin IA.card := (Fintype.equivFin IA).trans (finCongr (Fintype.card_coe IA))
    let eB : JB ≃ Fin JB.card := (Fintype.equivFin JB).trans (finCongr (Fintype.card_coe JB))
    let pairFn : Fin m → V × W := fun i =>
      ((eA.symm ⟨i.1, lt_of_lt_of_le i.2 hmA⟩).1,
       (eB.symm ⟨i.1, lt_of_lt_of_le i.2 hmB⟩).1)
    have hpair_inj : Function.Injective pairFn := by
      intro i j hij
      have h1 : (eA.symm ⟨i.1, lt_of_lt_of_le i.2 hmA⟩).1 =
          (eA.symm ⟨j.1, lt_of_lt_of_le j.2 hmA⟩).1 := (Prod.mk.inj hij).1
      have hsub : eA.symm ⟨i.1, lt_of_lt_of_le i.2 hmA⟩ =
          eA.symm ⟨j.1, lt_of_lt_of_le j.2 hmA⟩ := Subtype.ext h1
      have hfin := eA.symm.injective hsub
      exact Fin.ext (Fin.mk.inj hfin)
    let S : Finset (V × W) := Finset.univ.image pairFn
    have hS_card : S.card = m := by
      rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin]
    refine ⟨S, ⟨Finset.subset_univ _, ?_, ?_⟩, hS_card⟩
    · intro p hp q hq hadj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      by_cases hij : i = j
      · rw [hij] at hadj; exact PP.irrefl hadj
      · have hne_pair : pairFn i ≠ pairFn j := fun h => hij (hpair_inj h)
        have hne1 : (pairFn i).1 ≠ (pairFn j).1 := by
          intro h1
          have hsub : eA.symm ⟨i.1, lt_of_lt_of_le i.2 hmA⟩ =
              eA.symm ⟨j.1, lt_of_lt_of_le j.2 hmA⟩ := Subtype.ext h1
          exact hij (Fin.ext (Fin.mk.inj (eA.symm.injective hsub)))
        have hne2 : (pairFn i).2 ≠ (pairFn j).2 := by
          intro h2
          have hsub : eB.symm ⟨i.1, lt_of_lt_of_le i.2 hmB⟩ =
              eB.symm ⟨j.1, lt_of_lt_of_le j.2 hmB⟩ := Subtype.ext h2
          exact hij (Fin.ext (Fin.mk.inj (eB.symm.injective hsub)))
        have hiA : (pairFn i).1 ∈ IA := (eA.symm ⟨i.1, lt_of_lt_of_le i.2 hmA⟩).2
        have hjA : (pairFn j).1 ∈ IA := (eA.symm ⟨j.1, lt_of_lt_of_le j.2 hmA⟩).2
        have hiB : (pairFn i).2 ∈ JB := (eB.symm ⟨i.1, lt_of_lt_of_le i.2 hmB⟩).2
        have hjB : (pairFn j).2 ∈ JB := (eB.symm ⟨j.1, lt_of_lt_of_le j.2 hmB⟩).2
        have hnon : ¬PP.Adj (pairFn i) (pairFn j) :=
          (not_adj_penultimate_boxProd_iff hconnG hconnH hne_pair).mpr
            ⟨⟨hne1, hIA.2.1 _ hiA _ hjA⟩, ⟨hne2, hJB.2.1 _ hiB _ hjB⟩⟩
        exact hnon hadj
    · intro ⟨u, w⟩ _ hnotS
      by_contra hno_dom
      push Not at hno_dom
      rcases le_total IA.card JB.card with hAB | hBA
      · have hm_eq : m = IA.card := Nat.min_eq_left hAB
        by_cases huIA : u ∈ IA
        · let idxA : Fin IA.card := eA ⟨u, huIA⟩
          let idx : Fin m := ⟨idxA.1, by rw [hm_eq]; exact idxA.2⟩
          have hfst_eq : (pairFn idx).1 = u := by
            dsimp [pairFn]
            have hidx_eq : (⟨idx.1, lt_of_lt_of_le idx.2 hmA⟩ : Fin IA.card) = idxA :=
              Fin.ext rfl
            rw [hidx_eq]
            change (eA.symm (eA ⟨u, huIA⟩)).1 = u
            rw [Equiv.symm_apply_apply]
          have hmemS : pairFn idx ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
          have hne_p : (u, w) ≠ pairFn idx := fun h => hnotS (h ▸ hmemS)
          have hnon :=
            (not_adj_penultimate_boxProd_iff hconnG hconnH hne_p).mp
              (hno_dom (pairFn idx) hmemS)
          exact hnon.1.1 hfst_eq.symm
        · obtain ⟨a, haIA, hua⟩ := hIA.2.2 u (Finset.mem_univ u) huIA
          let idxA : Fin IA.card := eA ⟨a, haIA⟩
          let idx : Fin m := ⟨idxA.1, by rw [hm_eq]; exact idxA.2⟩
          have hfst_eq : (pairFn idx).1 = a := by
            dsimp [pairFn]
            have hidx_eq : (⟨idx.1, lt_of_lt_of_le idx.2 hmA⟩ : Fin IA.card) = idxA :=
              Fin.ext rfl
            rw [hidx_eq]
            change (eA.symm (eA ⟨a, haIA⟩)).1 = a
            rw [Equiv.symm_apply_apply]
          have hmemS : pairFn idx ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
          have hne_p : (u, w) ≠ pairFn idx := fun h => hnotS (h ▸ hmemS)
          have hnon :=
            (not_adj_penultimate_boxProd_iff hconnG hconnH hne_p).mp
              (hno_dom (pairFn idx) hmemS)
          rw [hfst_eq] at hnon
          exact hnon.1.2 hua
      · have hm_eq : m = JB.card := Nat.min_eq_right hBA
        by_cases hwJB : w ∈ JB
        · let idxB : Fin JB.card := eB ⟨w, hwJB⟩
          let idx : Fin m := ⟨idxB.1, by rw [hm_eq]; exact idxB.2⟩
          have hsnd_eq : (pairFn idx).2 = w := by
            dsimp [pairFn]
            have hidx_eq : (⟨idx.1, lt_of_lt_of_le idx.2 hmB⟩ : Fin JB.card) = idxB :=
              Fin.ext rfl
            rw [hidx_eq]
            change (eB.symm (eB ⟨w, hwJB⟩)).1 = w
            rw [Equiv.symm_apply_apply]
          have hmemS : pairFn idx ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
          have hne_p : (u, w) ≠ pairFn idx := fun h => hnotS (h ▸ hmemS)
          have hnon :=
            (not_adj_penultimate_boxProd_iff hconnG hconnH hne_p).mp
              (hno_dom (pairFn idx) hmemS)
          exact hnon.2.1 hsnd_eq.symm
        · obtain ⟨b, hbJB, hwb⟩ := hJB.2.2 w (Finset.mem_univ w) hwJB
          let idxB : Fin JB.card := eB ⟨b, hbJB⟩
          let idx : Fin m := ⟨idxB.1, by rw [hm_eq]; exact idxB.2⟩
          have hsnd_eq : (pairFn idx).2 = b := by
            dsimp [pairFn]
            have hidx_eq : (⟨idx.1, lt_of_lt_of_le idx.2 hmB⟩ : Fin JB.card) = idxB :=
              Fin.ext rfl
            rw [hidx_eq]
            change (eB.symm (eB ⟨b, hbJB⟩)).1 = b
            rw [Equiv.symm_apply_apply]
          have hmemS : pairFn idx ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
          have hne_p : (u, w) ≠ pairFn idx := fun h => hnotS (h ▸ hmemS)
          have hnon :=
            (not_adj_penultimate_boxProd_iff hconnG hconnH hne_p).mp
              (hno_dom (pairFn idx) hmemS)
          rw [hsnd_eq] at hnon
          exact hnon.2.2 hwb

/-- **Penultimate-Power Factor Theorem**:
If `G` and `H` are connected nontrivial finite graphs and the penultimate power
`(G □ H)^(graphDiam G + graphDiam H - 1)` is well-covered, then at least one of
`G^(graphDiam G - 1)` or `H^(graphDiam H - 1)` is well-covered. -/
theorem isWellCovered_penultimatePower_or [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hwc : IsWellCovered (distancePower (G □ H) (graphDiam G + graphDiam H - 1))) :
    IsWellCovered (distancePower G (graphDiam G - 1)) ∨
      IsWellCovered (distancePower H (graphDiam H - 1)) := by
  classical
  rw [← wellCoveredIn_univ_iff] at hwc ⊢
  rw [← wellCoveredIn_univ_iff]
  by_contra hneither
  push Not at hneither
  obtain ⟨hnotG, hnotH⟩ := hneither
  have hexG : ∃ IA IB : Finset V,
      MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ IA ∧
      MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ IB ∧
      IA.card < IB.card := by
    by_contra hallG
    push Not at hallG
    apply hnotG
    intro s t hs ht
    have h1 := hallG s t hs ht
    have h2 := hallG t s ht hs
    omega
  have hexH : ∃ JA JB : Finset W,
      MaxIndepIn (distancePower H (graphDiam H - 1)) Finset.univ JA ∧
      MaxIndepIn (distancePower H (graphDiam H - 1)) Finset.univ JB ∧
      JA.card < JB.card := by
    by_contra hallH
    push Not at hallH
    apply hnotH
    intro s t hs ht
    have h1 := hallH s t hs ht
    have h2 := hallH t s ht hs
    omega
  obtain ⟨IA, IB, hIA, hIB, hltG⟩ := hexG
  obtain ⟨JA, JB, hJA, hJB, hltH⟩ := hexH
  obtain ⟨Smin, hSmin, hcard_min⟩ :=
    (penultimatePower_maxIndep_card_iff hconnG hconnH (min IA.card JA.card)).mpr
      ⟨IA, JA, hIA, hJA, rfl⟩
  obtain ⟨Smax, hSmax, hcard_max⟩ :=
    (penultimatePower_maxIndep_card_iff hconnG hconnH (min IB.card JB.card)).mpr
      ⟨IB, JB, hIB, hJB, rfl⟩
  have heq := hwc Smin Smax hSmin hSmax
  rw [hcard_min, hcard_max] at heq
  omega

end PenultimateSpectrum

end TruthMines.WellCoveredProductPowers
