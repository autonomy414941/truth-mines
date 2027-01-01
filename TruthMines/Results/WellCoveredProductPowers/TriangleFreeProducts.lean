module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Card
public import TruthMines.Results.WellCoveredProductPowers.HartnellRallFactor

/-!
# Well-Covered Cartesian Products of Triangle-Free Graphs and Ma–Vu–Zhang Question 1.1

This module proves the complete classification of well-covered Cartesian products of connected
nontrivial triangle-free graphs (Hartnell, Rall, and Wash, *Graphs and Combinatorics* 34, 2018,
Lemmas 3.2, 3.4, 3.5, and Corollary 3.6, combined with `TruthMines.Results.WellCoveredPrisms`) and deduces
an unconditional affirmative answer to **Question 1.1** of Ma, Vu, and Zhang (`arXiv:2611.03956`)
for all connected nontrivial triangle-free graphs of arbitrary diameter:

* `not_isWellCovered_boxProd_of_triangleFree_card_ge_3`: if `G` and `H` are connected
  triangle-free graphs on finite vertex types each of cardinality at least `3`, then `G □ H` is
  never well-covered.
* `card_eq_2_or_of_isWellCovered_boxProd_triangleFree` (Hartnell–Rall–Wash Corollary 3.6):
  if `G` and `H` are connected nontrivial triangle-free finite graphs and `G □ H` is well-covered,
  then `Fintype.card V = 2` (so `G = ⊤`) or `Fintype.card W = 2` (so `H = ⊤`).
* `hasWellCoveredPowers_or_of_triangleFree`: for any connected nontrivial triangle-free finite
  graphs `G` and `H`, `HasWellCoveredPowers (G □ H)` implies
  `HasWellCoveredPowers G ∨ HasWellCoveredPowers H`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.WellCoveredProductPowers

open TruthMines.Core.Combinatorics.WellCoveredGraphs

section TriangleFreeHelpers

variable {V W : Type*}

private theorem not_adj_of_triangleFree {G : SimpleGraph V} (hG : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) : ¬G.Adj a c := by
  classical
  exact fun hac => hG {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- Any walk from inside a set `S` to a vertex outside `S` traverses an edge leaving `S`. -/
private theorem exists_adj_leaving_finset {G : SimpleGraph V} {S : Finset V}
    {u v : V} (hu : u ∈ S) (hv : v ∉ S) (p : G.Walk u v) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ S
    · exact ih hy hv
    · exact ⟨x, hu, y, hy, hxy⟩

/-- A connected graph on at least two vertices has no isolated vertices. -/
theorem exists_adj_of_connected_card_ge_2 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (x : V) :
    ∃ y : V, G.Adj x y := by
  classical
  have hlt : ({x} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_singleton, Finset.card_univ]
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨a, ha, b, _, hab⟩ :=
    exists_adj_leaving_finset (Finset.mem_singleton_self x) hv (hconn x v).some
  rw [Finset.mem_singleton] at ha
  subst ha
  exact ⟨b, hab⟩

/-- A connected graph on exactly two vertices is complete (`= ⊤`). -/
theorem eq_top_of_connected_card_eq_2 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V = 2) :
    G = ⊤ := by
  ext x y
  rw [SimpleGraph.top_adj]
  constructor
  · exact G.ne_of_adj
  · intro hxy
    classical
    obtain ⟨z, hxz⟩ := exists_adj_of_connected_card_ge_2 hconn (by omega) x
    by_cases hzy : z = y
    · subst hzy
      exact hxz
    · exfalso
      have hsub : ({x, y, z} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      have hxz_ne : x ≠ z := G.ne_of_adj hxz
      have hx_not : x ∉ ({y, z} : Finset V) := by
        simp [hxy, hxz_ne]
      have hy_not : y ∉ ({z} : Finset V) := by
        simp [Ne.symm hzy]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_singleton, Finset.card_univ, hcard] at hle
      omega

/-- **Hartnell–Rall–Wash (2018), Lemma 3.4**:
If `G` and `H` are connected triangle-free finite graphs with `3 ≤ Fintype.card V` and
`2 ≤ Fintype.card W`, and `G` has a leaf `x`, then `G □ H` is not well-covered. -/
theorem not_isWellCovered_boxProd_of_leaf_triangleFree [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hcardV : 3 ≤ Fintype.card V) (hcardW : 2 ≤ Fintype.card W)
    {x y : V} (hxy : G.Adj x y) (hleaf : ∀ u : V, G.Adj x u → u = y) :
    ¬IsWellCovered (G □ H) := by
  classical
  have hpair_lt : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]
    omega
  obtain ⟨vOut, -, hvOut⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  obtain ⟨aIn, haIn, zNbr, hzOut, haz⟩ :=
    exists_adj_leaving_finset (by simp : y ∈ ({x, y} : Finset V)) hvOut (hconnG y vOut).some
  have hay : aIn = y := by
    rcases Finset.mem_insert.mp haIn with rfl | ha2
    · exfalso
      have hzy := hleaf zNbr haz
      exact hzOut (by simp [hzy])
    · exact Finset.mem_singleton.mp ha2
  rw [hay] at haz
  have hzx : zNbr ≠ x := fun h => hzOut (by simp [h])
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  let s : W := Classical.arbitrary W
  obtain ⟨tFirst, hst⟩ := exists_adj_of_connected_card_ge_2 hconnH hcardW s
  let S : Set (V × W) :=
    {q | ((G.Adj y q.1 ∧ q.1 ≠ x) ∧ H.Adj s q.2) ∨
      (q.1 = y ∧ (H.Adj tFirst q.2 ∧ q.2 ≠ s))}
  refine not_isWellCovered_of_leaves S ?_ (p := (x, s)) (q₁ := (y, s)) (q₂ := (x, tFirst))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp q hq hadj
    rcases hp with ⟨⟨hpy, hpx⟩, hps⟩ | ⟨hpy, hpt, hps⟩ <;>
      rcases hq with ⟨⟨hqy, hqx⟩, hqs⟩ | ⟨hqy, hqt, hqs⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact not_adj_of_triangleFree hG hpy.symm hqy h1
      · exact not_adj_of_triangleFree hH hps.symm hqs h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨h1, h2⟩
      · rw [h2] at hps
        exact not_adj_of_triangleFree hH hst hqt hps
      · rw [h2, hqy] at hpy
        exact G.irrefl hpy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at hqs
        exact not_adj_of_triangleFree hH hst hpt hqs
      · rw [← h2, hpy] at hqy
        exact G.irrefl hqy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hpy, hqy] at h1
        exact G.irrefl h1
      · exact not_adj_of_triangleFree hH hpt.symm hqt h1
  · intro q hq hadj
    rcases hq with ⟨⟨hqy, hqx⟩, hqs⟩ | ⟨hqy, hqt, hqs⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hqy_eq := hleaf q.1 h1
        rw [hqy_eq] at hqy
        exact G.irrefl hqy
      · exact hqx h2.symm
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hqs h2.symm
      · rw [← h2] at hqy
        exact (G.ne_of_adj hxy) hqy
  · intro hq
    exact (G.ne_of_adj hxy).symm (Prod.mk.inj hq).1
  · intro hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact (H.ne_of_adj hst) h2
    · exact (G.ne_of_adj hxy).symm h2
  · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxy, rfl⟩)
  · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hst, rfl⟩)
  · intro ⟨u, w⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      by_cases hux : u = x
      · exact Or.inl (by rw [hux])
      · exact Or.inr ⟨(u, tFirst), Or.inl ⟨⟨h1, hux⟩, hst⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hst, rfl⟩)⟩
    · subst h2
      exact Or.inr ⟨(zNbr, w), Or.inl ⟨⟨haz, hzx⟩, h1⟩,
        SimpleGraph.boxProd_adj.mpr (Or.inl ⟨haz, rfl⟩)⟩
  · intro ⟨u, w⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      have huy := hleaf u h1
      subst huy
      exact Or.inr ⟨(zNbr, tFirst), Or.inl ⟨⟨haz, hzx⟩, hst⟩,
        SimpleGraph.boxProd_adj.mpr (Or.inl ⟨haz, rfl⟩)⟩
    · subst h2
      by_cases hws : w = s
      · exact Or.inl (by rw [hws])
      · exact Or.inr ⟨(y, w), Or.inr ⟨rfl, h1, hws⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxy, rfl⟩)⟩

/-- **Hartnell–Rall–Wash (2018), Lemma 3.2**:
If `G` and `H` are triangle-free finite graphs where every vertex of `G` and `H` has at least two
distinct neighbors, `W` is nonempty, and `G` has an isolatable vertex, then `G □ H` is not
well-covered. -/
theorem not_isWellCovered_boxProd_of_isIsolatable_minDeg_2_triangleFree [Fintype V] [Fintype W]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hdegG : ∀ u : V, ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b)
    (hdegH : ∀ w : W, ∃ a b : W, a ≠ b ∧ H.Adj w a ∧ H.Adj w b)
    {x : V} (hx : IsIsolatable G x) :
    ¬IsWellCovered (G □ H) := by
  classical
  obtain ⟨J, hJind, hJiso⟩ := isIsolatable_iff.mp hx
  obtain ⟨yFirst, ySecond, hy_ne, hxyFirst, hxySecond⟩ := hdegG x
  let s : W := Classical.arbitrary W
  obtain ⟨tFirst, tSecond, ht_ne, hstFirst, hstSecond⟩ := hdegH s
  have hy_nonadj : ¬G.Adj yFirst ySecond :=
    not_adj_of_triangleFree hG hxyFirst.symm hxySecond
  have ht_nonadj : ¬H.Adj tFirst tSecond :=
    not_adj_of_triangleFree hH hstFirst.symm hstSecond
  let A : Set W := {w | H.Adj tFirst w ∧ w ≠ s ∧ ¬H.Adj tSecond w}
  let B : Set W := {w | H.Adj tSecond w ∧ w ≠ s}
  let S : Set (V × W) :=
    {q | (q.1 ∈ J ∧ (q.2 = tFirst ∨ q.2 = tSecond)) ∨
      (q.1 = yFirst ∧ q.2 ∈ A) ∨ (q.1 = ySecond ∧ q.2 ∈ B)}
  have hx_notJ : x ∉ J := fun h => (hJiso x).mp (Or.inl h) rfl
  have hx_noJ : ∀ u ∈ J, ¬G.Adj x u := fun u hu hxu => (hJiso x).mp (Or.inr ⟨u, hu, hxu⟩) rfl
  refine not_isWellCovered_of_leaves S ?_ (p := (x, s)) (q₁ := (x, tFirst)) (q₂ := (x, tSecond))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp q hq hadj
    rcases hp with ⟨hpJ, hpt⟩ | ⟨hpy, hpA⟩ | ⟨hpy, hpB⟩ <;>
      rcases hq with ⟨hqJ, hqt⟩ | ⟨hqy, hqA⟩ | ⟨hqy, hqB⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hJind p.1 hpJ q.1 hqJ h1
      · rcases hpt with hpt | hpt <;> rcases hqt with hqt | hqt
        · rw [hpt, hqt] at h1; exact H.irrefl h1
        · rw [hpt, hqt] at h1; exact ht_nonadj h1
        · rw [hpt, hqt] at h1; exact ht_nonadj h1.symm
        · rw [hpt, hqt] at h1; exact H.irrefl h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2] at hpt
        rcases hpt with hpt | hpt
        · have h1 := hqA.1; rw [hpt] at h1; exact H.irrefl h1
        · have h1 := hqA.1; rw [hpt] at h1; exact ht_nonadj h1
      · rw [h2, hqy] at hpJ
        exact hx_noJ yFirst hpJ hxyFirst
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2] at hpt
        rcases hpt with hpt | hpt
        · have h1 := hqB.1; rw [hpt] at h1; exact ht_nonadj h1.symm
        · have h1 := hqB.1; rw [hpt] at h1; exact H.irrefl h1
      · rw [h2, hqy] at hpJ
        exact hx_noJ ySecond hpJ hxySecond
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at hqt
        rcases hqt with hqt | hqt
        · have h1 := hpA.1; rw [hqt] at h1; exact H.irrefl h1
        · have h1 := hpA.1; rw [hqt] at h1; exact ht_nonadj h1
      · rw [← h2, hpy] at hqJ
        exact hx_noJ yFirst hqJ hxyFirst
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hpy, hqy] at h1; exact G.irrefl h1
      · exact not_adj_of_triangleFree hH hpA.1.symm hqA.1 h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hpy, hqy] at h1; exact hy_nonadj h1
      · rw [hpy, hqy] at h2; exact hy_ne h2
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at hqt
        rcases hqt with hqt | hqt
        · have h1 := hpB.1; rw [hqt] at h1; exact ht_nonadj h1.symm
        · have h1 := hpB.1; rw [hqt] at h1; exact H.irrefl h1
      · rw [← h2, hpy] at hqJ
        exact hx_noJ ySecond hqJ hxySecond
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [hpy, hqy] at h1; exact hy_nonadj h1.symm
      · rw [hpy, hqy] at h2; exact hy_ne h2.symm
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hpy, hqy] at h1; exact G.irrefl h1
      · exact not_adj_of_triangleFree hH hpB.1.symm hqB.1 h1
  · intro q hq hadj
    rcases hq with ⟨hqJ, hqt⟩ | ⟨hqy, hqA⟩ | ⟨hqy, hqB⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hx_noJ q.1 hqJ h1
      · subst h2; exact hx_notJ hqJ
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hqA.2.1 h2.symm
      · rw [← h2] at hqy; exact (G.ne_of_adj hxyFirst) hqy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hqB.2 h2.symm
      · rw [← h2] at hqy; exact (G.ne_of_adj hxySecond) hqy
  · intro hq
    exact ht_ne (Prod.mk.inj hq).2
  · exact fun hadj => by
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.irrefl h1
      · exact ht_nonadj h1
  · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hstFirst, rfl⟩)
  · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hstSecond, rfl⟩)
  · intro ⟨u, w⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      have hux : u ≠ x := (G.ne_of_adj h1).symm
      rcases (hJiso u).mpr hux with huJ | ⟨v, hvJ, huv⟩
      · exact absurd h1 (hx_noJ u huJ)
      · exact Or.inr ⟨(v, tFirst), Or.inl ⟨hvJ, Or.inl rfl⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩)⟩
    · subst h2
      by_cases hws : w = s
      · exact Or.inl (by rw [hws])
      · by_cases hwt2 : H.Adj tSecond w
        · exact Or.inr ⟨(ySecond, w), Or.inr (Or.inr ⟨rfl, hwt2, hws⟩),
            SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxySecond, rfl⟩)⟩
        · exact Or.inr ⟨(yFirst, w), Or.inr (Or.inl ⟨rfl, h1, hws, hwt2⟩),
            SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxyFirst, rfl⟩)⟩
  · intro ⟨u, w⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      have hux : u ≠ x := (G.ne_of_adj h1).symm
      rcases (hJiso u).mpr hux with huJ | ⟨v, hvJ, huv⟩
      · exact absurd h1 (hx_noJ u huJ)
      · exact Or.inr ⟨(v, tSecond), Or.inl ⟨hvJ, Or.inr rfl⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩)⟩
    · subst h2
      by_cases hws : w = s
      · exact Or.inl (by rw [hws])
      · exact Or.inr ⟨(ySecond, w), Or.inr (Or.inr ⟨rfl, h1, hws⟩),
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxySecond, rfl⟩)⟩

end TriangleFreeHelpers

section TriangleFreeClassification

variable {V W : Type*}

/-- Core directional form of Hartnell–Rall–Wash Lemma 3.5 assuming `IsWellCovered G`. -/
private theorem not_isWellCovered_boxProd_of_triangleFree_aux [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hdegG : ∀ u : V, ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b)
    (hdegH : ∀ w : W, ∃ a b : W, a ≠ b ∧ H.Adj w a ∧ H.Adj w b)
    (hno_isoG : ∀ u : V, ¬IsIsolatable G u)
    (hGwc : IsWellCovered G) :
    ¬IsWellCovered (G □ H) := by
  classical
  let y : V := Classical.arbitrary V
  let Urem : Finset V := Finset.univ.filter fun u => u ≠ y ∧ ¬G.Adj y u
  obtain ⟨I, -, hIU, hI_ind, hI_max⟩ :=
    exists_maxIndepIn G (Finset.empty_subset Urem) (by simp)
  have hI_rem : ∀ u ∈ I, u ≠ y ∧ ¬G.Adj y u :=
    fun u hu => (Finset.mem_filter.mp (hIU hu)).2
  let undomY : Finset V :=
    Finset.univ.filter fun x => G.Adj y x ∧ ∀ u ∈ I, ¬G.Adj x u
  have hundom_ne : undomY.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hno_isoG y
    refine isIsolatable_of_finset I hI_ind (fun v => ?_)
    constructor
    · rintro (hvI | ⟨u, huI, hvu⟩) hvy
      · exact (hI_rem v hvI).1 hvy
      · subst hvy
        exact (hI_rem u huI).2 hvu
    · intro hvy
      by_cases hyadj : G.Adj y v
      · have hnot_undom : v ∉ undomY := by rw [hempty]; exact Finset.notMem_empty v
        have hex_u : ∃ u ∈ I, G.Adj v u := by
          by_contra hno
          push Not at hno
          exact hnot_undom (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyadj, hno⟩)
        exact Or.inr hex_u
      · by_cases hvI : v ∈ I
        · exact Or.inl hvI
        · have hvU : v ∈ Urem :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvy, hyadj⟩
          exact Or.inr (hI_max v hvU hvI)
  obtain ⟨x, hx_mem⟩ := hundom_ne
  obtain ⟨_, hyx, hx_noI⟩ := Finset.mem_filter.mp hx_mem
  have hundom_uniq : ∀ z ∈ undomY, z = x := by
    intro z hz_mem
    by_contra hzx
    obtain ⟨_, hyz, hz_noI⟩ := Finset.mem_filter.mp hz_mem
    apply not_isWellCovered_of_leaves (I : Set V)
      (fun a ha b hb => hI_ind a ha b hb)
      (p := y) (q₁ := x) (q₂ := z)
      (fun u hu => (hI_rem u hu).2)
      (Ne.symm hzx)
      (not_adj_of_triangleFree hG hyx.symm hyz)
      hyx hyz
      (fun n hxn => by
        by_cases hny : n = y
        · exact Or.inl hny
        · have hny_nadj : ¬G.Adj y n := not_adj_of_triangleFree hG hyx hxn
          have hnI : n ∉ I := fun h => hx_noI n h hxn
          obtain ⟨b, hbI, hnb⟩ :=
            hI_max n (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hny, hny_nadj⟩) hnI
          exact Or.inr ⟨b, hbI, hnb⟩)
      (fun n hzn => by
        by_cases hny : n = y
        · exact Or.inl hny
        · have hny_nadj : ¬G.Adj y n := not_adj_of_triangleFree hG hyz hzn
          have hnI : n ∉ I := fun h => hz_noI n h hzn
          obtain ⟨b, hbI, hnb⟩ :=
            hI_max n (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hny, hny_nadj⟩) hnI
          exact Or.inr ⟨b, hbI, hnb⟩)
    exact hGwc
  obtain ⟨wA, wB, hw_ne, hxwA, hxwB⟩ := hdegG x
  have hex_w : ∃ w : V, G.Adj x w ∧ w ≠ y := by
    by_cases hA : wA = y
    · exact ⟨wB, hxwB, fun hB => hw_ne (hA.trans hB.symm)⟩
    · exact ⟨wA, hxwA, hA⟩
  obtain ⟨w, hxw, hwy⟩ := hex_w
  have hwy_nadj : ¬G.Adj y w := not_adj_of_triangleFree hG hyx hxw
  have hw_notI : w ∉ I := fun hwI => hx_noI w hwI hxw
  let sSecond : W := Classical.arbitrary W
  obtain ⟨sFirst, tWitness, hst_ne, hsSecondFirst, hsSecondWitness⟩ := hdegH sSecond
  let Tset : Set W := {t | H.Adj sSecond t ∧ t ≠ sFirst}
  let Zset : Set W := {z | H.Adj sFirst z ∧ z ≠ sSecond}
  have htWitness : tWitness ∈ Tset := ⟨hsSecondWitness, Ne.symm hst_ne⟩
  let S : Set (V × W) :=
    {q | (q.1 ∈ I ∧ q.2 = sFirst) ∨
      (G.Adj y q.1 ∧ q.2 ∈ Tset) ∨
      (q.1 = w ∧ q.2 ∈ Zset)}
  refine not_isWellCovered_of_leaves S ?_
    (p := (y, sFirst)) (q₁ := (y, sSecond)) (q₂ := (x, sFirst))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp q hq hadj
    rcases hp with ⟨hpI, hps⟩ | ⟨hpy, hpT⟩ | ⟨hpw, hpZ⟩ <;>
      rcases hq with ⟨hqI, hqs⟩ | ⟨hqy, hqT⟩ | ⟨hqw, hqZ⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hI_ind p.1 hpI q.1 hqI h1
      · rw [hps, hqs] at h1; exact H.irrefl h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2, hps] at hqT; exact hqT.2 rfl
      · rw [h2] at hpI; exact (hI_rem q.1 hpI).2 hqy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, hps] at hqZ; exact H.irrefl hqZ.1
      · rw [h2, hqw] at hpI; exact hw_notI hpI
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2, hqs] at hpT; exact hpT.2 rfl
      · rw [← h2] at hqI; exact (hI_rem p.1 hqI).2 hpy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact not_adj_of_triangleFree hG hpy.symm hqy h1
      · exact not_adj_of_triangleFree hH hpT.1.symm hqT.1 h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2] at hpT
        exact not_adj_of_triangleFree hH hsSecondFirst hqZ.1 hpT.1
      · rw [h2, hqw] at hpy; exact hwy_nadj hpy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h2, hqs] at hpZ; exact H.irrefl hpZ.1
      · rw [← h2, hpw] at hqI; exact hw_notI hqI
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at hqT
        exact not_adj_of_triangleFree hH hsSecondFirst hpZ.1 hqT.1
      · rw [← h2, hpw] at hqy; exact hwy_nadj hqy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hpw, hqw] at h1; exact G.irrefl h1
      · exact not_adj_of_triangleFree hH hpZ.1.symm hqZ.1 h1
  · intro q hq hadj
    rcases hq with ⟨hqI, hqs⟩ | ⟨hqy, hqT⟩ | ⟨hqw, hqZ⟩
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (hI_rem q.1 hqI).2 h1
      · rw [hqs] at h1; exact H.irrefl h1
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hqT.2 h2.symm
      · rw [← h2] at hqy; exact G.irrefl hqy
    · rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [← h2] at hqZ; exact H.irrefl hqZ.1
      · exact hwy (hqw.symm.trans h2.symm)
  · intro hq
    exact (H.ne_of_adj hsSecondFirst) (Prod.mk.inj hq).2
  · intro hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact (H.ne_of_adj hsSecondFirst) h2
    · exact (G.ne_of_adj hyx) h2
  · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hsSecondFirst.symm, rfl⟩)
  · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hyx, rfl⟩)
  · intro ⟨u, z⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      exact Or.inr ⟨(u, tWitness), Or.inr (Or.inl ⟨h1, htWitness⟩),
        SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hsSecondWitness, rfl⟩)⟩
    · subst h2
      by_cases hzs : z = sFirst
      · exact Or.inl (by rw [hzs])
      · exact Or.inr ⟨(x, z), Or.inr (Or.inl ⟨hyx, h1, hzs⟩),
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hyx, rfl⟩)⟩
  · intro ⟨u, z⟩ hadj
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h2
      by_cases huy : u = y
      · exact Or.inl (by rw [huy])
      · have huy_nadj : ¬G.Adj y u := not_adj_of_triangleFree hG hyx h1
        have hu_notI : u ∉ I := fun huI => hx_noI u huI h1
        obtain ⟨b, hbI, hub⟩ :=
          hI_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huy, huy_nadj⟩) hu_notI
        exact Or.inr ⟨(b, sFirst), Or.inl ⟨hbI, rfl⟩,
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hub, rfl⟩)⟩
    · subst h2
      by_cases hzs : z = sSecond
      · subst hzs
        exact Or.inr ⟨(x, tWitness), Or.inr (Or.inl ⟨hyx, htWitness⟩),
          SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hsSecondWitness, rfl⟩)⟩
      · exact Or.inr ⟨(w, z), Or.inr (Or.inr ⟨rfl, h1, hzs⟩),
          SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxw, rfl⟩)⟩

/-- **Hartnell–Rall–Wash (2018), Lemma 3.5**:
If `G` and `H` are connected triangle-free finite graphs each having at least three vertices, then
`G □ H` is not well-covered. -/
theorem not_isWellCovered_boxProd_of_triangleFree_card_ge_3 [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hcardV : 3 ≤ Fintype.card V) (hcardW : 3 ≤ Fintype.card W) :
    ¬IsWellCovered (G □ H) := by
  intro hwc
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hdegG : ∀ u : V, ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b := by
    intro u
    obtain ⟨a, hua⟩ := exists_adj_of_connected_card_ge_2 hconnG (by omega) u
    by_contra hno
    have hleaf : ∀ v : V, G.Adj u v → v = a := by
      intro v huv
      by_contra hva
      exact hno ⟨a, v, Ne.symm hva, hua, huv⟩
    exact not_isWellCovered_boxProd_of_leaf_triangleFree hconnG hconnH hG hH
      hcardV (by omega) hua hleaf hwc
  have hdegH : ∀ w : W, ∃ a b : W, a ≠ b ∧ H.Adj w a ∧ H.Adj w b := by
    intro w
    obtain ⟨a, hwa⟩ := exists_adj_of_connected_card_ge_2 hconnH (by omega) w
    by_contra hno
    have hleaf : ∀ z : W, H.Adj w z → z = a := by
      intro z hwz
      by_contra hza
      exact hno ⟨a, z, Ne.symm hza, hwa, hwz⟩
    exact not_isWellCovered_boxProd_of_leaf_triangleFree hconnH hconnG hH hG
      hcardW (by omega) hwa hleaf (isWellCovered_boxProd_comm hwc)
  have hno_isoG : ∀ u : V, ¬IsIsolatable G u :=
    fun _ hu => not_isWellCovered_boxProd_of_isIsolatable_minDeg_2_triangleFree
      hG hH hdegG hdegH hu hwc
  have hno_isoH : ∀ w : W, ¬IsIsolatable H w :=
    fun _ hw => not_isWellCovered_boxProd_of_isIsolatable_minDeg_2_triangleFree
      hH hG hdegH hdegG hw (isWellCovered_boxProd_comm hwc)
  rcases isWellCovered_or_of_isWellCovered_boxProd hwc with hGwc | hHwc
  · exact not_isWellCovered_boxProd_of_triangleFree_aux hG hH hdegG hdegH hno_isoG hGwc hwc
  · exact not_isWellCovered_boxProd_of_triangleFree_aux hH hG hdegH hdegG hno_isoH hHwc
      (isWellCovered_boxProd_comm hwc)

/-- **Hartnell–Rall–Wash (2018), Corollary 3.6**:
If `G` and `H` are connected nontrivial triangle-free finite graphs and `G □ H` is well-covered,
then at least one of `G` and `H` has exactly two vertices (and is therefore complete, `= ⊤`). -/
theorem card_eq_2_or_of_isWellCovered_boxProd_triangleFree [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hwc : IsWellCovered (G □ H)) :
    (Fintype.card V = 2 ∧ G = ⊤) ∨ (Fintype.card W = 2 ∧ H = ⊤) := by
  have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hW : 2 ≤ Fintype.card W := Fintype.one_lt_card
  by_cases hV2 : Fintype.card V = 2
  · exact Or.inl ⟨hV2, eq_top_of_connected_card_eq_2 hconnG hV2⟩
  · by_cases hW2 : Fintype.card W = 2
    · exact Or.inr ⟨hW2, eq_top_of_connected_card_eq_2 hconnH hW2⟩
    · exfalso
      exact not_isWellCovered_boxProd_of_triangleFree_card_ge_3 hconnG hconnH hG hH
        (by omega) (by omega) hwc

/-- A complete graph has the well-covered powers property. -/
theorem hasWellCoveredPowers_top {U : Type*} [Fintype U] :
    HasWellCoveredPowers (⊤ : SimpleGraph U) := by
  intro d hd
  have htop : distancePower (⊤ : SimpleGraph U) d = ⊤ := by
    ext x y
    rw [distancePower_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨h0, -⟩ hxy
      rw [hxy, SimpleGraph.dist_self] at h0
      exact lt_irrefl 0 h0
    · intro hxy
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj x y).mpr hxy)]
      exact ⟨Nat.one_pos, hd⟩
  rw [htop]
  exact isWellCovered_top

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`) Question 1.1 for Triangle-Free Graphs**:
For any two connected nontrivial triangle-free finite graphs `G` and `H`, if `G □ H` has the
well-covered powers property (or even if `G □ H` is merely well-covered), then at least one of
`G` and `H` is complete (`K₂`) and therefore has the well-covered powers property. -/
theorem hasWellCoveredPowers_or_of_triangleFree [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3)
    (hwcp : HasWellCoveredPowers (G □ H)) :
    HasWellCoveredPowers G ∨ HasWellCoveredPowers H := by
  have hwc : IsWellCovered (G □ H) := by
    have h1 := hwcp 1 (le_refl 1)
    rwa [distancePower_one] at h1
  rcases card_eq_2_or_of_isWellCovered_boxProd_triangleFree hconnG hconnH hG hH hwc with
    ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl hasWellCoveredPowers_top
  · exact Or.inr hasWellCoveredPowers_top

end TriangleFreeClassification

end TruthMines.Results.WellCoveredProductPowers
