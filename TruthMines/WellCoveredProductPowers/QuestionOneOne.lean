import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import TruthMines.WellCoveredProductPowers.PenultimatePower

/-!
# Positive Regimes, Unbounded-Diameter Constructions, and Strict Reduction for Ma–Vu–Zhang Question 1.1

This module synthesizes our first-power, triangle-free, and penultimate-power results to advance
**Question 1.1** of Haobo Ma, Thanh Vu, and Wenlin Zhang, *Well-Covered Powers: Cartesian Products
and Cayley Graphs* (`arXiv:2611.03956v1`, November 2026):

1. **Unconditional Resolution up to Product Diameter Five**
   (`hasWellCoveredPowers_or_of_diam_le_two_le_three`,
   `hasWellCoveredPowers_or_of_diam_boxProd_le_five`):
   for any connected nontrivial finite graphs `G` and `H` with `graphDiam (G □ H) ≤ 5` (or
   `graphDiam G ≤ 2` and `graphDiam H ≤ 3`), `HasWellCoveredPowers (G □ H)` implies
   `HasWellCoveredPowers G ∨ HasWellCoveredPowers H`.
2. **Arbitrary-Diameter Isolatable vs. Diameter-Two Resolution**
   (`hasWellCoveredPowers_of_isIsolatable_of_diam_le_two`):
   if `G` has an isolatable vertex (with no bound on `graphDiam G`) and `H` is connected with
   `graphDiam H ≤ 2`, then `HasWellCoveredPowers (G □ H)` implies `HasWellCoveredPowers H`.
3. **Large-Clique Transfer & Arbitrarily Large Diameter `wcp` Graphs**
   (`isWellCovered_distancePower_boxProd_top_iff`, `hasWellCoveredPowers_boxProd_top_iff`,
   `exists_connected_hasWellCoveredPowers_of_diam`):
   formalizes Ma–Vu–Zhang Lemma 2.12, Theorem 2.11, and Corollary 2.13, constructing for every
   `D ≥ 1` a connected finite graph of exact diameter `D` having the well-covered powers property
   (answering Pham and Vu's diameter-three question in Lean 4).
4. **Un-Weakened Exact Logical Reduction of Question 1.1**
   (`maVuZhangQuestionOneOne_iff_reduced`):
   proves without weakening any hypothesis or quantifier that `MaVuZhangQuestionOneOne` is
   logically equivalent (`↔`) to `ReducedHeterogeneousWcpQuestion`, restricting attention to
   connected, self-centered, non-complete graph pairs of product diameter at least `6` (`DG ≥ 2`,
   `DH ≥ 3`, not both triangle-free) satisfying first-power, penultimate-power, and
   non-isolatability constraints.
-/

set_option autoImplicit false

namespace TruthMines.WellCoveredProductPowers

open TruthMines.WellCoveredCartesianSquares
open TruthMines.WellCoveredPrisms

section SymmetryAndBoundedDiameter

variable {V W : Type*}

/-- Swap coordinates along a walk in `H □ G` to obtain a walk of equal length in `G □ H`. -/
def swapBoxWalk {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : W × V} (w : (H □ G).Walk p q) : (G □ H).Walk p.swap q.swap :=
  w.map ⟨Prod.swap, fun hadj => by
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨h1, h2⟩)
    · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h1, h2⟩)⟩

theorem length_swapBoxWalk {G : SimpleGraph V} {H : SimpleGraph W}
    {p q : W × V} (w : (H □ G).Walk p q) :
    (swapBoxWalk w).length = w.length := by
  simp [swapBoxWalk]

theorem dist_boxProd_comm {G : SimpleGraph V} {H : SimpleGraph W} (p q : W × V) :
    (H □ G).dist p q = (G □ H).dist p.swap q.swap := by
  by_cases hreach : (H □ G).Reachable p q
  · have hreach' : (G □ H).Reachable p.swap q.swap :=
      ⟨swapBoxWalk hreach.some⟩
    apply le_antisymm
    · obtain ⟨w', hw'⟩ := hreach'.exists_walk_length_eq_dist
      calc (H □ G).dist p q ≤ (swapBoxWalk w').length := SimpleGraph.dist_le (swapBoxWalk w')
        _ = w'.length := length_swapBoxWalk w'
        _ = (G □ H).dist p.swap q.swap := hw'
    · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      calc (G □ H).dist p.swap q.swap ≤ (swapBoxWalk w).length := SimpleGraph.dist_le _
        _ = w.length := length_swapBoxWalk w
        _ = (H □ G).dist p q := hw
  · have hnot' : ¬(G □ H).Reachable p.swap q.swap := fun ⟨w'⟩ =>
      hreach ⟨swapBoxWalk w'⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hreach,
      SimpleGraph.dist_eq_zero_of_not_reachable hnot']

/-- Symmetry of `HasWellCoveredPowers` across `G □ H` and `H □ G`. -/
theorem hasWellCoveredPowers_boxProd_comm [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hwcp : HasWellCoveredPowers (G □ H)) :
    HasWellCoveredPowers (H □ G) := by
  classical
  intro d hd
  have hpow := hwcp d hd
  rw [← wellCoveredIn_univ_iff] at hpow ⊢
  have hinj : Function.Injective (Prod.swap : W × V → V × W) := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  have toSwap : ∀ s : Finset (W × V),
      MaxIndepIn (distancePower (H □ G) d) Finset.univ s →
        MaxIndepIn (distancePower (G □ H) d) Finset.univ (s.image Prod.swap) := by
    rintro s ⟨-, hind, hmax⟩
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro a ha b hb hadj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      apply hind p hp q hq
      rw [distancePower_adj, dist_boxProd_comm]
      exact hadj
    · intro ⟨v, w⟩ _ hnot
      have hwv : (w, v) ∉ s := fun h =>
        hnot (Finset.mem_image.mpr ⟨(w, v), h, rfl⟩)
      obtain ⟨q, hq, hadj⟩ := hmax (w, v) (Finset.mem_univ _) hwv
      refine ⟨q.swap, Finset.mem_image.mpr ⟨q, hq, rfl⟩, ?_⟩
      rw [distancePower_adj] at hadj ⊢
      rwa [dist_boxProd_comm] at hadj
  intro s t hs ht
  have heq := hpow _ _ (toSwap s hs) (toSwap t ht)
  rwa [Finset.card_image_of_injective s hinj, Finset.card_image_of_injective t hinj] at heq

/-- **Resolution of Question 1.1 for `(graphDiam G ≤ 2, graphDiam H ≤ 3)`**:
combining Hartnell–Rall Theorem 2 at power `1` with the Penultimate-Power Factor Theorem at power
`graphDiam G + graphDiam H - 1` settles Question 1.1 whenever one factor has diameter at most `2`
and the other has diameter at most `3`. -/
theorem hasWellCoveredPowers_or_of_diam_le_two_le_three [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdG : graphDiam G ≤ 2) (hdH : graphDiam H ≤ 3)
    (hwcp : HasWellCoveredPowers (G □ H)) :
    HasWellCoveredPowers G ∨ HasWellCoveredPowers H := by
  by_cases hGwc : IsWellCovered G
  · exact Or.inl (hasWellCoveredPowers_of_isWellCovered_of_diam_le_two hconnG hGwc hdG)
  · have hposG := graphDiam_pos_of_nontrivial hconnG
    have hdG_ne_one : graphDiam G ≠ 1 := by
      intro h1
      have htop := (graphDiam_eq_one_iff_eq_top hconnG).mp h1
      rw [htop] at hGwc
      exact hGwc isWellCovered_top
    have hdG_eq : graphDiam G = 2 := by omega
    have hwcProd : IsWellCovered (G □ H) := by
      have h1 := hwcp 1 (le_refl 1)
      rwa [distancePower_one] at h1
    have hHwc : IsWellCovered H := by
      rcases isWellCovered_or_of_isWellCovered_boxProd hwcProd with h | h
      · exact absurd h hGwc
      · exact h
    by_cases hdH2 : graphDiam H ≤ 2
    · exact Or.inr (hasWellCoveredPowers_of_isWellCovered_of_diam_le_two hconnH hHwc hdH2)
    · have hdH_eq : graphDiam H = 3 := by omega
      have hpen_wc : IsWellCovered (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) :=
        hwcp (graphDiam G + graphDiam H - 1) (by omega)
      have hnot_penG : ¬IsWellCovered (distancePower G (graphDiam G - 1)) := by
        rw [hdG_eq]
        change ¬IsWellCovered (distancePower G 1)
        rwa [distancePower_one]
      have hH_sq : IsWellCovered (distancePower H 2) := by
        rcases isWellCovered_penultimatePower_or hconnG hconnH hpen_wc with hGpen | hHpen
        · exact absurd hGpen hnot_penG
        · rwa [hdH_eq] at hHpen
      refine Or.inr (fun d hd => ?_)
      by_cases hd1 : d = 1
      · rw [hd1, distancePower_one]
        exact hHwc
      · by_cases hd2 : d = 2
        · rw [hd2]
          exact hH_sq
        · rw [distancePower_eq_top_of_diam_le hconnH (by omega : graphDiam H ≤ d)]
          exact isWellCovered_top

/-- **Unconditional Resolution of Ma–Vu–Zhang Question 1.1 up to Product Diameter Five**:
for any connected nontrivial finite graphs `G` and `H` with `graphDiam (G □ H) ≤ 5`, if
`G □ H` has the well-covered powers property, then at least one of `G` and `H` has the
well-covered powers property. -/
theorem hasWellCoveredPowers_or_of_diam_boxProd_le_five [Fintype V] [Fintype W]
    [Nontrivial V] [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hconnG : G.Connected) (hconnH : H.Connected)
    (hdProd : graphDiam (G □ H) ≤ 5)
    (hwcp : HasWellCoveredPowers (G □ H)) :
    HasWellCoveredPowers G ∨ HasWellCoveredPowers H := by
  rw [graphDiam_boxProd hconnG hconnH] at hdProd
  have hposG := graphDiam_pos_of_nontrivial hconnG
  have hposH := graphDiam_pos_of_nontrivial hconnH
  by_cases hdG1 : graphDiam G = 1
  · rw [(graphDiam_eq_one_iff_eq_top hconnG).mp hdG1]
    exact Or.inl hasWellCoveredPowers_top
  · by_cases hdH1 : graphDiam H = 1
    · rw [(graphDiam_eq_one_iff_eq_top hconnH).mp hdH1]
      exact Or.inr hasWellCoveredPowers_top
    · by_cases hdG2 : graphDiam G ≤ 2
      · exact hasWellCoveredPowers_or_of_diam_le_two_le_three hconnG hconnH hdG2 (by omega) hwcp
      · exact (hasWellCoveredPowers_or_of_diam_le_two_le_three hconnH hconnG
          (by omega) (by omega) (hasWellCoveredPowers_boxProd_comm hwcp)).symm

/-- **Arbitrary-Diameter Isolatable vs. Diameter-Two Resolution of Question 1.1**:
if `G` has an isolatable vertex (with no bound on `graphDiam G`) and `H` is connected with
`graphDiam H ≤ 2`, then `IsWellCovered (G □ H)` (and in particular `HasWellCoveredPowers (G □ H)`)
forces `HasWellCoveredPowers H`. -/
theorem hasWellCoveredPowers_of_isIsolatable_of_diam_le_two [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x : V}
    (hx : IsIsolatable G x) (hconnH : H.Connected) (hdH : graphDiam H ≤ 2)
    (hwc : IsWellCovered (G □ H)) :
    HasWellCoveredPowers H := by
  have hHwc : IsWellCovered H := by
    by_contra hnotH
    exact not_isWellCovered_boxProd_of_isIsolatable hx hnotH hwc
  exact hasWellCoveredPowers_of_isWellCovered_of_diam_le_two hconnH hHwc hdH

end SymmetryAndBoundedDiameter

section LargeCliqueTransferAndReduction

variable {V U : Type*}

/-- Independence number `α(G)` of a finite simple graph. -/
noncomputable def indepNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  (@Finset.filter (Finset V) (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b)
    (Classical.decPred _) Finset.univ.powerset).sup Finset.card

/-- Maximum degree `Δ(G)` of a finite simple graph. -/
noncomputable def maxDegreeVal [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun u =>
    (@Finset.filter V (fun v => G.Adj u v) (Classical.decPred _) Finset.univ).card

theorem card_le_indepNumber [Fintype V] {G : SimpleGraph V} {s : Finset V}
    (hs : ∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b) :
    s.card ≤ indepNumber G := by
  unfold indepNumber
  refine Finset.le_sup (f := Finset.card) ?_
  exact (@Finset.mem_filter (Finset V) (fun t => ∀ a ∈ t, ∀ b ∈ t, ¬G.Adj a b)
    (Classical.decPred _) Finset.univ.powerset s).mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ s), hs⟩

theorem indepNumber_le_card [Fintype V] (G : SimpleGraph V) :
    indepNumber G ≤ Fintype.card V := by
  unfold indepNumber
  refine Finset.sup_le fun s _ => ?_
  exact Finset.card_le_univ s

theorem maxDegreeVal_add_one_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    maxDegreeVal G + 1 ≤ Fintype.card V := by
  classical
  unfold maxDegreeVal
  have hle : (Finset.univ.sup fun u : V =>
      (@Finset.filter V (fun v => G.Adj u v) (Classical.decPred _) Finset.univ).card) ≤
      Fintype.card V - 1 := by
    refine Finset.sup_le fun u _ => ?_
    have hsub : (@Finset.filter V (fun v => G.Adj u v) (Classical.decPred _) Finset.univ) ⊆
        Finset.univ.erase u := by
      intro v hv
      have hadj := ((@Finset.mem_filter V (fun z => G.Adj u z) (Classical.decPred _)
        Finset.univ v).mp hv).2
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, Finset.mem_univ v⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hc
    exact hc
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Lemma 2.12**:
For a connected finite graph `G` and complete graph `⊤` on `U` with `Nontrivial U` and
`indepNumber G ≤ Fintype.card U`, for every `d ≥ 2`, `(G □ ⊤)^d` is well-covered if and only if
`G^(d - 1)` is well-covered. -/
theorem isWellCovered_distancePower_boxProd_top_iff [Fintype V] [Fintype U]
    [Nontrivial U] {G : SimpleGraph V} (hconnG : G.Connected)
    (ht : indepNumber G ≤ Fintype.card U) {d : ℕ} (hd : 2 ≤ d) :
    IsWellCovered (distancePower (G □ (⊤ : SimpleGraph U)) d) ↔
      IsWellCovered (distancePower G (d - 1)) := by
  classical
  have hconnTop : (⊤ : SimpleGraph U).Connected := SimpleGraph.connected_top
  let PProd := distancePower (G □ (⊤ : SimpleGraph U)) d
  let PBase := distancePower G (d - 1)
  have projLift :
      (∀ S : Finset (V × U), MaxIndepIn PProd Finset.univ S →
        MaxIndepIn PBase Finset.univ (S.image Prod.fst) ∧
          (S.image Prod.fst).card = S.card) ∧
      (∀ A : Finset V, MaxIndepIn PBase Finset.univ A →
        ∃ S : Finset (V × U), MaxIndepIn PProd Finset.univ S ∧ S.card = A.card) := by
    constructor
    · rintro S ⟨-, hS_ind, hS_max⟩
      have hinj : Set.InjOn Prod.fst (S : Set (V × U)) := by
        intro p hp q hq hfst
        by_contra hpq
        have hc_ne : p.2 ≠ q.2 := fun hc => hpq (Prod.ext hfst hc)
        have hdist : (G □ (⊤ : SimpleGraph U)).dist p q = 1 := by
          rw [dist_boxProd hconnG hconnTop, hfst, SimpleGraph.dist_self, zero_add,
            SimpleGraph.dist_top_of_ne hc_ne]
        exact hS_ind p hp q hq (by rw [distancePower_adj, hdist]; omega)
      have hBase_ind : ∀ a ∈ S.image Prod.fst, ∀ b ∈ S.image Prod.fst, ¬PBase.Adj a b := by
        intro a ha b hb hadj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        rw [distancePower_adj] at hadj
        have htop_le : (⊤ : SimpleGraph U).dist p.2 q.2 ≤ 1 := by
          by_cases hc : p.2 = q.2
          · simp [hc]
          · rw [SimpleGraph.dist_top_of_ne hc]
        have hprod_dist := dist_boxProd hconnG hconnTop p.1 q.1 p.2 q.2
        exact hS_ind p hp q hq (by rw [distancePower_adj, hprod_dist]; omega)
      refine ⟨⟨Finset.subset_univ _, hBase_ind, fun u _ hu_not => ?_⟩,
        Finset.card_image_of_injOn hinj⟩
      by_contra hno
      push Not at hno
      let extA : Finset V := insert u (S.image Prod.fst)
      have hext_indG : ∀ a ∈ extA, ∀ b ∈ extA, ¬G.Adj a b := by
        intro a ha b hb hab
        have hp_adj : PBase.Adj a b := by
          rw [distancePower_adj, SimpleGraph.dist_eq_one_iff_adj.mpr hab]
          omega
        rcases Finset.mem_insert.mp ha with ha_eq | ha' <;>
          rcases Finset.mem_insert.mp hb with hb_eq | hb'
        · rw [ha_eq, hb_eq] at hab; exact G.irrefl hab
        · rw [ha_eq] at hp_adj; exact hno b hb' hp_adj
        · rw [hb_eq] at hp_adj; exact hno a ha' hp_adj.symm
        · exact hBase_ind a ha' b hb' hp_adj
      have hext_card : extA.card ≤ Fintype.card U :=
        (card_le_indepNumber hext_indG).trans ht
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_image_of_injOn hinj] at hext_card
      have hsnd_lt : (S.image Prod.snd).card < (Finset.univ : Finset U).card := by
        have hle := Finset.card_image_le (f := Prod.snd) (s := S)
        rw [Finset.card_univ]
        omega
      obtain ⟨cFree, -, hcFree⟩ := Finset.exists_mem_notMem_of_card_lt_card hsnd_lt
      have huc_notS : (u, cFree) ∉ S := fun h =>
        hcFree (Finset.mem_image_of_mem Prod.snd h)
      obtain ⟨q, hqS, hadj⟩ := hS_max (u, cFree) (Finset.mem_univ _) huc_notS
      rw [distancePower_adj, dist_boxProd hconnG hconnTop] at hadj
      have hq1_mem : q.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem Prod.fst hqS
      have huq1_ne : u ≠ q.1 := fun h => hu_not (h ▸ hq1_mem)
      have hdist_pos : 0 < G.dist u q.1 :=
        Nat.pos_of_ne_zero (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨huq1_ne, hconnG _ _⟩)
      have hdist_gt : d - 1 < G.dist u q.1 := by
        by_contra hle
        exact hno q.1 hq1_mem ⟨hdist_pos, Nat.not_lt.mp hle⟩
      have hc_ne : cFree ≠ q.2 := fun h =>
        hcFree (h ▸ Finset.mem_image_of_mem Prod.snd hqS)
      rw [SimpleGraph.dist_top_of_ne hc_ne] at hadj
      omega
    · rintro A ⟨-, hA_ind, hA_max⟩
      have hA_indG : ∀ a ∈ A, ∀ b ∈ A, ¬G.Adj a b := by
        intro a ha b hb hab
        exact hA_ind a ha b hb ⟨by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab]; omega,
          by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab]; omega⟩
      have hAU : A.card ≤ Fintype.card U := (card_le_indepNumber hA_indG).trans ht
      let eA : A ≃ Fin A.card := (Fintype.equivFin A).trans (finCongr (Fintype.card_coe A))
      let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
      let liftFn : A → V × U := fun x =>
        (x.1, eU.symm ⟨(eA x).1, lt_of_lt_of_le (eA x).2 hAU⟩)
      have hlift_inj : Function.Injective liftFn := by
        intro x y hxy
        exact Subtype.ext (Prod.mk.inj hxy).1
      let S : Finset (V × U) := Finset.univ.image liftFn
      have hS_card : S.card = A.card := by
        rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_coe]
      refine ⟨S, ⟨Finset.subset_univ _, ?_, ?_⟩, hS_card⟩
      · intro p hp q hq hadj
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hq
        by_cases hxy : x = y
        · rw [hxy] at hadj; exact PProd.irrefl hadj
        · rw [distancePower_adj, dist_boxProd hconnG hconnTop] at hadj
          have hne_fst : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          have hpos_fst : 0 < G.dist x.1 y.1 :=
            Nat.pos_of_ne_zero
              (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hne_fst, hconnG _ _⟩)
          have hgt_fst : d - 1 < G.dist x.1 y.1 := by
            by_contra hle
            exact hA_ind x.1 x.2 y.1 y.2 ⟨hpos_fst, Nat.not_lt.mp hle⟩
          have hne_snd : (liftFn x).2 ≠ (liftFn y).2 := by
            intro hsnd
            have hfin := eU.symm.injective hsnd
            exact hxy (eA.injective (Fin.ext (Fin.mk.inj hfin)))
          change 0 < G.dist x.1 y.1 + (⊤ : SimpleGraph U).dist (liftFn x).2 (liftFn y).2 ∧
            G.dist x.1 y.1 + (⊤ : SimpleGraph U).dist (liftFn x).2 (liftFn y).2 ≤ d at hadj
          rw [SimpleGraph.dist_top_of_ne hne_snd] at hadj
          omega
      · intro ⟨u, c⟩ _ hnotS
        by_cases huA : u ∈ A
        · let x : A := ⟨u, huA⟩
          have hxS : liftFn x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
          have hc_ne : c ≠ (liftFn x).2 := fun h =>
            hnotS (by
              have heq : (u, c) = liftFn x := Prod.ext rfl h
              rwa [heq])
          refine ⟨liftFn x, hxS, ?_⟩
          rw [distancePower_adj, dist_boxProd hconnG hconnTop]
          change 0 < G.dist u x.1 + (⊤ : SimpleGraph U).dist c (liftFn x).2 ∧
            G.dist u x.1 + (⊤ : SimpleGraph U).dist c (liftFn x).2 ≤ d
          rw [SimpleGraph.dist_self, zero_add, SimpleGraph.dist_top_of_ne hc_ne]
          omega
        · obtain ⟨a, haA, hua⟩ := hA_max u (Finset.mem_univ u) huA
          let x : A := ⟨a, haA⟩
          have hxS : liftFn x ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ x)
          refine ⟨liftFn x, hxS, ?_⟩
          rw [distancePower_adj] at hua ⊢
          rw [dist_boxProd hconnG hconnTop]
          have htop_le : (⊤ : SimpleGraph U).dist c (liftFn x).2 ≤ 1 := by
            by_cases hc : c = (liftFn x).2
            · simp [hc]
            · rw [SimpleGraph.dist_top_of_ne hc]
          change 0 < G.dist u a + (⊤ : SimpleGraph U).dist c (liftFn x).2 ∧
            G.dist u a + (⊤ : SimpleGraph U).dist c (liftFn x).2 ≤ d
          omega
  rw [← wellCoveredIn_univ_iff, ← wellCoveredIn_univ_iff]
  constructor
  · intro hwcProd A B hA hB
    obtain ⟨SA, hSA, hcA⟩ := projLift.2 A hA
    obtain ⟨SB, hSB, hcB⟩ := projLift.2 B hB
    have heq := hwcProd SA SB hSA hSB
    omega
  · intro hwcBase SA SB hSA hSB
    obtain ⟨hA, hcA⟩ := projLift.1 SA hSA
    obtain ⟨hB, hcB⟩ := projLift.1 SB hSB
    have heq := hwcBase _ _ hA hB
    omega

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Theorem 2.11(2)**:
If `indepNumber G ≤ Fintype.card U` (`Nontrivial U`) and `G □ ⊤` has the well-covered powers
property for connected `G`, then `G` itself has the well-covered powers property. -/
theorem hasWellCoveredPowers_of_boxProd_top [Fintype V] [Fintype U]
    [Nontrivial U] {G : SimpleGraph V} (hconnG : G.Connected)
    (ht : indepNumber G ≤ Fintype.card U)
    (hwcp : HasWellCoveredPowers (G □ (⊤ : SimpleGraph U))) :
    HasWellCoveredPowers G := by
  intro r hr
  have hpow := hwcp (r + 1) (by omega)
  have hiff := isWellCovered_distancePower_boxProd_top_iff (U := U) hconnG ht (d := r + 1) (by omega)
  simpa using hiff.mp hpow

/-- First-power fiber saturation when `maxDegreeVal G + 1 ≤ Fintype.card U`: `G □ ⊤` is
well-covered (with every maximal independent set of size `Fintype.card V`). -/
theorem isWellCovered_boxProd_top_of_maxDegree [Fintype V] [Fintype U]
    (G : SimpleGraph V) (ht : maxDegreeVal G + 1 ≤ Fintype.card U) :
    IsWellCovered (G □ (⊤ : SimpleGraph U)) := by
  classical
  rw [← wellCoveredIn_univ_iff]
  have card_eq : ∀ S : Finset (V × U),
      MaxIndepIn (G □ (⊤ : SimpleGraph U)) Finset.univ S → S.card = Fintype.card V := by
    rintro S ⟨-, hS_ind, hS_max⟩
    have hinj : Set.InjOn Prod.fst (S : Set (V × U)) := by
      intro p hp q hq hfst
      by_contra hpq
      have hc_ne : p.2 ≠ q.2 := fun hc => hpq (Prod.ext hfst hc)
      exact hS_ind p hp q hq
        (SimpleGraph.boxProd_adj.mpr (Or.inr ⟨(SimpleGraph.top_adj _ _).mpr hc_ne, hfst⟩))
    have hsurj : S.image Prod.fst = Finset.univ := by
      ext u
      simp only [Finset.mem_univ, iff_true]
      by_contra hu_not
      let nbrS : Finset (V × U) := S.filter fun q => G.Adj u q.1
      have hnbr_fst_sub : nbrS.image Prod.fst ⊆ Finset.univ.filter (fun v => G.Adj u v) := by
        intro v hv
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, (Finset.mem_filter.mp hq).2⟩
      have hnbr_inj : Set.InjOn Prod.fst (nbrS : Set (V × U)) :=
        hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
      have hnbr_card : nbrS.card ≤ maxDegreeVal G := by
        calc nbrS.card = (nbrS.image Prod.fst).card := (Finset.card_image_of_injOn hnbr_inj).symm
          _ ≤ (Finset.univ.filter fun v => G.Adj u v).card := Finset.card_le_card hnbr_fst_sub
          _ ≤ maxDegreeVal G :=
            Finset.le_sup (f := fun x => (Finset.univ.filter fun v => G.Adj x v).card)
              (Finset.mem_univ u)
      have hsnd_lt : (nbrS.image Prod.snd).card < (Finset.univ : Finset U).card := by
        have hle := Finset.card_image_le (f := Prod.snd) (s := nbrS)
        rw [Finset.card_univ]
        omega
      obtain ⟨cFree, -, hcFree⟩ := Finset.exists_mem_notMem_of_card_lt_card hsnd_lt
      have huc_notS : (u, cFree) ∉ S := fun h =>
        hu_not (Finset.mem_image_of_mem Prod.fst h)
      obtain ⟨q, hqS, hadj⟩ := hS_max (u, cFree) (Finset.mem_univ _) huc_notS
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hGadj, hceq⟩ | ⟨_, hveq⟩
      · have hq_nbr : q ∈ nbrS := Finset.mem_filter.mpr ⟨hqS, hGadj⟩
        have hmem : q.2 ∈ nbrS.image Prod.snd := Finset.mem_image_of_mem Prod.snd hq_nbr
        dsimp at hceq
        rw [← hceq] at hmem
        exact hcFree hmem
      · have hmem : q.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem Prod.fst hqS
        dsimp at hveq
        rw [← hveq] at hmem
        exact hu_not hmem
    calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ = (Finset.univ : Finset V).card := by rw [hsurj]
      _ = Fintype.card V := Finset.card_univ
  intro s t hs ht
  rw [card_eq s hs, card_eq t ht]

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Theorem 2.11**:
For a connected finite graph `G` and `max (indepNumber G) (maxDegreeVal G + 1) ≤ Fintype.card U`
(`Nontrivial U`), `G □ ⊤` has the well-covered powers property if and only if `G` has the
well-covered powers property. -/
theorem hasWellCoveredPowers_boxProd_top_iff [Fintype V] [Fintype U]
    [Nontrivial U] {G : SimpleGraph V} (hconnG : G.Connected)
    (ht : max (indepNumber G) (maxDegreeVal G + 1) ≤ Fintype.card U) :
    HasWellCoveredPowers (G □ (⊤ : SimpleGraph U)) ↔ HasWellCoveredPowers G := by
  have ht_ind : indepNumber G ≤ Fintype.card U := (le_max_left _ _).trans ht
  have ht_deg : maxDegreeVal G + 1 ≤ Fintype.card U := (le_max_right _ _).trans ht
  refine ⟨hasWellCoveredPowers_of_boxProd_top hconnG ht_ind, fun hwcpG d hd => ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · rw [distancePower_one]
    exact isWellCovered_boxProd_top_of_maxDegree G ht_deg
  · exact (isWellCovered_distancePower_boxProd_top_iff hconnG ht_ind hd_gt).mpr
      (hwcpG (d - 1) (by omega))

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Corollary 2.13 (Refuting Pham–Vu's Diameter-Three
Question)**:
For every `D ≥ 1`, there exists a finite nontrivial vertex type `V` and a connected graph
`G : SimpleGraph V` having the well-covered powers property with `graphDiam G = D`. -/
theorem exists_connected_hasWellCoveredPowers_of_diam :
    ∀ D : ℕ, 1 ≤ D →
      ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
        G.Connected ∧ HasWellCoveredPowers G ∧ graphDiam G = D
  | 0, h => absurd h (by omega)
  | 1, _ =>
    ⟨Bool, inferInstance, inferInstance, ⊤, SimpleGraph.connected_top, hasWellCoveredPowers_top,
      (graphDiam_eq_one_iff_eq_top SimpleGraph.connected_top).mpr rfl⟩
  | D + 2, _ => by
    obtain ⟨V, hFV, hNV, G, hconnG, hwcpG, hdG⟩ :=
      exists_connected_hasWellCoveredPowers_of_diam (D + 1) (by omega)
    let _ : Fintype V := hFV
    have : Nontrivial V := hNV
    have : Nonempty V := hconnG.nonempty
    let k : ℕ := Fintype.card V + 1
    have hk_nt : Nontrivial (Fin k) := by
      refine Fin.nontrivial_iff_two_le.mpr ?_
      have : 2 ≤ Fintype.card V := Fintype.one_lt_card
      omega
    have : Nontrivial (Fin k) := hk_nt
    have hconnTop : (⊤ : SimpleGraph (Fin k)).Connected := SimpleGraph.connected_top
    have ht : max (indepNumber G) (maxDegreeVal G + 1) ≤ Fintype.card (Fin k) := by
      rw [Fintype.card_fin]
      have h1 := indepNumber_le_card G
      have h2 := maxDegreeVal_add_one_le_card G
      omega
    refine ⟨V × Fin k, inferInstance, inferInstance, G □ (⊤ : SimpleGraph (Fin k)),
      connected_boxProd hconnG hconnTop,
      (hasWellCoveredPowers_boxProd_top_iff hconnG ht).mpr hwcpG, ?_⟩
    rw [graphDiam_boxProd hconnG hconnTop, hdG,
      (graphDiam_eq_one_iff_eq_top hconnTop).mpr rfl]

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Question 1.1** for connected nontrivial finite simple
graphs. -/
def MaVuZhangQuestionOneOne : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → HasWellCoveredPowers (G □ H) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-- **Strictly Reduced Remainder of Ma–Vu–Zhang Question 1.1**:
both factors are self-centered, have diameter at least `2` with product diameter at least `6`, are
not both triangle-free, satisfy first-power and penultimate-power factor inheritance, and admit no
isolatable vertex against a non-well-covered partner. -/
def ReducedHeterogeneousWcpQuestion : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    IsSelfCentered G → IsSelfCentered H →
    2 ≤ graphDiam G → 2 ≤ graphDiam H → 6 ≤ graphDiam (G □ H) →
    ¬(G.CliqueFree 3 ∧ H.CliqueFree 3) →
    (IsWellCovered G ∨ IsWellCovered H) →
    (IsWellCovered (distancePower G (graphDiam G - 1)) ∨
      IsWellCovered (distancePower H (graphDiam H - 1))) →
    (¬IsWellCovered H → ∀ u : V, ¬IsIsolatable G u) →
    (¬IsWellCovered G → ∀ w : W, ¬IsIsolatable H w) →
    HasWellCoveredPowers (G □ H) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-- **Un-Weakened Exact Logical Reduction of Ma–Vu–Zhang Question 1.1**:
`MaVuZhangQuestionOneOne` holds in full generality if and only if `ReducedHeterogeneousWcpQuestion`
holds on the strictly narrowed residual class (`graphDiam (G □ H) ≥ 6`, self-centered non-complete
factors, not both triangle-free, satisfying first-power, penultimate-power, and non-isolatability
conditions). -/
theorem maVuZhangQuestionOneOne_iff_reduced :
    MaVuZhangQuestionOneOne ↔ ReducedHeterogeneousWcpQuestion := by
  constructor
  · intro hAll V W _ _ _ _ G H hconnG hconnH _ _ _ _ _ _ _ _ _ _ hwcp
    exact hAll V W G H hconnG hconnH hwcp
  · intro hRed V W _ _ _ _ G H hconnG hconnH hwcp
    by_cases hdProd : graphDiam (G □ H) ≤ 5
    · exact hasWellCoveredPowers_or_of_diam_boxProd_le_five hconnG hconnH hdProd hwcp
    · have hposG := graphDiam_pos_of_nontrivial hconnG
      have hposH := graphDiam_pos_of_nontrivial hconnH
      by_cases hdG1 : graphDiam G = 1
      · rw [(graphDiam_eq_one_iff_eq_top hconnG).mp hdG1]
        exact Or.inl hasWellCoveredPowers_top
      · by_cases hdH1 : graphDiam H = 1
        · rw [(graphDiam_eq_one_iff_eq_top hconnH).mp hdH1]
          exact Or.inr hasWellCoveredPowers_top
        · by_cases htf : G.CliqueFree 3 ∧ H.CliqueFree 3
          · exact hasWellCoveredPowers_or_of_triangleFree hconnG hconnH htf.1 htf.2 hwcp
          · obtain ⟨hscG, hscH⟩ :=
              isSelfCentered_factors_of_hasWellCoveredPowers_boxProd hconnG hconnH hwcp
            have hwc1 : IsWellCovered (G □ H) := by
              have h1 := hwcp 1 (le_refl 1)
              rwa [distancePower_one] at h1
            have hpen : IsWellCovered (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) :=
              hwcp (graphDiam G + graphDiam H - 1) (by omega)
            exact hRed V W G H hconnG hconnH hscG hscH (by omega) (by omega) (by omega) htf
              (isWellCovered_or_of_isWellCovered_boxProd hwc1)
              (isWellCovered_penultimatePower_or hconnG hconnH hpen)
              (fun hnotH _ hu => not_isWellCovered_boxProd_of_isIsolatable hu hnotH hwc1)
              (fun hnotG _ hw => not_isWellCovered_boxProd_of_isIsolatable hw hnotG
                (isWellCovered_boxProd_comm hwc1))
              hwcp

end LargeCliqueTransferAndReduction

end TruthMines.WellCoveredProductPowers
