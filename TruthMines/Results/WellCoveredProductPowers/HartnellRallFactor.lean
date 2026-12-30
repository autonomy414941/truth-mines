module

public import TruthMines.Results.WellCoveredProductPowers.Statement
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import TruthMines.Core.Combinatorics.WellCoveredGraphs

/-!
# Hartnell–Rall Factor Inheritance for Well-Covered Cartesian Products

This module formalizes in pure-kernel Lean 4 the main structural theorems of Bert L. Hartnell and
Douglas F. Rall, *On the Cartesian product of non well-covered graphs*, Electron. J. Combin. 20(2),
Paper P21 (2013):

* `not_isWellCovered_boxProd_of_isIsolatable` (Theorem 4): if `G` has an isolatable vertex and `H`
  is not well-covered, then `G □ H` is not well-covered.
* `card_eq_or_of_disjoint_maxIndepIn` (rectangle-swap form of Lemma 5): if neither `G` nor `H` has
  an isolatable vertex and `G □ H` is well-covered, then every maximal independent set in `G`
  (resp. `H`) admits a disjoint maximal independent set, and for any disjoint maximal independent
  pairs `(IA, IB)` in `G` and `(JA, JB)` in `H`, `(IA.card = IB.card) ∨ (JA.card = JB.card)`.
* `isWellCovered_or_of_isWellCovered_boxProd` (Theorem 2, answering Topp and Volkmann's question):
  for any finite simple graphs `G` and `H`, if `G □ H` is well-covered, then `G` is well-covered
  or `H` is well-covered.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.WellCoveredProductPowers

open TruthMines.Core.Combinatorics.WellCoveredGraphs

section IsolatableObstruction

variable {V W : Type*}

/-- Symmetry of well-coveredness across `G □ H` and `H □ G`. -/
theorem isWellCovered_boxProd_comm [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hwc : IsWellCovered (G □ H)) :
    IsWellCovered (H □ G) := by
  classical
  rw [← wellCoveredIn_univ_iff] at hwc ⊢
  let swapPair : W × V → V × W := Prod.swap
  have hinj : Function.Injective swapPair := fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  have toSwap : ∀ s : Finset (W × V), MaxIndepIn (H □ G) Finset.univ s →
      MaxIndepIn (G □ H) Finset.univ (s.image swapPair) := by
    rintro s ⟨-, hind, hmax⟩
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
      apply hind p hp q hq
      rcases SimpleGraph.boxProd_adj.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨h1, h2⟩)
      · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h1, h2⟩)
    · intro ⟨v, w⟩ _ hnot
      have hwv : (w, v) ∉ s := fun h =>
        hnot (Finset.mem_image.mpr ⟨(w, v), h, rfl⟩)
      obtain ⟨⟨w', v'⟩, hmem, hadj⟩ := hmax (w, v) (Finset.mem_univ _) hwv
      refine ⟨(v', w'), Finset.mem_image.mpr ⟨(w', v'), hmem, rfl⟩, ?_⟩
      rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨h1, h2⟩)
      · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h1, h2⟩)
  intro s t hs ht
  have hcard := hwc _ _ (toSwap s hs) (toSwap t ht)
  rwa [Finset.card_image_of_injective s hinj, Finset.card_image_of_injective t hinj] at hcard

/-- Finite-set criterion for `IsIsolatable G x`: an independent `Finset` whose closed
neighborhood is exactly `Finset.univ \ {x}` witnesses `IsIsolatable G x`. -/
theorem isIsolatable_of_finset {G : SimpleGraph V} {x : V} (I : Finset V)
    (hind : ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b)
    (hdom : ∀ v : V, (v ∈ I ∨ ∃ u ∈ I, G.Adj v u) ↔ v ≠ x) :
    IsIsolatable G x := by
  rw [isIsolatable_iff]
  refine ⟨(I : Set V), ?_, ?_⟩
  · intro a ha b hb
    exact hind a ha b hb
  · intro v
    simpa using hdom v

/-- **Hartnell–Rall (2013), Theorem 4**: If `G` has an isolatable vertex and `H` is not
well-covered, then `G □ H` is not well-covered. -/
theorem not_isWellCovered_boxProd_of_isIsolatable [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x : V}
    (hx : IsIsolatable G x) (hH : ¬IsWellCovered H) :
    ¬IsWellCovered (G □ H) := by
  classical
  rw [← wellCoveredIn_univ_iff] at hH ⊢
  intro hwc
  apply hH
  intro sFirst sSecond hsFirst hsSecond
  by_contra hne
  have hex : ∃ A B : Finset W,
      MaxIndepIn H Finset.univ A ∧ MaxIndepIn H Finset.univ B ∧ B.card < A.card := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨sSecond, sFirst, hsSecond, hsFirst, hlt⟩
    · exact ⟨sFirst, sSecond, hsFirst, hsSecond, hgt⟩
  obtain ⟨A, B, hA, hB, hBA⟩ := hex
  obtain ⟨Jset, hJind, hJiso⟩ := isIsolatable_iff.mp hx
  let Ibase : Finset V := Finset.univ.filter (· ∈ Jset)
  have hIbase_ind : ∀ a ∈ Ibase, ∀ b ∈ Ibase, ¬G.Adj a b := by
    intro a ha b hb
    exact hJind a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2
  have hx_not_Ibase : x ∉ Ibase := by
    intro hmem
    exact (hJiso x).mp (Or.inl (Finset.mem_filter.mp hmem).2) rfl
  have hx_no_adj_Ibase : ∀ u ∈ Ibase, ¬G.Adj x u := by
    intro u hu hxu
    exact (hJiso x).mp (Or.inr ⟨u, (Finset.mem_filter.mp hu).2, hxu⟩) rfl
  have hIbase_cov : ∀ v : V, v ≠ x → v ∉ Ibase → ∃ u ∈ Ibase, G.Adj v u := by
    intro v hvx hvnot
    rcases (hJiso v).mpr hvx with hmem | ⟨u, hu, hvu⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩) hvnot
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, hvu⟩
  let Vrem : Finset V := Finset.univ.filter fun v => v ≠ x ∧ ¬G.Adj x v
  let Usub : Finset (V × W) := Vrem ×ˢ Finset.univ
  have hseed_sub : Ibase ×ˢ A ⊆ Usub := by
    intro ⟨u, w⟩ huw
    obtain ⟨hu, -⟩ := Finset.mem_product.mp huw
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩,
      Finset.mem_univ w⟩
    · intro hux
      rw [hux] at hu
      exact hx_not_Ibase hu
    · exact hx_no_adj_Ibase u hu
  have hseed_ind : ∀ p ∈ Ibase ×ˢ A, ∀ q ∈ Ibase ×ˢ A, ¬(G □ H).Adj p q := by
    intro ⟨u, w⟩ hp ⟨u', w'⟩ hq hadj
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp
    obtain ⟨hu', hw'⟩ := Finset.mem_product.mp hq
    rcases SimpleGraph.boxProd_adj.mp hadj with ⟨hGadj, _⟩ | ⟨hHadj, _⟩
    · exact hIbase_ind u hu u' hu' hGadj
    · exact hA.2.1 w hw w' hw' hHadj
  obtain ⟨J, hseedJ, hJU, hJ_ind, hJ_max⟩ := exists_maxIndepIn (G □ H) hseed_sub hseed_ind
  have hJ_vrem : ∀ p ∈ J, p.1 ≠ x ∧ ¬G.Adj x p.1 := by
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_product.mp (hJU hp)).1).2
  have hJ_dom_A : ∀ y : V, G.Adj x y → ∀ a ∈ A, ∃ p ∈ J, (G □ H).Adj (y, a) p := by
    intro y hxy a ha
    have hyx : y ≠ x := (G.ne_of_adj hxy).symm
    have hyI : y ∉ Ibase := fun hy => hx_no_adj_Ibase y hy hxy
    obtain ⟨u, hu, hyu⟩ := hIbase_cov y hyx hyI
    refine ⟨(u, a), hseedJ (Finset.mem_product.mpr ⟨hu, ha⟩), ?_⟩
    exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hyu, rfl⟩)
  let XA : Finset (V × W) :=
    Finset.univ.filter fun q => G.Adj x q.1 ∧ ∀ p ∈ J, ¬(G □ H).Adj q p
  let XB : Finset (V × W) :=
    Finset.univ.filter fun q => G.Adj x q.1 ∧ (∀ p ∈ J, ¬(G □ H).Adj q p) ∧ q.2 ∉ B
  have hXBA : XB ⊆ XA := by
    intro q hq
    obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1, h2⟩
  obtain ⟨L, -, hLXB, hL_ind, hL_max⟩ :=
    exists_maxIndepIn (G □ H) (Finset.empty_subset XB) (by simp)
  obtain ⟨M, hLM, hMXA, hM_ind, hM_max⟩ :=
    exists_maxIndepIn (G □ H) (hLXB.trans hXBA) hL_ind
  let fibA : Finset (V × W) := ({x} : Finset V) ×ˢ A
  let fibB : Finset (V × W) := ({x} : Finset V) ×ˢ B
  let totA : Finset (V × W) := (J ∪ fibA) ∪ M
  let totB : Finset (V × W) := (J ∪ fibB) ∪ L
  have htotA_max : MaxIndepIn (G □ H) Finset.univ totA := by
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro p hp q hq hadj
      simp only [totA, Finset.mem_union] at hp hq
      rcases hp with (hpJ | hpF) | hpM <;>
        rcases hq with (hqJ | hqF) | hqM
      · exact hJ_ind p hpJ q hqJ hadj
      · obtain ⟨hqx, _⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hqx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hqx] at h1
          exact (hJ_vrem p hpJ).2 h1.symm
        · exact (hJ_vrem p hpJ).1 (h2.trans hqx)
      · exact ((Finset.mem_filter.mp (hMXA hqM)).2.2 p hpJ) hadj.symm
      · obtain ⟨hpx, _⟩ := Finset.mem_product.mp hpF
        rw [Finset.mem_singleton] at hpx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hpx] at h1
          exact (hJ_vrem q hqJ).2 h1
        · exact (hJ_vrem q hqJ).1 (h2.symm.trans hpx)
      · obtain ⟨hpx, hpa⟩ := Finset.mem_product.mp hpF
        obtain ⟨hqx, hqa⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hpx hqx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hpx, hqx] at h1
          exact G.irrefl h1
        · exact hA.2.1 p.2 hpa q.2 hqa h1
      · obtain ⟨hpx, hpa⟩ := Finset.mem_product.mp hpF
        rw [Finset.mem_singleton] at hpx
        obtain ⟨_, hq_adj, hq_noJ⟩ := Finset.mem_filter.mp (hMXA hqM)
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpa
          obtain ⟨r, hrJ, hqr⟩ := hJ_dom_A q.1 hq_adj q.2 hpa
          exact hq_noJ r hrJ hqr
        · rw [← h2, hpx] at hq_adj
          exact G.irrefl hq_adj
      · exact ((Finset.mem_filter.mp (hMXA hpM)).2.2 q hqJ) hadj
      · obtain ⟨hqx, hqa⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hqx
        obtain ⟨_, hp_adj, hp_noJ⟩ := Finset.mem_filter.mp (hMXA hpM)
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [← h2] at hqa
          obtain ⟨r, hrJ, hpr⟩ := hJ_dom_A p.1 hp_adj p.2 hqa
          exact hp_noJ r hrJ hpr
        · rw [h2, hqx] at hp_adj
          exact G.irrefl hp_adj
      · exact hM_ind p hpM q hqM hadj
    · intro ⟨u, w⟩ _ hnot
      by_cases hux : u = x
      · subst hux
        have hwA : w ∉ A := fun hw =>
          hnot (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hw⟩)))
        obtain ⟨a, haA, hwa⟩ := hA.2.2 w (Finset.mem_univ w) hwA
        refine ⟨(u, a), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, haA⟩)), ?_⟩
        exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hwa, rfl⟩)
      · by_cases hxadj : G.Adj x u
        · by_cases hdomJ : ∃ p ∈ J, (G □ H).Adj (u, w) p
          · obtain ⟨p, hpJ, hadj⟩ := hdomJ
            exact ⟨p, Finset.mem_union_left _ (Finset.mem_union_left _ hpJ), hadj⟩
          · push Not at hdomJ
            have hmemXA : (u, w) ∈ XA :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxadj, hdomJ⟩
            have hnotM : (u, w) ∉ M := fun hm => hnot (Finset.mem_union_right _ hm)
            obtain ⟨m, hmM, hadj⟩ := hM_max (u, w) hmemXA hnotM
            exact ⟨m, Finset.mem_union_right _ hmM, hadj⟩
        · have hmemU : (u, w) ∈ Usub :=
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux, hxadj⟩,
              Finset.mem_univ w⟩
          have hnotJ : (u, w) ∉ J := fun hj =>
            hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
          obtain ⟨p, hpJ, hadj⟩ := hJ_max (u, w) hmemU hnotJ
          exact ⟨p, Finset.mem_union_left _ (Finset.mem_union_left _ hpJ), hadj⟩
  have htotB_max : MaxIndepIn (G □ H) Finset.univ totB := by
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro p hp q hq hadj
      simp only [totB, Finset.mem_union] at hp hq
      rcases hp with (hpJ | hpF) | hpL <;>
        rcases hq with (hqJ | hqF) | hqL
      · exact hJ_ind p hpJ q hqJ hadj
      · obtain ⟨hqx, _⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hqx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hqx] at h1
          exact (hJ_vrem p hpJ).2 h1.symm
        · exact (hJ_vrem p hpJ).1 (h2.trans hqx)
      · exact ((Finset.mem_filter.mp (hLXB hqL)).2.2.1 p hpJ) hadj.symm
      · obtain ⟨hpx, _⟩ := Finset.mem_product.mp hpF
        rw [Finset.mem_singleton] at hpx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [hpx] at h1
          exact (hJ_vrem q hqJ).2 h1
        · exact (hJ_vrem q hqJ).1 (h2.symm.trans hpx)
      · obtain ⟨hpx, hpb⟩ := Finset.mem_product.mp hpF
        obtain ⟨hqx, hqb⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hpx hqx
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hpx, hqx] at h1
          exact G.irrefl h1
        · exact hB.2.1 p.2 hpb q.2 hqb h1
      · obtain ⟨hpx, hpb⟩ := Finset.mem_product.mp hpF
        rw [Finset.mem_singleton] at hpx
        obtain ⟨_, hq_adj, _, hq_notB⟩ := Finset.mem_filter.mp (hLXB hqL)
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpb
          exact hq_notB hpb
        · rw [← h2, hpx] at hq_adj
          exact G.irrefl hq_adj
      · exact ((Finset.mem_filter.mp (hLXB hpL)).2.2.1 q hqJ) hadj
      · obtain ⟨hqx, hqb⟩ := Finset.mem_product.mp hqF
        rw [Finset.mem_singleton] at hqx
        obtain ⟨_, hp_adj, _, hp_notB⟩ := Finset.mem_filter.mp (hLXB hpL)
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [← h2] at hqb
          exact hp_notB hqb
        · rw [h2, hqx] at hp_adj
          exact G.irrefl hp_adj
      · exact hL_ind p hpL q hqL hadj
    · intro ⟨u, w⟩ _ hnot
      by_cases hux : u = x
      · subst hux
        have hwB : w ∉ B := fun hw =>
          hnot (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hw⟩)))
        obtain ⟨b, hbB, hwb⟩ := hB.2.2 w (Finset.mem_univ w) hwB
        refine ⟨(u, b), Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hbB⟩)), ?_⟩
        exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hwb, rfl⟩)
      · by_cases hxadj : G.Adj x u
        · by_cases hdomJ : ∃ p ∈ J, (G □ H).Adj (u, w) p
          · obtain ⟨p, hpJ, hadj⟩ := hdomJ
            exact ⟨p, Finset.mem_union_left _ (Finset.mem_union_left _ hpJ), hadj⟩
          · push Not at hdomJ
            by_cases hwB : w ∈ B
            · refine ⟨(x, w), Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_product.mpr ⟨Finset.mem_singleton_self x, hwB⟩)), ?_⟩
              exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hxadj.symm, rfl⟩)
            · have hmemXB : (u, w) ∈ XB :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxadj, hdomJ, hwB⟩
              have hnotL : (u, w) ∉ L := fun hl => hnot (Finset.mem_union_right _ hl)
              obtain ⟨l, hlL, hadj⟩ := hL_max (u, w) hmemXB hnotL
              exact ⟨l, Finset.mem_union_right _ hlL, hadj⟩
        · have hmemU : (u, w) ∈ Usub :=
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hux, hxadj⟩,
              Finset.mem_univ w⟩
          have hnotJ : (u, w) ∉ J := fun hj =>
            hnot (Finset.mem_union_left _ (Finset.mem_union_left _ hj))
          obtain ⟨p, hpJ, hadj⟩ := hJ_max (u, w) hmemU hnotJ
          exact ⟨p, Finset.mem_union_left _ (Finset.mem_union_left _ hpJ), hadj⟩
  have hdisj_JA : Disjoint J fibA := by
    rw [Finset.disjoint_left]
    intro p hpJ hpF
    exact (hJ_vrem p hpJ).1 (Finset.mem_singleton.mp (Finset.mem_product.mp hpF).1)
  have hdisj_JB : Disjoint J fibB := by
    rw [Finset.disjoint_left]
    intro p hpJ hpF
    exact (hJ_vrem p hpJ).1 (Finset.mem_singleton.mp (Finset.mem_product.mp hpF).1)
  have hdisj_AM : Disjoint (J ∪ fibA) M := by
    rw [Finset.disjoint_left]
    intro p hp hpM
    have hp_adj := (Finset.mem_filter.mp (hMXA hpM)).2.1
    rcases Finset.mem_union.mp hp with hpJ | hpF
    · exact (hJ_vrem p hpJ).2 hp_adj
    · rw [Finset.mem_singleton.mp (Finset.mem_product.mp hpF).1] at hp_adj
      exact G.irrefl hp_adj
  have hdisj_BL : Disjoint (J ∪ fibB) L := by
    rw [Finset.disjoint_left]
    intro p hp hpL
    have hp_adj := (Finset.mem_filter.mp (hLXB hpL)).2.1
    rcases Finset.mem_union.mp hp with hpJ | hpF
    · exact (hJ_vrem p hpJ).2 hp_adj
    · rw [Finset.mem_singleton.mp (Finset.mem_product.mp hpF).1] at hp_adj
      exact G.irrefl hp_adj
  have hcardA : totA.card = J.card + A.card + M.card := by
    dsimp only [totA, fibA]
    rw [Finset.card_union_of_disjoint hdisj_AM, Finset.card_union_of_disjoint hdisj_JA,
      Finset.card_product, Finset.card_singleton, one_mul]
  have hcardB : totB.card = J.card + B.card + L.card := by
    dsimp only [totB, fibB]
    rw [Finset.card_union_of_disjoint hdisj_BL, Finset.card_union_of_disjoint hdisj_JB,
      Finset.card_product, Finset.card_singleton, one_mul]
  have heq := hwc totA totB htotA_max htotB_max
  have hLM_card := Finset.card_le_card hLM
  omega

end IsolatableObstruction

section RectangleSwapAndFactorTheorem

variable {V W : Type*}

/-- **Rectangle-swap identity (unconditional strengthening of Hartnell–Rall Lemma 5)**:
If `G □ H` is well-covered, `(IA, IB)` are disjoint maximal independent sets of `G`, and
`(JA, JB)` are disjoint maximal independent sets of `H`, then `IA.card = IB.card` or
`JA.card = JB.card`. -/
theorem card_eq_or_of_disjoint_maxIndepIn [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hwc : IsWellCovered (G □ H))
    {IA IB : Finset V} {JA JB : Finset W}
    (hdisjG : Disjoint IA IB) (hIA : MaxIndepIn G Finset.univ IA)
    (hIB : MaxIndepIn G Finset.univ IB)
    (hdisjH : Disjoint JA JB) (hJA : MaxIndepIn H Finset.univ JA)
    (hJB : MaxIndepIn H Finset.univ JB) :
    IA.card = IB.card ∨ JA.card = JB.card := by
  classical
  rw [← wellCoveredIn_univ_iff] at hwc
  let remR : Finset (V × W) :=
    (Finset.univ.filter fun u => u ∉ IA ∧ u ∉ IB) ×ˢ
      (Finset.univ.filter fun w => w ∉ JA ∧ w ∉ JB)
  obtain ⟨K, -, hKR, hK_ind, hK_max⟩ :=
    exists_maxIndepIn (G □ H) (Finset.empty_subset remR) (by simp)
  have hK_coords : ∀ q ∈ K, (q.1 ∉ IA ∧ q.1 ∉ IB) ∧ (q.2 ∉ JA ∧ q.2 ∉ JB) := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp (hKR hq)
    exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  have diagMax : ∀ (GA GB : Finset V) (HA HB : Finset W),
      Disjoint GA GB → MaxIndepIn G Finset.univ GA → MaxIndepIn G Finset.univ GB →
      Disjoint HA HB → MaxIndepIn H Finset.univ HA → MaxIndepIn H Finset.univ HB →
      (∀ q ∈ K, (q.1 ∉ GA ∧ q.1 ∉ GB) ∧ (q.2 ∉ HA ∧ q.2 ∉ HB)) →
      (∀ u w, (u ∉ GA ∧ u ∉ GB) → (w ∉ HA ∧ w ∉ HB) → (u, w) ∈ remR) →
      MaxIndepIn (G □ H) Finset.univ (((GA ×ˢ HA) ∪ (GB ×ˢ HB)) ∪ K) ∧
        (((GA ×ˢ HA) ∪ (GB ×ˢ HB)) ∪ K).card =
          GA.card * HA.card + GB.card * HB.card + K.card := by
    intro GA GB HA HB hdG hGA hGB hdH hHA hHB hKc hmemR
    have hdisj_diag : Disjoint (GA ×ˢ HA) (GB ×ˢ HB) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact Finset.disjoint_left.mp hdG (Finset.mem_product.mp hp1).1
        (Finset.mem_product.mp hp2).1
    have hdisj_K : Disjoint ((GA ×ˢ HA) ∪ (GB ×ˢ HB)) K := by
      rw [Finset.disjoint_left]
      intro p hp hpK
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact (hKc p hpK).1.1 (Finset.mem_product.mp hp1).1
      · exact (hKc p hpK).1.2 (Finset.mem_product.mp hp2).1
    refine ⟨⟨Finset.subset_univ _, ?_, ?_⟩, ?_⟩
    · intro p hp q hq hadj
      simp only [Finset.mem_union] at hp hq
      rcases hp with (hp1 | hp2) | hpK <;>
        rcases hq with (hq1 | hq2) | hqK
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp1
        obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq1
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hGA.2.1 p.1 hpG q.1 hqG h1
        · exact hHA.2.1 p.2 hpH q.2 hqH h1
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp1
        obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq2
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpH
          exact Finset.disjoint_left.mp hdH hpH hqH
        · rw [h2] at hpG
          exact Finset.disjoint_left.mp hdG hpG hqG
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp1
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpH
          exact (hKc q hqK).2.1 hpH
        · rw [h2] at hpG
          exact (hKc q hqK).1.1 hpG
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp2
        obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq1
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [← h2] at hqH
          exact Finset.disjoint_left.mp hdH hqH hpH
        · rw [← h2] at hqG
          exact Finset.disjoint_left.mp hdG hqG hpG
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp2
        obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq2
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hGB.2.1 p.1 hpG q.1 hqG h1
        · exact hHB.2.1 p.2 hpH q.2 hqH h1
      · obtain ⟨hpG, hpH⟩ := Finset.mem_product.mp hp2
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2] at hpH
          exact (hKc q hqK).2.2 hpH
        · rw [h2] at hpG
          exact (hKc q hqK).1.2 hpG
      · obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq1
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [← h2] at hqH
          exact (hKc p hpK).2.1 hqH
        · rw [← h2] at hqG
          exact (hKc p hpK).1.1 hqG
      · obtain ⟨hqG, hqH⟩ := Finset.mem_product.mp hq2
        rcases SimpleGraph.boxProd_adj.mp hadj with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [← h2] at hqH
          exact (hKc p hpK).2.2 hqH
        · rw [← h2] at hqG
          exact (hKc p hpK).1.2 hqG
      · exact hK_ind p hpK q hqK hadj
    · intro ⟨u, w⟩ _ hnot
      by_cases huA : u ∈ GA
      · have hwA : w ∉ HA := fun hw =>
          hnot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨huA, hw⟩)))
        obtain ⟨b, hb, hwb⟩ := hHA.2.2 w (Finset.mem_univ w) hwA
        refine ⟨(u, b), Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨huA, hb⟩)), ?_⟩
        exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hwb, rfl⟩)
      · by_cases huB : u ∈ GB
        · have hwB : w ∉ HB := fun hw =>
            hnot (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_product.mpr ⟨huB, hw⟩)))
          obtain ⟨b, hb, hwb⟩ := hHB.2.2 w (Finset.mem_univ w) hwB
          refine ⟨(u, b), Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨huB, hb⟩)), ?_⟩
          exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨hwb, rfl⟩)
        · by_cases hwA : w ∈ HA
          · obtain ⟨a, ha, hua⟩ := hGA.2.2 u (Finset.mem_univ u) huA
            refine ⟨(a, w), Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_product.mpr ⟨ha, hwA⟩)), ?_⟩
            exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hua, rfl⟩)
          · by_cases hwB : w ∈ HB
            · obtain ⟨a, ha, hua⟩ := hGB.2.2 u (Finset.mem_univ u) huB
              refine ⟨(a, w), Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_product.mpr ⟨ha, hwB⟩)), ?_⟩
              exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨hua, rfl⟩)
            · have hnotK : (u, w) ∉ K := fun hk => hnot (Finset.mem_union_right _ hk)
              obtain ⟨k, hk, hadj⟩ := hK_max (u, w) (hmemR u w ⟨huA, huB⟩ ⟨hwA, hwB⟩) hnotK
              exact ⟨k, Finset.mem_union_right _ hk, hadj⟩
    · rw [Finset.card_union_of_disjoint hdisj_K, Finset.card_union_of_disjoint hdisj_diag,
        Finset.card_product, Finset.card_product]
  obtain ⟨hmPrimary, hcPrimary⟩ := diagMax IA IB JA JB hdisjG hIA hIB hdisjH hJA hJB hK_coords
    (fun u w hu hw => Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)
  obtain ⟨hmSwapped, hcSwapped⟩ := diagMax IB IA JA JB hdisjG.symm hIB hIA hdisjH hJA hJB
    (fun q hq => ⟨⟨(hK_coords q hq).1.2, (hK_coords q hq).1.1⟩, (hK_coords q hq).2⟩)
    (fun u w hu hw => Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.2, hu.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩)
  have heq := hwc _ _ hmPrimary hmSwapped
  rw [hcPrimary, hcSwapped] at heq
  have hsum : IA.card * JA.card + IB.card * JB.card = IB.card * JA.card + IA.card * JB.card :=
    Nat.add_right_cancel heq
  by_contra hneither
  push Not at hneither
  obtain ⟨hneG, hneH⟩ := hneither
  have hlt_cross : ∀ {a b c d : ℕ}, a < b → c < d → a * c + b * d ≠ b * c + a * d := by
    intro a b c d hab hcd
    have hb : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
    have hd : d = c + (d - c) := (Nat.add_sub_of_le hcd.le).symm
    have hpos : 0 < (b - a) * (d - c) :=
      Nat.mul_pos (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hcd)
    have hid : a * c + (a + (b - a)) * (c + (d - c)) =
        (a + (b - a)) * c + a * (c + (d - c)) + (b - a) * (d - c) := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    intro heq_abcd
    rw [hb, hd] at heq_abcd
    omega
  rcases Nat.lt_or_gt_of_ne hneG with hGlt | hGgt <;>
    rcases Nat.lt_or_gt_of_ne hneH with hHlt | hHgt
  · exact hlt_cross hGlt hHlt hsum
  · have hsum' : IA.card * JB.card + IB.card * JA.card = IB.card * JB.card + IA.card * JA.card := by
      omega
    exact hlt_cross hGlt hHgt hsum'
  · have hsum' : IB.card * JA.card + IA.card * JB.card = IA.card * JA.card + IB.card * JB.card := by
      omega
    exact hlt_cross hGgt hHlt hsum'
  · have hsum' : IB.card * JB.card + IA.card * JA.card = IA.card * JB.card + IB.card * JA.card := by
      omega
    exact hlt_cross hGgt hHgt hsum'

/-- **Hartnell–Rall Lemma 3 + Minimal-Intersection Exchange**:
If `G` has no isolatable vertex and every pair of disjoint maximal independent sets of `G` has
equal cardinality, then `G` is well-covered. -/
theorem isWellCovered_of_no_isolatable_of_disjoint_card_eq [Fintype V]
    {G : SimpleGraph V} (hno_iso : ∀ v : V, ¬IsIsolatable G v)
    (hdisj_eq : ∀ IA IB : Finset V, Disjoint IA IB →
      MaxIndepIn G Finset.univ IA → MaxIndepIn G Finset.univ IB → IA.card = IB.card) :
    IsWellCovered G := by
  classical
  rw [← wellCoveredIn_univ_iff]
  by_contra hnot_wc
  let indepPool : Finset (Finset V) :=
    Finset.univ.powerset.filter fun s => ∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b
  have hpool_ne : indepPool.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨Imax, hImax_mem, hImax_le⟩ := indepPool.exists_max_image Finset.card hpool_ne
  have hImax_ind : ∀ a ∈ Imax, ∀ b ∈ Imax, ¬G.Adj a b :=
    (Finset.mem_filter.mp hImax_mem).2
  have hmax_is_maxIndep : ∀ s : Finset V,
      (∀ a ∈ s, ∀ b ∈ s, ¬G.Adj a b) → s.card = Imax.card → MaxIndepIn G Finset.univ s := by
    intro s hs_ind hs_card
    refine ⟨Finset.subset_univ s, hs_ind, fun a _ has => ?_⟩
    by_contra hno
    push Not at hno
    have hins_mem : insert a s ∈ indepPool := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
        rcases Finset.mem_insert.mp hy with hy_eq | hy'
      · rw [hx_eq, hy_eq] at hxy; exact G.irrefl hxy
      · rw [hx_eq] at hxy; exact hno y hy' hxy
      · rw [hy_eq] at hxy; exact hno x hx' hxy.symm
      · exact hs_ind x hx' y hy' hxy
    have hle := hImax_le (insert a s) hins_mem
    rw [Finset.card_insert_of_notMem has, hs_card] at hle
    omega
  have hImax_mi : MaxIndepIn G Finset.univ Imax := hmax_is_maxIndep Imax hImax_ind rfl
  have hex_smaller : ∃ J : Finset V, MaxIndepIn G Finset.univ J ∧ J.card < Imax.card := by
    by_contra hall
    push Not at hall
    apply hnot_wc
    intro s t hs ht
    have hs_le : s.card ≤ Imax.card :=
      hImax_le s (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs.1, hs.2.1⟩)
    have ht_le : t.card ≤ Imax.card :=
      hImax_le t (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht.1, ht.2.1⟩)
    have hs_ge := hall s hs
    have ht_ge := hall t ht
    omega
  obtain ⟨J, hJ_mi, hJ_lt⟩ := hex_smaller
  let maxPool : Finset (Finset V) :=
    indepPool.filter fun s => s.card = Imax.card
  have hmaxPool_ne : maxPool.Nonempty :=
    ⟨Imax, Finset.mem_filter.mpr ⟨hImax_mem, rfl⟩⟩
  obtain ⟨I, hI_mem, hI_min⟩ :=
    maxPool.exists_min_image (fun s => (s ∩ J).card) hmaxPool_ne
  obtain ⟨hI_pool, hI_card⟩ := Finset.mem_filter.mp hI_mem
  have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ¬G.Adj a b := (Finset.mem_filter.mp hI_pool).2
  have hI_mi : MaxIndepIn G Finset.univ I := hmax_is_maxIndep I hI_ind hI_card
  have hnot_disj : ¬Disjoint I J := by
    intro hdisj
    have heq := hdisj_eq I J hdisj hI_mi hJ_mi
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨v, hvI, hvJ⟩ := hnot_disj
  let F : Finset V :=
    Finset.univ.filter fun w => w ∉ I.erase v ∧ ∀ u ∈ I.erase v, ¬G.Adj w u
  have hex_w : ∃ w ∈ F, w ≠ v := by
    by_contra hno_w
    push Not at hno_w
    apply hno_iso v
    refine isIsolatable_of_finset (I.erase v)
      (fun a ha b hb => hI_ind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
      (fun z => ?_)
    constructor
    · rintro (hz | ⟨u, hu, hzu⟩) hzv
      · subst hzv
        exact Finset.notMem_erase z I hz
      · subst hzv
        exact hI_ind z hvI u (Finset.mem_of_mem_erase hu) hzu
    · intro hzv
      by_contra hneither
      push Not at hneither
      have hzF : z ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hneither.1, hneither.2⟩
      exact hzv (hno_w z hzF)
  obtain ⟨w, hwF, hwv⟩ := hex_w
  obtain ⟨_, hw_not_er, hw_no_adj⟩ := Finset.mem_filter.mp hwF
  have hvw_adj : G.Adj v w := by
    by_contra hnot_adj
    let bigSet : Finset V := insert w I
    have hw_not_I : w ∉ I := by
      intro hwI
      exact hw_not_er (Finset.mem_erase.mpr ⟨hwv, hwI⟩)
    have hbig_mem : bigSet ∈ indepPool := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
        rcases Finset.mem_insert.mp hy with hy_eq | hy'
      · rw [hx_eq, hy_eq] at hxy; exact G.irrefl hxy
      · rw [hx_eq] at hxy
        by_cases hyv : y = v
        · rw [hyv] at hxy
          exact hnot_adj hxy.symm
        · exact hw_no_adj y (Finset.mem_erase.mpr ⟨hyv, hy'⟩) hxy
      · rw [hy_eq] at hxy
        by_cases hxv : x = v
        · rw [hxv] at hxy
          exact hnot_adj hxy
        · exact hw_no_adj x (Finset.mem_erase.mpr ⟨hxv, hx'⟩) hxy.symm
      · exact hI_ind x hx' y hy' hxy
    have hle := hImax_le bigSet hbig_mem
    rw [Finset.card_insert_of_notMem hw_not_I, hI_card] at hle
    omega
  have hw_not_J : w ∉ J := fun hwJ => hJ_mi.2.1 v hvJ w hwJ hvw_adj
  let Iswap : Finset V := insert w (I.erase v)
  have hIswap_pool : Iswap ∈ maxPool := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
        rcases Finset.mem_insert.mp hy with hy_eq | hy'
      · rw [hx_eq, hy_eq] at hxy; exact G.irrefl hxy
      · rw [hx_eq] at hxy; exact hw_no_adj y hy' hxy
      · rw [hy_eq] at hxy; exact hw_no_adj x hx' hxy.symm
      · exact hI_ind x (Finset.mem_of_mem_erase hx') y (Finset.mem_of_mem_erase hy') hxy
    · rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hvI]
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨v, hvI⟩
      omega
  have hinter_eq : Iswap ∩ J = (I ∩ J).erase v := by
    ext z
    simp only [Iswap, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hzv, hzI⟩, hzJ⟩
      · exact absurd hzJ hw_not_J
      · exact ⟨hzv, hzI, hzJ⟩
    · rintro ⟨hzv, hzI, hzJ⟩
      exact ⟨Or.inr ⟨hzv, hzI⟩, hzJ⟩
  have hmin_le := hI_min Iswap hIswap_pool
  rw [hinter_eq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hvI, hvJ⟩)] at hmin_le
  have hpos_inter : 0 < (I ∩ J).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvI, hvJ⟩⟩
  omega

/-- **Hartnell–Rall (2013), Theorem 2**:
If the Cartesian product `G □ H` of two finite simple graphs is well-covered, then at least one of
`G` or `H` is well-covered. -/
theorem isWellCovered_or_of_isWellCovered_boxProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hwc : IsWellCovered (G □ H)) :
    IsWellCovered G ∨ IsWellCovered H := by
  by_contra hneither
  push Not at hneither
  obtain ⟨hnotG, hnotH⟩ := hneither
  have hno_isoG : ∀ v : V, ¬IsIsolatable G v :=
    fun _ hv => not_isWellCovered_boxProd_of_isIsolatable hv hnotH hwc
  have hno_isoH : ∀ w : W, ¬IsIsolatable H w :=
    fun _ hw => not_isWellCovered_boxProd_of_isIsolatable hw hnotG (isWellCovered_boxProd_comm hwc)
  by_cases hexH : ∃ JA JB : Finset W,
      Disjoint JA JB ∧ MaxIndepIn H Finset.univ JA ∧ MaxIndepIn H Finset.univ JB ∧
        JA.card ≠ JB.card
  · obtain ⟨JA, JB, hdH, hJA, hJB, hneH⟩ := hexH
    have hdisjG : ∀ IA IB : Finset V, Disjoint IA IB →
        MaxIndepIn G Finset.univ IA → MaxIndepIn G Finset.univ IB → IA.card = IB.card := by
      intro IA IB hdG hIA hIB
      rcases card_eq_or_of_disjoint_maxIndepIn hwc hdG hIA hIB hdH hJA hJB with h | h
      · exact h
      · exact absurd h hneH
    exact hnotG (isWellCovered_of_no_isolatable_of_disjoint_card_eq hno_isoG hdisjG)
  · push Not at hexH
    exact hnotH (isWellCovered_of_no_isolatable_of_disjoint_card_eq hno_isoH hexH)

end RectangleSwapAndFactorTheorem

end TruthMines.Results.WellCoveredProductPowers
