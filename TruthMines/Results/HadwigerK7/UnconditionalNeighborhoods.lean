module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import TruthMines.Results.HadwigerK7.CliqueMinors
public import TruthMines.Results.HadwigerK7.CriticalObstructions
public import TruthMines.Results.HadwigerK7.NeighborhoodStructure

/-!
# Unconditional Mader-Free Degree-8 and Degree-9 Neighborhood Theorems for `K_7`-Minor-Free Graphs

Completes the unconditional, Mader-connectivity-free and computer-free formalization of the local
degree-`8` and degree-`9` neighborhood theorems of Rolek, Song, and Thomas (*European J. Combin.*
**110** (2023), 103711, Theorem 1.2(ii)–(iii)) for `8`-minor-critical `K_7`-minor-free graphs, together with
an `(α₀, c(h₀))`-augmented Kempe star-forest minor lift:

1. `hasCliqueMinor_of_indep_kempe_star_forest_with_alpha_hub`: upgrades
   `hasCliqueMinor_of_indep_kempe_star_forest` by proving that any designated hub `h₀ ∈ N_G(u) \ I`
   (`π h₀ = h₀`) is joined by a `7`th-color `(c(h₀), α₀)`-prechain avoiding `{u} ∪ I` to at least
   one vertex `y ∈ I`, adding an extra edge `(h₀, y)` without losing branch-set disjointness.
2. `exists_four_clique_of_degree_eight`, `exists_two_disjoint_four_cliques_of_degree_eight`, and
   `exists_two_five_cliques_of_degree_eight`: proves unconditionally and without Mader's
   `7`-connectivity theorem that every degree-`8` vertex `u` of an `8`-minor-critical
   `K_7`-minor-free graph has `N_G(u)` partitioned into two vertex-disjoint `4`-cliques (hence `u`
   lies in two `5`-cliques meeting only at `u`).
3. `ramsey_four_three_nine`, `one_le_inner_degree_of_degree_nine_no_four_clique`,
   `exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique`, and
   `degree_nine_neighborhood_structure`: proves unconditionally, without Mader's `7`-connectivity
   theorem and without computer case analysis, that every degree-`9` vertex `u` of an
   `8`-minor-critical `K_7`-minor-free graph either lies in a `5`-clique in `G[N_G[u]]` or satisfies
   `α(G[N_G(u)]) = 3` and `1 ≤ δ(G[N_G(u)]) ≤ 4`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

open SimpleGraph

section FactAAugmentedKempeStarForest

private lemma reflTransGen_mono_local {W : Type*} {R S : W → W → Prop}
    (h : ∀ p q : W, R p q → S p q) {x y : W}
    (hxy : Relation.ReflTransGen R x y) : Relation.ReflTransGen S x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail m q' _ hs ih => exact ih.tail (h m q' hs)

/-- The `(α₀, c(h₀))`-augmented Kempe star-forest graph on `G.neighborFinset u`, obtained from
`indepKempeStarGraph G u I π` by adding the single edge between a designated hub `h₀` and an
independent-set vertex `y`. -/
def indepKempeStarAlphaGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (I : Finset V) (π : V → V) (h₀ y : V) :
    SimpleGraph (G.neighborFinset u) where
  Adj w₁ w₂ :=
    (indepKempeStarGraph G u I π).Adj w₁ w₂ ∨
      (w₁ ≠ w₂ ∧ ((w₁.1 = h₀ ∧ w₂.1 = y) ∨ (w₁.1 = y ∧ w₂.1 = h₀)))
  symm := ⟨fun _ _ h => by
    rcases h with hadj | ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with hadj | ⟨hne, _⟩
    · exact (indepKempeStarGraph G u I π).loopless.irrefl _ hadj
    · exact hne rfl⟩

/-- **Fact-A `(α₀, c(h₀))`-Augmented Kempe Star-Forest Minor Lift Theorem**: Let `G` be a
`k`-minor-critical graph (`3 ≤ k`), let `I ⊆ G.neighborFinset u` be a nonempty independent set
attaining the Dirac bound `k + I.card = G.degree u + 2`, let `π : V → V` be an idempotent
star-forest hub map on `Z = G.neighborFinset u \ I`, and let `h₀ ∈ Z` be a designated hub
(`π h₀ = h₀`). Because `G` is not `(k - 1)`-colorable, `h₀` must reach at least one `y ∈ I` along a
`(c(h₀), α₀)`-Kempe chain in `G - u`, so if `indepKempeStarAlphaGraph G u I π h₀ y` contains a `K_r`
minor for every `y ∈ I`, then `G` contains a `K_{r+1}` minor. -/
theorem hasCliqueMinor_of_indep_kempe_star_forest_with_alpha_hub
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hCrit : IsMinorCritical G k) (hk : 3 ≤ k)
    {u : V} {I : Finset V} (hI_ne : I.Nonempty) (hI_sub : I ⊆ G.neighborFinset u)
    (hI_indep : G.IsIndepSet (I : Set V)) (hI_card : k + I.card = G.degree u + 2)
    {π : V → V}
    (hπ_mem : ∀ z ∈ G.neighborFinset u \ I, π z ∈ G.neighborFinset u \ I)
    (hπ_idem : ∀ z ∈ G.neighborFinset u \ I, π (π z) = π z)
    {h₀ : V} (hh₀_mem : h₀ ∈ G.neighborFinset u \ I) (hh₀_hub : π h₀ = h₀)
    (hMinor : ∀ y ∈ I, HasCliqueMinor (indepKempeStarAlphaGraph G u I π h₀ y) r) :
    HasCliqueMinor G (r + 1) := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := N \ I
  have hu_notI : u ∉ I := fun huI =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hI_sub huI))
  obtain ⟨y₀, hy₀I⟩ := hI_ne
  let C₀ : Finset V := insert u I
  have hC₀_card : 2 ≤ C₀.card := by
    have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨y₀, hy₀I⟩
    rw [Finset.card_insert_of_notMem hu_notI]; omega
  have hC₀_conn : (G.induce (C₀ : Set V)).Connected := by
    refine induce_connected_of_anchor (x₀ := u) (by simp [C₀]) ?_
    intro w hw
    simp only [C₀, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hw
    rcases hw with hwu | hwI
    · rw [hwu]
    · exact .single ⟨(G.mem_neighborFinset u w).mp (hI_sub hwI), by simp [C₀],
        by simp [C₀, hwI]⟩
  obtain ⟨c_full, α₀, hc_const, hc_ext⟩ :=
    exists_coloring_contracting_finset hCrit hC₀_card hC₀_conn
  have hc_on_I : ∀ y ∈ I, c_full y = α₀ := fun y hy =>
    hc_const y (Finset.mem_insert_of_mem hy)
  let W₀ : Set V := ({u}ᶜ : Set V)
  let G₀ : SimpleGraph W₀ := G.induce W₀
  let c₀ : W₀ → Fin (k - 1) := fun w => c_full w.1
  have hc₀_prop : ∀ ⦃x y : W₀⦄, G₀.Adj x y → c₀ x ≠ c₀ y := by
    intro x y hadj
    apply hc_ext x.1 y.1 hadj
    rintro ⟨hxC, hyC⟩
    have hxI : x.1 ∈ I := by
      rcases Finset.mem_insert.mp hxC with hxu | hxI
      · exact False.elim (x.2 hxu)
      · exact hxI
    have hyI : y.1 ∈ I := by
      rcases Finset.mem_insert.mp hyC with hyu | hyI
      · exact False.elim (y.2 hyu)
      · exact hyI
    exact hI_indep hxI hyI (fun h => hadj.ne (Subtype.ext h)) hadj
  have hsurj_N : ∀ β : Fin (k - 1), ∃ w ∈ N, c_full w = β := by
    intro β
    by_contra hmiss
    simp only [not_exists, not_and] at hmiss
    let c_bad (v : V) : Fin (k - 1) := if v = u then β else c_full v
    apply hCrit.not_colorable
    refine ⟨Coloring.mk c_bad ?_⟩
    intro x y hadj
    by_cases hxu : x = u
    · have hyu : y ≠ u := hxu ▸ hadj.ne.symm
      simp only [c_bad, hxu, hyu, ↓reduceIte]
      exact fun hEq => hmiss y ((G.mem_neighborFinset u y).mpr (hxu ▸ hadj)) hEq.symm
    · by_cases hyu : y = u
      · simp only [c_bad, hxu, hyu, ↓reduceIte]
        exact hmiss x ((G.mem_neighborFinset u x).mpr (hyu ▸ hadj).symm)
      · simp only [c_bad, hxu, hyu, ↓reduceIte]
        exact hc₀_prop (x := ⟨x, hxu⟩) (y := ⟨y, hyu⟩) hadj
  have hZI_disj : Disjoint Z I := Finset.disjoint_left.mpr (fun x hxZ hxI =>
    (Finset.mem_sdiff.mp hxZ).2 hxI)
  have hZ_card : Z.card = k - 2 := by
    have hunion : Z ∪ I = N := Finset.sdiff_union_of_subset hI_sub
    have hcard_u := Finset.card_union_of_disjoint hZI_disj
    rw [hunion] at hcard_u
    have hN : N.card = G.degree u := rfl
    omega
  have hy₀_notZ : y₀ ∉ Z := fun h => (Finset.mem_sdiff.mp h).2 hy₀I
  let S₁ : Finset V := insert y₀ Z
  have hS₁_card : S₁.card = k - 1 := by
    rw [Finset.card_insert_of_notMem hy₀_notZ, hZ_card]; omega
  have hfS₁_surj : Function.Surjective (fun s : S₁ => c_full s.1) := by
    intro β
    obtain ⟨w, hwN, hwβ⟩ := hsurj_N β
    by_cases hwI : w ∈ I
    · refine ⟨⟨y₀, Finset.mem_insert_self y₀ Z⟩, ?_⟩
      dsimp only; rw [hc_on_I y₀ hy₀I, ← hc_on_I w hwI, hwβ]
    · exact ⟨⟨w, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hwN, hwI⟩)⟩, hwβ⟩
  have hfS₁_inj : Function.Injective (fun s : S₁ => c_full s.1) := by
    have hcard_eq : Fintype.card S₁ = Fintype.card (Fin (k - 1)) := by
      rw [Fintype.card_coe, hS₁_card, Fintype.card_fin]
    exact (Equiv.ofBijective _
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfS₁_surj, hcard_eq⟩)).injective
  have hcZ_ne_α₀ : ∀ z ∈ Z, c_full z ≠ α₀ := by
    intro z hz hEq
    have hzy₀ : z ≠ y₀ := fun h => hy₀_notZ (h ▸ hz)
    have hsub := hfS₁_inj (a₁ := ⟨z, Finset.mem_insert_of_mem hz⟩)
      (a₂ := ⟨y₀, Finset.mem_insert_self y₀ Z⟩) (hEq.trans (hc_on_I y₀ hy₀I).symm)
    exact hzy₀ (congrArg Subtype.val hsub)
  have hcZ_inj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, c_full z₁ = c_full z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    exact congrArg Subtype.val (hfS₁_inj
      (a₁ := ⟨z₁, Finset.mem_insert_of_mem hz₁⟩)
      (a₂ := ⟨z₂, Finset.mem_insert_of_mem hz₂⟩) hEq)
  have hmem_W₀_of_N : ∀ w ∈ N, w ∈ W₀ := fun w hw hwu =>
    G.loopless.irrefl u (hwu ▸ (G.mem_neighborFinset u w).mp hw)
  have hZ_sub_N : Z ⊆ N := fun z hz => (Finset.mem_sdiff.mp hz).1
  -- Standard `(c(h), c(z))`-Kempe linkage inside `Z`
  have hkempe_link : ∀ {h z : V} (hh : h ∈ Z) (hz : z ∈ Z), h ≠ z →
      InKempeChain G₀ c₀ (c_full h) (c_full z)
        ⟨h, hmem_W₀_of_N h (hZ_sub_N hh)⟩ ⟨z, hmem_W₀_of_N z (hZ_sub_N hz)⟩ := by
    intro h z hh hz hhz
    let hW : W₀ := ⟨h, hmem_W₀_of_N h (hZ_sub_N hh)⟩
    let zW : W₀ := ⟨z, hmem_W₀_of_N z (hZ_sub_N hz)⟩
    by_contra hnot
    let D : Set W₀ := {w : W₀ | InKempeChain G₀ c₀ (c_full z) (c_full h) zW w}
    have hzD : zW ∈ D := Relation.ReflTransGen.refl
    have hh_notD : hW ∉ D := by
      intro hhD
      have hrev : ∀ {p q : W₀},
          InKempeChain G₀ c₀ (c_full z) (c_full h) p q →
          InKempeChain G₀ c₀ (c_full h) (c_full z) q p := by
        intro p q hpq
        induction hpq with
        | refl => exact Relation.ReflTransGen.refl
        | @tail m q' _ hstep ih =>
          have hsymm : KempeRel G₀ c₀ (c_full h) (c_full z) q' m :=
            ⟨hstep.1.symm, hstep.2.2.symm, hstep.2.1.symm⟩
          exact (Relation.ReflTransGen.single hsymm).trans ih
      exact hnot (hrev hhD)
    let c' : W₀ → Fin (k - 1) := kempeSwap D c₀ (c_full z) (c_full h)
    have hc'_prop : ∀ ⦃x y : W₀⦄, G₀.Adj x y → c' x ≠ c' y :=
      kempeSwap_proper (a := c_full z) (b := c_full h) (r := zW) hc₀_prop (Or.inl rfl)
    have hmiss_cz : ∀ (w : V) (hw : w ∈ N), c' ⟨w, hmem_W₀_of_N w hw⟩ ≠ c_full z := by
      intro w hw
      let wW : W₀ := ⟨w, hmem_W₀_of_N w hw⟩
      have hne_zh : c_full z ≠ c_full h := fun hEq => hhz (hcZ_inj h hh z hz hEq.symm)
      by_cases hwI : w ∈ I
      · have h1 : c₀ wW ≠ c_full z :=
          fun hEq => hcZ_ne_α₀ z hz (hEq.symm.trans (hc_on_I w hwI))
        have h2 : c₀ wW ≠ c_full h :=
          fun hEq => hcZ_ne_α₀ h hh (hEq.symm.trans (hc_on_I w hwI))
        change kempeSwap D c₀ (c_full z) (c_full h) wW ≠ c_full z
        rw [kempeSwap_eq_of_ne D c₀ h1 h2]; exact h1
      · have hwZ : w ∈ Z := Finset.mem_sdiff.mpr ⟨hw, hwI⟩
        by_cases hwz : w = z
        · have hwEq : wW = zW := Subtype.ext hwz
          change c' wW ≠ c_full z; rw [hwEq]
          dsimp [c', kempeSwap]
          have hczW : c₀ zW = c_full z := rfl
          simp [hzD, hczW, hne_zh.symm]
        · by_cases hwh : w = h
          · have hwEq : wW = hW := Subtype.ext hwh
            change c' wW ≠ c_full z; rw [hwEq]
            dsimp [c', kempeSwap]; simp only [hh_notD, ↓reduceIte]; exact hne_zh.symm
          · have h1 : c₀ wW ≠ c_full z := fun hEq => hwz (hcZ_inj w hwZ z hz hEq)
            have h2 : c₀ wW ≠ c_full h := fun hEq => hwh (hcZ_inj w hwZ h hh hEq)
            change kempeSwap D c₀ (c_full z) (c_full h) wW ≠ c_full z
            rw [kempeSwap_eq_of_ne D c₀ h1 h2]; exact h1
    let c_global (v : V) : Fin (k - 1) :=
      if hvu : v = u then c_full z else c' ⟨v, hvu⟩
    apply hCrit.not_colorable
    refine ⟨Coloring.mk c_global ?_⟩
    intro x y hadj
    by_cases hxu : x = u
    · have hyu : y ≠ u := hxu ▸ hadj.ne.symm
      simp only [c_global, hxu, hyu, ↓reduceDIte]
      exact (hmiss_cz y ((G.mem_neighborFinset u y).mpr (hxu ▸ hadj))).symm
    · by_cases hyu : y = u
      · simp only [c_global, hxu, hyu, ↓reduceDIte]
        exact hmiss_cz x ((G.mem_neighborFinset u x).mpr (hyu ▸ hadj).symm)
      · simp only [c_global, hxu, hyu, ↓reduceDIte]
        exact hc'_prop (x := ⟨x, hxu⟩) (y := ⟨y, hyu⟩) hadj
  -- Fact-A `(c(h₀), α₀)`-Kempe linkage from `h₀` to some `y ∈ I`!
  let h₀W : W₀ := ⟨h₀, hmem_W₀_of_N h₀ (hZ_sub_N hh₀_mem)⟩
  have halpha_link : ∃ (y : V) (hyI : y ∈ I),
      InKempeChain G₀ c₀ (c_full h₀) α₀ h₀W ⟨y, hmem_W₀_of_N y (hI_sub hyI)⟩ := by
    by_contra hnone
    simp only [not_exists] at hnone
    let Dα : Set W₀ := {w : W₀ | InKempeChain G₀ c₀ (c_full h₀) α₀ h₀W w}
    have hh₀D : h₀W ∈ Dα := Relation.ReflTransGen.refl
    let c' : W₀ → Fin (k - 1) := kempeSwap Dα c₀ (c_full h₀) α₀
    have hc'_prop : ∀ ⦃x y : W₀⦄, G₀.Adj x y → c' x ≠ c' y :=
      kempeSwap_proper (a := c_full h₀) (b := α₀) (r := h₀W) hc₀_prop (Or.inl rfl)
    have hne_h₀α : c_full h₀ ≠ α₀ := hcZ_ne_α₀ h₀ hh₀_mem
    have hmiss_ch₀ : ∀ (w : V) (hw : w ∈ N), c' ⟨w, hmem_W₀_of_N w hw⟩ ≠ c_full h₀ := by
      intro w hw
      let wW : W₀ := ⟨w, hmem_W₀_of_N w hw⟩
      by_cases hwI : w ∈ I
      · have hw_notD : wW ∉ Dα := hnone w hwI
        change kempeSwap Dα c₀ (c_full h₀) α₀ wW ≠ c_full h₀
        dsimp [kempeSwap]; simp only [hw_notD, ↓reduceIte]
        change c_full w ≠ c_full h₀
        rw [hc_on_I w hwI]; exact hne_h₀α.symm
      · have hwZ : w ∈ Z := Finset.mem_sdiff.mpr ⟨hw, hwI⟩
        by_cases hwh₀ : w = h₀
        · have hwEq : wW = h₀W := Subtype.ext hwh₀
          change c' wW ≠ c_full h₀; rw [hwEq]
          dsimp [c', kempeSwap]
          have hch₀W : c₀ h₀W = c_full h₀ := rfl
          simp [hh₀D, hch₀W, hne_h₀α.symm]
        · have h1 : c₀ wW ≠ c_full h₀ := fun hEq => hwh₀ (hcZ_inj w hwZ h₀ hh₀_mem hEq)
          have h2 : c₀ wW ≠ α₀ := hcZ_ne_α₀ w hwZ
          change kempeSwap Dα c₀ (c_full h₀) α₀ wW ≠ c_full h₀
          rw [kempeSwap_eq_of_ne Dα c₀ h1 h2]; exact h1
    let c_global (v : V) : Fin (k - 1) :=
      if hvu : v = u then c_full h₀ else c' ⟨v, hvu⟩
    apply hCrit.not_colorable
    refine ⟨Coloring.mk c_global ?_⟩
    intro x y hadj
    by_cases hxu : x = u
    · have hyu : y ≠ u := hxu ▸ hadj.ne.symm
      simp only [c_global, hxu, hyu, ↓reduceDIte]
      exact (hmiss_ch₀ y ((G.mem_neighborFinset u y).mpr (hxu ▸ hadj))).symm
    · by_cases hyu : y = u
      · simp only [c_global, hxu, hyu, ↓reduceDIte]
        exact hmiss_ch₀ x ((G.mem_neighborFinset u x).mpr (hyu ▸ hadj).symm)
      · simp only [c_global, hxu, hyu, ↓reduceDIte]
        exact hc'_prop (x := ⟨x, hxu⟩) (y := ⟨y, hyu⟩) hadj
  obtain ⟨y_hit, hy_hitI, hlink_α⟩ := halpha_link
  let Tα : Set W₀ := {w : W₀ | w.1 ∈ I}
  have hh₀_notTα : h₀W ∉ Tα := (Finset.mem_sdiff.mp hh₀_mem).2
  obtain ⟨CWα, tWα, hh₀_CWα, hdisj_α, htTα, hreach_α, ⟨wWα, hwCWα, hstep_α⟩⟩ :=
    exists_avoiding_prechain hh₀_notTα hy_hitI hlink_α
  let y_star : V := tWα.1
  have hy_star_I : y_star ∈ I := htTα
  let Cα : Set V := Subtype.val '' CWα
  have hh₀_Cα : h₀ ∈ Cα := ⟨h₀W, hh₀_CWα, rfl⟩
  have hu_not_Cα : u ∉ Cα := by rintro ⟨xW, _, hval⟩; exact xW.2 hval
  have hI_disj_Cα : ∀ y ∈ I, y ∉ Cα := by
    rintro y hy ⟨xW, hxCW, hval⟩
    exact Set.disjoint_left.mp hdisj_α hxCW (hval.symm ▸ hy : xW.1 ∈ I)
  have hcolor_Cα : ∀ v ∈ Cα, c_full v = c_full h₀ ∨ c_full v = α₀ := by
    rintro _ ⟨xW, hxCW, rfl⟩
    exact inKempeChain_color (c := c₀) (Or.inl rfl)
      (reflTransGen_mono_local (fun _ _ hs => hs.1) (hreach_α xW hxCW))
  have hreach_Cα : ∀ v ∈ Cα, Relation.ReflTransGen (AdjInSet G Cα) h₀ v := by
    rintro _ ⟨xW, hxCW, rfl⟩
    have hwalk := hreach_α xW hxCW
    have hmono : ∀ {a b : W₀},
        Relation.ReflTransGen
          (fun p q => KempeRel G₀ c₀ (c_full h₀) α₀ p q ∧ p ∈ CWα ∧ q ∈ CWα) a b →
        Relation.ReflTransGen (AdjInSet G Cα) a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail m q' _ hs ih =>
        exact ih.tail ⟨hs.1.1, ⟨m, hs.2.1, rfl⟩, ⟨q', hs.2.2, rfl⟩⟩
    exact hmono hwalk
  have hadj_Cα_ystar : ∃ v ∈ Cα, G.Adj v y_star :=
    ⟨wWα.1, ⟨wWα, hwCWα, rfl⟩, hstep_α.1⟩
  -- Leaf-to-hub avoiding prechains inside `Z`
  have hpre : ∀ (z : V), z ∈ Z → π z ≠ z →
      ∃ C : Set V,
        π z ∈ C ∧ z ∉ C ∧ u ∉ C ∧
        (∀ w ∈ C, c_full w = c_full (π z) ∨ c_full w = c_full z) ∧
        (∀ w ∈ C, Relation.ReflTransGen (AdjInSet G C) (π z) w) ∧
        (∃ w ∈ C, G.Adj w z) := by
    intro z hz hne_π
    have hh : π z ∈ Z := hπ_mem z hz
    let hW : W₀ := ⟨π z, hmem_W₀_of_N (π z) (hZ_sub_N hh)⟩
    let zW : W₀ := ⟨z, hmem_W₀_of_N z (hZ_sub_N hz)⟩
    have hlink := hkempe_link hh hz hne_π
    have hh_notT : hW ∉ ({zW} : Set W₀) := by
      simp only [Set.mem_singleton_iff]
      exact fun hEq => hne_π (congrArg Subtype.val hEq)
    obtain ⟨CW, tW, hhCW, hdisj, htT, hreachW, ⟨wW, hwCW, hstep⟩⟩ :=
      exists_avoiding_prechain hh_notT (Set.mem_singleton zW) hlink
    rw [Set.mem_singleton_iff] at htT; subst htT
    refine ⟨Subtype.val '' CW, ⟨hW, hhCW, rfl⟩, ?_, ?_, ?_, ?_,
      ⟨wW.1, ⟨wW, hwCW, rfl⟩, hstep.1⟩⟩
    · rintro ⟨xW, hxCW, hval⟩
      have hxEq : xW = zW := Subtype.ext hval
      exact Set.disjoint_left.mp hdisj hxCW (hxEq ▸ Set.mem_singleton zW)
    · rintro ⟨xW, _, hval⟩; exact xW.2 hval
    · rintro _ ⟨xW, hxCW, rfl⟩
      exact inKempeChain_color (c := c₀) (Or.inl rfl)
        (reflTransGen_mono_local (fun _ _ hs => hs.1) (hreachW xW hxCW))
    · rintro _ ⟨xW, hxCW, rfl⟩
      have hwalk := hreachW xW hxCW
      have hmono : ∀ {a b : W₀},
          Relation.ReflTransGen
            (fun p q => KempeRel G₀ c₀ (c_full (π z)) (c_full z) p q ∧ p ∈ CW ∧ q ∈ CW) a b →
          Relation.ReflTransGen (AdjInSet G (Subtype.val '' CW)) a.1 b.1 := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail m q' _ hs ih =>
          exact ih.tail ⟨hs.1.1, ⟨m, hs.2.1, rfl⟩, ⟨q', hs.2.2, rfl⟩⟩
      exact hmono hwalk
  let chainOf (z : V) : Set V :=
    if h : z ∈ Z ∧ π z ≠ z then Classical.choose (hpre z h.1 h.2) else ∅
  have hchain_spec : ∀ {z : V}, z ∈ Z → π z ≠ z →
      π z ∈ chainOf z ∧ z ∉ chainOf z ∧ u ∉ chainOf z ∧
      (∀ w ∈ chainOf z, c_full w = c_full (π z) ∨ c_full w = c_full z) ∧
      (∀ w ∈ chainOf z, Relation.ReflTransGen (AdjInSet G (chainOf z)) (π z) w) ∧
      (∃ w ∈ chainOf z, G.Adj w z) := by
    intro z hz hne
    have hcond : z ∈ Z ∧ π z ≠ z := ⟨hz, hne⟩
    dsimp only [chainOf]; split_ifs
    exact Classical.choose_spec (hpre z hz hne)
  -- Build augmented branch bags on `Option N` (`none ↦ {u}`, `some w ↦ B w`)
  let baseHubBag (w : V) : Set V :=
    insert w (⋃ (z : V) (_ : z ∈ Z ∧ π z = w ∧ π z ≠ z), chainOf z)
  let hubBag (w : V) : Set V :=
    if w = h₀ then baseHubBag w ∪ Cα else baseHubBag w
  let B (w : N) : Set V :=
    if w.1 ∈ Z ∧ π w.1 = w.1 then hubBag w.1 else {w.1}
  have hB_nonhub : ∀ {w : N}, ¬ (w.1 ∈ Z ∧ π w.1 = w.1) → B w = {w.1} := by
    intro w hnot; dsimp only [B]; split_ifs; rfl
  have hB_hub : ∀ {w : N}, (w.1 ∈ Z ∧ π w.1 = w.1) → B w = hubBag w.1 := by
    intro w hh; dsimp only [B]; split_ifs; rfl
  have hw_mem_B : ∀ w : N, w.1 ∈ B w := by
    intro w
    by_cases hh : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub hh]; dsimp only [hubBag]
      split_ifs
      · exact Or.inl (Set.mem_insert w.1 _)
      · exact Set.mem_insert w.1 _
    · rw [hB_nonhub hh]; exact Set.mem_singleton w.1
  have hu_not_B : ∀ w : N, u ∉ B w := by
    intro w
    by_cases hh : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub hh]; dsimp only [hubBag]
      have hnot_base : u ∉ baseHubBag w.1 := by
        rintro (huw | hU)
        · exact hmem_W₀_of_N w.1 w.2 huw.symm
        · simp only [Set.mem_iUnion] at hU
          rcases hU with ⟨z, ⟨hzZ, _, hne_π⟩, huC⟩
          exact (hchain_spec hzZ hne_π).2.2.1 huC
      split_ifs
      · rintro (hb | hc); exact hnot_base hb; exact hu_not_Cα hc
      · exact hnot_base
    · rw [hB_nonhub hh]
      exact fun huw => hmem_W₀_of_N w.1 w.2 (Set.mem_singleton_iff.mp huw).symm
  have hchain_color_not_other_N : ∀ {z : V} (hzZ : z ∈ Z) (hne_π : π z ≠ z)
      {v : V} (hvC : v ∈ chainOf z) {q : V} (hqN : q ∈ N), q ≠ π z → v ≠ q := by
    intro z hzZ hne_π v hvC q hqN hq_ne hvq
    subst hvq
    obtain ⟨_, hv_notz, _, hv_col, _, _⟩ := hchain_spec hzZ hne_π
    by_cases hqI : v ∈ I
    · rcases hv_col v hvC with h1 | h2
      · exact hcZ_ne_α₀ (π z) (hπ_mem z hzZ) (h1.symm.trans (hc_on_I v hqI))
      · exact hcZ_ne_α₀ z hzZ (h2.symm.trans (hc_on_I v hqI))
    · have hqZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨hqN, hqI⟩
      rcases hv_col v hvC with h1 | h2
      · exact hq_ne (hcZ_inj v hqZ (π z) (hπ_mem z hzZ) h1)
      · exact hv_notz (hcZ_inj v hqZ z hzZ h2 ▸ hvC)
  have hCα_not_other_N : ∀ {v : V} (hvC : v ∈ Cα) {q : V} (hqN : q ∈ N), q ≠ h₀ → v ≠ q := by
    intro v hvC q hqN hq_ne hvq
    subst hvq
    by_cases hqI : v ∈ I
    · exact hI_disj_Cα v hqI hvC
    · have hqZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨hqN, hqI⟩
      rcases hcolor_Cα v hvC with h1 | h2
      · exact hq_ne (hcZ_inj v hqZ h₀ hh₀_mem h1)
      · exact hcZ_ne_α₀ v hqZ h2
  have hCα_disj_chain : ∀ {z : V} (hzZ : z ∈ Z) (hne_π : π z ≠ z),
      π z ≠ h₀ → Disjoint Cα (chainOf z) := by
    intro z hzZ hne_π hπ_ne
    refine Set.disjoint_left.mpr ?_
    intro v hvα hvz
    have hz_ne_h₀ : z ≠ h₀ := fun hEq => hne_π (hEq ▸ hh₀_hub)
    rcases hcolor_Cα v hvα with hα1 | hα2 <;>
      rcases (hchain_spec hzZ hne_π).2.2.2.1 v hvz with hz1 | hz2
    · exact hπ_ne (hcZ_inj (π z) (hπ_mem z hzZ) h₀ hh₀_mem (hz1.symm.trans hα1))
    · exact hz_ne_h₀ (hcZ_inj z hzZ h₀ hh₀_mem (hz2.symm.trans hα1))
    · exact hcZ_ne_α₀ (π z) (hπ_mem z hzZ) (hz1.symm.trans hα2)
    · exact hcZ_ne_α₀ z hzZ (hz2.symm.trans hα2)
  have hchains_disj_diff_hubs : ∀ {z₁ z₂ : V} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z)
      (hne₁ : π z₁ ≠ z₁) (hne₂ : π z₂ ≠ z₂),
      π z₁ ≠ π z₂ → Disjoint (chainOf z₁) (chainOf z₂) := by
    intro z₁ z₂ hz₁ hz₂ hne₁ hne₂ hhub_ne
    refine Set.disjoint_left.mpr ?_
    intro v hv₁ hv₂
    have hh₁ : π z₁ ∈ Z := hπ_mem z₁ hz₁
    have hh₂ : π z₂ ∈ Z := hπ_mem z₂ hz₂
    rcases (hchain_spec hz₁ hne₁).2.2.2.1 v hv₁ with hc1 | hc1 <;>
      rcases (hchain_spec hz₂ hne₂).2.2.2.1 v hv₂ with hc2 | hc2
    · exact hhub_ne (hcZ_inj (π z₁) hh₁ (π z₂) hh₂ (hc1.symm.trans hc2))
    · have hEq : π z₁ = z₂ := hcZ_inj (π z₁) hh₁ z₂ hz₂ (hc1.symm.trans hc2)
      have hidem₁ : π (π z₁) = π z₁ := hπ_idem z₁ hz₁
      rw [hEq] at hidem₁; exact hne₂ hidem₁
    · have hEq : z₁ = π z₂ := hcZ_inj z₁ hz₁ (π z₂) hh₂ (hc1.symm.trans hc2)
      have hidem₂ : π (π z₂) = π z₂ := hπ_idem z₂ hz₂
      rw [← hEq] at hidem₂; exact hne₁ hidem₂
    · have hEq : z₁ = z₂ := hcZ_inj z₁ hz₁ z₂ hz₂ (hc1.symm.trans hc2)
      exact hhub_ne (congrArg π hEq)
  have hbase_disj : ∀ {w : V} (hwZ : w ∈ Z) (hw_hub : π w = w) {q : V} (hqN : q ∈ N),
      w ≠ q → q ∉ baseHubBag w := by
    intro w _ _ q hqN hwq hmem
    rcases hmem with hEq | hU
    · exact hwq hEq.symm
    · simp only [Set.mem_iUnion] at hU
      rcases hU with ⟨z, ⟨hzZ, hπz, hne_π⟩, hqC⟩
      exact hchain_color_not_other_N hzZ hne_π hqC hqN (hπz.symm ▸ hwq.symm) rfl
  have hhub_disj_other_N : ∀ {w : V} (hwZ : w ∈ Z) (hw_hub : π w = w) {q : V} (hqN : q ∈ N),
      w ≠ q → q ∉ hubBag w := by
    intro w hwZ hw_hub q hqN hwq
    dsimp only [hubBag]
    split_ifs with hwh₀
    · rintro (hb | hc)
      · exact hbase_disj hwZ hw_hub hqN hwq hb
      · exact hCα_not_other_N hc hqN (hwh₀ ▸ hwq.symm) rfl
    · exact hbase_disj hwZ hw_hub hqN hwq
  have hB_disj : Pairwise (fun w₁ w₂ : N => Disjoint (B w₁) (B w₂)) := by
    intro w₁ w₂ hw_ne
    have hval_ne : w₁.1 ≠ w₂.1 := fun h => hw_ne (Subtype.ext h)
    by_cases hh₁ : w₁.1 ∈ Z ∧ π w₁.1 = w₁.1 <;> by_cases hh₂ : w₂.1 ∈ Z ∧ π w₂.1 = w₂.1
    · rw [hB_hub hh₁, hB_hub hh₂]
      refine Set.disjoint_left.mpr ?_
      intro v hv₁ hv₂
      have hv_not_w₂ : v ≠ w₂.1 := fun hEq =>
        hhub_disj_other_N hh₁.1 hh₁.2 w₂.2 hval_ne (hEq ▸ hv₁)
      have hv_not_w₁ : v ≠ w₁.1 := fun hEq =>
        hhub_disj_other_N hh₂.1 hh₂.2 w₁.2 hval_ne.symm (hEq ▸ hv₂)
      have hmem₁ : (∃ z₁ ∈ Z, π z₁ = w₁.1 ∧ π z₁ ≠ z₁ ∧ v ∈ chainOf z₁) ∨
          (w₁.1 = h₀ ∧ v ∈ Cα) := by
        dsimp only [hubBag] at hv₁
        split_ifs at hv₁ with hw₁h
        · rcases hv₁ with (hEq | hU) | hc
          · exact False.elim (hv_not_w₁ hEq)
          · simp only [Set.mem_iUnion] at hU
            rcases hU with ⟨z₁, ⟨hz₁, hπ₁, hne₁⟩, hvC⟩
            exact Or.inl ⟨z₁, hz₁, hπ₁, hne₁, hvC⟩
          · exact Or.inr ⟨hw₁h, hc⟩
        · rcases hv₁ with hEq | hU
          · exact False.elim (hv_not_w₁ hEq)
          · simp only [Set.mem_iUnion] at hU
            rcases hU with ⟨z₁, ⟨hz₁, hπ₁, hne₁⟩, hvC⟩
            exact Or.inl ⟨z₁, hz₁, hπ₁, hne₁, hvC⟩
      have hmem₂ : (∃ z₂ ∈ Z, π z₂ = w₂.1 ∧ π z₂ ≠ z₂ ∧ v ∈ chainOf z₂) ∨
          (w₂.1 = h₀ ∧ v ∈ Cα) := by
        dsimp only [hubBag] at hv₂
        split_ifs at hv₂ with hw₂h
        · rcases hv₂ with (hEq | hU) | hc
          · exact False.elim (hv_not_w₂ hEq)
          · simp only [Set.mem_iUnion] at hU
            rcases hU with ⟨z₂, ⟨hz₂, hπ₂, hne₂⟩, hvC⟩
            exact Or.inl ⟨z₂, hz₂, hπ₂, hne₂, hvC⟩
          · exact Or.inr ⟨hw₂h, hc⟩
        · rcases hv₂ with hEq | hU
          · exact False.elim (hv_not_w₂ hEq)
          · simp only [Set.mem_iUnion] at hU
            rcases hU with ⟨z₂, ⟨hz₂, hπ₂, hne₂⟩, hvC⟩
            exact Or.inl ⟨z₂, hz₂, hπ₂, hne₂, hvC⟩
      rcases hmem₁ with ⟨z₁, hz₁, hπ₁, hne₁, hvC₁⟩ | ⟨hw₁h, hvα₁⟩ <;>
        rcases hmem₂ with ⟨z₂, hz₂, hπ₂, hne₂, hvC₂⟩ | ⟨hw₂h, hvα₂⟩
      · exact Set.disjoint_left.mp
          (hchains_disj_diff_hubs hz₁ hz₂ hne₁ hne₂ (by rw [hπ₁, hπ₂]; exact hval_ne)) hvC₁ hvC₂
      · exact Set.disjoint_left.mp
          (hCα_disj_chain hz₁ hne₁ (by rw [hπ₁, ← hw₂h]; exact hval_ne)) hvα₂ hvC₁
      · exact Set.disjoint_left.mp
          (hCα_disj_chain hz₂ hne₂ (by rw [hπ₂, ← hw₁h]; exact hval_ne.symm)) hvα₁ hvC₂
      · exact hval_ne (hw₁h.trans hw₂h.symm)
    · rw [hB_hub hh₁, hB_nonhub hh₂]
      exact Set.disjoint_singleton_right.mpr (hhub_disj_other_N hh₁.1 hh₁.2 w₂.2 hval_ne)
    · rw [hB_nonhub hh₁, hB_hub hh₂]
      exact Set.disjoint_singleton_left.mpr (hhub_disj_other_N hh₂.1 hh₂.2 w₁.2 hval_ne.symm)
    · rw [hB_nonhub hh₁, hB_nonhub hh₂]
      exact Set.disjoint_singleton.mpr hval_ne
  have hB_conn : ∀ w : N, (G.induce (B w)).Connected := by
    intro w
    by_cases hh : w.1 ∈ Z ∧ π w.1 = w.1
    · refine induce_connected_of_anchor (hw_mem_B w) ?_
      intro v hv
      rw [hB_hub hh] at hv
      have hsub_base : baseHubBag w.1 ⊆ B w := by
        rw [hB_hub hh]; dsimp only [hubBag]
        split_ifs
        · exact Set.subset_union_left
        · exact Set.Subset.rfl
      have hreach_base : ∀ x ∈ baseHubBag w.1, Relation.ReflTransGen (AdjInSet G (B w)) w.1 x := by
        rintro x (hEq | hU)
        · rw [hEq]
        · simp only [Set.mem_iUnion] at hU
          rcases hU with ⟨z, ⟨hzZ, hπz, hne_π⟩, hxC⟩
          have hsub : chainOf z ⊆ B w := fun y hy =>
            hsub_base (Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨hzZ, hπz, hne_π⟩, hy⟩))
          have hwalk := (hchain_spec hzZ hne_π).2.2.2.2.1 x hxC
          rw [hπz] at hwalk
          exact reflTransGen_mono_local (fun _ _ hs => ⟨hs.1, hsub hs.2.1, hsub hs.2.2⟩) hwalk
      dsimp only [hubBag] at hv
      split_ifs at hv with hwh₀
      · rcases hv with hb | hc
        · exact hreach_base v hb
        · have hsubα : Cα ⊆ B w := by
            rw [hB_hub hh]; dsimp only [hubBag]; simp [hwh₀]
          have hwalk := hreach_Cα v hc
          rw [← hwh₀] at hwalk
          exact reflTransGen_mono_local (fun _ _ hs => ⟨hs.1, hsubα hs.2.1, hsubα hs.2.2⟩) hwalk
      · exact hreach_base v hv
    · rw [hB_nonhub hh]
      exact induce_connected_singleton G w.1
  let H_quot : SimpleGraph (Option N) :=
    bagQuotient G (Option.elim · {u} B)
  have hbag_conn : ∀ o : Option N, (G.induce (Option.elim o {u} B)).Connected := by
    intro o; cases o with
    | none => exact induce_connected_singleton G u
    | some w => exact hB_conn w
  have hbag_disj : Pairwise (fun o₁ o₂ : Option N =>
      Disjoint (Option.elim o₁ {u} B) (Option.elim o₂ {u} B)) := by
    intro o₁ o₂ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact False.elim (hne rfl)
      | some w => exact Set.disjoint_singleton_left.mpr (hu_not_B w)
    | some w₁ =>
      cases o₂ with
      | none => exact Set.disjoint_singleton_right.mpr (hu_not_B w₁)
      | some w₂ => exact hB_disj (fun h => hne (congrArg some h))
  have halpha_le : ∀ ⦃w₁ w₂ : N⦄,
      (indepKempeStarAlphaGraph G u I π h₀ y_star).Adj w₁ w₂ → H_quot.Adj (some w₁) (some w₂) := by
    intro w₁ w₂ hadj
    have hopt_ne : (some w₁ : Option N) ≠ some w₂ := fun h => by
      rcases hadj with hs | ⟨hne, _⟩
      · exact hs.1 (Option.some.inj h)
      · exact hne (Option.some.inj h)
    refine ⟨hopt_ne, ?_⟩
    rcases hadj with ⟨hne, hadjG | ⟨hz₁, hπ₁⟩ | ⟨hz₂, hπ₂⟩⟩ | ⟨hne, ⟨hw₁h, hw₂y⟩ | ⟨hw₁y, hw₂h⟩⟩
    · exact ⟨w₁.1, hw_mem_B w₁, w₂.1, hw_mem_B w₂, hadjG⟩
    · have hne_π₁ : π w₁.1 ≠ w₁.1 := fun h => hne (Subtype.ext (h.symm.trans hπ₁))
      have hh₂ : w₂.1 ∈ Z ∧ π w₂.1 = w₂.1 :=
        ⟨hπ₁ ▸ hπ_mem w₁.1 hz₁, by rw [← hπ₁]; exact hπ_idem w₁.1 hz₁⟩
      obtain ⟨v, hvC, hadj_vw₁⟩ := (hchain_spec hz₁ hne_π₁).2.2.2.2.2
      have hv_in_B₂ : v ∈ B w₂ := by
        rw [hB_hub hh₂]; dsimp only [hubBag]
        have hmem_base : v ∈ baseHubBag w₂.1 :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨w₁.1, ⟨hz₁, hπ₁, hne_π₁⟩, hvC⟩)
        split_ifs
        · exact Or.inl hmem_base
        · exact hmem_base
      exact ⟨w₁.1, hw_mem_B w₁, v, hv_in_B₂, hadj_vw₁.symm⟩
    · have hne_π₂ : π w₂.1 ≠ w₂.1 := fun h => hne (Subtype.ext (hπ₂.symm.trans h))
      have hh₁ : w₁.1 ∈ Z ∧ π w₁.1 = w₁.1 :=
        ⟨hπ₂ ▸ hπ_mem w₂.1 hz₂, by rw [← hπ₂]; exact hπ_idem w₂.1 hz₂⟩
      obtain ⟨v, hvC, hadj_vw₂⟩ := (hchain_spec hz₂ hne_π₂).2.2.2.2.2
      have hv_in_B₁ : v ∈ B w₁ := by
        rw [hB_hub hh₁]; dsimp only [hubBag]
        have hmem_base : v ∈ baseHubBag w₁.1 :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨w₂.1, ⟨hz₂, hπ₂, hne_π₂⟩, hvC⟩)
        split_ifs
        · exact Or.inl hmem_base
        · exact hmem_base
      exact ⟨v, hv_in_B₁, w₂.1, hw_mem_B w₂, hadj_vw₂⟩
    · obtain ⟨v, hvCα, hadj_vy⟩ := hadj_Cα_ystar
      have hh₁ : w₁.1 ∈ Z ∧ π w₁.1 = w₁.1 := ⟨hw₁h ▸ hh₀_mem, hw₁h ▸ hh₀_hub⟩
      have hv_in_B₁ : v ∈ B w₁ := by
        rw [hB_hub hh₁]; dsimp only [hubBag]; simp [hw₁h, hvCα]
      exact ⟨v, hv_in_B₁, w₂.1, hw_mem_B w₂, hw₂y ▸ hadj_vy⟩
    · obtain ⟨v, hvCα, hadj_vy⟩ := hadj_Cα_ystar
      have hh₂ : w₂.1 ∈ Z ∧ π w₂.1 = w₂.1 := ⟨hw₂h ▸ hh₀_mem, hw₂h ▸ hh₀_hub⟩
      have hv_in_B₂ : v ∈ B w₂ := by
        rw [hB_hub hh₂]; dsimp only [hubBag]; simp [hw₂h, hvCα]
      exact ⟨w₁.1, hw_mem_B w₁, v, hv_in_B₂, hw₁y ▸ hadj_vy.symm⟩
  obtain ⟨M⟩ := hMinor y_star hy_star_I
  have hquot_minor : HasCliqueMinor H_quot (r + 1) := by
    refine ⟨{
      branch := Fin.cases {none} (fun a => some '' M.branch a)
      connected := ?_
      disjoint := ?_
      adjacent := ?_
    }⟩
    · refine Fin.cases (induce_connected_singleton H_quot none) ?_
      intro a
      obtain ⟨w₀, hw₀⟩ := M.branch_nonempty a
      refine induce_connected_of_anchor (x₀ := some w₀) ⟨w₀, hw₀, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hconn_a := M.connected a
      obtain ⟨walk⟩ := hconn_a.preconnected ⟨w₀, hw₀⟩ ⟨w, hw⟩
      have hwalk_rel : ∀ {x y : M.branch a},
          (indepKempeStarAlphaGraph G u I π h₀ y_star |>.induce (M.branch a)).Walk x y →
          Relation.ReflTransGen (AdjInSet H_quot (some '' M.branch a)) (some x.1) (some y.1) := by
        intro x y wk
        induction wk with
        | nil => exact Relation.ReflTransGen.refl
        | @cons x m y hadj _ ih =>
          exact (Relation.ReflTransGen.single
            ⟨halpha_le hadj, ⟨x.1, x.2, rfl⟩, ⟨m.1, m.2, rfl⟩⟩).trans ih
      exact hwalk_rel walk
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => False.elim (h rfl)) ?_ j
        intro b _
        refine Set.disjoint_singleton_left.mpr ?_
        rintro ⟨w, _, hEq⟩; cases hEq
      · intro a
        refine Fin.cases ?_ ?_ j
        · intro _
          refine Set.disjoint_singleton_right.mpr ?_
          rintro ⟨w, _, hEq⟩; cases hEq
        · intro b hij
          have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
          cases hEq
          exact Set.disjoint_left.mp (M.disjoint hab) hw₁ hw₂
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => False.elim (h rfl)) ?_ j
        intro b _
        obtain ⟨w, hw⟩ := M.branch_nonempty b
        have hne_opt : (none : Option N) ≠ some w := by intro hEq; cases hEq
        exact ⟨none, Set.mem_singleton none, some w, ⟨w, hw, rfl⟩,
          ⟨hne_opt, u, Set.mem_singleton u, w.1, hw_mem_B w,
            (G.mem_neighborFinset u w.1).mp w.2⟩⟩
      · intro a
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨w, hw⟩ := M.branch_nonempty a
          have hne_opt : (some w : Option N) ≠ none := by intro hEq; cases hEq
          exact ⟨some w, ⟨w, hw, rfl⟩, none, Set.mem_singleton none,
            ⟨hne_opt, w.1, hw_mem_B w, u, Set.mem_singleton u,
              ((G.mem_neighborFinset u w.1).mp w.2).symm⟩⟩
        · intro b hij
          have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
          obtain ⟨w₁, hw₁, w₂, hw₂, hadj⟩ := M.adjacent a b hab
          exact ⟨some w₁, ⟨w₁, hw₁, rfl⟩, some w₂, ⟨w₂, hw₂, rfl⟩, halpha_le hadj⟩
  exact hasCliqueMinor_of_bagQuotient hbag_conn hbag_disj le_rfl hquot_minor

end FactAAugmentedKempeStarForest


section UnconditionalDegreeEightStructure

private lemma induce_connected_pair {W : Type*} {H : SimpleGraph W} {a b : W}
    (hab : H.Adj a b) : (H.induce ({a, b} : Set W)).Connected := by
  refine induce_connected_of_anchor (x₀ := a) (by simp) ?_
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hab, by simp, by simp⟩

private lemma hasCliqueMinor_six_of_two_pairs_four_singletons {W : Type*}
    {H : SimpleGraph W} (p₀ p₁ q₀ q₁ r₀ r₁ r₂ r₃ : W)
    (hp : H.Adj p₀ p₁) (hq : H.Adj q₀ q₁)
    (hdisj_pq : Disjoint ({p₀, p₁} : Set W) {q₀, q₁})
    (hr₀_p : r₀ ∉ ({p₀, p₁} : Set W)) (hr₁_p : r₁ ∉ ({p₀, p₁} : Set W))
    (hr₂_p : r₂ ∉ ({p₀, p₁} : Set W)) (hr₃_p : r₃ ∉ ({p₀, p₁} : Set W))
    (hr₀_q : r₀ ∉ ({q₀, q₁} : Set W)) (hr₁_q : r₁ ∉ ({q₀, q₁} : Set W))
    (hr₂_q : r₂ ∉ ({q₀, q₁} : Set W)) (hr₃_q : r₃ ∉ ({q₀, q₁} : Set W))
    (hr₀₁ : H.Adj r₀ r₁) (hr₀₂ : H.Adj r₀ r₂) (hr₀₃ : H.Adj r₀ r₃)
    (hr₁₂ : H.Adj r₁ r₂) (hr₁₃ : H.Adj r₁ r₃) (hr₂₃ : H.Adj r₂ r₃)
    (hpq : ∃ x ∈ ({p₀, p₁} : Set W), ∃ y ∈ ({q₀, q₁} : Set W), H.Adj x y)
    (hpr₀ : ∃ x ∈ ({p₀, p₁} : Set W), H.Adj x r₀)
    (hpr₁ : ∃ x ∈ ({p₀, p₁} : Set W), H.Adj x r₁)
    (hpr₂ : ∃ x ∈ ({p₀, p₁} : Set W), H.Adj x r₂)
    (hpr₃ : ∃ x ∈ ({p₀, p₁} : Set W), H.Adj x r₃)
    (hqr₀ : ∃ x ∈ ({q₀, q₁} : Set W), H.Adj x r₀)
    (hqr₁ : ∃ x ∈ ({q₀, q₁} : Set W), H.Adj x r₁)
    (hqr₂ : ∃ x ∈ ({q₀, q₁} : Set W), H.Adj x r₂)
    (hqr₃ : ∃ x ∈ ({q₀, q₁} : Set W), H.Adj x r₃) :
    HasCliqueMinor H 6 := by
  let B : Fin 6 → Set W := fun i =>
    if i.1 = 0 then {p₀, p₁}
    else if i.1 = 1 then {q₀, q₁}
    else if i.1 = 2 then {r₀}
    else if i.1 = 3 then {r₁}
    else if i.1 = 4 then {r₂}
    else {r₃}
  have hB0 : ∀ {i : Fin 6}, i.1 = 0 → B i = {p₀, p₁} := by
    intro i h; simp only [B, h, ↓reduceIte]
  have hB1 : ∀ {i : Fin 6}, i.1 = 1 → B i = {q₀, q₁} := by
    intro i h; dsimp only [B]; split_ifs <;> first | rfl | omega
  have hB2 : ∀ {i : Fin 6}, i.1 = 2 → B i = {r₀} := by
    intro i h; dsimp only [B]; split_ifs <;> first | rfl | omega
  have hB3 : ∀ {i : Fin 6}, i.1 = 3 → B i = {r₁} := by
    intro i h; dsimp only [B]; split_ifs <;> first | rfl | omega
  have hB4 : ∀ {i : Fin 6}, i.1 = 4 → B i = {r₂} := by
    intro i h; dsimp only [B]; split_ifs <;> first | rfl | omega
  have hB5 : ∀ {i : Fin 6}, i.1 = 5 → B i = {r₃} := by
    intro i h; dsimp only [B]; split_ifs <;> first | rfl | omega
  have sym_adj : ∀ {S T : Set W}, (∃ x ∈ S, ∃ y ∈ T, H.Adj x y) →
      (∃ y ∈ T, ∃ x ∈ S, H.Adj y x) := by
    rintro S T ⟨x, hx, y, hy, h⟩; exact ⟨y, hy, x, hx, h.symm⟩
  have sing_adj : ∀ {S : Set W} {r : W}, (∃ x ∈ S, H.Adj x r) →
      (∃ x ∈ S, ∃ y ∈ ({r} : Set W), H.Adj x y) := by
    rintro S r ⟨x, hx, h⟩; exact ⟨x, hx, r, Set.mem_singleton r, h⟩
  have pair_sing : ∀ {a b : W}, H.Adj a b →
      (∃ x ∈ ({a} : Set W), ∃ y ∈ ({b} : Set W), H.Adj x y) :=
    fun h => ⟨_, Set.mem_singleton _, _, Set.mem_singleton _, h⟩
  refine ⟨{
    branch := B
    connected := fun i => by
      have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
      rcases hc with h | h | h | h | h | h
      · rw [hB0 h]; exact induce_connected_pair hp
      · rw [hB1 h]; exact induce_connected_pair hq
      · rw [hB2 h]; exact induce_connected_singleton H r₀
      · rw [hB3 h]; exact induce_connected_singleton H r₁
      · rw [hB4 h]; exact induce_connected_singleton H r₂
      · rw [hB5 h]; exact induce_connected_singleton H r₃
    disjoint := fun i j hij => by
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      change Disjoint (B i) (B j)
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
      have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
      rcases hi with hi | hi | hi | hi | hi | hi <;>
        rcases hj with hj | hj | hj | hj | hj | hj
      · omega
      · rw [hB0 hi, hB1 hj]; exact hdisj_pq
      · rw [hB0 hi, hB2 hj]; exact Set.disjoint_singleton_right.mpr hr₀_p
      · rw [hB0 hi, hB3 hj]; exact Set.disjoint_singleton_right.mpr hr₁_p
      · rw [hB0 hi, hB4 hj]; exact Set.disjoint_singleton_right.mpr hr₂_p
      · rw [hB0 hi, hB5 hj]; exact Set.disjoint_singleton_right.mpr hr₃_p
      · rw [hB1 hi, hB0 hj]; exact hdisj_pq.symm
      · omega
      · rw [hB1 hi, hB2 hj]; exact Set.disjoint_singleton_right.mpr hr₀_q
      · rw [hB1 hi, hB3 hj]; exact Set.disjoint_singleton_right.mpr hr₁_q
      · rw [hB1 hi, hB4 hj]; exact Set.disjoint_singleton_right.mpr hr₂_q
      · rw [hB1 hi, hB5 hj]; exact Set.disjoint_singleton_right.mpr hr₃_q
      · rw [hB2 hi, hB0 hj]; exact Set.disjoint_singleton_left.mpr hr₀_p
      · rw [hB2 hi, hB1 hj]; exact Set.disjoint_singleton_left.mpr hr₀_q
      · omega
      · rw [hB2 hi, hB3 hj]; exact Set.disjoint_singleton.mpr hr₀₁.ne
      · rw [hB2 hi, hB4 hj]; exact Set.disjoint_singleton.mpr hr₀₂.ne
      · rw [hB2 hi, hB5 hj]; exact Set.disjoint_singleton.mpr hr₀₃.ne
      · rw [hB3 hi, hB0 hj]; exact Set.disjoint_singleton_left.mpr hr₁_p
      · rw [hB3 hi, hB1 hj]; exact Set.disjoint_singleton_left.mpr hr₁_q
      · rw [hB3 hi, hB2 hj]; exact Set.disjoint_singleton.mpr hr₀₁.ne.symm
      · omega
      · rw [hB3 hi, hB4 hj]; exact Set.disjoint_singleton.mpr hr₁₂.ne
      · rw [hB3 hi, hB5 hj]; exact Set.disjoint_singleton.mpr hr₁₃.ne
      · rw [hB4 hi, hB0 hj]; exact Set.disjoint_singleton_left.mpr hr₂_p
      · rw [hB4 hi, hB1 hj]; exact Set.disjoint_singleton_left.mpr hr₂_q
      · rw [hB4 hi, hB2 hj]; exact Set.disjoint_singleton.mpr hr₀₂.ne.symm
      · rw [hB4 hi, hB3 hj]; exact Set.disjoint_singleton.mpr hr₁₂.ne.symm
      · omega
      · rw [hB4 hi, hB5 hj]; exact Set.disjoint_singleton.mpr hr₂₃.ne
      · rw [hB5 hi, hB0 hj]; exact Set.disjoint_singleton_left.mpr hr₃_p
      · rw [hB5 hi, hB1 hj]; exact Set.disjoint_singleton_left.mpr hr₃_q
      · rw [hB5 hi, hB2 hj]; exact Set.disjoint_singleton.mpr hr₀₃.ne.symm
      · rw [hB5 hi, hB3 hj]; exact Set.disjoint_singleton.mpr hr₁₃.ne.symm
      · rw [hB5 hi, hB4 hj]; exact Set.disjoint_singleton.mpr hr₂₃.ne.symm
      · omega
    adjacent := fun i j hij => by
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
      have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
      rcases hi with hi | hi | hi | hi | hi | hi <;>
        rcases hj with hj | hj | hj | hj | hj | hj
      · omega
      · rw [hB0 hi, hB1 hj]; exact hpq
      · rw [hB0 hi, hB2 hj]; exact sing_adj hpr₀
      · rw [hB0 hi, hB3 hj]; exact sing_adj hpr₁
      · rw [hB0 hi, hB4 hj]; exact sing_adj hpr₂
      · rw [hB0 hi, hB5 hj]; exact sing_adj hpr₃
      · rw [hB1 hi, hB0 hj]; exact sym_adj hpq
      · omega
      · rw [hB1 hi, hB2 hj]; exact sing_adj hqr₀
      · rw [hB1 hi, hB3 hj]; exact sing_adj hqr₁
      · rw [hB1 hi, hB4 hj]; exact sing_adj hqr₂
      · rw [hB1 hi, hB5 hj]; exact sing_adj hqr₃
      · rw [hB2 hi, hB0 hj]; exact sym_adj (sing_adj hpr₀)
      · rw [hB2 hi, hB1 hj]; exact sym_adj (sing_adj hqr₀)
      · omega
      · rw [hB2 hi, hB3 hj]; exact pair_sing hr₀₁
      · rw [hB2 hi, hB4 hj]; exact pair_sing hr₀₂
      · rw [hB2 hi, hB5 hj]; exact pair_sing hr₀₃
      · rw [hB3 hi, hB0 hj]; exact sym_adj (sing_adj hpr₁)
      · rw [hB3 hi, hB1 hj]; exact sym_adj (sing_adj hqr₁)
      · rw [hB3 hi, hB2 hj]; exact pair_sing hr₀₁.symm
      · omega
      · rw [hB3 hi, hB4 hj]; exact pair_sing hr₁₂
      · rw [hB3 hi, hB5 hj]; exact pair_sing hr₁₃
      · rw [hB4 hi, hB0 hj]; exact sym_adj (sing_adj hpr₂)
      · rw [hB4 hi, hB1 hj]; exact sym_adj (sing_adj hqr₂)
      · rw [hB4 hi, hB2 hj]; exact pair_sing hr₀₂.symm
      · rw [hB4 hi, hB3 hj]; exact pair_sing hr₁₂.symm
      · omega
      · rw [hB4 hi, hB5 hj]; exact pair_sing hr₂₃
      · rw [hB5 hi, hB0 hj]; exact sym_adj (sing_adj hpr₃)
      · rw [hB5 hi, hB1 hj]; exact sym_adj (sing_adj hqr₃)
      · rw [hB5 hi, hB2 hj]; exact pair_sing hr₀₃.symm
      · rw [hB5 hi, hB3 hj]; exact pair_sing hr₁₃.symm
      · rw [hB5 hi, hB4 hj]; exact pair_sing hr₂₃.symm
      · omega
  }⟩

private lemma isNClique_three_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsNClique 3 ({a, b, c} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hab
    · exact hac
    · exact hab.symm
    · exact False.elim (hxy rfl)
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact False.elim (hxy rfl)
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne]), Finset.card_singleton]

private lemma isNClique_four_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) :
    G.IsNClique 4 ({a, b, c, d} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hab
    · exact hac
    · exact had
    · exact hab.symm
    · exact False.elim (hxy rfl)
    · exact hbc
    · exact hbd
    · exact hac.symm
    · exact hbc.symm
    · exact False.elim (hxy rfl)
    · exact hcd
    · exact had.symm
    · exact hbd.symm
    · exact hcd.symm
    · exact False.elim (hxy rfl)
  · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
      Finset.card_insert_of_notMem (by simp [hbc.ne, hbd.ne]),
      Finset.card_insert_of_notMem (by simp [hcd.ne]), Finset.card_singleton]

private lemma adj_or_of_alphaTwo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {M : Finset V}
    (hno_ind3 : ∀ J ⊆ M, G.IsIndepSet (J : Set V) → J.card ≤ 2)
    {a b c : V} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnab, hnac, hnbc⟩
  let J : Finset V := {a, b, c}
  have hJ_sub : J ⊆ M := by
    intro x hx; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hJ_ind : G.IsIndepSet (J : Set V) := by
    intro x hx y hy hxy
    simp only [J, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hxy rfl)
    · exact hnab
    · exact hnac
    · exact fun h => hnab h.symm
    · exact False.elim (hxy rfl)
    · exact hnbc
    · exact fun h => hnac h.symm
    · exact fun h => hnbc h.symm
    · exact False.elim (hxy rfl)
  have hJ_card : J.card = 3 := by
    dsimp [J]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hle := hno_ind3 J hJ_sub hJ_ind
  omega

/-- Unified 3-hub matching Kempe star-forest reduction on `(w, t₀)` inside any tight Dirac
independent set `I ⊆ G.neighborFinset u` (`8 + |I| = deg_G(u) + 2`) accompanied by six pairwise
distinct vertices `a, y, c, z, t₁, t₂ ∈ G.neighborFinset u \ I`. Used both at degree `8`
(`I = {w, t₀}`) and at degree `9` with an isolated open-neighborhood vertex `x`
(`I = {x, w, t₀}`). -/
private lemma hasCliqueMinor_seven_of_p4_kempe_configuration
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) {u : V} {I : Finset V}
    (hI_sub : I ⊆ G.neighborFinset u) (hI_indep : G.IsIndepSet (I : Set V))
    (hI_card : 8 + I.card = G.degree u + 2)
    {w t₀ a y c z t₁ t₂ : V}
    (hwI : w ∈ I) (ht₀I : t₀ ∈ I) (hwt₀ : w ≠ t₀)
    (haZ : a ∈ G.neighborFinset u \ I) (hyZ : y ∈ G.neighborFinset u \ I)
    (hcZ : c ∈ G.neighborFinset u \ I) (hzZ : z ∈ G.neighborFinset u \ I)
    (ht₁Z : t₁ ∈ G.neighborFinset u \ I) (ht₂Z : t₂ ∈ G.neighborFinset u \ I)
    (hZ_nodup : ([a, y, c, z, t₁, t₂] : List V).Nodup)
    (hwa : G.Adj w a) (hwy : G.Adj w y) (hwc : G.Adj w c) (hwz : G.Adj w z)
    (ht₀₁ : G.Adj t₀ t₁) (ht₀₂ : G.Adj t₀ t₂) (ht₁₂ : G.Adj t₁ t₂)
    (hcy : G.Adj c y) (hcz : G.Adj c z)
    (ht₀z : G.Adj t₀ z) (ht₁y : G.Adj t₁ y) (ht₁c : G.Adj t₁ c)
    (ht₂a : G.Adj t₂ a) (ht₂y : G.Adj t₂ y) :
    HasCliqueMinor G 7 := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := N \ I
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hZ_nodup
  rcases hZ_nodup with
    ⟨⟨hay, hac, haz, hat₁, hat₂⟩, ⟨hyc, hyz, hyt₁, hyt₂⟩, ⟨hcz_ne, hct₁, hct₂⟩,
      ⟨hzt₁, hzt₂⟩, ht₁t₂_ne⟩
  let π (x : V) : V :=
    if x = z then y
    else if x = t₁ then a
    else if x = t₂ then c
    else x
  have hπ_mem : ∀ x ∈ Z, π x ∈ Z := by
    intro x hx; dsimp only [π]; split_ifs
    · exact hyZ
    · exact haZ
    · exact hcZ
    · exact hx
  have hπ_idem : ∀ x ∈ Z, π (π x) = π x := by
    intro x _
    by_cases h1 : x = z
    · subst h1; simp only [π, ↓reduceIte, hyz, hyt₁, hyt₂]
    · by_cases h2 : x = t₁
      · subst h2; simp only [π, ↓reduceIte, hzt₁.symm, haz, hat₁, hat₂]
      · by_cases h3 : x = t₂
        · subst h3; simp only [π, ↓reduceIte, hzt₂.symm, ht₁t₂_ne.symm, hcz_ne, hct₁, hct₂]
        · simp only [π, h1, h2, h3, ↓reduceIte]
  let wN : N := ⟨w, hI_sub hwI⟩
  let t₀N : N := ⟨t₀, hI_sub ht₀I⟩
  let aN : N := ⟨a, (Finset.mem_sdiff.mp haZ).1⟩
  let yN : N := ⟨y, (Finset.mem_sdiff.mp hyZ).1⟩
  let cN : N := ⟨c, (Finset.mem_sdiff.mp hcZ).1⟩
  let zN : N := ⟨z, (Finset.mem_sdiff.mp hzZ).1⟩
  let t₁N : N := ⟨t₁, (Finset.mem_sdiff.mp ht₁Z).1⟩
  let t₂N : N := ⟨t₂, (Finset.mem_sdiff.mp ht₂Z).1⟩
  have hne_IZ : ∀ {p q : V}, p ∈ I → q ∈ Z → p ≠ q :=
    fun hp hq hEq => (Finset.mem_sdiff.mp hq).2 (hEq ▸ hp)
  let H : SimpleGraph N := indepKempeStarGraph G u I π
  have liftG : ∀ {u₁ u₂ : N}, G.Adj u₁.1 u₂.1 → H.Adj u₁ u₂ :=
    fun hadj => ⟨fun h => hadj.ne (congrArg Subtype.val h), Or.inl hadj⟩
  have hKempe_zy : H.Adj zN yN := by
    refine ⟨fun h => hyz.symm (congrArg Subtype.val h), Or.inr (Or.inl ⟨hzZ, ?_⟩)⟩
    simp only [zN, yN, π, ↓reduceIte]
  have hKempe_at₁ : H.Adj aN t₁N := by
    refine ⟨fun h => hat₁ (congrArg Subtype.val h), Or.inr (Or.inr ⟨ht₁Z, ?_⟩)⟩
    simp only [aN, t₁N, π, hzt₁.symm, ↓reduceIte]
  have hKempe_ct₂ : H.Adj cN t₂N := by
    refine ⟨fun h => hct₂ (congrArg Subtype.val h), Or.inr (Or.inr ⟨ht₂Z, ?_⟩)⟩
    simp only [cN, t₂N, π, hzt₂.symm, ht₁t₂_ne.symm, ↓reduceIte]
  have hMinor6 : HasCliqueMinor H 6 := by
    refine hasCliqueMinor_six_of_two_pairs_four_singletons
      wN aN zN t₀N yN cN t₁N t₂N
      (liftG hwa) (liftG ht₀z.symm)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (liftG hcy.symm) (liftG ht₁y.symm) (liftG ht₂y.symm)
      (liftG ht₁c.symm) hKempe_ct₂ (liftG ht₁₂)
      ⟨wN, by simp, zN, by simp, liftG hwz⟩
      ⟨wN, by simp, liftG hwy⟩
      ⟨wN, by simp, liftG hwc⟩
      ⟨aN, by simp, hKempe_at₁⟩
      ⟨aN, by simp, liftG ht₂a.symm⟩
      ⟨zN, by simp, hKempe_zy⟩
      ⟨zN, by simp, liftG hcz.symm⟩
      ⟨t₀N, by simp, liftG ht₀₁⟩
      ⟨t₀N, by simp, liftG ht₀₂⟩
    · refine Set.disjoint_left.mpr ?_
      intro v hv1 hv2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
      rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact hne_IZ hwI hzZ (congrArg Subtype.val (h1.symm.trans h2))
      · exact hwt₀ (congrArg Subtype.val (h1.symm.trans h2))
      · exact haz (congrArg Subtype.val (h1.symm.trans h2))
      · exact (hne_IZ ht₀I haZ).symm (congrArg Subtype.val (h1.symm.trans h2))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ hwI hyZ (congrArg Subtype.val h).symm,
        fun h => hay (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ hwI hcZ (congrArg Subtype.val h).symm,
        fun h => hac (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ hwI ht₁Z (congrArg Subtype.val h).symm,
        fun h => hat₁ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ hwI ht₂Z (congrArg Subtype.val h).symm,
        fun h => hat₂ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hyz (congrArg Subtype.val h),
        fun h => hne_IZ ht₀I hyZ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hcz_ne (congrArg Subtype.val h),
        fun h => hne_IZ ht₀I hcZ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hzt₁.symm (congrArg Subtype.val h),
        fun h => hne_IZ ht₀I ht₁Z (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hzt₂.symm (congrArg Subtype.val h),
        fun h => hne_IZ ht₀I ht₂Z (congrArg Subtype.val h).symm⟩
  exact hasCliqueMinor_of_indep_kempe_star_forest hCrit (by decide : 3 ≤ 8)
    ⟨w, hwI⟩ hI_sub hI_indep hI_card hπ_mem hπ_idem hMinor6

private lemma card_erase_ge_sub_one {V : Type*} [DecidableEq V] (S : Finset V) (a : V) :
    S.card - 1 ≤ (S.erase a).card := by
  by_cases ha : a ∈ S
  · rw [Finset.card_erase_of_mem ha]
  · rw [Finset.erase_eq_of_notMem ha]; omega

private lemma inner_degree_bounds_of_eight_k4Free_alphaTwo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hM_card : M.card = 8)
    (hno4 : ∀ W ⊆ M, ¬ G.IsNClique 4 W)
    (hno_ind3 : ∀ J ⊆ M, G.IsIndepSet (J : Set V) → J.card ≤ 2)
    {v : V} (hv : v ∈ M) :
    G.IsClique (((M.erase v).filter (fun w => ¬ G.Adj v w) : Finset V) : Set V) ∧
    4 ≤ (M.filter (fun w => G.Adj v w)).card ∧
    (M.filter (fun w => G.Adj v w)).card ≤ 5 ∧
    (M.filter (fun w => G.Adj v w)).card +
      ((M.erase v).filter (fun w => ¬ G.Adj v w)).card = 7 := by
  let Mv : Finset V := M.filter (fun w => G.Adj v w)
  let Rv : Finset V := (M.erase v).filter (fun w => ¬ G.Adj v w)
  have hdisj : Disjoint Mv Rv := Finset.disjoint_left.mpr
    (fun w hw1 hw2 => (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2)
  have hunion : Mv ∪ Rv = M.erase v := by
    ext w; simp only [Mv, Rv, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hwM, hadj⟩ | ⟨⟨hne, hwM⟩, _⟩)
      · exact ⟨hadj.ne.symm, hwM⟩
      · exact ⟨hne, hwM⟩
    · rintro ⟨hne, hwM⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨hwM, hadj⟩
      · exact Or.inr ⟨⟨hne, hwM⟩, hadj⟩
  have hsum : Mv.card + Rv.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv, hM_card]
  have hRv_sub : Rv ⊆ M := fun w hw =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
  have hRv_cl : G.IsClique (Rv : Set V) := by
    intro x hx y hy hxy
    have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
    have hnvx : ¬ G.Adj v x := (Finset.mem_filter.mp hx).2
    have hnvy : ¬ G.Adj v y := (Finset.mem_filter.mp hy).2
    rcases adj_or_of_alphaTwo hno_ind3 hv (hRv_sub hx) (hRv_sub hy)
      hxv.symm hyv.symm hxy with h1 | h2 | h3
    · exact False.elim (hnvx h1)
    · exact False.elim (hnvy h2)
    · exact h3
  have hRv_le3 : Rv.card ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ Rv.card := by omega
    obtain ⟨W, hWR, hW_card⟩ := Finset.exists_subset_card_eq h4
    exact hno4 W (hWR.trans hRv_sub)
      ⟨fun x hx y hy hxy => hRv_cl (hWR hx) (hWR hy) hxy, hW_card⟩
  have hMv_le5 : Mv.card ≤ 5 := by
    by_contra hgt
    have h6 : 6 ≤ Mv.card := by omega
    rcases ramsey_three_three_six G h6 with ⟨T, hTMv, hT3⟩ | ⟨I, hIMv, hI3, hI_ind⟩
    · have hv_notT : v ∉ T := fun hvT =>
        G.loopless.irrefl v (Finset.mem_filter.mp (hTMv hvT)).2
      have hW_sub : insert v T ⊆ M := Finset.insert_subset_iff.mpr
        ⟨hv, fun x hx => (Finset.mem_filter.mp (hTMv hx)).1⟩
      have hW4 : G.IsNClique 4 (insert v T) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hxv | hxT <;> rcases hy with hyv | hyT
          · exact False.elim (hxy (hxv.trans hyv.symm))
          · rw [hxv]; exact (Finset.mem_filter.mp (hTMv hyT)).2
          · rw [hyv]; exact ((Finset.mem_filter.mp (hTMv hxT)).2).symm
          · exact hT3.isClique hxT hyT hxy
        · rw [Finset.card_insert_of_notMem hv_notT, hT3.card_eq]
      exact hno4 (insert v T) hW_sub hW4
    · have hle2 := hno_ind3 I (fun x hx => (Finset.mem_filter.mp (hIMv hx)).1) hI_ind
      omega
  have hMv_ge4 : 4 ≤ Mv.card := by omega
  exact ⟨hRv_cl, hMv_ge4, hMv_le5, hsum⟩

private lemma exists_degree_four_in_eight_k4Free_alphaTwo {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hM_card : M.card = 8)
    (hno4 : ∀ W ⊆ M, ¬ G.IsNClique 4 W)
    (hno_ind3 : ∀ J ⊆ M, G.IsIndepSet (J : Set V) → J.card ≤ 2) :
    ∃ w ∈ M, (M.filter (fun x => G.Adj w x)).card = 4 := by
  by_contra hno_deg4
  push Not at hno_deg4
  let R (v : V) : Finset V := (M.erase v).filter (fun w => ¬ G.Adj v w)
  have hdeg5 : ∀ v ∈ M, (M.filter (fun w => G.Adj v w)).card = 5 ∧ (R v).card = 2 := by
    intro v hv
    obtain ⟨_, hge4, hle5, hsum⟩ :=
      inner_degree_bounds_of_eight_k4Free_alphaTwo hM_card hno4 hno_ind3 hv
    have hne4 := hno_deg4 v hv
    have hsum' : (M.filter (fun w => G.Adj v w)).card + (R v).card = 7 := hsum
    exact ⟨by omega, by omega⟩
  have hR_mem : ∀ {v w : V}, w ∈ R v ↔ w ≠ v ∧ w ∈ M ∧ ¬ G.Adj v w := by
    intro v w; simp only [R, Finset.mem_filter, Finset.mem_erase, and_assoc]
  have hother : ∀ {v x : V} (hv : v ∈ M) (hx : x ∈ R v),
      ∃ y ∈ M, y ≠ v ∧ y ≠ x ∧ ¬ G.Adj v y ∧ G.Adj x y ∧
        (∀ w ∈ M, w ≠ v → w ≠ x → w ≠ y → G.Adj v w) := by
    intro v x hv hx
    have hcard1 : ((R v).erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx, (hdeg5 v hv).2]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy_mem_er : y ∈ (R v).erase x := by rw [hy_eq]; simp
    have hyx : y ≠ x := (Finset.mem_erase.mp hy_mem_er).1
    have hyR : y ∈ R v := (Finset.mem_erase.mp hy_mem_er).2
    obtain ⟨hyv, hyM, hnvy⟩ := hR_mem.mp hyR
    have hRv_cl := (inner_degree_bounds_of_eight_k4Free_alphaTwo hM_card hno4 hno_ind3 hv).1
    have hxy_adj : G.Adj x y := hRv_cl hx hyR hyx.symm
    refine ⟨y, hyM, hyv, hyx, hnvy, hxy_adj, ?_⟩
    intro w hwM hwv hwx hwy
    by_contra hnadj
    have hwR : w ∈ R v := hR_mem.mpr ⟨hwv, hwM, hnadj⟩
    have hwer : w ∈ (R v).erase x := Finset.mem_erase.mpr ⟨hwx, hwR⟩
    rw [hy_eq, Finset.mem_singleton] at hwer
    exact hwy hwer
  obtain ⟨v₀, hv₀M⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  obtain ⟨v₁, hv₁R₀⟩ := Finset.card_pos.mp (by rw [(hdeg5 v₀ hv₀M).2]; decide)
  obtain ⟨v₃, hv₃M, hv₃₀, hv₃₁, hnv₀₃, hv₁₃_adj, hv₀_other⟩ := hother hv₀M hv₁R₀
  obtain ⟨hv₁₀, hv₁M, hnv₀₁⟩ := hR_mem.mp hv₁R₀
  have hv₀R₁ : v₀ ∈ R v₁ := hR_mem.mpr ⟨hv₁₀.symm, hv₀M, fun h => hnv₀₁ h.symm⟩
  obtain ⟨v₂, hv₂M, hv₂₁, hv₂₀, hnv₁₂, hv₀₂_adj, hv₁_other⟩ := hother hv₁M hv₀R₁
  have hv₂₃ : v₂ ≠ v₃ := fun hEq => hnv₀₃ (hEq ▸ hv₀₂_adj)
  have hv₀R₃ : v₀ ∈ R v₃ := hR_mem.mpr ⟨hv₃₀.symm, hv₀M, fun h => hnv₀₃ h.symm⟩
  obtain ⟨u₂, hu₂M, hu₂₃, hu₂₀, hnv₃u₂, hv₀u₂_adj, hv₃_other⟩ := hother hv₃M hv₀R₃
  have hu₂₁ : u₂ ≠ v₁ := fun hEq => hnv₀₁ (hEq ▸ hv₀u₂_adj)
  by_cases hu₂v₂ : u₂ = v₂
  · -- `R v₂ = {v₁, v₃}`
    have hv₁R₂ : v₁ ∈ R v₂ := hR_mem.mpr ⟨hv₂₁.symm, hv₁M, fun h => hnv₁₂ h.symm⟩
    obtain ⟨z, _, _, _, _, _, hv₂_other0⟩ := hother hv₂M hv₁R₂
    have hnv₃v₂ : ¬ G.Adj v₃ v₂ := hu₂v₂ ▸ hnv₃u₂
    have hv₃R₂ : v₃ ∈ R v₂ := hR_mem.mpr ⟨hv₂₃.symm, hv₃M, fun h => hnv₃v₂ h.symm⟩
    have hzv₃ : z = v₃ := by
      by_contra hne
      exact (hR_mem.mp hv₃R₂).2.2 (hv₂_other0 v₃ hv₃M hv₂₃.symm hv₃₁ (fun h => hne h.symm))
    have hv₂_other : ∀ w ∈ M, w ≠ v₂ → w ≠ v₁ → w ≠ v₃ → G.Adj v₂ w :=
      fun w hw1 hw2 hw3 hw4 => hv₂_other0 w hw1 hw2 hw3 (hzv₃ ▸ hw4)
    let Q : Finset V := (((M.erase v₀).erase v₁).erase v₂).erase v₃
    have hQ_sub : Q ⊆ M := fun w hw => by
      simp only [Q, Finset.mem_erase] at hw; exact hw.2.2.2.2
    have hQ_card : Q.card ≥ 4 := by
      have h1 := card_erase_ge_sub_one M v₀
      have h2 := card_erase_ge_sub_one (M.erase v₀) v₁
      have h3 := card_erase_ge_sub_one ((M.erase v₀).erase v₁) v₂
      have h4 : (((M.erase v₀).erase v₁).erase v₂).card - 1 ≤ Q.card :=
        card_erase_ge_sub_one (((M.erase v₀).erase v₁).erase v₂) v₃
      omega
    have hex_edge : ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ G.Adj p q := by
      by_contra hall
      have hind : G.IsIndepSet (Q : Set V) := by
        intro x hx y hy hxy hadj; exact hall ⟨x, hx, y, hy, hxy, hadj⟩
      have hle2 := hno_ind3 Q hQ_sub hind
      omega
    obtain ⟨p, hpQ, q, hqQ, _, hpq_adj⟩ := hex_edge
    have hp_mem : p ≠ v₃ ∧ p ≠ v₂ ∧ p ≠ v₁ ∧ p ≠ v₀ ∧ p ∈ M := by
      simpa only [Q, Finset.mem_erase] using hpQ
    have hq_mem : q ≠ v₃ ∧ q ≠ v₂ ∧ q ≠ v₁ ∧ q ≠ v₀ ∧ q ∈ M := by
      simpa only [Q, Finset.mem_erase] using hqQ
    have h4cl := isNClique_four_of_adj hv₀₂_adj
      (hv₀_other p hp_mem.2.2.2.2 hp_mem.2.2.2.1 hp_mem.2.2.1 hp_mem.1)
      (hv₀_other q hq_mem.2.2.2.2 hq_mem.2.2.2.1 hq_mem.2.2.1 hq_mem.1)
      (hv₂_other p hp_mem.2.2.2.2 hp_mem.2.1 hp_mem.2.2.1 hp_mem.1)
      (hv₂_other q hq_mem.2.2.2.2 hq_mem.2.1 hq_mem.2.2.1 hq_mem.1)
      hpq_adj
    have hsub4 : ({v₀, v₂, p, q} : Finset V) ⊆ M := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hv₀M
      · exact hv₂M
      · exact hp_mem.2.2.2.2
      · exact hq_mem.2.2.2.2
    exact hno4 {v₀, v₂, p, q} hsub4 h4cl
  · let Q : Finset V := ((((M.erase v₀).erase v₁).erase v₂).erase v₃).erase u₂
    have hQ_sub : Q ⊆ M := fun w hw => by
      simp only [Q, Finset.mem_erase] at hw; exact hw.2.2.2.2.2
    have hQ_card : Q.card = 3 := by
      have h1 : (M.erase v₀).card = 7 := by rw [Finset.card_erase_of_mem hv₀M, hM_card]
      have h2 : ((M.erase v₀).erase v₁).card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₁₀, hv₁M⟩), h1]
      have h3 : (((M.erase v₀).erase v₁).erase v₂).card = 5 := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hv₂₁, Finset.mem_erase.mpr ⟨hv₂₀, hv₂M⟩⟩), h2]
      have h4 : ((((M.erase v₀).erase v₁).erase v₂).erase v₃).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₂₃.symm,
          Finset.mem_erase.mpr ⟨hv₃₁, Finset.mem_erase.mpr ⟨hv₃₀, hv₃M⟩⟩⟩), h3]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₂₃,
        Finset.mem_erase.mpr ⟨hu₂v₂, Finset.mem_erase.mpr ⟨hu₂₁,
          Finset.mem_erase.mpr ⟨hu₂₀, hu₂M⟩⟩⟩⟩), h4]
    have hv₁R₂ : v₁ ∈ R v₂ := hR_mem.mpr ⟨hv₂₁.symm, hv₁M, fun h => hnv₁₂ h.symm⟩
    obtain ⟨z₂, _, _, hz₂₁, _, _, hv₂_other⟩ := hother hv₂M hv₁R₂
    have hv₃Ru₂ : v₃ ∈ R u₂ := hR_mem.mpr ⟨hu₂₃.symm, hv₃M, fun h => hnv₃u₂ h.symm⟩
    obtain ⟨w₂, _, _, hw₂₃, _, _, hu₂_other⟩ := hother hu₂M hv₃Ru₂
    by_cases hv₂u₂_adj : G.Adj v₂ u₂
    · have hcard_rem : 1 ≤ ((Q.erase z₂).erase w₂).card := by
        have ha := card_erase_ge_sub_one Q z₂
        have hb := card_erase_ge_sub_one (Q.erase z₂) w₂
        omega
      obtain ⟨p, hp_rem⟩ := Finset.card_pos.mp (by omega : 0 < ((Q.erase z₂).erase w₂).card)
      have hpw₂ : p ≠ w₂ := (Finset.mem_erase.mp hp_rem).1
      have hpz₂ : p ≠ z₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_rem).2).1
      have hpQ : p ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_rem).2).2
      have hp_mem : p ≠ u₂ ∧ p ≠ v₃ ∧ p ≠ v₂ ∧ p ≠ v₁ ∧ p ≠ v₀ ∧ p ∈ M := by
        simpa only [Q, Finset.mem_erase] using hpQ
      have h4cl := isNClique_four_of_adj hv₀₂_adj hv₀u₂_adj
        (hv₀_other p hp_mem.2.2.2.2.2 hp_mem.2.2.2.2.1 hp_mem.2.2.2.1 hp_mem.2.1)
        hv₂u₂_adj
        (hv₂_other p hp_mem.2.2.2.2.2 hp_mem.2.2.1 hp_mem.2.2.2.1 hpz₂)
        (hu₂_other p hp_mem.2.2.2.2.2 hp_mem.1 hp_mem.2.1 hpw₂)
      have hsub4 : ({v₀, v₂, u₂, p} : Finset V) ⊆ M := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hv₀M
        · exact hv₂M
        · exact hu₂M
        · exact hp_mem.2.2.2.2.2
      exact hno4 {v₀, v₂, u₂, p} hsub4 h4cl
    · have hz₂_eq : z₂ = u₂ := by
        by_contra hne
        exact hv₂u₂_adj (hv₂_other u₂ hu₂M hu₂v₂ hu₂₁ (fun h => hne h.symm))
      have hw₂_eq : w₂ = v₂ := by
        by_contra hne
        exact hv₂u₂_adj ((hu₂_other v₂ hv₂M (fun h => hu₂v₂ h.symm) hv₂₃ (fun h => hne h.symm)).symm)
      have hv₂_other' : ∀ w ∈ M, w ≠ v₂ → w ≠ v₁ → w ≠ u₂ → G.Adj v₂ w :=
        fun w hw1 hw2 hw3 hw4 => hv₂_other w hw1 hw2 hw3 (hz₂_eq ▸ hw4)
      have hu₂_other' : ∀ w ∈ M, w ≠ u₂ → w ≠ v₃ → w ≠ v₂ → G.Adj u₂ w :=
        fun w hw1 hw2 hw3 hw4 => hu₂_other w hw1 hw2 hw3 (hw₂_eq ▸ hw4)
      have hex_edge : ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ G.Adj p q := by
        by_contra hall
        have hind : G.IsIndepSet (Q : Set V) := by
          intro x hx y hy hxy hadj; exact hall ⟨x, hx, y, hy, hxy, hadj⟩
        have hle2 := hno_ind3 Q hQ_sub hind
        omega
      obtain ⟨p, hpQ, q, hqQ, _, hpq_adj⟩ := hex_edge
      have hp_mem : p ≠ u₂ ∧ p ≠ v₃ ∧ p ≠ v₂ ∧ p ≠ v₁ ∧ p ≠ v₀ ∧ p ∈ M := by
        simpa only [Q, Finset.mem_erase] using hpQ
      have hq_mem : q ≠ u₂ ∧ q ≠ v₃ ∧ q ≠ v₂ ∧ q ≠ v₁ ∧ q ≠ v₀ ∧ q ∈ M := by
        simpa only [Q, Finset.mem_erase] using hqQ
      let S6 : Finset V := {v₀, v₁, v₂, v₃, u₂, q}
      have hS6_sub : S6 ⊆ M.filter (fun w => G.Adj p w) := by
        intro w hw
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hw
        refine Finset.mem_filter.mpr ?_
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hv₀M, (hv₀_other p hp_mem.2.2.2.2.2 hp_mem.2.2.2.2.1
            hp_mem.2.2.2.1 hp_mem.2.1).symm⟩
        · exact ⟨hv₁M, (hv₁_other p hp_mem.2.2.2.2.2 hp_mem.2.2.2.1
            hp_mem.2.2.2.2.1 hp_mem.2.2.1).symm⟩
        · exact ⟨hv₂M, (hv₂_other' p hp_mem.2.2.2.2.2 hp_mem.2.2.1
            hp_mem.2.2.2.1 hp_mem.1).symm⟩
        · exact ⟨hv₃M, (hv₃_other p hp_mem.2.2.2.2.2 hp_mem.2.1
            hp_mem.2.2.2.2.1 hp_mem.1).symm⟩
        · exact ⟨hu₂M, (hu₂_other' p hp_mem.2.2.2.2.2 hp_mem.1
            hp_mem.2.1 hp_mem.2.2.1).symm⟩
        · exact ⟨hq_mem.2.2.2.2.2, hpq_adj⟩
      have hS6_card : S6.card = 6 := by
        dsimp [S6]
        rw [Finset.card_insert_of_notMem (by simp [hv₁₀.symm, hv₂₀.symm, hv₃₀.symm, hu₂₀.symm,
            hq_mem.2.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hv₂₁.symm, hv₃₁.symm, hu₂₁.symm,
            hq_mem.2.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hv₂₃, Ne.symm hu₂v₂,
            hq_mem.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hu₂₃.symm, hq_mem.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hq_mem.1.symm]),
          Finset.card_singleton]
      have hle5 : S6.card ≤ (M.filter (fun w => G.Adj p w)).card :=
        Finset.card_le_card hS6_sub
      have hp5 := (hdeg5 p hp_mem.2.2.2.2.2).1
      omega

private lemma exists_p4_kempe_configuration_of_eight_k4Free_alphaTwo
    {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset V}
    (hM_card : M.card = 8)
    (hno4 : ∀ W ⊆ M, ¬ G.IsNClique 4 W)
    (hno_ind3 : ∀ J ⊆ M, G.IsIndepSet (J : Set V) → J.card ≤ 2) :
    ∃ w t₀ a y c z t₁ t₂ : V,
      w ∈ M ∧ t₀ ∈ M ∧ a ∈ M ∧ y ∈ M ∧ c ∈ M ∧ z ∈ M ∧ t₁ ∈ M ∧ t₂ ∈ M ∧
      ([w, t₀, a, y, c, z, t₁, t₂] : List V).Nodup ∧
      ¬ G.Adj w t₀ ∧
      G.Adj w a ∧ G.Adj w y ∧ G.Adj w c ∧ G.Adj w z ∧
      G.Adj t₀ t₁ ∧ G.Adj t₀ t₂ ∧ G.Adj t₁ t₂ ∧
      G.Adj c y ∧ G.Adj c z ∧
      G.Adj t₀ z ∧ G.Adj t₁ y ∧ G.Adj t₁ c ∧ G.Adj t₂ a ∧ G.Adj t₂ y := by
  obtain ⟨w, hwM, hw_deg4⟩ :=
    exists_degree_four_in_eight_k4Free_alphaTwo hM_card hno4 hno_ind3
  let X : Finset V := M.filter (fun x => G.Adj w x)
  let T : Finset V := (M.erase w).filter (fun x => ¬ G.Adj w x)
  obtain ⟨hT_cl, _, _, hXT_sum⟩ :=
    inner_degree_bounds_of_eight_k4Free_alphaTwo hM_card hno4 hno_ind3 hwM
  have hX_card : X.card = 4 := hw_deg4
  have hT_card : T.card = 3 := by
    change X.card + T.card = 7 at hXT_sum; omega
  have hX_sub : X ⊆ M := fun x hx => (Finset.mem_filter.mp hx).1
  have hT_sub : T ⊆ M := fun x hx =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
  have hw_notX : w ∉ X := fun h => G.loopless.irrefl w (Finset.mem_filter.mp h).2
  have hw_notT : w ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hXT_disj : ∀ {x t : V}, x ∈ X → t ∈ T → x ≠ t := fun hx ht hEq =>
    (Finset.mem_filter.mp ht).2 (hEq ▸ (Finset.mem_filter.mp hx).2)
  obtain ⟨s₀, s₁, s₂, hs₀₁, hs₀₂, hs₁₂, hT_eq⟩ := Finset.card_eq_three.mp hT_card
  have hs₀T : s₀ ∈ T := by rw [hT_eq]; simp
  have hs₁T : s₁ ∈ T := by rw [hT_eq]; simp
  have hs₂T : s₂ ∈ T := by rw [hT_eq]; simp
  have hs₀₁_adj : G.Adj s₀ s₁ := hT_cl hs₀T hs₁T hs₀₁
  have hs₀₂_adj : G.Adj s₀ s₂ := hT_cl hs₀T hs₂T hs₀₂
  have hs₁₂_adj : G.Adj s₁ s₂ := hT_cl hs₁T hs₂T hs₁₂
  have hno_tri_X : ∀ {a b c : V}, a ∈ X → b ∈ X → c ∈ X →
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    rintro a b c ha hb hc ⟨hab, hac, hbc⟩
    have h4 := isNClique_four_of_adj
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
      hab hac hbc
    have hsub : ({w, a, b, c} : Finset V) ⊆ M := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hwM
      · exact hX_sub ha
      · exact hX_sub hb
      · exact hX_sub hc
    exact hno4 {w, a, b, c} hsub h4
  have hno_all_T : ∀ {x a b c : V}, x ∈ M → a ∈ T → b ∈ T → c ∈ T →
      a ≠ b → a ≠ c → b ≠ c → ¬ (G.Adj x a ∧ G.Adj x b ∧ G.Adj x c) := by
    rintro x a b c hxM ha hb hc hab hac hbc ⟨hxa, hxb, hxc⟩
    have h4 := isNClique_four_of_adj hxa hxb hxc
      (hT_cl ha hb hab) (hT_cl ha hc hac) (hT_cl hb hc hbc)
    have hsub : ({x, a, b, c} : Finset V) ⊆ M := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hxM
      · exact hT_sub ha
      · exact hT_sub hb
      · exact hT_sub hc
    exact hno4 {x, a, b, c} hsub h4
  have hhas_nbr_X : ∀ x ∈ X, ∃ y ∈ X, G.Adj x y := by
    intro x hxX
    by_contra hnone
    push Not at hnone
    obtain ⟨_, hge4, _, _⟩ :=
      inner_degree_bounds_of_eight_k4Free_alphaTwo hM_card hno4 hno_ind3 (hX_sub hxX)
    have hnot_all3 : ¬ (G.Adj x s₀ ∧ G.Adj x s₁ ∧ G.Adj x s₂) :=
      hno_all_T (hX_sub hxX) hs₀T hs₁T hs₂T hs₀₁ hs₀₂ hs₁₂
    have hMx_sub : M.filter (fun v => G.Adj x v) ⊆ insert w T := by
      intro v hv
      obtain ⟨hvM, hxv⟩ := Finset.mem_filter.mp hv
      by_cases hvw : v = w
      · rw [hvw]; exact Finset.mem_insert_self w T
      · by_cases hwv : G.Adj w v
        · exact False.elim (hnone v (Finset.mem_filter.mpr ⟨hvM, hwv⟩) hxv)
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw, hvM⟩, hwv⟩)
    have hmiss : ∃ s ∈ T, ¬ G.Adj x s := by
      by_cases h0 : G.Adj x s₀
      · by_cases h1 : G.Adj x s₁
        · exact ⟨s₂, hs₂T, fun h2 => hnot_all3 ⟨h0, h1, h2⟩⟩
        · exact ⟨s₁, hs₁T, h1⟩
      · exact ⟨s₀, hs₀T, h0⟩
    obtain ⟨s, hsT, hnxs⟩ := hmiss
    have hMx_er : M.filter (fun v => G.Adj x v) ⊆ (insert w T).erase s := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hMx_sub hv⟩
      rintro rfl
      exact hnxs (Finset.mem_filter.mp hv).2
    have hcard_er : ((insert w T).erase s).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hsT),
        Finset.card_insert_of_notMem hw_notT, hT_card]
    have hle3 := Finset.card_le_card hMx_er
    omega
  -- Extract an induced/spanning `P_4` `(x₀, x₁, x₂, x₃)` inside `X`
  have hex_p4 : ∃ x₀ x₁ x₂ x₃ : V,
      x₀ ∈ X ∧ x₁ ∈ X ∧ x₂ ∈ X ∧ x₃ ∈ X ∧
      ([x₀, x₁, x₂, x₃] : List V).Nodup ∧
      G.Adj x₀ x₁ ∧ G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧
      ¬ G.Adj x₀ x₂ ∧ ¬ G.Adj x₁ x₃ := by
    have hX_not_cl : ¬ G.IsClique (X : Set V) := by
      intro hcl
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      obtain ⟨q, hq_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hp]; omega : 0 < (X.erase p).card)
      obtain ⟨hq_ne_p, hq⟩ := Finset.mem_erase.mp hq_er
      obtain ⟨r, hr_er⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem hp]; omega :
          0 < ((X.erase p).erase q).card)
      obtain ⟨hr_ne_q, hr_erp⟩ := Finset.mem_erase.mp hr_er
      obtain ⟨hr_ne_p, hr⟩ := Finset.mem_erase.mp hr_erp
      exact hno_tri_X hp hq hr ⟨hcl hp hq hq_ne_p.symm, hcl hp hr hr_ne_p.symm,
        hcl hq hr hr_ne_q.symm⟩
    have hex_non : ∃ p ∈ X, ∃ q ∈ X, p ≠ q ∧ ¬ G.Adj p q := by
      by_contra hall
      apply hX_not_cl
      intro p hp q hq hpq
      by_contra hnadj
      exact hall ⟨p, hp, q, hq, hpq, hnadj⟩
    obtain ⟨p, hpX, q, hqX, hpq_ne, hnpq⟩ := hex_non
    have hrem2 : ((X.erase p).erase q).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq_ne.symm, hqX⟩),
        Finset.card_erase_of_mem hpX, hX_card]
    obtain ⟨u₁, u₂, hu₁₂_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hu₁_rem : u₁ ∈ (X.erase p).erase q := by rw [hrem_eq]; simp
    have hu₂_rem : u₂ ∈ (X.erase p).erase q := by rw [hrem_eq]; simp
    obtain ⟨hu₁q, hu₁_erp⟩ := Finset.mem_erase.mp hu₁_rem
    obtain ⟨hu₁p, hu₁X⟩ := Finset.mem_erase.mp hu₁_erp
    obtain ⟨hu₂q, hu₂_erp⟩ := Finset.mem_erase.mp hu₂_rem
    obtain ⟨hu₂p, hu₂X⟩ := Finset.mem_erase.mp hu₂_erp
    have hX_cases : ∀ v ∈ X, v = p ∨ v = q ∨ v = u₁ ∨ v = u₂ := by
      intro v hv
      by_cases hvp : v = p
      · exact Or.inl hvp
      · by_cases hvq : v = q
        · exact Or.inr (Or.inl hvq)
        · have hv_rem : v ∈ (X.erase p).erase q :=
            Finset.mem_erase.mpr ⟨hvq, Finset.mem_erase.mpr ⟨hvp, hv⟩⟩
          rw [hrem_eq] at hv_rem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_rem
          exact Or.inr (Or.inr hv_rem)
    have hu₁_hit : G.Adj u₁ p ∨ G.Adj u₁ q := by
      rcases adj_or_of_alphaTwo hno_ind3 (hX_sub hu₁X) (hX_sub hpX) (hX_sub hqX)
        hu₁p hu₁q hpq_ne with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hnpq h3)
    have hu₂_hit : G.Adj u₂ p ∨ G.Adj u₂ q := by
      rcases adj_or_of_alphaTwo hno_ind3 (hX_sub hu₂X) (hX_sub hpX) (hX_sub hqX)
        hu₂p hu₂q hpq_ne with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hnpq h3)
    have hnot_deg3_X : ∀ {a b c d : V}, a ∈ X → b ∈ X → c ∈ X → d ∈ X →
        b ≠ c → b ≠ d → c ≠ d → ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d) := by
      rintro a b c d ha hb hc hd hbc hbd hcd ⟨hab, hac, had⟩
      rcases adj_or_of_alphaTwo hno_ind3 (hX_sub hb) (hX_sub hc) (hX_sub hd)
        hbc hbd hcd with h1 | h2 | h3
      · exact hno_tri_X ha hb hc ⟨hab, hac, h1⟩
      · exact hno_tri_X ha hb hd ⟨hab, had, h2⟩
      · exact hno_tri_X ha hc hd ⟨hac, had, h3⟩
    by_cases hu₁_both : G.Adj u₁ p ∧ G.Adj u₁ q
    · have hnu₁₂ : ¬ G.Adj u₁ u₂ := fun h =>
        hnot_deg3_X hu₁X hpX hqX hu₂X hpq_ne hu₂p.symm hu₂q.symm
          ⟨hu₁_both.1, hu₁_both.2, h⟩
      rcases hu₂_hit with hu₂p_adj | hu₂q_adj
      · refine ⟨q, u₁, p, u₂, hqX, hu₁X, hpX, hu₂X, ?_,
          hu₁_both.2.symm, hu₁_both.1, hu₂p_adj.symm, fun h => hnpq h.symm, hnu₁₂⟩
        simp [hu₁q.symm, hpq_ne.symm, hu₂q.symm, hu₁p, hu₁₂_ne, hu₂p.symm]
      · refine ⟨p, u₁, q, u₂, hpX, hu₁X, hqX, hu₂X, ?_,
          hu₁_both.1.symm, hu₁_both.2, hu₂q_adj.symm, hnpq, hnu₁₂⟩
        simp [hu₁p.symm, hpq_ne, hu₂p.symm, hu₁q, hu₁₂_ne, hu₂q.symm]
    · by_cases hu₂_both : G.Adj u₂ p ∧ G.Adj u₂ q
      · have hnu₁₂ : ¬ G.Adj u₂ u₁ := fun h =>
          hnot_deg3_X hu₂X hpX hqX hu₁X hpq_ne hu₁p.symm hu₁q.symm
            ⟨hu₂_both.1, hu₂_both.2, h⟩
        rcases hu₁_hit with hu₁p_adj | hu₁q_adj
        · refine ⟨q, u₂, p, u₁, hqX, hu₂X, hpX, hu₁X, ?_,
            hu₂_both.2.symm, hu₂_both.1, hu₁p_adj.symm, fun h => hnpq h.symm, hnu₁₂⟩
          simp [hu₂q.symm, hpq_ne.symm, hu₁q.symm, hu₂p, hu₁₂_ne.symm, hu₁p.symm]
        · refine ⟨p, u₂, q, u₁, hpX, hu₂X, hqX, hu₁X, ?_,
            hu₂_both.1.symm, hu₂_both.2, hu₁q_adj.symm, hnpq, hnu₁₂⟩
          simp [hu₂p.symm, hpq_ne, hu₁p.symm, hu₂q, hu₁₂_ne.symm, hu₁q.symm]
      · -- Neither `u₁` nor `u₂` hits both `p` and `q`; rule out `2K₂` via `T` pigeonhole!
        have hno_2k2 : ∀ {a₁ b₁ a₂ b₂ : V},
            a₁ ∈ X → b₁ ∈ X → a₂ ∈ X → b₂ ∈ X →
            G.Adj a₁ b₁ → G.Adj a₂ b₂ →
            ¬ G.Adj a₁ a₂ → ¬ G.Adj a₁ b₂ → ¬ G.Adj b₁ a₂ → ¬ G.Adj b₁ b₂ → False := by
          intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ he₁ he₂ hn11 hn12 hn21 hn22
          have hT_dich : ∀ s ∈ T, (G.Adj s a₁ ∧ G.Adj s b₁) ∨ (G.Adj s a₂ ∧ G.Adj s b₂) := by
            intro s hsT
            by_contra hneither
            push Not at hneither
            have hleft : ∃ x ∈ ({a₁, b₁} : Finset V), ¬ G.Adj s x := by
              by_cases h : G.Adj s a₁
              · exact ⟨b₁, by simp, hneither.1 h⟩
              · exact ⟨a₁, by simp, h⟩
            have hright : ∃ y ∈ ({a₂, b₂} : Finset V), ¬ G.Adj s y := by
              by_cases h : G.Adj s a₂
              · exact ⟨b₂, by simp, hneither.2 h⟩
              · exact ⟨a₂, by simp, h⟩
            obtain ⟨x, hx, hnsx⟩ := hleft
            obtain ⟨y, hy, hnsy⟩ := hright
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            have ⟨hxX, hyX, hnxy, hxy_ne⟩ : x ∈ X ∧ y ∈ X ∧ ¬ G.Adj x y ∧ x ≠ y := by
              rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
              · rw [hx1, hy1]; exact ⟨ha₁, ha₂, hn11, fun h => hn12 (h ▸ he₂)⟩
              · rw [hx1, hy2]; exact ⟨ha₁, hb₂, hn12, fun h => hn11 (h ▸ he₂.symm)⟩
              · rw [hx2, hy1]; exact ⟨hb₁, ha₂, hn21, fun h => hn22 (h ▸ he₂)⟩
              · rw [hx2, hy2]; exact ⟨hb₁, hb₂, hn22, fun h => hn21 (h ▸ he₂.symm)⟩
            rcases adj_or_of_alphaTwo hno_ind3 (hT_sub hsT) (hX_sub hxX) (hX_sub hyX)
              (hXT_disj hxX hsT).symm (hXT_disj hyX hsT).symm hxy_ne with h1 | h2 | h3
            · exact hnsx h1
            · exact hnsy h2
            · exact hnxy h3
          have hpair_kill : ∀ {t t' u v : V}, t ∈ T → t' ∈ T → t ≠ t' →
              u ∈ X → v ∈ X → G.Adj u v → G.Adj t u → G.Adj t v → G.Adj t' u → G.Adj t' v →
              False := by
            intro t t' u v ht ht' htt' huX hvX huv htu htv ht'u ht'v
            have h4 := isNClique_four_of_adj (hT_cl ht ht' htt') htu htv ht'u ht'v huv
            have hsub : ({t, t', u, v} : Finset V) ⊆ M := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact hT_sub ht
              · exact hT_sub ht'
              · exact hX_sub huX
              · exact hX_sub hvX
            exact hno4 {t, t', u, v} hsub h4
          rcases hT_dich s₀ hs₀T with h0 | h0 <;>
            rcases hT_dich s₁ hs₁T with h1 | h1 <;>
            rcases hT_dich s₂ hs₂T with h2 | h2
          · exact hpair_kill hs₀T hs₁T hs₀₁ ha₁ hb₁ he₁ h0.1 h0.2 h1.1 h1.2
          · exact hpair_kill hs₀T hs₁T hs₀₁ ha₁ hb₁ he₁ h0.1 h0.2 h1.1 h1.2
          · exact hpair_kill hs₀T hs₂T hs₀₂ ha₁ hb₁ he₁ h0.1 h0.2 h2.1 h2.2
          · exact hpair_kill hs₁T hs₂T hs₁₂ ha₂ hb₂ he₂ h1.1 h1.2 h2.1 h2.2
          · exact hpair_kill hs₁T hs₂T hs₁₂ ha₁ hb₁ he₁ h1.1 h1.2 h2.1 h2.2
          · exact hpair_kill hs₀T hs₂T hs₀₂ ha₂ hb₂ he₂ h0.1 h0.2 h2.1 h2.2
          · exact hpair_kill hs₀T hs₁T hs₀₁ ha₂ hb₂ he₂ h0.1 h0.2 h1.1 h1.2
          · exact hpair_kill hs₀T hs₁T hs₀₁ ha₂ hb₂ he₂ h0.1 h0.2 h1.1 h1.2
        rcases hu₁_hit with hu₁p_adj | hu₁q_adj
        · have hnu₁q : ¬ G.Adj u₁ q := fun h => hu₁_both ⟨hu₁p_adj, h⟩
          obtain ⟨y, hyX, hqy⟩ := hhas_nbr_X q hqX
          have hu₂q_adj : G.Adj u₂ q := by
            rcases hX_cases y hyX with hy | hy | hy | hy <;> rw [hy] at hqy
            · exact False.elim (hnpq hqy.symm)
            · exact False.elim (G.loopless.irrefl q hqy)
            · exact False.elim (hnu₁q hqy.symm)
            · exact hqy.symm
          have hnu₂p : ¬ G.Adj u₂ p := fun h => hu₂_both ⟨h, hu₂q_adj⟩
          have hu₁₂_adj : G.Adj u₁ u₂ := by
            by_contra hnu₁₂
            -- Note `p ≠ q`, `p ≠ u₂`, `u₁ ≠ q`, `u₁ ≠ u₂`
            exact hno_2k2 hpX hu₁X hqX hu₂X hu₁p_adj.symm hu₂q_adj.symm
              hnpq (fun h => hnu₂p h.symm) hnu₁q hnu₁₂
          refine ⟨p, u₁, u₂, q, hpX, hu₁X, hu₂X, hqX, ?_,
            hu₁p_adj.symm, hu₁₂_adj, hu₂q_adj, fun h => hnu₂p h.symm, hnu₁q⟩
          simp [hu₁p.symm, hu₂p.symm, hpq_ne, hu₁₂_ne, hu₁q, hu₂q]
        · have hnu₁p : ¬ G.Adj u₁ p := fun h => hu₁_both ⟨h, hu₁q_adj⟩
          obtain ⟨y, hyX, hpy⟩ := hhas_nbr_X p hpX
          have hu₂p_adj : G.Adj u₂ p := by
            rcases hX_cases y hyX with hy | hy | hy | hy <;> rw [hy] at hpy
            · exact False.elim (G.loopless.irrefl p hpy)
            · exact False.elim (hnpq hpy)
            · exact False.elim (hnu₁p hpy.symm)
            · exact hpy.symm
          have hnu₂q : ¬ G.Adj u₂ q := fun h => hu₂_both ⟨hu₂p_adj, h⟩
          have hu₁₂_adj : G.Adj u₁ u₂ := by
            by_contra hnu₁₂
            exact hno_2k2 hqX hu₁X hpX hu₂X hu₁q_adj.symm hu₂p_adj.symm
              (fun h => hnpq h.symm) (fun h => hnu₂q h.symm) hnu₁p hnu₁₂
          refine ⟨q, u₁, u₂, p, hqX, hu₁X, hu₂X, hpX, ?_,
            hu₁q_adj.symm, hu₁₂_adj, hu₂p_adj, fun h => hnu₂q h.symm, hnu₁p⟩
          simp [hu₁q.symm, hu₂q.symm, hpq_ne.symm, hu₁₂_ne, hu₁p, hu₂p]
  obtain ⟨x₀, x₁, x₂, x₃, hx₀X, hx₁X, hx₂X, hx₃X, hX_nodup,
    hx₀₁, hx₁₂, hx₂₃, hnx₀₂, hnx₁₃⟩ := hex_p4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hX_nodup
  rcases hX_nodup with ⟨⟨hx₀₁_ne, hx₀₂_ne, hx₀₃_ne⟩, ⟨hx₁₂_ne, hx₁₃_ne⟩, hx₂₃_ne⟩
  -- Every `t ∈ T` hits `{x₀, x₂}` and `{x₁, x₃}`
  have hhit_02 : ∀ t ∈ T, G.Adj t x₀ ∨ G.Adj t x₂ := by
    intro t ht
    rcases adj_or_of_alphaTwo hno_ind3 (hT_sub ht) (hX_sub hx₀X) (hX_sub hx₂X)
      (hXT_disj hx₀X ht).symm (hXT_disj hx₂X ht).symm hx₀₂_ne with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (hnx₀₂ h3)
  have hhit_13 : ∀ t ∈ T, G.Adj t x₁ ∨ G.Adj t x₃ := by
    intro t ht
    rcases adj_or_of_alphaTwo hno_ind3 (hT_sub ht) (hX_sub hx₁X) (hX_sub hx₃X)
      (hXT_disj hx₁X ht).symm (hXT_disj hx₃X ht).symm hx₁₃_ne with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (hnx₁₃ h3)
  have hc4_pair : ∀ t ∈ T,
      (G.Adj t x₀ ∧ G.Adj t x₁) ∨ (G.Adj t x₁ ∧ G.Adj t x₂) ∨
      (G.Adj t x₂ ∧ G.Adj t x₃) ∨ (G.Adj t x₀ ∧ G.Adj t x₃) := by
    intro t ht
    rcases hhit_02 t ht with h0 | h2 <;> rcases hhit_13 t ht with h1 | h3
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h0, h3⟩))
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
  have hno_share_edge : ∀ {t t' u v : V}, t ∈ T → t' ∈ T → t ≠ t' →
      u ∈ X → v ∈ X → G.Adj u v →
      ¬ ((G.Adj t u ∧ G.Adj t v) ∧ (G.Adj t' u ∧ G.Adj t' v)) := by
    rintro t t' u v ht ht' htt' huX hvX huv ⟨⟨htu, htv⟩, ⟨ht'u, ht'v⟩⟩
    have h4 := isNClique_four_of_adj (hT_cl ht ht' htt') htu htv ht'u ht'v huv
    have hsub : ({t, t', u, v} : Finset V) ⊆ M := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hT_sub ht
      · exact hT_sub ht'
      · exact hX_sub huX
      · exact hX_sub hvX
    exact hno4 {t, t', u, v} hsub h4
  have hno_share_03 : ∀ {t t' t'' : V}, t ∈ T → t' ∈ T → t'' ∈ T →
      t ≠ t' → t ≠ t'' → t' ≠ t'' →
      ¬ ((G.Adj t x₀ ∧ G.Adj t x₃) ∧ (G.Adj t' x₀ ∧ G.Adj t' x₃)) := by
    rintro t t' t'' ht ht' ht'' htt' htt'' ht't'' ⟨⟨ht0, ht3⟩, ⟨ht'0, ht'3⟩⟩
    by_cases he03 : G.Adj x₀ x₃
    · exact hno_share_edge ht ht' htt' hx₀X hx₃X he03 ⟨⟨ht0, ht3⟩, ⟨ht'0, ht'3⟩⟩
    · rcases adj_or_of_alphaTwo hno_ind3 (hT_sub ht'') (hX_sub hx₀X) (hX_sub hx₃X)
        (hXT_disj hx₀X ht'').symm (hXT_disj hx₃X ht'').symm hx₀₃_ne with h0 | h3 | h03
      · exact hno_all_T (hX_sub hx₀X) ht ht' ht'' htt' htt'' ht't''
          ⟨ht0.symm, ht'0.symm, h0.symm⟩
      · exact hno_all_T (hX_sub hx₃X) ht ht' ht'' htt' htt'' ht't''
          ⟨ht3.symm, ht'3.symm, h3.symm⟩
      · exact he03 h03
  -- Helper packaging an explicit valid 8-tuple `(w, t₀, a, y, c, z, t₁, t₂)`
  have pack_tuple : ∀ {t₀ t₁ t₂ a y c z : V},
      t₀ ∈ T → t₁ ∈ T → t₂ ∈ T → t₀ ≠ t₁ → t₀ ≠ t₂ → t₁ ≠ t₂ →
      a ∈ X → y ∈ X → c ∈ X → z ∈ X →
      a ≠ y → a ≠ c → a ≠ z → y ≠ c → y ≠ z → c ≠ z →
      G.Adj c y → G.Adj c z →
      G.Adj t₀ z → G.Adj t₁ y → G.Adj t₁ c → G.Adj t₂ a → G.Adj t₂ y →
      ∃ w' t₀' a' y' c' z' t₁' t₂' : V,
        w' ∈ M ∧ t₀' ∈ M ∧ a' ∈ M ∧ y' ∈ M ∧ c' ∈ M ∧ z' ∈ M ∧ t₁' ∈ M ∧ t₂' ∈ M ∧
        ([w', t₀', a', y', c', z', t₁', t₂'] : List V).Nodup ∧
        ¬ G.Adj w' t₀' ∧
        G.Adj w' a' ∧ G.Adj w' y' ∧ G.Adj w' c' ∧ G.Adj w' z' ∧
        G.Adj t₀' t₁' ∧ G.Adj t₀' t₂' ∧ G.Adj t₁' t₂' ∧
        G.Adj c' y' ∧ G.Adj c' z' ∧
        G.Adj t₀' z' ∧ G.Adj t₁' y' ∧ G.Adj t₁' c' ∧ G.Adj t₂' a' ∧ G.Adj t₂' y' := by
    intro t₀ t₁ t₂ a y c z ht₀ ht₁ ht₂ ht₀₁ ht₀₂ ht₁₂ ha hy hc hz
      hay hac haz hyc hyz hcz_ne hcy hcz ht₀z ht₁y ht₁c ht₂a ht₂y
    refine ⟨w, t₀, a, y, c, z, t₁, t₂,
      hwM, hT_sub ht₀, hX_sub ha, hX_sub hy, hX_sub hc, hX_sub hz, hT_sub ht₁, hT_sub ht₂,
      ?_, (Finset.mem_filter.mp ht₀).2,
      (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hy).2,
      (Finset.mem_filter.mp hc).2, (Finset.mem_filter.mp hz).2,
      hT_cl ht₀ ht₁ ht₀₁, hT_cl ht₀ ht₂ ht₀₂, hT_cl ht₁ ht₂ ht₁₂,
      hcy, hcz, ht₀z, ht₁y, ht₁c, ht₂a, ht₂y⟩
    have hw_ne_T : ∀ {t : V}, t ∈ T → w ≠ t :=
      fun ht h => hw_notT (h ▸ ht)
    have hw_ne_X : ∀ {x : V}, x ∈ X → w ≠ x :=
      fun hx h => hw_notX (h ▸ hx)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact ⟨⟨hw_ne_T ht₀, hw_ne_X ha, hw_ne_X hy, hw_ne_X hc, hw_ne_X hz,
        hw_ne_T ht₁, hw_ne_T ht₂⟩,
      ⟨(hXT_disj ha ht₀).symm, (hXT_disj hy ht₀).symm, (hXT_disj hc ht₀).symm,
        (hXT_disj hz ht₀).symm, ht₀₁, ht₀₂⟩,
      ⟨hay, hac, haz, hXT_disj ha ht₁, hXT_disj ha ht₂⟩,
      ⟨hyc, hyz, hXT_disj hy ht₁, hXT_disj hy ht₂⟩,
      ⟨hcz_ne, hXT_disj hc ht₁, hXT_disj hc ht₂⟩,
      ⟨hXT_disj hz ht₁, hXT_disj hz ht₂⟩,
      ht₁₂⟩
  -- Helper when one vertex `t₂ ∈ T` holds `(x₀, x₃)` and `(u_a, u_b)` are the other two in `T`
  have solve_with_03 : ∀ {t₂ u_a u_b : V},
      t₂ ∈ T → u_a ∈ T → u_b ∈ T → t₂ ≠ u_a → t₂ ≠ u_b → u_a ≠ u_b →
      G.Adj t₂ x₀ ∧ G.Adj t₂ x₃ →
      ∃ w' t₀' a' y' c' z' t₁' t₂' : V,
        w' ∈ M ∧ t₀' ∈ M ∧ a' ∈ M ∧ y' ∈ M ∧ c' ∈ M ∧ z' ∈ M ∧ t₁' ∈ M ∧ t₂' ∈ M ∧
        ([w', t₀', a', y', c', z', t₁', t₂'] : List V).Nodup ∧
        ¬ G.Adj w' t₀' ∧
        G.Adj w' a' ∧ G.Adj w' y' ∧ G.Adj w' c' ∧ G.Adj w' z' ∧
        G.Adj t₀' t₁' ∧ G.Adj t₀' t₂' ∧ G.Adj t₁' t₂' ∧
        G.Adj c' y' ∧ G.Adj c' z' ∧
        G.Adj t₀' z' ∧ G.Adj t₁' y' ∧ G.Adj t₁' c' ∧ G.Adj t₂' a' ∧ G.Adj t₂' y' := by
    intro t₂ u_a u_b ht₂ hua hub ht₂a ht₂b hab ht₂_03
    have hua_not03 : ¬ (G.Adj u_a x₀ ∧ G.Adj u_a x₃) :=
      fun h => hno_share_03 ht₂ hua hub ht₂a ht₂b hab ⟨ht₂_03, h⟩
    have hub_not03 : ¬ (G.Adj u_b x₀ ∧ G.Adj u_b x₃) :=
      fun h => hno_share_03 ht₂ hub hua ht₂b ht₂a hab.symm ⟨ht₂_03, h⟩
    have finish_03_pair : ∀ {t₁ t₀ : V},
        t₁ ∈ T → t₀ ∈ T → t₂ ≠ t₁ → t₂ ≠ t₀ → t₁ ≠ t₀ →
        (G.Adj t₁ x₀ ∧ G.Adj t₁ x₁) ∨ (G.Adj t₁ x₂ ∧ G.Adj t₁ x₃) →
        ∃ w' t₀' a' y' c' z' t₁' t₂' : V,
          w' ∈ M ∧ t₀' ∈ M ∧ a' ∈ M ∧ y' ∈ M ∧ c' ∈ M ∧ z' ∈ M ∧ t₁' ∈ M ∧ t₂' ∈ M ∧
          ([w', t₀', a', y', c', z', t₁', t₂'] : List V).Nodup ∧
          ¬ G.Adj w' t₀' ∧
          G.Adj w' a' ∧ G.Adj w' y' ∧ G.Adj w' c' ∧ G.Adj w' z' ∧
          G.Adj t₀' t₁' ∧ G.Adj t₀' t₂' ∧ G.Adj t₁' t₂' ∧
          G.Adj c' y' ∧ G.Adj c' z' ∧
          G.Adj t₀' z' ∧ G.Adj t₁' y' ∧ G.Adj t₁' c' ∧ G.Adj t₂' a' ∧ G.Adj t₂' y' := by
      intro t₁ t₀ ht₁ ht₀ ht₂₁ ht₂₀ ht₁₀ hcase
      rcases hcase with ⟨ht₁0, ht₁1⟩ | ⟨ht₁2, ht₁3⟩
      · -- Reverse `M3`: `(a, y, c, z) = (x₃, x₀, x₁, x₂)`, needs `t₀ ~ x₂`
        have ht₀2 : G.Adj t₀ x₂ := by
          rcases hhit_02 t₀ ht₀ with h0 | h2
          · exact False.elim (hno_all_T (hX_sub hx₀X) ht₀ ht₁ ht₂ ht₁₀.symm ht₂₀.symm ht₂₁.symm
              ⟨h0.symm, ht₁0.symm, ht₂_03.1.symm⟩)
          · exact h2
        exact pack_tuple ht₀ ht₁ ht₂ ht₁₀.symm ht₂₀.symm ht₂₁.symm
          hx₃X hx₀X hx₁X hx₂X hx₀₃_ne.symm hx₁₃_ne.symm hx₂₃_ne.symm
          hx₀₁_ne hx₀₂_ne hx₁₂_ne hx₀₁.symm hx₁₂ ht₀2 ht₁0 ht₁1 ht₂_03.2 ht₂_03.1
      · -- Forward `M3`: `(a, y, c, z) = (x₀, x₃, x₂, x₁)`, needs `t₀ ~ x₁`
        have ht₀1 : G.Adj t₀ x₁ := by
          rcases hhit_13 t₀ ht₀ with h1 | h3
          · exact h1
          · exact False.elim (hno_all_T (hX_sub hx₃X) ht₀ ht₁ ht₂ ht₁₀.symm ht₂₀.symm ht₂₁.symm
              ⟨h3.symm, ht₁3.symm, ht₂_03.2.symm⟩)
        exact pack_tuple ht₀ ht₁ ht₂ ht₁₀.symm ht₂₀.symm ht₂₁.symm
          hx₀X hx₃X hx₂X hx₁X hx₀₃_ne hx₀₂_ne hx₀₁_ne
          hx₂₃_ne.symm hx₁₃_ne.symm hx₁₂_ne.symm hx₂₃ hx₁₂.symm
          ht₀1 ht₁3 ht₁2 ht₂_03.1 ht₂_03.2
    rcases hc4_pair u_a hua with ha01 | ha12 | ha23 | ha03
    · exact finish_03_pair hua hub ht₂a ht₂b hab (Or.inl ha01)
    · rcases hc4_pair u_b hub with hb01 | hb12 | hb23 | hb03
      · exact finish_03_pair hub hua ht₂b ht₂a hab.symm (Or.inl hb01)
      · exact False.elim (hno_share_edge hua hub hab hx₁X hx₂X hx₁₂ ⟨ha12, hb12⟩)
      · exact finish_03_pair hub hua ht₂b ht₂a hab.symm (Or.inr hb23)
      · exact False.elim (hub_not03 hb03)
    · exact finish_03_pair hua hub ht₂a ht₂b hab (Or.inr ha23)
    · exact False.elim (hua_not03 ha03)
  by_cases h0_03 : G.Adj s₀ x₀ ∧ G.Adj s₀ x₃
  · exact solve_with_03 hs₀T hs₁T hs₂T hs₀₁ hs₀₂ hs₁₂ h0_03
  · by_cases h1_03 : G.Adj s₁ x₀ ∧ G.Adj s₁ x₃
    · exact solve_with_03 hs₁T hs₀T hs₂T hs₀₁.symm hs₁₂ hs₀₂ h1_03
    · by_cases h2_03 : G.Adj s₂ x₀ ∧ G.Adj s₂ x₃
      · exact solve_with_03 hs₂T hs₀T hs₁T hs₀₂.symm hs₁₂.symm hs₀₁ h2_03
      · -- None of `s₀, s₁, s₂` holds `(x₀, x₃)`: they biject onto `(x₀, x₁)`, `(x₁, x₂)`, `(x₂, x₃)`!
        have hm1 : ∀ {t₀ t₁ t₂ : V},
            t₀ ∈ T → t₁ ∈ T → t₂ ∈ T → t₀ ≠ t₁ → t₀ ≠ t₂ → t₁ ≠ t₂ →
            (G.Adj t₂ x₀ ∧ G.Adj t₂ x₁) →
            (G.Adj t₁ x₁ ∧ G.Adj t₁ x₂) →
            (G.Adj t₀ x₂ ∧ G.Adj t₀ x₃) →
            ∃ w' t₀' a' y' c' z' t₁' t₂' : V,
              w' ∈ M ∧ t₀' ∈ M ∧ a' ∈ M ∧ y' ∈ M ∧ c' ∈ M ∧ z' ∈ M ∧ t₁' ∈ M ∧ t₂' ∈ M ∧
              ([w', t₀', a', y', c', z', t₁', t₂'] : List V).Nodup ∧
              ¬ G.Adj w' t₀' ∧
              G.Adj w' a' ∧ G.Adj w' y' ∧ G.Adj w' c' ∧ G.Adj w' z' ∧
              G.Adj t₀' t₁' ∧ G.Adj t₀' t₂' ∧ G.Adj t₁' t₂' ∧
              G.Adj c' y' ∧ G.Adj c' z' ∧
              G.Adj t₀' z' ∧ G.Adj t₁' y' ∧ G.Adj t₁' c' ∧ G.Adj t₂' a' ∧ G.Adj t₂' y' :=
          fun ht₀ ht₁ ht₂ ht₀₁ ht₀₂ ht₁₂ h01 h12 h23 =>
            pack_tuple ht₀ ht₁ ht₂ ht₀₁ ht₀₂ ht₁₂
              hx₀X hx₁X hx₂X hx₃X hx₀₁_ne hx₀₂_ne hx₀₃_ne hx₁₂_ne hx₁₃_ne hx₂₃_ne
              hx₁₂.symm hx₂₃ h23.2 h12.1 h12.2 h01.1 h01.2
        have hc0 : (G.Adj s₀ x₀ ∧ G.Adj s₀ x₁) ∨ (G.Adj s₀ x₁ ∧ G.Adj s₀ x₂) ∨
            (G.Adj s₀ x₂ ∧ G.Adj s₀ x₃) := by
          rcases hc4_pair s₀ hs₀T with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (h0_03 h)
        have hc1 : (G.Adj s₁ x₀ ∧ G.Adj s₁ x₁) ∨ (G.Adj s₁ x₁ ∧ G.Adj s₁ x₂) ∨
            (G.Adj s₁ x₂ ∧ G.Adj s₁ x₃) := by
          rcases hc4_pair s₁ hs₁T with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (h1_03 h)
        have hc2 : (G.Adj s₂ x₀ ∧ G.Adj s₂ x₁) ∨ (G.Adj s₂ x₁ ∧ G.Adj s₂ x₂) ∨
            (G.Adj s₂ x₂ ∧ G.Adj s₂ x₃) := by
          rcases hc4_pair s₂ hs₂T with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (h2_03 h)
        rcases hc0 with c0 | c0 | c0 <;>
          rcases hc1 with c1 | c1 | c1 <;>
          rcases hc2 with c2 | c2 | c2
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₀X hx₁X hx₀₁ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₀X hx₁X hx₀₁ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₀X hx₁X hx₀₁ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₀X hx₁X hx₀₁ ⟨c0, c2⟩)
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₁X hx₂X hx₁₂ ⟨c1, c2⟩)
        · exact hm1 hs₂T hs₁T hs₀T hs₁₂.symm hs₀₂.symm hs₀₁.symm c0 c1 c2
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₀X hx₁X hx₀₁ ⟨c0, c2⟩)
        · exact hm1 hs₁T hs₂T hs₀T hs₁₂ hs₀₁.symm hs₀₂.symm c0 c2 c1
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₂X hx₃X hx₂₃ ⟨c1, c2⟩)
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₀X hx₁X hx₀₁ ⟨c1, c2⟩)
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₁X hx₂X hx₁₂ ⟨c0, c2⟩)
        · exact hm1 hs₂T hs₀T hs₁T hs₀₂.symm hs₁₂.symm hs₀₁ c1 c0 c2
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₁X hx₂X hx₁₂ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₁X hx₂X hx₁₂ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₁X hx₂X hx₁₂ ⟨c0, c1⟩)
        · exact hm1 hs₁T hs₀T hs₂T hs₀₁.symm hs₁₂ hs₀₂ c2 c0 c1
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₁X hx₂X hx₁₂ ⟨c0, c2⟩)
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₂X hx₃X hx₂₃ ⟨c1, c2⟩)
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₀X hx₁X hx₀₁ ⟨c1, c2⟩)
        · exact hm1 hs₀T hs₂T hs₁T hs₀₂ hs₀₁ hs₁₂.symm c1 c2 c0
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₂X hx₃X hx₂₃ ⟨c0, c2⟩)
        · exact hm1 hs₀T hs₁T hs₂T hs₀₁ hs₀₂ hs₁₂ c2 c1 c0
        · exact False.elim (hno_share_edge hs₁T hs₂T hs₁₂ hx₁X hx₂X hx₁₂ ⟨c1, c2⟩)
        · exact False.elim (hno_share_edge hs₀T hs₂T hs₀₂ hx₂X hx₃X hx₂₃ ⟨c0, c2⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₂X hx₃X hx₂₃ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₂X hx₃X hx₂₃ ⟨c0, c1⟩)
        · exact False.elim (hno_share_edge hs₀T hs₁T hs₀₁ hx₂X hx₃X hx₂₃ ⟨c0, c1⟩)

/-- **Unconditional Mader-Free Degree-8 Open-Neighborhood `4`-Clique Theorem**: Every degree-`8`
vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G` has a `4`-clique in its open
neighborhood `G.neighborFinset u`. -/
theorem exists_four_clique_of_degree_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 8) :
    ∃ W ⊆ G.neighborFinset u, G.IsNClique 4 W := by
  classical
  let N : Finset V := G.neighborFinset u
  by_contra hnone
  have hno4 : ∀ W ⊆ N, ¬ G.IsNClique 4 W := fun W hW hcl => hnone ⟨W, hW, hcl⟩
  have hno_ind3 : ∀ J ⊆ N, G.IsIndepSet (J : Set V) → J.card ≤ 2 := by
    intro J hJ hJ_ind
    by_cases hne : J.Nonempty
    · have h := degree_add_two_ge_add_indep_of_minorCritical hCrit u hne hJ hJ_ind
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  have hN_card : N.card = 8 := hdeg
  obtain ⟨w, t₀, a, y, c, z, t₁, t₂,
    hwN, ht₀N, haN, hyN, hcN, hzN, ht₁N, ht₂N,
    hnodup, hnwt₀, hwa, hwy, hwc, hwz, ht₀₁, ht₀₂, ht₁₂, hcy, hcz,
    ht₀z, ht₁y, ht₁c, ht₂a, ht₂y⟩ :=
    exists_p4_kempe_configuration_of_eight_k4Free_alphaTwo hN_card hno4 hno_ind3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnodup
  rcases hnodup with ⟨⟨hwt₀, hwa_ne, hwy_ne, hwc_ne, hwz_ne, hwt₁_ne, hwt₂_ne⟩,
    ⟨ht₀a_ne, ht₀y_ne, ht₀c_ne, ht₀z_ne, ht₀₁_ne, ht₀₂_ne⟩, hZ_nodup_rest⟩
  let I : Finset V := {w, t₀}
  have hI_sub : I ⊆ N := by
    intro v hv; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro p hp q hq hpq
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact False.elim (hpq rfl)
    · exact hnwt₀
    · exact fun h => hnwt₀ h.symm
    · exact False.elim (hpq rfl)
  have hI_card : 8 + I.card = G.degree u + 2 := by
    dsimp [I]; rw [Finset.card_insert_of_notMem (by simp [hwt₀]), Finset.card_singleton, hdeg]
  have memZ : ∀ {v : V}, v ∈ N → w ≠ v → t₀ ≠ v → v ∈ N \ I := by
    intro v hv hwv ht₀v
    refine Finset.mem_sdiff.mpr ⟨hv, ?_⟩
    simp [I, hwv.symm, ht₀v.symm]
  have hZ_nodup : ([a, y, c, z, t₁, t₂] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact hZ_nodup_rest
  exact hNo7 (hasCliqueMinor_seven_of_p4_kempe_configuration hCrit hI_sub hI_ind hI_card
    (by simp [I]) (by simp [I]) hwt₀
    (memZ haN hwa_ne ht₀a_ne) (memZ hyN hwy_ne ht₀y_ne)
    (memZ hcN hwc_ne ht₀c_ne) (memZ hzN hwz_ne ht₀z_ne)
    (memZ ht₁N hwt₁_ne ht₀₁_ne) (memZ ht₂N hwt₂_ne ht₀₂_ne)
    hZ_nodup hwa hwy hwc hwz ht₀₁ ht₀₂ ht₁₂ hcy hcz ht₀z ht₁y ht₁c ht₂a ht₂y)

/-- **Unconditional Mader-Free Degree-8 Two-Disjoint-`K_4` Partition Theorem**
(Rolek–Song–Thomas 2023, Theorem 1.2(ii), proved without Mader's `7`-connectivity theorem):
For every degree-`8` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G`,
`G.neighborFinset u` partitions into two vertex-disjoint `4`-cliques `K₁` and `K₂`. -/
theorem exists_two_disjoint_four_cliques_of_degree_eight
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 8) :
    ∃ K₁ K₂ : Finset V,
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = G.neighborFinset u ∧
      G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ := by
  obtain ⟨W, hW_sub, hW4⟩ := exists_four_clique_of_degree_eight hCrit hNo7 hdeg
  exact two_disjoint_four_cliques_of_four_clique_of_degree_eight hCrit hNo7 hdeg hW_sub hW4

/-- **Unconditional Mader-Free Degree-8 Two-`K_5` Closed-Neighborhood Theorem**:
Every degree-`8` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G` belongs to two
`5`-cliques `L₁, L₂ ⊆ insert u (G.neighborFinset u)` whose intersection is `{u}` and whose union is
`insert u (G.neighborFinset u)`. -/
theorem exists_two_five_cliques_of_degree_eight
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 8) :
    ∃ L₁ L₂ : Finset V,
      L₁ ∩ L₂ = {u} ∧ L₁ ∪ L₂ = insert u (G.neighborFinset u) ∧
      G.IsNClique 5 L₁ ∧ G.IsNClique 5 L₂ := by
  obtain ⟨K₁, K₂, hdisj, hunion, hK₁, hK₂⟩ :=
    exists_two_disjoint_four_cliques_of_degree_eight hCrit hNo7 hdeg
  have hK₁_sub : K₁ ⊆ G.neighborFinset u := by rw [← hunion]; exact Finset.subset_union_left
  have hK₂_sub : K₂ ⊆ G.neighborFinset u := by rw [← hunion]; exact Finset.subset_union_right
  have hu_not₁ : u ∉ K₁ := fun h =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hK₁_sub h))
  have hu_not₂ : u ∉ K₂ := fun h =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hK₂_sub h))
  have mk5 : ∀ {K : Finset V}, K ⊆ G.neighborFinset u → u ∉ K → G.IsNClique 4 K →
      G.IsNClique 5 (insert u K) := by
    intro K hK_sub hu_not hK
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hxu | hxK <;> rcases hy with hyu | hyK
      · exact False.elim (hxy (hxu.trans hyu.symm))
      · rw [hxu]; exact (G.mem_neighborFinset u y).mp (hK_sub hyK)
      · rw [hyu]; exact ((G.mem_neighborFinset u x).mp (hK_sub hxK)).symm
      · exact hK.isClique hxK hyK hxy
    · rw [Finset.card_insert_of_notMem hu_not, hK.card_eq]
  refine ⟨insert u K₁, insert u K₂, ?_, ?_, mk5 hK₁_sub hu_not₁ hK₁, mk5 hK₂_sub hu_not₂ hK₂⟩
  · ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvu | hv₁, hvu2 | hv₂⟩
      · exact hvu
      · exact hvu
      · exact hvu2
      · exact False.elim (Finset.disjoint_left.mp hdisj hv₁ hv₂)
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  · ext v
    simp only [ ← hunion, Finset.mem_union, Finset.mem_insert]
    tauto

end UnconditionalDegreeEightStructure


section UnconditionalDegreeNineStructure

private lemma even_sum_inner_degrees_local {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 ∣ S.sum (fun x => (S.filter (fun y => G.Adj x y)).card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have head_eq : ((insert a s).filter (fun y => G.Adj a y)).card =
        (s.filter (fun y => G.Adj a y)).card := by
      congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hya | hys, hadj⟩
        · rw [hya] at hadj; exact False.elim (G.loopless.irrefl a hadj)
        · exact ⟨hys, hadj⟩
      · rintro ⟨hys, hadj⟩; exact ⟨Or.inr hys, hadj⟩
    have tail_eq : s.sum (fun x => ((insert a s).filter (fun y => G.Adj x y)).card) =
        s.sum (fun x => (s.filter (fun y => G.Adj x y)).card) +
        (s.filter (fun y => G.Adj a y)).card := by
      have hpoint : ∀ x ∈ s, ((insert a s).filter (fun y => G.Adj x y)).card =
          (s.filter (fun y => G.Adj x y)).card + (if G.Adj a x then 1 else 0) := by
        intro x _
        rw [Finset.filter_insert]
        by_cases hxa : G.Adj x a
        · have hax : G.Adj a x := hxa.symm
          simp only [hxa, hax, ↓reduceIte]
          exact Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)
        · have hnax : ¬ G.Adj a x := fun h => hxa h.symm
          simp only [hxa, hnax, ↓reduceIte, Nat.add_zero]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.card_filter]
    rw [head_eq, tail_eq]
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + (s.filter (fun y => G.Adj a y)).card, ?_⟩
    omega

/-- **Ramsey Theorem `R(4, 3) = 9` for Simple Graphs**: Every finite vertex set `S` of cardinality
`S.card = 9` contains either a `4`-clique or an independent set of cardinality `3`. -/
theorem ramsey_four_three_nine {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : S.card = 9) :
    (∃ W ⊆ S, G.IsNClique 4 W) ∨
    (∃ I ⊆ S, I.card = 3 ∧ G.IsIndepSet (I : Set V)) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno4, hno3i⟩
  have hno_ind3 : ∀ J ⊆ S, G.IsIndepSet (J : Set V) → J.card ≤ 2 := by
    intro J hJ hJ_ind
    by_contra hgt
    have h3 : 3 ≤ J.card := by omega
    obtain ⟨I, hIJ, hI_card⟩ := Finset.exists_subset_card_eq h3
    exact hno3i I (hIJ.trans hJ) hI_card (fun x hx y hy hxy => hJ_ind (hIJ hx) (hIJ hy) hxy)
  have hreg5 : ∀ v ∈ S, (S.filter (fun w => G.Adj v w)).card = 5 := by
    intro v hv
    let Mv : Finset V := S.filter (fun w => G.Adj v w)
    let Rv : Finset V := (S.erase v).filter (fun w => ¬ G.Adj v w)
    have hdisj : Disjoint Mv Rv := Finset.disjoint_left.mpr
      (fun w hw1 hw2 => (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2)
    have hunion : Mv ∪ Rv = S.erase v := by
      ext w; simp only [Mv, Rv, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hwS, hadj⟩ | ⟨⟨hne, hwS⟩, _⟩)
        · exact ⟨hadj.ne.symm, hwS⟩
        · exact ⟨hne, hwS⟩
      · rintro ⟨hne, hwS⟩
        by_cases hadj : G.Adj v w
        · exact Or.inl ⟨hwS, hadj⟩
        · exact Or.inr ⟨⟨hne, hwS⟩, hadj⟩
    have hsum : Mv.card + Rv.card = 8 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv, hS]
    have hRv_sub : Rv ⊆ S := fun w hw =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
    have hRv_cl : G.IsClique (Rv : Set V) := by
      intro x hx y hy hxy
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
      have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
      have hnvx : ¬ G.Adj v x := (Finset.mem_filter.mp hx).2
      have hnvy : ¬ G.Adj v y := (Finset.mem_filter.mp hy).2
      rcases adj_or_of_alphaTwo hno_ind3 hv (hRv_sub hx) (hRv_sub hy)
        hxv.symm hyv.symm hxy with h1 | h2 | h3
      · exact False.elim (hnvx h1)
      · exact False.elim (hnvy h2)
      · exact h3
    have hRv_le3 : Rv.card ≤ 3 := by
      by_contra hgt
      have h4 : 4 ≤ Rv.card := by omega
      obtain ⟨W, hWR, hW_card⟩ := Finset.exists_subset_card_eq h4
      exact hno4 W (hWR.trans hRv_sub)
        ⟨fun x hx y hy hxy => hRv_cl (hWR hx) (hWR hy) hxy, hW_card⟩
    have hMv_le5 : Mv.card ≤ 5 := by
      by_contra hgt
      have h6 : 6 ≤ Mv.card := by omega
      rcases ramsey_three_three_six G h6 with ⟨T, hTMv, hT3⟩ | ⟨I, hIMv, hI3, hI_ind⟩
      · have hv_notT : v ∉ T := fun hvT =>
          G.loopless.irrefl v (Finset.mem_filter.mp (hTMv hvT)).2
        have hW_sub : insert v T ⊆ S := Finset.insert_subset_iff.mpr
          ⟨hv, fun x hx => (Finset.mem_filter.mp (hTMv hx)).1⟩
        have hW4 : G.IsNClique 4 (insert v T) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with hxv | hxT <;> rcases hy with hyv | hyT
            · exact False.elim (hxy (hxv.trans hyv.symm))
            · rw [hxv]; exact (Finset.mem_filter.mp (hTMv hyT)).2
            · rw [hyv]; exact ((Finset.mem_filter.mp (hTMv hxT)).2).symm
            · exact hT3.isClique hxT hyT hxy
          · rw [Finset.card_insert_of_notMem hv_notT, hT3.card_eq]
        exact hno4 (insert v T) hW_sub hW4
      · exact hno3i I (fun x hx => (Finset.mem_filter.mp (hIMv hx)).1) hI3 hI_ind
    change Mv.card = 5; omega
  obtain ⟨m, hm⟩ := even_sum_inner_degrees_local G S
  have hsum45 : S.sum (fun v => (S.filter (fun w => G.Adj v w)).card) = 45 := by
    rw [Finset.sum_congr rfl hreg5, Finset.sum_const, smul_eq_mul, hS]
  omega

/-- **Mader-Free Degree-9 Open-Neighborhood Minimum Degree `δ(G[N_G(u)]) ≥ 1` Theorem**:
At any degree-`9` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G` whose open
neighborhood `G.neighborFinset u` is `K_4`-free, every neighbor `x ∈ G.neighborFinset u` has at
least one neighbor inside `G.neighborFinset u`. -/
theorem one_le_inner_degree_of_degree_nine_no_four_clique
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u x : V} (hdeg : G.degree u = 9)
    (hno4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W)
    (hx : x ∈ G.neighborFinset u) :
    1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj x w)).card := by
  classical
  let N : Finset V := G.neighborFinset u
  change 1 ≤ (N.filter (fun w => G.Adj x w)).card
  by_contra hzero
  have hcard0 : (N.filter (fun w => G.Adj x w)).card = 0 := by omega
  have hempty : N.filter (fun w => G.Adj x w) = ∅ := Finset.card_eq_zero.mp hcard0
  have hisol : ∀ w ∈ N, ¬ G.Adj x w := fun w hw hadj => by
    have hmem : w ∈ N.filter (fun v => G.Adj x v) := Finset.mem_filter.mpr ⟨hw, hadj⟩
    rw [hempty] at hmem; exact Finset.notMem_empty w hmem
  let M : Finset V := N.erase x
  have hM_sub : M ⊆ N := Finset.erase_subset x N
  have hM_card : M.card = 8 := by
    rw [Finset.card_erase_of_mem hx]; exact Nat.sub_eq_of_eq_add hdeg
  have hno4_M : ∀ W ⊆ M, ¬ G.IsNClique 4 W := fun W hW => hno4 W (hW.trans hM_sub)
  have hno_ind3_M : ∀ J ⊆ M, G.IsIndepSet (J : Set V) → J.card ≤ 2 := by
    intro J hJM hJ_ind
    have hx_notJ : x ∉ J := fun hxJ => (Finset.mem_erase.mp (hJM hxJ)).1 rfl
    let J' : Finset V := insert x J
    have hJ'_sub : J' ⊆ N := Finset.insert_subset_iff.mpr ⟨hx, hJM.trans hM_sub⟩
    have hJ'_ind : G.IsIndepSet (J' : Set V) := by
      intro p hp q hq hpq
      simp only [J', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with hpx | hpJ <;> rcases hq with hqx | hqJ
      · exact False.elim (hpq (hpx.trans hqx.symm))
      · rw [hpx]; exact hisol q (hM_sub (hJM hqJ))
      · rw [hqx]; exact fun h => hisol p (hM_sub (hJM hpJ)) h.symm
      · exact hJ_ind hpJ hqJ hpq
    have h : 8 + J'.card ≤ G.degree u + 2 :=
      degree_add_two_ge_add_indep_of_minorCritical hCrit u
        ⟨x, Finset.mem_insert_self x J⟩ hJ'_sub hJ'_ind
    have hcardJ' : J'.card = J.card + 1 := Finset.card_insert_of_notMem hx_notJ
    omega
  obtain ⟨w, t₀, a, y, c, z, t₁, t₂,
    hwM, ht₀M, haM, hyM, hcM, hzM, ht₁M, ht₂M,
    hnodup, hnwt₀, hwa, hwy, hwc, hwz, ht₀₁, ht₀₂, ht₁₂, hcy, hcz,
    ht₀z, ht₁y, ht₁c, ht₂a, ht₂y⟩ :=
    exists_p4_kempe_configuration_of_eight_k4Free_alphaTwo hM_card hno4_M hno_ind3_M
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hnodup
  rcases hnodup with ⟨⟨hwt₀, hwa_ne, hwy_ne, hwc_ne, hwz_ne, hwt₁_ne, hwt₂_ne⟩,
    ⟨ht₀a_ne, ht₀y_ne, ht₀c_ne, ht₀z_ne, ht₀₁_ne, ht₀₂_ne⟩, hZ_nodup_rest⟩
  have hxw : x ≠ w := (Finset.mem_erase.mp hwM).1.symm
  have hxt₀ : x ≠ t₀ := (Finset.mem_erase.mp ht₀M).1.symm
  let I : Finset V := {x, w, t₀}
  have hI_sub : I ⊆ N := by
    intro v hv; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hM_sub hwM
    · exact hM_sub ht₀M
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro p hp q hq hpq
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with hp1 | hp2 | hp3 <;> rcases hq with hq1 | hq2 | hq3
    · exact False.elim (hpq (hp1.trans hq1.symm))
    · rw [hp1, hq2]; exact hisol w (hM_sub hwM)
    · rw [hp1, hq3]; exact hisol t₀ (hM_sub ht₀M)
    · rw [hp2, hq1]; exact fun h => hisol w (hM_sub hwM) h.symm
    · exact False.elim (hpq (hp2.trans hq2.symm))
    · rw [hp2, hq3]; exact hnwt₀
    · rw [hp3, hq1]; exact fun h => hisol t₀ (hM_sub ht₀M) h.symm
    · rw [hp3, hq2]; exact fun h => hnwt₀ h.symm
    · exact False.elim (hpq (hp3.trans hq3.symm))
  have hI_card : 8 + I.card = G.degree u + 2 := by
    have hcard3 : I.card = 3 := by
      dsimp [I]
      rw [Finset.card_insert_of_notMem (by simp [hxw, hxt₀]),
        Finset.card_insert_of_notMem (by simp [hwt₀]), Finset.card_singleton]
    rw [hcard3, hdeg]
  have memZ : ∀ {v : V}, v ∈ M → w ≠ v → t₀ ≠ v → v ∈ N \ I := by
    intro v hvM hwv ht₀v
    refine Finset.mem_sdiff.mpr ⟨hM_sub hvM, ?_⟩
    have hvx : v ≠ x := (Finset.mem_erase.mp hvM).1
    simp [I, hvx, hwv.symm, ht₀v.symm]
  have hZ_nodup : ([a, y, c, z, t₁, t₂] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true, ← ne_eq]
    exact hZ_nodup_rest
  exact hNo7 (hasCliqueMinor_seven_of_p4_kempe_configuration hCrit hI_sub hI_ind hI_card
    (by simp [I]) (by simp [I]) hwt₀
    (memZ haM hwa_ne ht₀a_ne) (memZ hyM hwy_ne ht₀y_ne)
    (memZ hcM hwc_ne ht₀c_ne) (memZ hzM hwz_ne ht₀z_ne)
    (memZ ht₁M hwt₁_ne ht₀₁_ne) (memZ ht₂M hwt₂_ne ht₀₂_ne)
    hZ_nodup hwa hwy hwc hwz ht₀₁ ht₀₂ ht₁₂ hcy hcz ht₀z ht₁y ht₁c ht₂a ht₂y)

/-- Unified 2-hub Kempe star-forest obstruction for degree-`9` independent triples `I = {a₀, a₁, a₂}`:
if five pairwise distinct vertices `z₀, z₁, z₂, z₃, z₄ ∈ N_G(u) \ I` satisfy `z₃ ~ z₄`,
`a₀ ~ {z₀, z₁, z₃, z₄}`, `a₁ ~ {z₀, z₂, z₃, z₄}`, and `a₂ ~ {z₀, z₁, z₂, z₃, z₄}`, then the
2-hub Kempe star forest `z₂ ↦ z₁`, `z₃ ↦ z₀`, `z₄ ↦ z₀` lifts the six branch sets
`{a₀, z₁}, {a₁, z₂}, {a₂}, {z₀}, {z₃}, {z₄}` to a `K_7` minor of `G`. -/
private lemma no_indep_triple_two_hub_obstruction_of_degree_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    {a₀ a₁ a₂ z₀ z₁ z₂ z₃ z₄ : V}
    (ha₀N : a₀ ∈ G.neighborFinset u) (ha₁N : a₁ ∈ G.neighborFinset u)
    (ha₂N : a₂ ∈ G.neighborFinset u)
    (ha₀₁ : a₀ ≠ a₁) (ha₀₂ : a₀ ≠ a₂) (ha₁₂ : a₁ ≠ a₂)
    (hna₀₁ : ¬ G.Adj a₀ a₁) (hna₀₂ : ¬ G.Adj a₀ a₂) (hna₁₂ : ¬ G.Adj a₁ a₂)
    (hz₀Z : z₀ ∈ G.neighborFinset u \ ({a₀, a₁, a₂} : Finset V))
    (hz₁Z : z₁ ∈ G.neighborFinset u \ ({a₀, a₁, a₂} : Finset V))
    (hz₂Z : z₂ ∈ G.neighborFinset u \ ({a₀, a₁, a₂} : Finset V))
    (hz₃Z : z₃ ∈ G.neighborFinset u \ ({a₀, a₁, a₂} : Finset V))
    (hz₄Z : z₄ ∈ G.neighborFinset u \ ({a₀, a₁, a₂} : Finset V))
    (hZ_nodup : ([z₀, z₁, z₂, z₃, z₄] : List V).Nodup)
    (ha₀z₀ : G.Adj a₀ z₀) (ha₀z₁ : G.Adj a₀ z₁) (ha₀z₃ : G.Adj a₀ z₃) (ha₀z₄ : G.Adj a₀ z₄)
    (ha₁z₀ : G.Adj a₁ z₀) (ha₁z₂ : G.Adj a₁ z₂) (ha₁z₃ : G.Adj a₁ z₃) (ha₁z₄ : G.Adj a₁ z₄)
    (ha₂z₀ : G.Adj a₂ z₀) (ha₂z₁ : G.Adj a₂ z₁) (ha₂z₂ : G.Adj a₂ z₂)
    (ha₂z₃ : G.Adj a₂ z₃) (ha₂z₄ : G.Adj a₂ z₄)
    (hz₃₄ : G.Adj z₃ z₄) : False := by
  classical
  let N : Finset V := G.neighborFinset u
  let I : Finset V := {a₀, a₁, a₂}
  let Z : Finset V := N \ I
  have hI_sub : I ⊆ N := by
    intro v hv; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro p hp q hq hpq
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with hp1 | hp2 | hp3 <;> rcases hq with hq1 | hq2 | hq3
    · exact False.elim (hpq (hp1.trans hq1.symm))
    · rw [hp1, hq2]; exact hna₀₁
    · rw [hp1, hq3]; exact hna₀₂
    · rw [hp2, hq1]; exact fun h => hna₀₁ h.symm
    · exact False.elim (hpq (hp2.trans hq2.symm))
    · rw [hp2, hq3]; exact hna₁₂
    · rw [hp3, hq1]; exact fun h => hna₀₂ h.symm
    · rw [hp3, hq2]; exact fun h => hna₁₂ h.symm
    · exact False.elim (hpq (hp3.trans hq3.symm))
  have hI_card : 8 + I.card = G.degree u + 2 := by
    have hc3 : I.card = 3 := by
      dsimp [I]
      rw [Finset.card_insert_of_notMem (by simp [ha₀₁, ha₀₂]),
        Finset.card_insert_of_notMem (by simp [ha₁₂]), Finset.card_singleton]
    rw [hc3, hdeg]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true, ← ne_eq] at hZ_nodup
  rcases hZ_nodup with ⟨⟨hz₀₁, hz₀₂, hz₀₃, hz₀₄⟩, ⟨hz₁₂, hz₁₃, hz₁₄⟩, ⟨hz₂₃, hz₂₄⟩, hz₃₄_ne⟩
  let π (x : V) : V :=
    if x = z₂ then z₁
    else if x = z₃ ∨ x = z₄ then z₀
    else x
  have hπ_mem : ∀ x ∈ Z, π x ∈ Z := by
    intro x hx; dsimp only [π]; split_ifs
    · exact hz₁Z
    · exact hz₀Z
    · exact hx
  have hπ_idem : ∀ x ∈ Z, π (π x) = π x := by
    intro x _
    by_cases h1 : x = z₂
    · subst h1; simp only [π, ↓reduceIte, hz₁₂, hz₁₃, hz₁₄, or_self]
    · by_cases h2 : x = z₃ ∨ x = z₄
      · simp only [π, h1, h2, ↓reduceIte, hz₀₂, hz₀₃, hz₀₄, or_self]
      · simp only [π, h1, h2, ↓reduceIte]
  let a₀N : N := ⟨a₀, ha₀N⟩
  let a₁N : N := ⟨a₁, ha₁N⟩
  let a₂N : N := ⟨a₂, ha₂N⟩
  let z₀N : N := ⟨z₀, (Finset.mem_sdiff.mp hz₀Z).1⟩
  let z₁N : N := ⟨z₁, (Finset.mem_sdiff.mp hz₁Z).1⟩
  let z₂N : N := ⟨z₂, (Finset.mem_sdiff.mp hz₂Z).1⟩
  let z₃N : N := ⟨z₃, (Finset.mem_sdiff.mp hz₃Z).1⟩
  let z₄N : N := ⟨z₄, (Finset.mem_sdiff.mp hz₄Z).1⟩
  have hne_IZ : ∀ {p q : V}, p ∈ I → q ∈ Z → p ≠ q :=
    fun hp hq hEq => (Finset.mem_sdiff.mp hq).2 (hEq ▸ hp)
  have ha₀I : a₀ ∈ I := by simp [I]
  have ha₁I : a₁ ∈ I := by simp [I]
  have ha₂I : a₂ ∈ I := by simp [I]
  let H : SimpleGraph N := indepKempeStarGraph G u I π
  have liftG : ∀ {u₁ u₂ : N}, G.Adj u₁.1 u₂.1 → H.Adj u₁ u₂ :=
    fun hadj => ⟨fun h => hadj.ne (congrArg Subtype.val h), Or.inl hadj⟩
  have hKempe_z₁₂ : H.Adj z₁N z₂N := by
    refine ⟨fun h => hz₁₂ (congrArg Subtype.val h), Or.inr (Or.inr ⟨hz₂Z, ?_⟩)⟩
    simp only [z₁N, z₂N, π, ↓reduceIte]
  have hKempe_z₀₃ : H.Adj z₀N z₃N := by
    refine ⟨fun h => hz₀₃ (congrArg Subtype.val h), Or.inr (Or.inr ⟨hz₃Z, ?_⟩)⟩
    simp only [z₀N, z₃N, π, hz₂₃.symm, true_or, ↓reduceIte]
  have hKempe_z₀₄ : H.Adj z₀N z₄N := by
    refine ⟨fun h => hz₀₄ (congrArg Subtype.val h), Or.inr (Or.inr ⟨hz₄Z, ?_⟩)⟩
    simp only [z₀N, z₄N, π, hz₂₄.symm, or_true, ↓reduceIte]
  have hMinor6 : HasCliqueMinor H 6 := by
    refine hasCliqueMinor_six_of_two_pairs_four_singletons
      a₀N z₁N a₁N z₂N a₂N z₀N z₃N z₄N
      (liftG ha₀z₁) (liftG ha₁z₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (liftG ha₂z₀) (liftG ha₂z₃) (liftG ha₂z₄)
      hKempe_z₀₃ hKempe_z₀₄ (liftG hz₃₄)
      ⟨z₁N, by simp, z₂N, by simp, hKempe_z₁₂⟩
      ⟨z₁N, by simp, liftG ha₂z₁.symm⟩
      ⟨a₀N, by simp, liftG ha₀z₀⟩
      ⟨a₀N, by simp, liftG ha₀z₃⟩
      ⟨a₀N, by simp, liftG ha₀z₄⟩
      ⟨z₂N, by simp, liftG ha₂z₂.symm⟩
      ⟨a₁N, by simp, liftG ha₁z₀⟩
      ⟨a₁N, by simp, liftG ha₁z₃⟩
      ⟨a₁N, by simp, liftG ha₁z₄⟩
    · refine Set.disjoint_left.mpr ?_
      intro v hv1 hv2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1 hv2
      rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact ha₀₁ (congrArg Subtype.val (h1.symm.trans h2))
      · exact hne_IZ ha₀I hz₂Z (congrArg Subtype.val (h1.symm.trans h2))
      · exact (hne_IZ ha₁I hz₁Z).symm (congrArg Subtype.val (h1.symm.trans h2))
      · exact hz₁₂ (congrArg Subtype.val (h1.symm.trans h2))
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => ha₀₂ (congrArg Subtype.val h).symm,
        fun h => hne_IZ ha₂I hz₁Z (congrArg Subtype.val h)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₀I hz₀Z (congrArg Subtype.val h).symm,
        fun h => hz₀₁ (congrArg Subtype.val h)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₀I hz₃Z (congrArg Subtype.val h).symm,
        fun h => hz₁₃ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₀I hz₄Z (congrArg Subtype.val h).symm,
        fun h => hz₁₄ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => ha₁₂ (congrArg Subtype.val h).symm,
        fun h => hne_IZ ha₂I hz₂Z (congrArg Subtype.val h)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₁I hz₀Z (congrArg Subtype.val h).symm,
        fun h => hz₀₂ (congrArg Subtype.val h)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₁I hz₃Z (congrArg Subtype.val h).symm,
        fun h => hz₂₃ (congrArg Subtype.val h).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hne_IZ ha₁I hz₄Z (congrArg Subtype.val h).symm,
        fun h => hz₂₄ (congrArg Subtype.val h).symm⟩
  exact hNo7 (hasCliqueMinor_of_indep_kempe_star_forest hCrit (by decide : 3 ≤ 8)
    ⟨a₀, ha₀I⟩ hI_sub hI_ind hI_card hπ_mem hπ_idem hMinor6)

/-- **Mader-Free Degree-9 Independent-Triple Common-Neighbor Bound (`≤ 4`)**:
At every degree-`9` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G` (even without
assuming `G[N_G(u)]` is `K_4`-free), any `3`-element independent set `I ⊆ G.neighborFinset u` has at
most `4` common neighbors in `G.neighborFinset u`. In particular, `G[N_G(u)]` cannot contain any
join `K̄_3 + H_6` (such as `K̄_3 + C_6`) with an independent `K̄_3`. -/
theorem four_ge_common_neighbors_of_three_indep_of_degree_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    {I : Finset V} (hI_sub : I ⊆ G.neighborFinset u)
    (hI_card : I.card = 3) (hI_ind : G.IsIndepSet (I : Set V)) :
    ((G.neighborFinset u).filter (fun z => ∀ a ∈ I, G.Adj a z)).card ≤ 4 := by
  classical
  let N : Finset V := G.neighborFinset u
  change (N.filter (fun z => ∀ a ∈ I, G.Adj a z)).card ≤ 4
  by_contra hgt
  have h5 : 5 ≤ (N.filter (fun z => ∀ a ∈ I, G.Adj a z)).card := by omega
  obtain ⟨a₀, a₁, a₂, ha₀₁, ha₀₂, ha₁₂, hI_eq⟩ := Finset.card_eq_three.mp hI_card
  have ha₀I : a₀ ∈ I := by rw [hI_eq]; simp
  have ha₁I : a₁ ∈ I := by rw [hI_eq]; simp
  have ha₂I : a₂ ∈ I := by rw [hI_eq]; simp
  obtain ⟨S5, hS5_sub, hS5_card⟩ := Finset.exists_subset_card_eq h5
  have hS5_N : S5 ⊆ N := fun z hz => (Finset.mem_filter.mp (hS5_sub hz)).1
  have hS5_Z : ∀ z ∈ S5, z ∈ N \ ({a₀, a₁, a₂} : Finset V) := by
    intro z hz
    rw [← hI_eq]
    refine Finset.mem_sdiff.mpr ⟨hS5_N hz, ?_⟩
    intro hzI
    exact G.loopless.irrefl z ((Finset.mem_filter.mp (hS5_sub hz)).2 z hzI)
  have hex_edge : ∃ z₃ ∈ S5, ∃ z₄ ∈ S5, z₃ ≠ z₄ ∧ G.Adj z₃ z₄ := by
    by_contra hall
    have hind : G.IsIndepSet (S5 : Set V) := by
      intro x hx y hy hxy hadj; exact hall ⟨x, hx, y, hy, hxy, hadj⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S5.card)
    have hdir := degree_add_two_ge_add_indep_of_minorCritical hCrit u ⟨w, hw⟩ hS5_N hind
    omega
  obtain ⟨z₃, hz₃S, z₄, hz₄S, hz₃₄_ne, hz₃₄_adj⟩ := hex_edge
  have hrem3 : ((S5.erase z₃).erase z₄).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz₃₄_ne.symm, hz₄S⟩),
      Finset.card_erase_of_mem hz₃S, hS5_card]
  obtain ⟨z₀, z₁, z₂, hz₀₁, hz₀₂, hz₁₂, hrem_eq⟩ := Finset.card_eq_three.mp hrem3
  have hz₀_rem : z₀ ∈ (S5.erase z₃).erase z₄ := by rw [hrem_eq]; simp
  have hz₁_rem : z₁ ∈ (S5.erase z₃).erase z₄ := by rw [hrem_eq]; simp
  have hz₂_rem : z₂ ∈ (S5.erase z₃).erase z₄ := by rw [hrem_eq]; simp
  obtain ⟨hz₀₄, hz₀_er₃⟩ := Finset.mem_erase.mp hz₀_rem
  obtain ⟨hz₀₃, hz₀S⟩ := Finset.mem_erase.mp hz₀_er₃
  obtain ⟨hz₁₄, hz₁_er₃⟩ := Finset.mem_erase.mp hz₁_rem
  obtain ⟨hz₁₃, hz₁S⟩ := Finset.mem_erase.mp hz₁_er₃
  obtain ⟨hz₂₄, hz₂_er₃⟩ := Finset.mem_erase.mp hz₂_rem
  obtain ⟨hz₂₃, hz₂S⟩ := Finset.mem_erase.mp hz₂_er₃
  have hall_adj : ∀ a ∈ I, ∀ z ∈ S5, G.Adj a z :=
    fun a ha z hz => (Finset.mem_filter.mp (hS5_sub hz)).2 a ha
  have hnodup5 : ([z₀, z₁, z₂, z₃, z₄] : List V).Nodup := by
    simp [hz₀₁, hz₀₂, hz₀₃, hz₀₄, hz₁₂, hz₁₃, hz₁₄, hz₂₃, hz₂₄, hz₃₄_ne]
  exact no_indep_triple_two_hub_obstruction_of_degree_nine hCrit hNo7 hdeg
    (hI_sub ha₀I) (hI_sub ha₁I) (hI_sub ha₂I) ha₀₁ ha₀₂ ha₁₂
    (hI_ind ha₀I ha₁I ha₀₁) (hI_ind ha₀I ha₂I ha₀₂) (hI_ind ha₁I ha₂I ha₁₂)
    (hS5_Z z₀ hz₀S) (hS5_Z z₁ hz₁S) (hS5_Z z₂ hz₂S) (hS5_Z z₃ hz₃S) (hS5_Z z₄ hz₄S)
    hnodup5
    (hall_adj a₀ ha₀I z₀ hz₀S) (hall_adj a₀ ha₀I z₁ hz₁S)
    (hall_adj a₀ ha₀I z₃ hz₃S) (hall_adj a₀ ha₀I z₄ hz₄S)
    (hall_adj a₁ ha₁I z₀ hz₀S) (hall_adj a₁ ha₁I z₂ hz₂S)
    (hall_adj a₁ ha₁I z₃ hz₃S) (hall_adj a₁ ha₁I z₄ hz₄S)
    (hall_adj a₂ ha₂I z₀ hz₀S) (hall_adj a₂ ha₂I z₁ hz₁S) (hall_adj a₂ ha₂I z₂ hz₂S)
    (hall_adj a₂ ha₂I z₃ hz₃S) (hall_adj a₂ ha₂I z₄ hz₄S)
    hz₃₄_adj

private lemma finset_triple_swap {V : Type*} [DecidableEq V] (a b c : V) :
    ({b, a, c} : Finset V) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_rot {V : Type*} [DecidableEq V] (a b c : V) :
    ({c, a, b} : Finset V) = {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_triple_dup {V : Type*} [DecidableEq V] (a b : V) :
    ({a, b, a} : Finset V) = {a, b} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma finset_union_three_singletons {V : Type*} [DecidableEq V] (a b c : V) :
    ({a} : Finset V) ∪ ({b} ∪ {c}) = {a, b, c} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

private lemma ne_of_triple_card_three {V : Type*} [DecidableEq V] {a b c : V}
    (h : ({a, b, c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h1 := Finset.card_insert_le a ({c} : Finset V)
    rw [Finset.insert_idem] at h; rw [Finset.card_singleton] at h1; omega
  · rintro rfl
    have hEq : ({a, b, a} : Finset V) = {a, b} := finset_triple_dup a b
    rw [hEq] at h
    have h1 := Finset.card_insert_le a ({b} : Finset V)
    rw [Finset.card_singleton] at h1; omega
  · rintro rfl
    have hEq : ({a, b, b} : Finset V) = {a, b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
    rw [hEq] at h
    have h1 := Finset.card_insert_le a ({b} : Finset V)
    rw [Finset.card_singleton] at h1; omega

private lemma finset_quad_rot {V : Type*} [DecidableEq V] (a b c d : V) :
    ({a, b, c, d} : Finset V) = insert d {a, b, c} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma kill_four_common_of_degree_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    (hge5 : ∀ v ∈ G.neighborFinset u, 5 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card)
    (hno_ind4 : ∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3)
    {b₀ b₁ b₂ : V}
    (hb₀N : b₀ ∈ G.neighborFinset u) (hb₁N : b₁ ∈ G.neighborFinset u)
    (hb₂N : b₂ ∈ G.neighborFinset u)
    (hb₀₁ : b₀ ≠ b₁) (hb₀₂ : b₀ ≠ b₂) (hb₁₂ : b₁ ≠ b₂)
    (hnb₀₁ : ¬ G.Adj b₀ b₁) (hnb₀₂ : ¬ G.Adj b₀ b₂) (hnb₁₂ : ¬ G.Adj b₁ b₂)
    (hC_ge4 : 4 ≤ ((G.neighborFinset u \ ({b₀, b₁, b₂} : Finset V)).filter
      (fun z => G.Adj b₀ z ∧ G.Adj b₁ z ∧ G.Adj b₂ z)).card) : False := by
  classical
  let N : Finset V := G.neighborFinset u
  have hN_card : N.card = 9 := hdeg
  let Ib : Finset V := {b₀, b₁, b₂}
  let Zb : Finset V := N \ Ib
  have hIb_sub : Ib ⊆ N := by
    intro x hx; simp only [Ib, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hIb_card : Ib.card = 3 := by
    dsimp [Ib]
    rw [Finset.card_insert_of_notMem (by simp [hb₀₁, hb₀₂]),
      Finset.card_insert_of_notMem (by simp [hb₁₂]), Finset.card_singleton]
  have hZb_card : Zb.card = 6 := by
    have hunion : Zb ∪ Ib = N := Finset.sdiff_union_of_subset hIb_sub
    have hdisj : Disjoint Zb Ib := Finset.sdiff_disjoint
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hsum; omega
  have hdeg_Zb : ∀ b ∈ Ib, 5 ≤ (Zb.filter (fun z => G.Adj b z)).card := by
    intro b hbI
    have hEq : N.filter (fun z => G.Adj b z) = Zb.filter (fun z => G.Adj b z) := by
      ext z; simp only [Zb, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hzN, hbz⟩
        refine ⟨⟨hzN, ?_⟩, hbz⟩
        intro hzI
        simp only [Ib, Finset.mem_insert, Finset.mem_singleton] at hbI hzI
        rcases hbI with hb1 | hb2 | hb3 <;> rcases hzI with hz1 | hz2 | hz3
        · rw [hb1, hz1] at hbz; exact G.loopless.irrefl _ hbz
        · rw [hb1, hz2] at hbz; exact hnb₀₁ hbz
        · rw [hb1, hz3] at hbz; exact hnb₀₂ hbz
        · rw [hb2, hz1] at hbz; exact hnb₀₁ hbz.symm
        · rw [hb2, hz2] at hbz; exact G.loopless.irrefl _ hbz
        · rw [hb2, hz3] at hbz; exact hnb₁₂ hbz
        · rw [hb3, hz1] at hbz; exact hnb₀₂ hbz.symm
        · rw [hb3, hz2] at hbz; exact hnb₁₂ hbz.symm
        · rw [hb3, hz3] at hbz; exact G.loopless.irrefl _ hbz
      · rintro ⟨⟨hzN, _⟩, hbz⟩; exact ⟨hzN, hbz⟩
    rw [← hEq]; exact hge5 b (hIb_sub hbI)
  obtain ⟨C4, hC4_sub, hC4_card⟩ := Finset.exists_subset_card_eq hC_ge4
  have hC4_Zb : C4 ⊆ Zb := fun z hz => (Finset.mem_filter.mp (hC4_sub hz)).1
  have hC4_N : C4 ⊆ N := fun z hz => (Finset.mem_sdiff.mp (hC4_Zb hz)).1
  have hex_edge : ∃ z₃ ∈ C4, ∃ z₄ ∈ C4, z₃ ≠ z₄ ∧ G.Adj z₃ z₄ := by
    by_contra hall
    have hind : G.IsIndepSet (C4 : Set V) := by
      intro x hx y hy hxy hadj; exact hall ⟨x, hx, y, hy, hxy, hadj⟩
    have hle3 := hno_ind4 C4 hC4_N hind
    omega
  obtain ⟨z₃, hz₃C4, z₄, hz₄C4, hz₃₄_ne, hz₃₄_adj⟩ := hex_edge
  have hrem2 : ((C4.erase z₃).erase z₄).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz₃₄_ne.symm, hz₄C4⟩),
      Finset.card_erase_of_mem hz₃C4, hC4_card]
  obtain ⟨z₀, z₁, hz₀₁_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hz₀_rem : z₀ ∈ (C4.erase z₃).erase z₄ := by rw [hrem_eq]; simp
  have hz₁_rem : z₁ ∈ (C4.erase z₃).erase z₄ := by rw [hrem_eq]; simp
  obtain ⟨hz₀₄, hz₀_er₃⟩ := Finset.mem_erase.mp hz₀_rem
  obtain ⟨hz₀₃, hz₀C4⟩ := Finset.mem_erase.mp hz₀_er₃
  obtain ⟨hz₁₄, hz₁_er₃⟩ := Finset.mem_erase.mp hz₁_rem
  obtain ⟨hz₁₃, hz₁C4⟩ := Finset.mem_erase.mp hz₁_er₃
  have hW2_card : (Zb \ C4).card = 2 := by
    have hunion : (Zb \ C4) ∪ C4 = Zb := Finset.sdiff_union_of_subset hC4_Zb
    have hdisj : Disjoint (Zb \ C4) C4 := Finset.sdiff_disjoint
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hsum; omega
  obtain ⟨w₁, w₂, _, hW2_eq⟩ := Finset.card_eq_two.mp hW2_card
  have hw₁W : w₁ ∈ Zb \ C4 := by rw [hW2_eq]; simp
  have hw₂W : w₂ ∈ Zb \ C4 := by rw [hW2_eq]; simp
  have hhit_W2 : ∀ b ∈ Ib, G.Adj b w₁ ∨ G.Adj b w₂ := by
    intro b hbI
    by_contra hmiss
    push Not at hmiss
    have hsub_C4 : Zb.filter (fun z => G.Adj b z) ⊆ C4 := by
      intro z hz
      obtain ⟨hzZ, hbz⟩ := Finset.mem_filter.mp hz
      by_contra hz_notC4
      have hzW : z ∈ Zb \ C4 := Finset.mem_sdiff.mpr ⟨hzZ, hz_notC4⟩
      rw [hW2_eq] at hzW
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzW
      rcases hzW with hz1 | hz2
      · rw [hz1] at hbz; exact hmiss.1 hbz
      · rw [hz2] at hbz; exact hmiss.2 hbz
    have hle4 := Finset.card_le_card hsub_C4
    have h5 := hdeg_Zb b hbI
    omega
  have fire : ∀ {p₀ p₁ p₂ z₂ : V},
      p₀ ∈ N → p₁ ∈ N → p₂ ∈ N →
      p₀ ≠ p₁ → p₀ ≠ p₂ → p₁ ≠ p₂ →
      ¬ G.Adj p₀ p₁ → ¬ G.Adj p₀ p₂ → ¬ G.Adj p₁ p₂ →
      ({p₀, p₁, p₂} : Finset V) = Ib →
      (∀ z ∈ C4, G.Adj p₀ z ∧ G.Adj p₁ z ∧ G.Adj p₂ z) →
      z₂ ∈ Zb \ C4 → G.Adj p₁ z₂ → G.Adj p₂ z₂ → False := by
    intro p₀ p₁ p₂ z₂ hp₀ hp₁ hp₂ hp₀₁ hp₀₂ hp₁₂ hnp₀₁ hnp₀₂ hnp₁₂ hEqIb hC4_all hz₂W hp₁z₂ hp₂z₂
    have hz₂Zb : z₂ ∈ Zb := (Finset.mem_sdiff.mp hz₂W).1
    have hz₂_notC4 : z₂ ∉ C4 := (Finset.mem_sdiff.mp hz₂W).2
    have hne_C4 : ∀ {c : V}, c ∈ C4 → c ≠ z₂ := fun hc h => hz₂_notC4 (h ▸ hc)
    have hnodup5 : ([z₀, z₁, z₂, z₃, z₄] : List V).Nodup := by
      simp [hz₀₁_ne, hne_C4 hz₀C4, hz₀₃, hz₀₄, hne_C4 hz₁C4, hz₁₃, hz₁₄,
        (hne_C4 hz₃C4).symm, (hne_C4 hz₄C4).symm, hz₃₄_ne]
    have hZb_eq : N \ ({p₀, p₁, p₂} : Finset V) = Zb := by rw [hEqIb]
    refine no_indep_triple_two_hub_obstruction_of_degree_nine hCrit hNo7 hdeg
      hp₀ hp₁ hp₂ hp₀₁ hp₀₂ hp₁₂ hnp₀₁ hnp₀₂ hnp₁₂
      (by rw [hZb_eq]; exact hC4_Zb hz₀C4)
      (by rw [hZb_eq]; exact hC4_Zb hz₁C4)
      (by rw [hZb_eq]; exact hz₂Zb)
      (by rw [hZb_eq]; exact hC4_Zb hz₃C4)
      (by rw [hZb_eq]; exact hC4_Zb hz₄C4)
      hnodup5
      (hC4_all z₀ hz₀C4).1 (hC4_all z₁ hz₁C4).1 (hC4_all z₃ hz₃C4).1 (hC4_all z₄ hz₄C4).1
      (hC4_all z₀ hz₀C4).2.1 hp₁z₂ (hC4_all z₃ hz₃C4).2.1 (hC4_all z₄ hz₄C4).2.1
      (hC4_all z₀ hz₀C4).2.2 (hC4_all z₁ hz₁C4).2.2 hp₂z₂
      (hC4_all z₃ hz₃C4).2.2 (hC4_all z₄ hz₄C4).2.2 hz₃₄_adj
  have hc4_orig : ∀ z ∈ C4, G.Adj b₀ z ∧ G.Adj b₁ z ∧ G.Adj b₂ z :=
    fun z hz => (Finset.mem_filter.mp (hC4_sub hz)).2
  rcases hhit_W2 b₀ (by simp [Ib]) with h0 | h0 <;>
    rcases hhit_W2 b₁ (by simp [Ib]) with h1 | h1 <;>
    rcases hhit_W2 b₂ (by simp [Ib]) with h2 | h2
  · exact fire hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ rfl hc4_orig hw₁W h1 h2
  · exact fire hb₂N hb₀N hb₁N hb₀₂.symm hb₁₂.symm hb₀₁
      (fun h => hnb₀₂ h.symm) (fun h => hnb₁₂ h.symm) hnb₀₁
      (finset_triple_rot b₀ b₁ b₂)
      (fun z hz => ⟨(hc4_orig z hz).2.2, (hc4_orig z hz).1, (hc4_orig z hz).2.1⟩) hw₁W h0 h1
  · exact fire hb₁N hb₀N hb₂N hb₀₁.symm hb₁₂ hb₀₂
      (fun h => hnb₀₁ h.symm) hnb₁₂ hnb₀₂
      (finset_triple_swap b₀ b₁ b₂)
      (fun z hz => ⟨(hc4_orig z hz).2.1, (hc4_orig z hz).1, (hc4_orig z hz).2.2⟩) hw₁W h0 h2
  · exact fire hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ rfl hc4_orig hw₂W h1 h2
  · exact fire hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ rfl hc4_orig hw₁W h1 h2
  · exact fire hb₁N hb₀N hb₂N hb₀₁.symm hb₁₂ hb₀₂
      (fun h => hnb₀₁ h.symm) hnb₁₂ hnb₀₂
      (finset_triple_swap b₀ b₁ b₂)
      (fun z hz => ⟨(hc4_orig z hz).2.1, (hc4_orig z hz).1, (hc4_orig z hz).2.2⟩) hw₂W h0 h2
  · exact fire hb₂N hb₀N hb₁N hb₀₂.symm hb₁₂.symm hb₀₁
      (fun h => hnb₀₂ h.symm) (fun h => hnb₁₂ h.symm) hnb₀₁
      (finset_triple_rot b₀ b₁ b₂)
      (fun z hz => ⟨(hc4_orig z hz).2.2, (hc4_orig z hz).1, (hc4_orig z hz).2.1⟩) hw₂W h0 h1
  · exact fire hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ rfl hc4_orig hw₂W h1 h2

/-- **Unconditional Mader-Free & Computer-Free Degree-9 Minimum Inner-Degree Bound
`δ(G[N_G(u)]) ≤ 4`** (Rolek–Song–Thomas 2023, Theorem 1.2(iii), proved without Mader's
`7`-connectivity theorem and without computer case analysis):
At any degree-`9` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G` whose open
neighborhood `G.neighborFinset u` contains no `4`-clique, there exists a neighbor
`v ∈ G.neighborFinset u` with inner degree `((G.neighborFinset u).filter (G.Adj v ·)).card ≤ 4`. -/
theorem exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9)
    (hno4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W) :
    ∃ v ∈ G.neighborFinset u, ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 4 := by
  classical
  let N : Finset V := G.neighborFinset u
  have hN_card : N.card = 9 := hdeg
  by_contra hnone
  push Not at hnone
  have hge5 : ∀ v ∈ N, 5 ≤ (N.filter (fun w => G.Adj v w)).card := hnone
  have hno_ind4 : ∀ J ⊆ N, G.IsIndepSet (J : Set V) → J.card ≤ 3 := by
    intro J hJ hJ_ind
    by_cases hne : J.Nonempty
    · have h := degree_add_two_ge_add_indep_of_minorCritical hCrit u hne hJ hJ_ind
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  have kill_four_common : ∀ {b₀ b₁ b₂ : V},
      b₀ ∈ N → b₁ ∈ N → b₂ ∈ N →
      b₀ ≠ b₁ → b₀ ≠ b₂ → b₁ ≠ b₂ →
      ¬ G.Adj b₀ b₁ → ¬ G.Adj b₀ b₂ → ¬ G.Adj b₁ b₂ →
      4 ≤ ((N \ ({b₀, b₁, b₂} : Finset V)).filter
        (fun z => G.Adj b₀ z ∧ G.Adj b₁ z ∧ G.Adj b₂ z)).card → False :=
    fun hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ hC_ge4 =>
      kill_four_common_of_degree_nine hCrit hNo7 hdeg hge5 hno_ind4
        hb₀N hb₁N hb₂N hb₀₁ hb₀₂ hb₁₂ hnb₀₁ hnb₀₂ hnb₁₂ hC_ge4
  -- Extract initial independent triple `I = {a₀, a₁, a₂} ⊆ N` via `R(4, 3) = 9`!
  have hex_I : ∃ I ⊆ N, I.card = 3 ∧ G.IsIndepSet (I : Set V) := by
    rcases ramsey_four_three_nine G hN_card with ⟨W, hWN, hW4⟩ | hI
    · exact False.elim (hno4 W hWN hW4)
    · exact hI
  obtain ⟨I, hI_sub, hI_card, hI_ind⟩ := hex_I
  obtain ⟨a₀, a₁, a₂, ha₀₁, ha₀₂, ha₁₂, hI_eq⟩ := Finset.card_eq_three.mp hI_card
  have ha₀I : a₀ ∈ I := by rw [hI_eq]; simp
  have ha₁I : a₁ ∈ I := by rw [hI_eq]; simp
  have ha₂I : a₂ ∈ I := by rw [hI_eq]; simp
  have ha₀N : a₀ ∈ N := hI_sub ha₀I
  have ha₁N : a₁ ∈ N := hI_sub ha₁I
  have ha₂N : a₂ ∈ N := hI_sub ha₂I
  have hna₀₁ : ¬ G.Adj a₀ a₁ := hI_ind ha₀I ha₁I ha₀₁
  have hna₀₂ : ¬ G.Adj a₀ a₂ := hI_ind ha₀I ha₂I ha₀₂
  have hna₁₂ : ¬ G.Adj a₁ a₂ := hI_ind ha₁I ha₂I ha₁₂
  let Z : Finset V := N \ ({a₀, a₁, a₂} : Finset V)
  have hZ_card : Z.card = 6 := by
    have hsub3 : ({a₀, a₁, a₂} : Finset V) ⊆ N := hI_eq ▸ hI_sub
    have hcard3 : ({a₀, a₁, a₂} : Finset V).card = 3 := hI_eq ▸ hI_card
    have hunion : Z ∪ ({a₀, a₁, a₂} : Finset V) = N := Finset.sdiff_union_of_subset hsub3
    have hdisj : Disjoint Z ({a₀, a₁, a₂} : Finset V) := Finset.sdiff_disjoint
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard3] at hsum; omega
  let C : Finset V := Z.filter (fun z => G.Adj a₀ z ∧ G.Adj a₁ z ∧ G.Adj a₂ z)
  by_cases hC4 : 4 ≤ C.card
  · exact kill_four_common ha₀N ha₁N ha₂N ha₀₁ ha₀₂ ha₁₂ hna₀₁ hna₀₂ hna₁₂ hC4
  · -- `C.card ≤ 3`: then `M₀, M₁, M₂` each have card `1` and distinct elements `m₀, m₁, m₂`!
    let M₀ : Finset V := Z.filter (fun z => ¬ G.Adj a₀ z)
    let M₁ : Finset V := Z.filter (fun z => ¬ G.Adj a₁ z)
    let M₂ : Finset V := Z.filter (fun z => ¬ G.Adj a₂ z)
    have hM_le1 : ∀ {a : V}, a ∈ ({a₀, a₁, a₂} : Finset V) →
        (Z.filter (fun z => ¬ G.Adj a z)).card ≤ 1 := by
      intro a ha
      have hEq : N.filter (fun z => G.Adj a z) = Z.filter (fun z => G.Adj a z) := by
        ext z; simp only [Z, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzN, haz⟩
          refine ⟨⟨hzN, ?_⟩, haz⟩
          intro hzI
          rw [← hI_eq] at ha hzI
          by_cases hEq_az : a = z
          · exact G.loopless.irrefl a (hEq_az ▸ haz)
          · exact hI_ind ha hzI hEq_az haz
        · rintro ⟨⟨hzN, _⟩, haz⟩; exact ⟨hzN, haz⟩
      have h5 : 5 ≤ (Z.filter (fun z => G.Adj a z)).card := by
        rw [← hEq]; rw [← hI_eq] at ha; exact hge5 a (hI_sub ha)
      have hpart : (Z.filter (fun z => G.Adj a z)).card +
          (Z.filter (fun z => ¬ G.Adj a z)).card = Z.card := by
        have hd : Disjoint (Z.filter (fun z => G.Adj a z)) (Z.filter (fun z => ¬ G.Adj a z)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
        have hu : Z.filter (fun z => G.Adj a z) ∪ Z.filter (fun z => ¬ G.Adj a z) = Z := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h => h.elim And.left And.left,
            fun hz => if h : G.Adj a z then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩⟩
        have hs := Finset.card_union_of_disjoint hd
        rw [hu] at hs; exact hs.symm
      omega
    have hM₀_le1 : M₀.card ≤ 1 := hM_le1 (by simp)
    have hM₁_le1 : M₁.card ≤ 1 := hM_le1 (by simp)
    have hM₂_le1 : M₂.card ≤ 1 := hM_le1 (by simp)
    have hZC_sub : Z \ C ⊆ M₀ ∪ (M₁ ∪ M₂) := by
      intro z hz
      obtain ⟨hzZ, hz_notC⟩ := Finset.mem_sdiff.mp hz
      have hnot : ¬ (G.Adj a₀ z ∧ G.Adj a₁ z ∧ G.Adj a₂ z) :=
        fun h => hz_notC (Finset.mem_filter.mpr ⟨hzZ, h⟩)
      by_cases h0 : G.Adj a₀ z
      · by_cases h1 : G.Adj a₁ z
        · have h2 : ¬ G.Adj a₂ z := fun h2 => hnot ⟨h0, h1, h2⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzZ, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzZ, h1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzZ, h0⟩)
    have hZC_sum : (Z \ C).card + C.card = 6 := by
      have hunion : (Z \ C) ∪ C = Z := Finset.sdiff_union_of_subset (Finset.filter_subset _ Z)
      have hdisj : Disjoint (Z \ C) C := Finset.sdiff_disjoint
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion, hZ_card] at h; exact h.symm
    have hU_le : (M₀ ∪ (M₁ ∪ M₂)).card ≤ M₀.card + M₁.card + M₂.card := by
      have h1 := Finset.card_union_le M₀ (M₁ ∪ M₂)
      have h2 := Finset.card_union_le M₁ M₂
      omega
    have hZC_le_U : (Z \ C).card ≤ (M₀ ∪ (M₁ ∪ M₂)).card := Finset.card_le_card hZC_sub
    have hC_card : C.card = 3 := by omega
    have hZC_card3 : (Z \ C).card = 3 := by omega
    have hM₀_card1 : M₀.card = 1 := by omega
    have hM₁_card1 : M₁.card = 1 := by omega
    have hM₂_card1 : M₂.card = 1 := by omega
    obtain ⟨m₀, hm₀_eq⟩ := Finset.card_eq_one.mp hM₀_card1
    obtain ⟨m₁, hm₁_eq⟩ := Finset.card_eq_one.mp hM₁_card1
    obtain ⟨m₂, hm₂_eq⟩ := Finset.card_eq_one.mp hM₂_card1
    have hm₀M : m₀ ∈ M₀ := by rw [hm₀_eq]; simp
    have hm₁M : m₁ ∈ M₁ := by rw [hm₁_eq]; simp
    have hm₂M : m₂ ∈ M₂ := by rw [hm₂_eq]; simp
    have hm₀Z : m₀ ∈ Z := (Finset.mem_filter.mp hm₀M).1
    have hm₁Z : m₁ ∈ Z := (Finset.mem_filter.mp hm₁M).1
    have hm₂Z : m₂ ∈ Z := (Finset.mem_filter.mp hm₂M).1
    have hna₀m₀ : ¬ G.Adj a₀ m₀ := (Finset.mem_filter.mp hm₀M).2
    have hna₁m₁ : ¬ G.Adj a₁ m₁ := (Finset.mem_filter.mp hm₁M).2
    have hna₂m₂ : ¬ G.Adj a₂ m₂ := (Finset.mem_filter.mp hm₂M).2
    have hadj_a₀ : ∀ z ∈ Z, z ≠ m₀ → G.Adj a₀ z := by
      intro z hz hne; by_contra hn
      have hzM : z ∈ M₀ := Finset.mem_filter.mpr ⟨hz, hn⟩
      rw [hm₀_eq, Finset.mem_singleton] at hzM; exact hne hzM
    have hadj_a₁ : ∀ z ∈ Z, z ≠ m₁ → G.Adj a₁ z := by
      intro z hz hne; by_contra hn
      have hzM : z ∈ M₁ := Finset.mem_filter.mpr ⟨hz, hn⟩
      rw [hm₁_eq, Finset.mem_singleton] at hzM; exact hne hzM
    have hadj_a₂ : ∀ z ∈ Z, z ≠ m₂ → G.Adj a₂ z := by
      intro z hz hne; by_contra hn
      have hzM : z ∈ M₂ := Finset.mem_filter.mpr ⟨hz, hn⟩
      rw [hm₂_eq, Finset.mem_singleton] at hzM; exact hne hzM
    have hU_eq : M₀ ∪ (M₁ ∪ M₂) = {m₀, m₁, m₂} := by
      rw [hm₀_eq, hm₁_eq, hm₂_eq]; exact finset_union_three_singletons m₀ m₁ m₂
    have hU_card3 : ({m₀, m₁, m₂} : Finset V).card = 3 := by
      have hge3 : 3 ≤ ({m₀, m₁, m₂} : Finset V).card := by rw [← hU_eq]; omega
      have hle3 : ({m₀, m₁, m₂} : Finset V).card ≤ 3 := by
        have h1 := Finset.card_insert_le m₀ ({m₁, m₂} : Finset V)
        have h2 := Finset.card_insert_le m₁ ({m₂} : Finset V)
        rw [Finset.card_singleton] at h2; omega
      omega
    obtain ⟨hm₀₁, hm₀₂, hm₁₂⟩ := ne_of_triple_card_three hU_card3
    have hZC_eq : Z \ C = {m₀, m₁, m₂} :=
      Finset.eq_of_subset_of_card_le (hU_eq ▸ hZC_sub) (by rw [hZC_card3, hU_card3])
    have hm_notC : ∀ {m c : V}, m ∈ ({m₀, m₁, m₂} : Finset V) → c ∈ C → m ≠ c := by
      intro m c hm hc hEq
      rw [← hZC_eq] at hm
      exact (Finset.mem_sdiff.mp hm).2 (hEq ▸ hc)
    obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hC_eq⟩ := Finset.card_eq_three.mp hC_card
    have hc₁C : c₁ ∈ C := by rw [hC_eq]; simp
    have hc₂C : c₂ ∈ C := by rw [hC_eq]; simp
    have hc₃C : c₃ ∈ C := by rw [hC_eq]; simp
    -- Subcase 3a: if `C` contains any edge `z₃ ~ z₄`, fire the 2-hub Kempe lemma with `z₁=m₁, z₂=m₀`!
    have kill_edge_C : ∀ {z₀ z₃ z₄ : V},
        z₀ ∈ C → z₃ ∈ C → z₄ ∈ C → z₀ ≠ z₃ → z₀ ≠ z₄ → z₃ ≠ z₄ → G.Adj z₃ z₄ → False := by
      intro z₀ z₃ z₄ hz₀C hz₃C hz₄C hz₀₃ hz₀₄ hz₃₄ hz₃₄_adj
      have hz₀ := Finset.mem_filter.mp hz₀C
      have hz₃ := Finset.mem_filter.mp hz₃C
      have hz₄ := Finset.mem_filter.mp hz₄C
      have hnodup5 : ([z₀, m₁, m₀, z₃, z₄] : List V).Nodup := by
        simp [(hm_notC (m := m₁) (by simp) hz₀C).symm,
          (hm_notC (m := m₀) (by simp) hz₀C).symm, hz₀₃, hz₀₄,
          hm₀₁.symm, hm_notC (m := m₁) (by simp) hz₃C, hm_notC (m := m₁) (by simp) hz₄C,
          hm_notC (m := m₀) (by simp) hz₃C, hm_notC (m := m₀) (by simp) hz₄C, hz₃₄]
      exact no_indep_triple_two_hub_obstruction_of_degree_nine hCrit hNo7 hdeg
        ha₀N ha₁N ha₂N ha₀₁ ha₀₂ ha₁₂ hna₀₁ hna₀₂ hna₁₂
        hz₀.1 hm₁Z hm₀Z hz₃.1 hz₄.1 hnodup5
        hz₀.2.1 (hadj_a₀ m₁ hm₁Z hm₀₁.symm) hz₃.2.1 hz₄.2.1
        hz₀.2.2.1 (hadj_a₁ m₀ hm₀Z hm₀₁) hz₃.2.2.1 hz₄.2.2.1
        hz₀.2.2.2 (hadj_a₂ m₁ hm₁Z hm₁₂) (hadj_a₂ m₀ hm₀Z hm₀₂) hz₃.2.2.2 hz₄.2.2.2
        hz₃₄_adj
    by_cases he12 : G.Adj c₁ c₂
    · exact kill_edge_C hc₃C hc₁C hc₂C hc₁₃.symm hc₂₃.symm hc₁₂ he12
    · by_cases he13 : G.Adj c₁ c₃
      · exact kill_edge_C hc₂C hc₁C hc₃C hc₁₂.symm hc₂₃ hc₁₃ he13
      · by_cases he23 : G.Adj c₂ c₃
        · exact kill_edge_C hc₁C hc₂C hc₃C hc₁₂ hc₁₃ hc₂₃ he23
        · -- Subcase 3b: `C = {c₁, c₂, c₃}` is independent!
          have hC_ind : ∀ {x y : V}, x ∈ C → y ∈ C → ¬ G.Adj x y := by
            intro x y hx hy hadj
            rw [hC_eq] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
            · rw [hx1, hy1] at hadj; exact G.loopless.irrefl _ hadj
            · rw [hx1, hy2] at hadj; exact he12 hadj
            · rw [hx1, hy3] at hadj; exact he13 hadj
            · rw [hx2, hy1] at hadj; exact he12 hadj.symm
            · rw [hx2, hy2] at hadj; exact G.loopless.irrefl _ hadj
            · rw [hx2, hy3] at hadj; exact he23 hadj
            · rw [hx3, hy1] at hadj; exact he13 hadj.symm
            · rw [hx3, hy2] at hadj; exact he23 hadj.symm
            · rw [hx3, hy3] at hadj; exact G.loopless.irrefl _ hadj
          have hN_decomp : ∀ v ∈ N, v ∈ ({a₀, a₁, a₂} : Finset V) ∨ v ∈ C ∨
              v ∈ ({m₀, m₁, m₂} : Finset V) := by
            intro v hvN
            by_cases hvI : v ∈ ({a₀, a₁, a₂} : Finset V)
            · exact Or.inl hvI
            · have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨hvN, hvI⟩
              by_cases hvC : v ∈ C
              · exact Or.inr (Or.inl hvC)
              · have hvZC : v ∈ Z \ C := Finset.mem_sdiff.mpr ⟨hvZ, hvC⟩
                rw [hZC_eq] at hvZC; exact Or.inr (Or.inr hvZC)
          -- No vertex of `{m₀, m₁, m₂}` can be adjacent to both other vertices of `{m₀, m₁, m₂}`!
          have hno_m_deg2 : ∀ {ma mb mc aa ab ac : V},
              ma ∈ Z → mb ∈ Z → mc ∈ Z →
              aa ∈ N → ab ∈ N → ac ∈ N →
              ({ma, mb, mc} : Finset V) = {m₀, m₁, m₂} →
              ({aa, ab, ac} : Finset V) = {a₀, a₁, a₂} →
              mb ≠ mc → ¬ G.Adj aa ma →
              G.Adj ab ma → G.Adj ab mc → G.Adj ac ma → G.Adj ac mb →
              (∀ c ∈ C, G.Adj ab c ∧ G.Adj ac c) →
              ¬ (G.Adj ma mb ∧ G.Adj ma mc) := by
            rintro ma mb mc aa ab ac hmaZ hmbZ hmcZ haaN habN hacN hmeq haeq hmbc hnaa_ma
              hab_ma hab_mc hac_ma hac_mb hC_bc ⟨hmab, hmac⟩
            have hmaN : ma ∈ N := (Finset.mem_sdiff.mp hmaZ).1
            have hmbN : mb ∈ N := (Finset.mem_sdiff.mp hmbZ).1
            have hmcN : mc ∈ N := (Finset.mem_sdiff.mp hmcZ).1
            -- `ma` must have at least one neighbor `c* ∈ C` (since `deg_N(ma) ≥ 5`)
            have hex_c : ∃ c ∈ C, G.Adj ma c := by
              by_contra hnoc
              push Not at hnoc
              have hsub4 : N.filter (fun v => G.Adj ma v) ⊆ {ab, ac, mb, mc} := by
                intro v hv
                obtain ⟨hvN, hmav⟩ := Finset.mem_filter.mp hv
                rcases hN_decomp v hvN with hvI | hvC | hvM
                · rw [← haeq] at hvI
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvI ⊢
                  rcases hvI with h1 | h2 | h3
                  · rw [h1] at hmav; exact False.elim (hnaa_ma hmav.symm)
                  · exact Or.inl h2
                  · exact Or.inr (Or.inl h3)
                · exact False.elim (hnoc v hvC hmav)
                · rw [← hmeq] at hvM
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvM ⊢
                  rcases hvM with h1 | h2 | h3
                  · rw [h1] at hmav; exact False.elim (G.loopless.irrefl _ hmav)
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr h3))
              have hle4 : (N.filter (fun v => G.Adj ma v)).card ≤ 4 := by
                refine (Finset.card_le_card hsub4).trans ?_
                have h1 := Finset.card_insert_le ab ({ac, mb, mc} : Finset V)
                have h2 := Finset.card_insert_le ac ({mb, mc} : Finset V)
                have h3 := Finset.card_insert_le mb ({mc} : Finset V)
                rw [Finset.card_singleton] at h3; omega
              have h5 := hge5 ma hmaN
              omega
            obtain ⟨c, hcC, hmac_c⟩ := hex_c
            have hcN : c ∈ N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcC).1).1
            have hnc_mb : ¬ G.Adj c mb := by
              intro hcmb
              have h4 := isNClique_four_of_adj (hC_bc c hcC).2 hac_ma hac_mb
                hmac_c.symm hcmb hmab
              have hsub : ({ac, c, ma, mb} : Finset V) ⊆ N := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              exact hno4 {ac, c, ma, mb} hsub h4
            have hnc_mc : ¬ G.Adj c mc := by
              intro hcmc
              have h4 := isNClique_four_of_adj (hC_bc c hcC).1 hab_ma hab_mc
                hmac_c.symm hcmc hmac
              have hsub : ({ab, c, ma, mc} : Finset V) ⊆ N := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              exact hno4 {ab, c, ma, mc} hsub h4
            have hsub_c4 : N.filter (fun v => G.Adj c v) ⊆ {a₀, a₁, a₂, ma} := by
              intro v hv
              obtain ⟨hvN, hcv⟩ := Finset.mem_filter.mp hv
              rcases hN_decomp v hvN with hvI | hvC | hvM
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hvI ⊢
                rcases hvI with h1 | h2 | h3
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (Or.inl h3))
              · exact False.elim (hC_ind hcC hvC hcv)
              · rw [← hmeq] at hvM
                simp only [Finset.mem_insert, Finset.mem_singleton] at hvM ⊢
                rcases hvM with h1 | h2 | h3
                · exact Or.inr (Or.inr (Or.inr h1))
                · rw [h2] at hcv; exact False.elim (hnc_mb hcv)
                · rw [h3] at hcv; exact False.elim (hnc_mc hcv)
            have hle4 : (N.filter (fun v => G.Adj c v)).card ≤ 4 := by
              refine (Finset.card_le_card hsub_c4).trans ?_
              have h1 := Finset.card_insert_le a₀ ({a₁, a₂, ma} : Finset V)
              have h2 := Finset.card_insert_le a₁ ({a₂, ma} : Finset V)
              have h3 := Finset.card_insert_le a₂ ({ma} : Finset V)
              rw [Finset.card_singleton] at h3; omega
            have h5 := hge5 c hcN
            omega
          have hno0 : ¬ (G.Adj m₀ m₁ ∧ G.Adj m₀ m₂) :=
            hno_m_deg2 hm₀Z hm₁Z hm₂Z ha₀N ha₁N ha₂N rfl rfl hm₁₂ hna₀m₀
              (hadj_a₁ m₀ hm₀Z hm₀₁) (hadj_a₁ m₂ hm₂Z hm₁₂.symm)
              (hadj_a₂ m₀ hm₀Z hm₀₂) (hadj_a₂ m₁ hm₁Z hm₁₂)
              (fun c hc => ⟨(Finset.mem_filter.mp hc).2.2.1, (Finset.mem_filter.mp hc).2.2.2⟩)
          have hno1 : ¬ (G.Adj m₁ m₀ ∧ G.Adj m₁ m₂) :=
            hno_m_deg2 hm₁Z hm₀Z hm₂Z ha₁N ha₀N ha₂N
              (finset_triple_swap m₀ m₁ m₂) (finset_triple_swap a₀ a₁ a₂) hm₀₂ hna₁m₁
              (hadj_a₀ m₁ hm₁Z hm₀₁.symm) (hadj_a₀ m₂ hm₂Z hm₀₂.symm)
              (hadj_a₂ m₁ hm₁Z hm₁₂) (hadj_a₂ m₀ hm₀Z hm₀₂)
              (fun c hc => ⟨(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2.2⟩)
          have hno2 : ¬ (G.Adj m₂ m₀ ∧ G.Adj m₂ m₁) :=
            hno_m_deg2 hm₂Z hm₀Z hm₁Z ha₂N ha₀N ha₁N
              (finset_triple_rot m₀ m₁ m₂) (finset_triple_rot a₀ a₁ a₂) hm₀₁ hna₂m₂
              (hadj_a₀ m₂ hm₂Z hm₀₂.symm) (hadj_a₀ m₁ hm₁Z hm₀₁.symm)
              (hadj_a₁ m₂ hm₂Z hm₁₂.symm) (hadj_a₁ m₀ hm₀Z hm₀₁)
              (fun c hc => ⟨(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2.1⟩)
          -- Any vertex `m* ∈ {m₀, m₁, m₂}` isolated in `{m₀, m₁, m₂}` must hit all `3` of `C`!
          have finish_isol_m : ∀ {ms mb mc as ab ac : V},
              ms ∈ Z → ({ms, mb, mc} : Finset V) = {m₀, m₁, m₂} →
              ({as, ab, ac} : Finset V) = {a₀, a₁, a₂} →
              ¬ G.Adj as ms → ¬ G.Adj ms mb → ¬ G.Adj ms mc → False := by
            intro ms mb mc as ab ac hmsZ hmeq haeq hnas_ms hnms_b hnms_c
            have hmsN : ms ∈ N := (Finset.mem_sdiff.mp hmsZ).1
            have hhit_all_C : ∀ c ∈ C, G.Adj c ms := by
              intro c hcC
              by_contra hnc
              have hsub4 : N.filter (fun v => G.Adj ms v) ⊆ insert ab (insert ac (C.erase c)) := by
                intro v hv
                obtain ⟨hvN, hmsv⟩ := Finset.mem_filter.mp hv
                rcases hN_decomp v hvN with hvI | hvC | hvM
                · rw [← haeq] at hvI
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvI
                  rcases hvI with h1 | h2 | h3
                  · rw [h1] at hmsv; exact False.elim (hnas_ms hmsv.symm)
                  · rw [h2]; exact Finset.mem_insert_self _ _
                  · rw [h3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_erase.mpr ⟨?_, hvC⟩))
                  intro hvc; rw [hvc] at hmsv; exact hnc hmsv.symm
                · rw [← hmeq] at hvM
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
                  rcases hvM with h1 | h2 | h3
                  · rw [h1] at hmsv; exact False.elim (G.loopless.irrefl _ hmsv)
                  · rw [h2] at hmsv; exact False.elim (hnms_b hmsv)
                  · rw [h3] at hmsv; exact False.elim (hnms_c hmsv)
              have hcer_card : (C.erase c).card = 2 := by
                rw [Finset.card_erase_of_mem hcC, hC_card]
              have hle4 : (N.filter (fun v => G.Adj ms v)).card ≤ 4 := by
                refine (Finset.card_le_card hsub4).trans ?_
                have h1 := Finset.card_insert_le ab (insert ac (C.erase c))
                have h2 := Finset.card_insert_le ac (C.erase c)
                omega
              have h5 := hge5 ms hmsN
              omega
            -- Now `{a₀, a₁, a₂, ms}` are `4` common neighbors of `C = {c₁, c₂, c₃}` in `N \ C`!
            have hc₁N : c₁ ∈ N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₁C).1).1
            have hc₂N : c₂ ∈ N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₂C).1).1
            have hc₃N : c₃ ∈ N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₃C).1).1
            let S4 : Finset V := {a₀, a₁, a₂, ms}
            have hms_notI : ms ∉ ({a₀, a₁, a₂} : Finset V) := (Finset.mem_sdiff.mp hmsZ).2
            have hS4_card : S4.card = 4 := by
              have hEq : S4 = insert ms ({a₀, a₁, a₂} : Finset V) :=
                finset_quad_rot a₀ a₁ a₂ ms
              rw [hEq, Finset.card_insert_of_notMem hms_notI, ← hI_eq, hI_card]
            have hI_notC : ∀ {a : V}, a ∈ ({a₀, a₁, a₂} : Finset V) → a ∉ C :=
              fun ha haC => (Finset.mem_sdiff.mp (Finset.mem_filter.mp haC).1).2 ha
            have hms_notC : ms ∉ C := by
              intro hmsC
              have hmem : ms ∈ ({m₀, m₁, m₂} : Finset V) := by rw [← hmeq]; simp
              exact hm_notC hmem hmsC rfl
            have hS4_sub : S4 ⊆ (N \ ({c₁, c₂, c₃} : Finset V)).filter
                (fun z => G.Adj c₁ z ∧ G.Adj c₂ z ∧ G.Adj c₃ z) := by
              intro z hz
              rw [← hC_eq]
              refine Finset.mem_filter.mpr ?_
              simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz1 | hz2 | hz3 | hz4 <;>
                first
                | (rw [hz1]; exact ⟨Finset.mem_sdiff.mpr ⟨ha₀N, hI_notC (by simp)⟩,
                    (Finset.mem_filter.mp hc₁C).2.1.symm,
                    (Finset.mem_filter.mp hc₂C).2.1.symm,
                    (Finset.mem_filter.mp hc₃C).2.1.symm⟩)
                | (rw [hz2]; exact ⟨Finset.mem_sdiff.mpr ⟨ha₁N, hI_notC (by simp)⟩,
                    (Finset.mem_filter.mp hc₁C).2.2.1.symm,
                    (Finset.mem_filter.mp hc₂C).2.2.1.symm,
                    (Finset.mem_filter.mp hc₃C).2.2.1.symm⟩)
                | (rw [hz3]; exact ⟨Finset.mem_sdiff.mpr ⟨ha₂N, hI_notC (by simp)⟩,
                    (Finset.mem_filter.mp hc₁C).2.2.2.symm,
                    (Finset.mem_filter.mp hc₂C).2.2.2.symm,
                    (Finset.mem_filter.mp hc₃C).2.2.2.symm⟩)
                | (rw [hz4]; exact ⟨Finset.mem_sdiff.mpr ⟨hmsN, hms_notC⟩,
                    hhit_all_C c₁ hc₁C, hhit_all_C c₂ hc₂C, hhit_all_C c₃ hc₃C⟩)
            exact kill_four_common hc₁N hc₂N hc₃N hc₁₂ hc₁₃ hc₂₃ he12 he13 he23
              (hS4_card ▸ Finset.card_le_card hS4_sub)
          by_cases hm01_adj : G.Adj m₀ m₁
          · have hnm02 : ¬ G.Adj m₀ m₂ := fun h => hno0 ⟨hm01_adj, h⟩
            have hnm12 : ¬ G.Adj m₁ m₂ := fun h => hno1 ⟨hm01_adj.symm, h⟩
            exact finish_isol_m hm₂Z (finset_triple_rot m₀ m₁ m₂) (finset_triple_rot a₀ a₁ a₂)
              hna₂m₂ (fun h => hnm02 h.symm) (fun h => hnm12 h.symm)
          · by_cases hm02_adj : G.Adj m₀ m₂
            · have hnm12 : ¬ G.Adj m₂ m₁ := fun h => hno2 ⟨hm02_adj.symm, h⟩
              exact finish_isol_m hm₁Z (finset_triple_swap m₀ m₁ m₂) (finset_triple_swap a₀ a₁ a₂)
                hna₁m₁ (fun h => hm01_adj h.symm) (fun h => hnm12 h.symm)
            · exact finish_isol_m hm₀Z rfl rfl hna₀m₀ hm01_adj hm02_adj

/-- **Unconditional Mader-Free & Computer-Free Degree-9 Neighborhood Dichotomy Theorem**
(Full Rolek–Song–Thomas 2023, Theorem 1.2(iii), proved without Mader's `7`-connectivity theorem and
without computer case analysis):
For every degree-`9` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G`, the closed
neighborhood `insert u (G.neighborFinset u)` contains a `4`-clique containing `u`, and either:
- `insert u (G.neighborFinset u)` contains a `5`-clique containing `u`, or
- `G.neighborFinset u` has exact independence number `α(G[N_G(u)]) = 3` and minimum inner degree
  `1 ≤ δ(G[N_G(u)]) ≤ 4`. -/
theorem degree_nine_neighborhood_structure
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 9) :
    (∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K) ∧
    ((∃ L ⊆ insert u (G.neighborFinset u), u ∈ L ∧ G.IsNClique 5 L) ∨
      ((∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
        (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) ∧
        (∀ v ∈ G.neighborFinset u,
          1 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card) ∧
        (∃ v ∈ G.neighborFinset u,
          ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 4))) := by
  classical
  refine ⟨exists_four_clique_in_closed_neighborhood_of_degree_nine hCrit hdeg, ?_⟩
  by_cases hex4 : ∃ W ⊆ G.neighborFinset u, G.IsNClique 4 W
  · obtain ⟨W, hW_sub, hW4⟩ := hex4
    have hu_notW : u ∉ W := fun h =>
      G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hW_sub h))
    refine Or.inl ⟨insert u W, Finset.insert_subset_insert u hW_sub,
      Finset.mem_insert_self u W, ?_⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hxu | hxW <;> rcases hy with hyu | hyW
      · exact False.elim (hxy (hxu.trans hyu.symm))
      · rw [hxu]; exact (G.mem_neighborFinset u y).mp (hW_sub hyW)
      · rw [hyu]; exact ((G.mem_neighborFinset u x).mp (hW_sub hxW)).symm
      · exact hW4.isClique hxW hyW hxy
    · rw [Finset.card_insert_of_notMem hu_notW, hW4.card_eq]
  · have hno4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W := fun W hW hcl => hex4 ⟨W, hW, hcl⟩
    obtain ⟨v, hvN, hv_le4⟩ :=
      exists_neighbor_inner_degree_le_four_of_degree_nine_no_four_clique hCrit hNo7 hdeg hno4
    obtain ⟨halpha_le, hex_I⟩ :=
      exists_three_indep_of_degree_nine_no_four_clique hCrit hdeg hno4 hvN hv_le4
    exact Or.inr ⟨halpha_le, hex_I,
      fun x hx => one_le_inner_degree_of_degree_nine_no_four_clique hCrit hNo7 hdeg hno4 hx,
      ⟨v, hvN, hv_le4⟩⟩

end UnconditionalDegreeNineStructure

end TruthMines.Results.HadwigerK7
