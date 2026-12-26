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

/-!
# Neighborhood Structure and Generalized Kempe Star-Forest Reductions for `K_7`-Minor-Free Graphs

Deepens `TruthMines.Results.HadwigerK7.CriticalObstructions` with three unconditional, Mader-connectivity-free
structural packages for `8`-minor-critical `K_7`-minor-free graphs:

1. `hasCliqueMinor_of_indep_kempe_star_forest`: generalizes `hasCliqueMinor_of_kempe_star_forest`
   from non-adjacent pairs at degree `k` to arbitrary independent sets `I ⊆ N_G(u)` of tight Dirac
   size `|I| = deg_G(u) + 2 - k` (covering `|I| = 2` at degree `8`, `|I| = 3` at degree `9`, and
   `|I| = s + 2` at degree `k + s`, matching the star-forest case of Rolek–Song 2017 Lemma 1.6).
2. `two_disjoint_four_cliques_of_three_common_neighbors` and
   `two_disjoint_four_cliques_of_four_clique_of_degree_eight`: proves without Mader's `7`-connectivity
   theorem that at any degree-`8` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph, either
   a neighbor of inner degree `3` or any `4`-clique in `N_G(u)` forces `N_G(u)` to partition into
   two vertex-disjoint `4`-cliques (so `u` lies in two `5`-cliques meeting only at `u`).
3. `ramsey_three_three_six`, `exists_four_clique_in_closed_neighborhood_of_degree_nine`, and
   `exists_three_indep_of_degree_nine_no_four_clique`: elementary `R(3, 3) = 6` + handshake parity
   proof that every degree-`9` vertex `u` of an `8`-minor-critical graph has a `4`-clique in
   `G[N_G[u]]`, and if `G[N_G[u]]` has no `5`-clique and `δ(G[N_G(u)]) ≤ 4` then `α(G[N_G(u)]) = 3`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

open SimpleGraph

section GeneralizedIndepKempeStarForest

private lemma reflTransGen_mono' {W : Type*} {R S : W → W → Prop}
    (h : ∀ p q : W, R p q → S p q) {x y : W}
    (hxy : Relation.ReflTransGen R x y) : Relation.ReflTransGen S x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail m q' _ hs ih => exact ih.tail (h m q' hs)

/-- The Kempe-augmented neighborhood graph on `G.neighborFinset u` associated to an independent
subset `I ⊆ G.neighborFinset u` and a star-forest hub map `π : V → V` on
`Z = G.neighborFinset u \ I`. -/
def indepKempeStarGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (I : Finset V) (π : V → V) :
    SimpleGraph (G.neighborFinset u) where
  Adj w₁ w₂ :=
    let Z := G.neighborFinset u \ I
    w₁ ≠ w₂ ∧ (G.Adj w₁.1 w₂.1 ∨ (w₁.1 ∈ Z ∧ π w₁.1 = w₂.1) ∨ (w₂.1 ∈ Z ∧ π w₂.1 = w₁.1))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hadj | h₁ | h₂⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h₁)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h₂)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma exists_indep_kempe_prechains {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hCrit : IsMinorCritical G k) (hk : 3 ≤ k)
    {u : V} {I : Finset V} (hI_ne : I.Nonempty) (hI_sub : I ⊆ G.neighborFinset u)
    (hI_indep : G.IsIndepSet (I : Set V)) (hI_card : k + I.card = G.degree u + 2)
    {π : V → V}
    (hπ_mem : ∀ z ∈ G.neighborFinset u \ I, π z ∈ G.neighborFinset u \ I) :
    let Z := G.neighborFinset u \ I
    ∃ (c_full : V → Fin (k - 1)) (α₀ : Fin (k - 1)) (chainOf : V → Set V),
      (∀ y ∈ I, c_full y = α₀) ∧
      (∀ z ∈ Z, c_full z ≠ α₀) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, c_full z₁ = c_full z₂ → z₁ = z₂) ∧
      (∀ {z : V}, z ∈ Z → π z ≠ z →
        π z ∈ chainOf z ∧ z ∉ chainOf z ∧ u ∉ chainOf z ∧
        (∀ w ∈ chainOf z, c_full w = c_full (π z) ∨ c_full w = c_full z) ∧
        (∀ w ∈ chainOf z, Relation.ReflTransGen (AdjInSet G (chainOf z)) (π z) w) ∧
        (∃ w ∈ chainOf z, G.Adj w z)) := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := N \ I
  have hu_notI : u ∉ I := fun huI =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hI_sub huI))
  obtain ⟨y₀, hy₀I⟩ := hI_ne
  let C₀ : Finset V := insert u I
  have hC₀_card : 2 ≤ C₀.card := by
    have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨y₀, hy₀I⟩
    rw [Finset.card_insert_of_notMem hu_notI]
    omega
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
    rw [Finset.card_insert_of_notMem hy₀_notZ, hZ_card]
    omega
  have hfS₁_surj : Function.Surjective (fun s : S₁ => c_full s.1) := by
    intro β
    obtain ⟨w, hwN, hwβ⟩ := hsurj_N β
    by_cases hwI : w ∈ I
    · refine ⟨⟨y₀, Finset.mem_insert_self y₀ Z⟩, ?_⟩
      dsimp only
      rw [hc_on_I y₀ hy₀I, ← hc_on_I w hwI, hwβ]
    · exact ⟨⟨w, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hwN, hwI⟩)⟩, hwβ⟩
  have hfS₁_inj : Function.Injective (fun s : S₁ => c_full s.1) := by
    have hcard_eq : Fintype.card S₁ = Fintype.card (Fin (k - 1)) := by
      rw [Fintype.card_coe, hS₁_card, Fintype.card_fin]
    let eS := Equiv.ofBijective _
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfS₁_surj, hcard_eq⟩)
    exact eS.injective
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
            dsimp [c', kempeSwap]
            simp only [hh_notD, ↓reduceIte]
            exact hne_zh.symm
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
    · rintro ⟨xW, _, hval⟩
      exact xW.2 hval
    · rintro _ ⟨xW, hxCW, rfl⟩
      have hkc : InKempeChain G₀ c₀ (c_full (π z)) (c_full z) hW xW :=
        reflTransGen_mono' (fun _ _ hs => hs.1) (hreachW xW hxCW)
      exact inKempeChain_color (c := c₀) (Or.inl rfl) hkc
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
  refine ⟨c_full, α₀,
    fun z => if h : z ∈ Z ∧ π z ≠ z then Classical.choose (hpre z h.1 h.2) else ∅,
    hc_on_I, hcZ_ne_α₀, hcZ_inj, ?_⟩
  intro z hz hne
  have hcond : z ∈ Z ∧ π z ≠ z := ⟨hz, hne⟩
  dsimp only
  split_ifs
  exact Classical.choose_spec (hpre z hz hne)

/-- **Generalized Independent-Set Kempe Star-Forest Minor Lift Theorem**: Let `G` be a
`k`-minor-critical graph (`3 ≤ k`), let `u : V` be a vertex, and let `I ⊆ G.neighborFinset u`
be a nonempty independent set attaining the Dirac bound `k + I.card = G.degree u + 2`
(so `(G.neighborFinset u \ I).card = k - 2`). For any idempotent star-forest hub map `π : V → V`
on `Z = G.neighborFinset u \ I`, every `K_r` minor of `indepKempeStarGraph G u I π` lifts to a
`K_{r+1}` minor of `G`. -/
theorem hasCliqueMinor_of_indep_kempe_star_forest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hCrit : IsMinorCritical G k) (hk : 3 ≤ k)
    {u : V} {I : Finset V} (hI_ne : I.Nonempty) (hI_sub : I ⊆ G.neighborFinset u)
    (hI_indep : G.IsIndepSet (I : Set V)) (hI_card : k + I.card = G.degree u + 2)
    {π : V → V}
    (hπ_mem : ∀ z ∈ G.neighborFinset u \ I, π z ∈ G.neighborFinset u \ I)
    (hπ_idem : ∀ z ∈ G.neighborFinset u \ I, π (π z) = π z)
    (hMinor : HasCliqueMinor (indepKempeStarGraph G u I π) r) :
    HasCliqueMinor G (r + 1) := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := N \ I
  have hmem_W₀_of_N : ∀ w ∈ N, w ≠ u := fun w hw hwu =>
    G.loopless.irrefl u (hwu ▸ (G.mem_neighborFinset u w).mp hw)
  obtain ⟨c_full, α₀, chainOf, hc_on_I, hcZ_ne_α₀, hcZ_inj, hchain_spec⟩ :=
    exists_indep_kempe_prechains hCrit hk hI_ne hI_sub hI_indep hI_card hπ_mem
  let hubBag (w : V) : Set V :=
    insert w (⋃ (z : V) (_ : z ∈ Z ∧ π z = w ∧ π z ≠ z), chainOf z)
  let B (w : N) : Set V :=
    if w.1 ∈ Z ∧ π w.1 = w.1 then hubBag w.1 else {w.1}
  have hB_nonhub : ∀ {w : N}, ¬ (w.1 ∈ Z ∧ π w.1 = w.1) → B w = {w.1} := by
    intro w hnot; dsimp only [B]; split_ifs; rfl
  have hB_hub : ∀ {w : N}, (w.1 ∈ Z ∧ π w.1 = w.1) → B w = hubBag w.1 := by
    intro w hhub; dsimp only [B]; split_ifs; rfl
  have hw_mem_B : ∀ w : N, w.1 ∈ B w := by
    intro w
    by_cases h : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub h]; exact Set.mem_insert w.1 _
    · rw [hB_nonhub h]; exact Set.mem_singleton w.1
  have hu_not_B : ∀ w : N, u ∉ B w := by
    intro w hmem
    by_cases hwZ : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub hwZ] at hmem
      rcases Set.mem_insert_iff.mp hmem with hEq | hU
      · exact (hmem_W₀_of_N w.1 w.2) hEq.symm
      · rcases Set.mem_iUnion₂.mp hU with ⟨z, ⟨hzZ, _, hne⟩, huC⟩
        exact (hchain_spec hzZ hne).2.2.1 huC
    · rw [hB_nonhub hwZ, Set.mem_singleton_iff] at hmem
      exact (hmem_W₀_of_N w.1 w.2) hmem.symm
  have hB_conn : ∀ w : N, (G.induce (B w)).Connected := by
    intro w
    by_cases hwZ : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub hwZ]
      refine induce_connected_of_anchor (x₀ := w.1) (Set.mem_insert w.1 _) ?_
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hU
      · exact Relation.ReflTransGen.refl
      · rcases Set.mem_iUnion₂.mp hU with ⟨z, hcond, hxC⟩
        have hsub : chainOf z ⊆ hubBag w.1 :=
          fun y hy => Set.mem_insert_of_mem w.1 (Set.mem_biUnion hcond hy)
        have hwalk := (hchain_spec hcond.1 hcond.2.2).2.2.2.2.1 x hxC
        rw [hcond.2.1] at hwalk
        exact reflTransGen_adjInSet_mono le_rfl hsub hwalk
    · rw [hB_nonhub hwZ]
      exact induce_connected_singleton G w.1
  have hB_color : ∀ (w : N), w.1 ∈ Z → ∀ x ∈ B w,
      ∃ z ∈ Z, π z = π w.1 ∧ c_full x = c_full z ∧ (x = z → z = w.1) := by
    intro w hwZ x hx
    by_cases hhub : w.1 ∈ Z ∧ π w.1 = w.1
    · rw [hB_hub hhub] at hx
      rcases Set.mem_insert_iff.mp hx with rfl | hU
      · exact ⟨w.1, hwZ, rfl, rfl, fun _ => rfl⟩
      · rcases Set.mem_iUnion₂.mp hU with ⟨z, ⟨hzZ, hπz, hne⟩, hxC⟩
        rcases (hchain_spec hzZ hne).2.2.2.1 x hxC with hcx_hub | hcx_leaf
        · refine ⟨w.1, hwZ, rfl, ?_, fun _ => rfl⟩
          rw [hπz] at hcx_hub; exact hcx_hub
        · refine ⟨z, hzZ, hπz.trans hhub.2.symm, hcx_leaf, ?_⟩
          intro hxz; subst hxz
          exact False.elim ((hchain_spec hzZ hne).2.1 hxC)
    · rw [hB_nonhub hhub, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨w.1, hwZ, rfl, rfl, fun _ => rfl⟩
  have hB_disj : Pairwise (fun w₁ w₂ : N => Disjoint (B w₁) (B w₂)) := by
    intro w₁ w₂ hne
    refine Set.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    have hw_ne : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
    have hI_nonhub : ∀ w : N, w.1 ∈ I → B w = {w.1} ∧ c_full w.1 = α₀ := by
      intro w hwI
      refine ⟨hB_nonhub (fun h => (Finset.mem_sdiff.mp h.1).2 hwI), hc_on_I w.1 hwI⟩
    by_cases h₁I : w₁.1 ∈ I <;> by_cases h₂I : w₂.1 ∈ I
    · obtain ⟨hB₁, _⟩ := hI_nonhub w₁ h₁I
      obtain ⟨hB₂, _⟩ := hI_nonhub w₂ h₂I
      rw [hB₁, Set.mem_singleton_iff] at hx₁
      rw [hB₂, Set.mem_singleton_iff] at hx₂
      exact hw_ne (hx₁.symm.trans hx₂)
    · have h₂Z : w₂.1 ∈ Z := Finset.mem_sdiff.mpr ⟨w₂.2, h₂I⟩
      obtain ⟨hB₁, hc₁⟩ := hI_nonhub w₁ h₁I
      rw [hB₁, Set.mem_singleton_iff] at hx₁
      obtain ⟨z, hzZ, _, hcz, _⟩ := hB_color w₂ h₂Z x hx₂
      exact hcZ_ne_α₀ z hzZ (hcz.symm.trans (hx₁.symm ▸ hc₁))
    · have h₁Z : w₁.1 ∈ Z := Finset.mem_sdiff.mpr ⟨w₁.2, h₁I⟩
      obtain ⟨hB₂, hc₂⟩ := hI_nonhub w₂ h₂I
      rw [hB₂, Set.mem_singleton_iff] at hx₂
      obtain ⟨z, hzZ, _, hcz, _⟩ := hB_color w₁ h₁Z x hx₁
      exact hcZ_ne_α₀ z hzZ (hcz.symm.trans (hx₂.symm ▸ hc₂))
    · have h₁Z : w₁.1 ∈ Z := Finset.mem_sdiff.mpr ⟨w₁.2, h₁I⟩
      have h₂Z : w₂.1 ∈ Z := Finset.mem_sdiff.mpr ⟨w₂.2, h₂I⟩
      obtain ⟨z₁, hz₁Z, hπ₁, hcz₁, hleaf₁⟩ := hB_color w₁ h₁Z x hx₁
      obtain ⟨z₂, hz₂Z, hπ₂, hcz₂, hleaf₂⟩ := hB_color w₂ h₂Z x hx₂
      have hz_eq : z₁ = z₂ := hcZ_inj z₁ hz₁Z z₂ hz₂Z (hcz₁.symm.trans hcz₂)
      subst hz_eq
      have hπw_eq : π w₁.1 = π w₂.1 := hπ₁.symm.trans hπ₂
      by_cases hhub₁ : π w₁.1 = w₁.1
      · have hnot_hub₂ : ¬ (w₂.1 ∈ Z ∧ π w₂.1 = w₂.1) := by
          rintro ⟨_, hh₂⟩
          exact hw_ne (hhub₁.symm.trans (hπw_eq.trans hh₂))
        rw [hB_nonhub hnot_hub₂, Set.mem_singleton_iff] at hx₂
        have hcw₂ : c_full z₁ = c_full w₂.1 := hcz₁.symm.trans (hx₂ ▸ rfl)
        have hz_eq_w₂ : z₁ = w₂.1 := hcZ_inj z₁ hz₁Z w₂.1 h₂Z hcw₂
        exact hw_ne ((hleaf₁ (hx₂.trans hz_eq_w₂.symm)).symm.trans hz_eq_w₂)
      · have hnot_hub₁ : ¬ (w₁.1 ∈ Z ∧ π w₁.1 = w₁.1) := fun h => hhub₁ h.2
        rw [hB_nonhub hnot_hub₁, Set.mem_singleton_iff] at hx₁
        have hcw₁ : c_full z₁ = c_full w₁.1 := hcz₂.symm.trans (hx₁ ▸ rfl)
        have hz_eq_w₁ : z₁ = w₁.1 := hcZ_inj z₁ hz₁Z w₁.1 h₁Z hcw₁
        exact hw_ne (hz_eq_w₁.symm.trans (hleaf₂ (hx₁.trans hz_eq_w₁.symm)))
  let P : Option N → Set V
    | none => {u}
    | some w => B w
  have hP_conn : ∀ i : Option N, (G.induce (P i)).Connected := by
    rintro (_ | w)
    · exact induce_connected_singleton G u
    · exact hB_conn w
  have hP_disj : Pairwise (fun i j : Option N => Disjoint (P i) (P j)) := by
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · rename_i w; exact Set.disjoint_singleton_left.mpr (hu_not_B w)
    · rename_i w; exact Set.disjoint_singleton_right.mpr (hu_not_B w)
    · rename_i w₁ w₂; exact hB_disj (fun h => hij (congrArg some h))
  have hstar_le : ∀ {w₁ w₂ : N}, (indepKempeStarGraph G u I π).Adj w₁ w₂ →
      (bagQuotient G P).Adj (some w₁) (some w₂) := by
    intro w₁ w₂ ⟨hne, hcase⟩
    refine ⟨fun h => hne (Option.some.inj h), ?_⟩
    rcases hcase with hadj | ⟨hw₁Z, hπ₁⟩ | ⟨hw₂Z, hπ₂⟩
    · exact ⟨w₁.1, hw_mem_B w₁, w₂.1, hw_mem_B w₂, hadj⟩
    · have hne_val : π w₁.1 ≠ w₁.1 := fun hEq => hne (Subtype.ext (hEq.symm.trans hπ₁))
      obtain ⟨_, _, _, _, _, ⟨v₀, hv₀, hadj⟩⟩ := hchain_spec hw₁Z hne_val
      have hw₂_hub : w₂.1 ∈ Z ∧ π w₂.1 = w₂.1 := by
        rw [← hπ₁]; exact ⟨hπ_mem w₁.1 hw₁Z, hπ_idem w₁.1 hw₁Z⟩
      have hv₀_in_B₂ : v₀ ∈ B w₂ := by
        rw [hB_hub hw₂_hub]
        exact Set.mem_insert_of_mem w₂.1 (Set.mem_biUnion ⟨hw₁Z, hπ₁, hne_val⟩ hv₀)
      exact ⟨w₁.1, hw_mem_B w₁, v₀, hv₀_in_B₂, hadj.symm⟩
    · have hne_val : π w₂.1 ≠ w₂.1 := fun hEq => hne (Subtype.ext (hπ₂.symm.trans hEq))
      obtain ⟨_, _, _, _, _, ⟨v₀, hv₀, hadj⟩⟩ := hchain_spec hw₂Z hne_val
      have hw₁_hub : w₁.1 ∈ Z ∧ π w₁.1 = w₁.1 := by
        rw [← hπ₂]; exact ⟨hπ_mem w₂.1 hw₂Z, hπ_idem w₂.1 hw₂Z⟩
      have hv₀_in_B₁ : v₀ ∈ B w₁ := by
        rw [hB_hub hw₁_hub]
        exact Set.mem_insert_of_mem w₁.1 (Set.mem_biUnion ⟨hw₂Z, hπ₂, hne_val⟩ hv₀)
      exact ⟨v₀, hv₀_in_B₁, w₂.1, hw_mem_B w₂, hadj⟩
  rcases hMinor with ⟨M⟩
  apply hasCliqueMinor_of_bagQuotient hP_conn hP_disj (le_rfl : bagQuotient G P ≤ bagQuotient G P)
  refine ⟨{
    branch := Fin.cases ({none} : Set (Option N)) (fun a => Option.some '' M.branch a)
    connected := ?_
    disjoint := ?_
    adjacent := ?_
  }⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact induce_connected_singleton (bagQuotient G P) none
    · intro a
      obtain ⟨⟨w₀, hw₀⟩, hreach⟩ := (induce_connected_iff _ (M.branch a)).mp (M.connected a)
      refine induce_connected_of_anchor ⟨w₀, hw₀, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hwalk := hreach w₀ hw₀ w hw
      have hmono : ∀ {x y : N},
          Relation.ReflTransGen (AdjInSet (indepKempeStarGraph G u I π) (M.branch a)) x y →
          Relation.ReflTransGen (AdjInSet (bagQuotient G P) (Option.some '' M.branch a))
            (some x) (some y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail m q' _ hs ih =>
          exact ih.tail ⟨hstar_le hs.1, ⟨m, hs.2.1, rfl⟩, ⟨q', hs.2.2, rfl⟩⟩
      exact hmono hwalk
  · intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro hij; exact False.elim (hij rfl)
      · intro b _
        refine Set.disjoint_singleton_left.mpr ?_
        rintro ⟨_, _, hEq⟩; cases hEq
    · intro a j
      refine Fin.cases ?_ ?_ j
      · intro _
        refine Set.disjoint_singleton_right.mpr ?_
        rintro ⟨_, _, hEq⟩; cases hEq
      · intro b hij
        have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
        exact Set.disjoint_image_of_injective (Option.some_injective N) (M.disjoint hab)
  · intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro hij; exact False.elim (hij rfl)
      · intro b _
        obtain ⟨w, hw⟩ := M.branch_nonempty b
        have hne_opt : (none : Option N) ≠ some w := by intro hEq; cases hEq
        exact ⟨none, Set.mem_singleton none, some w, ⟨w, hw, rfl⟩,
          ⟨hne_opt, u, Set.mem_singleton u, w.1, hw_mem_B w,
            (G.mem_neighborFinset u w.1).mp w.2⟩⟩
    · intro a j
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
        exact ⟨some w₁, ⟨w₁, hw₁, rfl⟩, some w₂, ⟨w₂, hw₂, rfl⟩, hstar_le hadj⟩

end GeneralizedIndepKempeStarForest


section DegreeEightTwoDisjointFourCliques

private lemma hasCliqueMinor_of_bags_and_clique {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {m : ℕ} (B : Fin m → Set W)
    (hB_conn : ∀ i : Fin m, (H.induce (B i)).Connected)
    (hB_disj : Pairwise (fun i j : Fin m => Disjoint (B i) (B j)))
    (hB_adj : ∀ i j : Fin m, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, H.Adj x y)
    (Q : Finset W) (hQ_clique : H.IsClique (Q : Set W))
    (hBQ_disj : ∀ (i : Fin m) (q : W), q ∈ Q → q ∉ B i)
    (hBQ_adj : ∀ (i : Fin m) (q : W), q ∈ Q → ∃ x ∈ B i, H.Adj x q) :
    HasCliqueMinor H (m + Q.card) := by
  classical
  let eSum : (Fin m ⊕ Q) ≃ Fin (m + Q.card) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum])
  refine ⟨{
    branch := fun k =>
      match eSum.symm k with
      | Sum.inl i => B i
      | Sum.inr q => {(q : W)}
    connected := fun k => by
      cases eSum.symm k with
      | inl i => exact hB_conn i
      | inr q => exact induce_connected_singleton H (q : W)
    disjoint := fun k₁ k₂ hk => by
      have hne : eSum.symm k₁ ≠ eSum.symm k₂ := eSum.symm.injective.ne hk
      change Disjoint
        (match eSum.symm k₁ with | Sum.inl i => B i | Sum.inr q => {(q : W)})
        (match eSum.symm k₂ with | Sum.inl i => B i | Sum.inr q => {(q : W)})
      cases h₁ : eSum.symm k₁ <;> cases h₂ : eSum.symm k₂
      · rename_i i j
        refine hB_disj (fun hEq => hne ?_)
        rw [h₁, h₂, hEq]
      · rename_i i q
        exact Set.disjoint_singleton_right.mpr (hBQ_disj i q.1 q.2)
      · rename_i q i
        exact Set.disjoint_singleton_left.mpr (hBQ_disj i q.1 q.2)
      · rename_i q₁ q₂
        refine Set.disjoint_singleton.mpr (fun hEq => hne ?_)
        rw [h₁, h₂]
        exact congrArg Sum.inr (Subtype.ext hEq)
    adjacent := fun k₁ k₂ hk => by
      have hne : eSum.symm k₁ ≠ eSum.symm k₂ := eSum.symm.injective.ne hk
      cases h₁ : eSum.symm k₁ <;> cases h₂ : eSum.symm k₂
      · rename_i i j
        refine hB_adj i j (fun hEq => hne ?_)
        rw [h₁, h₂, hEq]
      · rename_i i q
        obtain ⟨x, hx, hadj⟩ := hBQ_adj i q.1 q.2
        exact ⟨x, hx, q.1, Set.mem_singleton _, hadj⟩
      · rename_i q i
        obtain ⟨x, hx, hadj⟩ := hBQ_adj i q.1 q.2
        exact ⟨q.1, Set.mem_singleton _, x, hx, hadj.symm⟩
      · rename_i q₁ q₂
        have hq_ne : (q₁ : W) ≠ (q₂ : W) := fun hEq =>
          hne (h₁.trans (congrArg Sum.inr (Subtype.ext hEq) |>.trans h₂.symm))
        exact ⟨q₁.1, Set.mem_singleton _, q₂.1, Set.mem_singleton _,
          hQ_clique q₁.2 q₂.2 hq_ne⟩
  }⟩

private lemma hasCliqueMinor_of_two_bags_and_clique {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} (S₀ S₁ : Set W)
    (hconn₀ : (H.induce S₀).Connected) (hconn₁ : (H.induce S₁).Connected)
    (hdisj₀₁ : Disjoint S₀ S₁) (hadj₀₁ : ∃ x ∈ S₀, ∃ y ∈ S₁, H.Adj x y)
    (Q : Finset W) (hQ_clique : H.IsClique (Q : Set W))
    (hd₀ : ∀ q ∈ Q, q ∉ S₀) (hd₁ : ∀ q ∈ Q, q ∉ S₁)
    (ha₀ : ∀ q ∈ Q, ∃ x ∈ S₀, H.Adj x q) (ha₁ : ∀ q ∈ Q, ∃ x ∈ S₁, H.Adj x q) :
    HasCliqueMinor H (2 + Q.card) := by
  let B : Fin 2 → Set W := fun i => if i.1 = 0 then S₀ else S₁
  have hB0 : ∀ {i : Fin 2}, i.1 = 0 → B i = S₀ := by
    intro i h; dsimp only [B]; split_ifs; rfl
  have hB1 : ∀ {i : Fin 2}, i.1 = 1 → B i = S₁ := by
    intro i h; dsimp only [B]; split_ifs with h0
    · omega
    · rfl
  refine hasCliqueMinor_of_bags_and_clique B ?_ ?_ ?_ Q hQ_clique ?_ ?_
  · intro i
    have hc : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hc with h | h
    · rw [hB0 h]; exact hconn₀
    · rw [hB1 h]; exact hconn₁
  · intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    change Disjoint (B i) (B j)
    have hi_c : i.1 = 0 ∨ i.1 = 1 := by omega
    have hj_c : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hi_c with hi | hi <;> rcases hj_c with hj | hj
    · omega
    · rw [hB0 hi, hB1 hj]; exact hdisj₀₁
    · rw [hB1 hi, hB0 hj]; exact hdisj₀₁.symm
    · omega
  · intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi_c : i.1 = 0 ∨ i.1 = 1 := by omega
    have hj_c : j.1 = 0 ∨ j.1 = 1 := by omega
    rcases hi_c with hi | hi <;> rcases hj_c with hj | hj
    · omega
    · rw [hB0 hi, hB1 hj]; exact hadj₀₁
    · rw [hB1 hi, hB0 hj]; obtain ⟨x, hx, y, hy, h⟩ := hadj₀₁; exact ⟨y, hy, x, hx, h.symm⟩
    · omega
  · intro i q hq
    have hc : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hc with h | h
    · rw [hB0 h]; exact hd₀ q hq
    · rw [hB1 h]; exact hd₁ q hq
  · intro i q hq
    have hc : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hc with h | h
    · rw [hB0 h]; exact ha₀ q hq
    · rw [hB1 h]; exact ha₁ q hq

private lemma hasCliqueMinor_of_three_bags_and_clique {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} (S₀ S₁ S₂ : Set W)
    (hconn₀ : (H.induce S₀).Connected) (hconn₁ : (H.induce S₁).Connected)
    (hconn₂ : (H.induce S₂).Connected)
    (hdisj₀₁ : Disjoint S₀ S₁) (hdisj₀₂ : Disjoint S₀ S₂) (hdisj₁₂ : Disjoint S₁ S₂)
    (hadj₀₁ : ∃ x ∈ S₀, ∃ y ∈ S₁, H.Adj x y)
    (hadj₀₂ : ∃ x ∈ S₀, ∃ y ∈ S₂, H.Adj x y)
    (hadj₁₂ : ∃ x ∈ S₁, ∃ y ∈ S₂, H.Adj x y)
    (Q : Finset W) (hQ_clique : H.IsClique (Q : Set W))
    (hd₀ : ∀ q ∈ Q, q ∉ S₀) (hd₁ : ∀ q ∈ Q, q ∉ S₁) (hd₂ : ∀ q ∈ Q, q ∉ S₂)
    (ha₀ : ∀ q ∈ Q, ∃ x ∈ S₀, H.Adj x q)
    (ha₁ : ∀ q ∈ Q, ∃ x ∈ S₁, H.Adj x q)
    (ha₂ : ∀ q ∈ Q, ∃ x ∈ S₂, H.Adj x q) :
    HasCliqueMinor H (3 + Q.card) := by
  let B : Fin 3 → Set W := fun i => if i.1 = 0 then S₀ else if i.1 = 1 then S₁ else S₂
  have hB0 : ∀ {i : Fin 3}, i.1 = 0 → B i = S₀ := by
    intro i h; dsimp only [B]; split_ifs; rfl
  have hB1 : ∀ {i : Fin 3}, i.1 = 1 → B i = S₁ := by
    intro i h; dsimp only [B]; split_ifs
    · omega
    · rfl
  have hB2 : ∀ {i : Fin 3}, i.1 = 2 → B i = S₂ := by
    intro i h; dsimp only [B]; split_ifs
    · omega
    · omega
    · rfl
  refine hasCliqueMinor_of_bags_and_clique B ?_ ?_ ?_ Q hQ_clique ?_ ?_
  · intro i
    have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hc with h | h | h
    · rw [hB0 h]; exact hconn₀
    · rw [hB1 h]; exact hconn₁
    · rw [hB2 h]; exact hconn₂
  · intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    change Disjoint (B i) (B j)
    have hi_c : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    have hj_c : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
    rcases hi_c with hi | hi | hi <;> rcases hj_c with hj | hj | hj
    · omega
    · rw [hB0 hi, hB1 hj]; exact hdisj₀₁
    · rw [hB0 hi, hB2 hj]; exact hdisj₀₂
    · rw [hB1 hi, hB0 hj]; exact hdisj₀₁.symm
    · omega
    · rw [hB1 hi, hB2 hj]; exact hdisj₁₂
    · rw [hB2 hi, hB0 hj]; exact hdisj₀₂.symm
    · rw [hB2 hi, hB1 hj]; exact hdisj₁₂.symm
    · omega
  · intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi_c : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    have hj_c : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
    rcases hi_c with hi | hi | hi <;> rcases hj_c with hj | hj | hj
    · omega
    · rw [hB0 hi, hB1 hj]; exact hadj₀₁
    · rw [hB0 hi, hB2 hj]; exact hadj₀₂
    · rw [hB1 hi, hB0 hj]; obtain ⟨x, hx, y, hy, h⟩ := hadj₀₁; exact ⟨y, hy, x, hx, h.symm⟩
    · omega
    · rw [hB1 hi, hB2 hj]; exact hadj₁₂
    · rw [hB2 hi, hB0 hj]; obtain ⟨x, hx, y, hy, h⟩ := hadj₀₂; exact ⟨y, hy, x, hx, h.symm⟩
    · rw [hB2 hi, hB1 hj]; obtain ⟨x, hx, y, hy, h⟩ := hadj₁₂; exact ⟨y, hy, x, hx, h.symm⟩
    · omega
  · intro i q hq
    have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hc with h | h | h
    · rw [hB0 h]; exact hd₀ q hq
    · rw [hB1 h]; exact hd₁ q hq
    · rw [hB2 h]; exact hd₂ q hq
  · intro i q hq
    have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hc with h | h | h
    · rw [hB0 h]; exact ha₀ q hq
    · rw [hB1 h]; exact ha₁ q hq
    · rw [hB2 h]; exact ha₂ q hq

/-- **Inner-Degree-3 Two-Disjoint-`K_4` Partition Theorem**: At any degree-`8` vertex `u` of an
`8`-minor-critical `K_7`-minor-free graph `G`, if a neighbor `v ∈ G.neighborFinset u` has
inner neighborhood degree `((G.neighborFinset u).filter (G.Adj v)).card = 3`, then
`K₁ = insert v ((G.neighborFinset u).filter (G.Adj v))` and `K₂ = G.neighborFinset u \ K₁`
form two vertex-disjoint `4`-cliques partitioning `G.neighborFinset u`. -/
theorem two_disjoint_four_cliques_of_three_common_neighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u v : V} (hdeg : G.degree u = 8) (hv : v ∈ G.neighborFinset u)
    (hcardM : ((G.neighborFinset u).filter (fun w => G.Adj v w)).card = 3) :
    let M := (G.neighborFinset u).filter (fun w => G.Adj v w)
    let K₁ := insert v M
    let K₂ := G.neighborFinset u \ K₁
    Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = G.neighborFinset u ∧
      G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ := by
  classical
  let N : Finset V := G.neighborFinset u
  let M : Finset V := N.filter (fun w => G.Adj v w)
  let K₁ : Finset V := insert v M
  let K₂ : Finset V := N \ K₁
  have hv_notM : v ∉ M := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hK₁_sub : K₁ ⊆ N := Finset.insert_subset_iff.mpr
    ⟨hv, fun _ hw => (Finset.mem_filter.mp hw).1⟩
  have hK₁_card : K₁.card = 4 := by
    rw [Finset.card_insert_of_notMem hv_notM, hcardM]
  have hdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr
    (fun _ hx₁ hx₂ => (Finset.mem_sdiff.mp hx₂).2 hx₁)
  have hunion : K₁ ∪ K₂ = N := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hK₁_sub
  have hK₂_card : K₂.card = 4 := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion] at h1
    have hN : N.card = G.degree u := rfl
    omega
  have hK₂_cl : G.IsClique (K₂ : Set V) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_sdiff.mp hx
    have hy' := Finset.mem_sdiff.mp hy
    have hxv : v ≠ x := fun h => hx'.2 (h ▸ Finset.mem_insert_self v M)
    have hyv : v ≠ y := fun h => hy'.2 (h ▸ Finset.mem_insert_self v M)
    have hnvx : ¬ G.Adj v x := fun h =>
      hx'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx'.1, h⟩))
    have hnvy : ¬ G.Adj v y := fun h =>
      hy'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy'.1, h⟩))
    rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hv hx'.1 hy'.1 hxv hyv hxy with
      h1 | h2 | h3
    · exact False.elim (hnvx h1)
    · exact False.elim (hnvy h2)
    · exact h3
  have hM_cl : G.IsClique (M : Set V) := by
    have hCaseB : ∀ {a b d : V}, a ∈ M → b ∈ M → d ∈ M →
        a ≠ b → a ≠ d → b ≠ d → ¬ G.Adj a b → ¬ G.Adj a d → False := by
      intro a b d haM hbM hdM hab had hbd hnab hnad
      have haN : a ∈ N := (Finset.mem_filter.mp haM).1
      have hbN : b ∈ N := (Finset.mem_filter.mp hbM).1
      have hdN : d ∈ N := (Finset.mem_filter.mp hdM).1
      have hva : G.Adj v a := (Finset.mem_filter.mp haM).2
      have hvb : G.Adj v b := (Finset.mem_filter.mp hbM).2
      have hvd : G.Adj v d := (Finset.mem_filter.mp hdM).2
      have hbd_adj : G.Adj b d := by
        rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hbN hdN hab had hbd with
          h1 | h2 | h3
        · exact False.elim (hnab h1)
        · exact False.elim (hnad h2)
        · exact h3
      have hex_w₀ : ∃ w₀ ∈ K₂, ¬ G.Adj a w₀ := by
        by_contra hall
        simp only [not_exists, not_and, Classical.not_not] at hall
        have ha_notK₂ : a ∉ K₂ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem haM)
        have hsub5 : insert a K₂ ⊆ N := Finset.insert_subset_iff.mpr
          ⟨haN, fun _ hw => (Finset.mem_sdiff.mp hw).1⟩
        have hcl5 : G.IsClique ((insert a K₂ : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hxa | hxK <;> rcases hy with hya | hyK
          · exact False.elim (hxy (hxa.trans hya.symm))
          · rw [hxa]; exact hall y hyK
          · rw [hya]; exact (hall x hxK).symm
          · exact hK₂_cl hxK hyK hxy
        have hcard5 : (insert a K₂).card = 5 := by
          rw [Finset.card_insert_of_notMem ha_notK₂, hK₂_card]
        exact no_five_clique_in_neighborhood hCrit hNo7 u hsub5 ⟨hcl5, hcard5⟩
      obtain ⟨w₀, hw₀K₂, hnaw₀⟩ := hex_w₀
      have hw₀N : w₀ ∈ N := (Finset.mem_sdiff.mp hw₀K₂).1
      have hw₀_notK₁ : w₀ ∉ K₁ := (Finset.mem_sdiff.mp hw₀K₂).2
      have hvw₀_ne : v ≠ w₀ := fun h => hw₀_notK₁ (h ▸ Finset.mem_insert_self v M)
      have hnvw₀ : ¬ G.Adj v w₀ := fun h =>
        hw₀_notK₁ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw₀N, h⟩))
      have haw₀_ne : a ≠ w₀ := fun h => hw₀_notK₁ (h ▸ Finset.mem_insert_of_mem haM)
      have hbw₀_ne : b ≠ w₀ := fun h => hw₀_notK₁ (h ▸ Finset.mem_insert_of_mem hbM)
      have hdw₀_ne : d ≠ w₀ := fun h => hw₀_notK₁ (h ▸ Finset.mem_insert_of_mem hdM)
      have hbw₀_adj : G.Adj b w₀ := by
        rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hbN hw₀N hab haw₀_ne hbw₀_ne with
          h1 | h2 | h3
        · exact False.elim (hnab h1)
        · exact False.elim (hnaw₀ h2)
        · exact h3
      let Z : Finset V := (N.erase v).erase w₀
      have haZ : a ∈ Z := Finset.mem_erase.mpr
        ⟨haw₀_ne, Finset.mem_erase.mpr ⟨hva.ne.symm, haN⟩⟩
      have hdZ : d ∈ Z := Finset.mem_erase.mpr
        ⟨hdw₀_ne, Finset.mem_erase.mpr ⟨hvd.ne.symm, hdN⟩⟩
      let π (z : V) : V :=
        if z = a then a else if z = d then d else if G.Adj a z then d else a
      have hπ_mem : ∀ z ∈ Z, π z ∈ Z := by
        intro z _; dsimp only [π]; split_ifs <;> assumption
      have hπa : π a = a := by simp [π]
      have hπd : π d = d := by simp [π, had.symm]
      have hπ_idem : ∀ z ∈ Z, π (π z) = π z := by
        intro z _
        have hcases : π z = a ∨ π z = d := by
          dsimp only [π]; split_ifs <;> simp
        rcases hcases with h | h <;> rw [h]
        · exact hπa
        · exact hπd
      let Hstar := kempeStarGraph G u v w₀ π
      let vN : N := ⟨v, hv⟩
      let aN : N := ⟨a, haN⟩
      let w₀N : N := ⟨w₀, hw₀N⟩
      let bN : N := ⟨b, hbN⟩
      let dN : N := ⟨d, hdN⟩
      have hva_star : Hstar.Adj vN aN := ⟨fun h => hva.ne (congrArg Subtype.val h), Or.inl hva⟩
      have hbw₀_star : Hstar.Adj w₀N bN :=
        ⟨fun h => hbw₀_ne.symm (congrArg Subtype.val h), Or.inl hbw₀_adj.symm⟩
      have hconn0 : (Hstar.induce ({vN, aN} : Set N)).Connected := by
        refine induce_connected_of_anchor (x₀ := vN) (Set.mem_insert vN _) ?_
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxv | hxa
        · rw [hxv]
        · rw [Set.mem_singleton_iff] at hxa; rw [hxa]
          exact .single ⟨hva_star, Set.mem_insert vN _, Set.mem_insert_of_mem vN rfl⟩
      have hconn1 : (Hstar.induce ({w₀N, bN} : Set N)).Connected := by
        refine induce_connected_of_anchor (x₀ := w₀N) (Set.mem_insert w₀N _) ?_
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hxw | hxb
        · rw [hxw]
        · rw [Set.mem_singleton_iff] at hxb; rw [hxb]
          exact .single ⟨hbw₀_star, Set.mem_insert w₀N _, Set.mem_insert_of_mem w₀N rfl⟩
      have hconn2 : (Hstar.induce ({dN} : Set N)).Connected := induce_connected_singleton Hstar dN
      have hMemK₁ : v ∈ K₁ ∧ a ∈ K₁ ∧ b ∈ K₁ ∧ d ∈ K₁ :=
        ⟨Finset.mem_insert_self v M, Finset.mem_insert_of_mem haM,
         Finset.mem_insert_of_mem hbM, Finset.mem_insert_of_mem hdM⟩
      have hdisj01 : Disjoint ({vN, aN} : Set N) ({w₀N, bN} : Set N) := by
        refine Set.disjoint_left.mpr (fun x hx0 hx1 => ?_)
        rcases Set.mem_insert_iff.mp hx0 with h0 | h0 <;>
          rcases Set.mem_insert_iff.mp hx1 with h1 | h1
        · exact hvw₀_ne (congrArg Subtype.val (h0.symm.trans h1))
        · rw [Set.mem_singleton_iff] at h1
          exact hvb.ne (congrArg Subtype.val (h0.symm.trans h1))
        · rw [Set.mem_singleton_iff] at h0
          exact haw₀_ne (congrArg Subtype.val (h0.symm.trans h1))
        · rw [Set.mem_singleton_iff] at h0 h1
          exact hab (congrArg Subtype.val (h0.symm.trans h1))
      have hdisj02 : Disjoint ({vN, aN} : Set N) ({dN} : Set N) := by
        refine Set.disjoint_singleton_right.mpr (fun hmem => ?_)
        rcases Set.mem_insert_iff.mp hmem with h0 | h0
        · exact hvd.ne (congrArg Subtype.val h0).symm
        · rw [Set.mem_singleton_iff] at h0
          exact had (congrArg Subtype.val h0).symm
      have hdisj12 : Disjoint ({w₀N, bN} : Set N) ({dN} : Set N) := by
        refine Set.disjoint_singleton_right.mpr (fun hmem => ?_)
        rcases Set.mem_insert_iff.mp hmem with h1 | h1
        · exact hdw₀_ne (congrArg Subtype.val h1)
        · rw [Set.mem_singleton_iff] at h1
          exact hbd (congrArg Subtype.val h1).symm
      have hadj01 : ∃ x ∈ ({vN, aN} : Set N), ∃ y ∈ ({w₀N, bN} : Set N), Hstar.Adj x y :=
        ⟨vN, Set.mem_insert vN _, bN, Set.mem_insert_of_mem w₀N rfl,
          ⟨fun h => hvb.ne (congrArg Subtype.val h), Or.inl hvb⟩⟩
      have hadj02 : ∃ x ∈ ({vN, aN} : Set N), ∃ y ∈ ({dN} : Set N), Hstar.Adj x y :=
        ⟨vN, Set.mem_insert vN _, dN, rfl,
          ⟨fun h => hvd.ne (congrArg Subtype.val h), Or.inl hvd⟩⟩
      have hadj12 : ∃ x ∈ ({w₀N, bN} : Set N), ∃ y ∈ ({dN} : Set N), Hstar.Adj x y :=
        ⟨bN, Set.mem_insert_of_mem w₀N rfl, dN, rfl,
          ⟨fun h => hbd (congrArg Subtype.val h), Or.inl hbd_adj⟩⟩
      let Q3 : Finset N := Finset.univ.filter (fun w : N => w.1 ∈ K₂.erase w₀)
      have hQ3_card : Q3.card = 3 := by
        have hbij : Q3.card = (K₂.erase w₀).card := by
          refine Finset.card_bij (fun (w : N) _ => w.1) ?_ ?_ ?_
          · intro w hw; exact (Finset.mem_filter.mp hw).2
          · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
          · intro x hx
            have hxN : x ∈ N := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).1
            exact ⟨⟨x, hxN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hw₀K₂, hK₂_card]
      have hQ3_cl : Hstar.IsClique (Q3 : Set N) := by
        intro x hx y hy hxy
        have hxK₂ : x.1 ∈ K₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).2).2
        have hyK₂ : y.1 ∈ K₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).2).2
        exact ⟨hxy, Or.inl (hK₂_cl hxK₂ hyK₂ (fun h => hxy (Subtype.ext h)))⟩
      have hd0 : ∀ q ∈ Q3, q ∉ ({vN, aN} : Set N) := by
        intro q hq hmem
        have hq_notK₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hq).2).2).2
        rcases Set.mem_insert_iff.mp hmem with h0 | h0
        · exact hq_notK₁ ((congrArg Subtype.val h0).symm ▸ hMemK₁.1)
        · rw [Set.mem_singleton_iff] at h0
          exact hq_notK₁ ((congrArg Subtype.val h0).symm ▸ hMemK₁.2.1)
      have hd1 : ∀ q ∈ Q3, q ∉ ({w₀N, bN} : Set N) := by
        intro q hq hmem
        have hq_er := (Finset.mem_filter.mp hq).2
        rcases Set.mem_insert_iff.mp hmem with h1 | h1
        · exact (Finset.mem_erase.mp hq_er).1 (congrArg Subtype.val h1)
        · rw [Set.mem_singleton_iff] at h1
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq_er).2).2
            ((congrArg Subtype.val h1).symm ▸ hMemK₁.2.2.1)
      have hd2 : ∀ q ∈ Q3, q ∉ ({dN} : Set N) := by
        intro q hq hmem
        rw [Set.mem_singleton_iff] at hmem
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hq).2).2).2
          ((congrArg Subtype.val hmem).symm ▸ hMemK₁.2.2.2)
      have ha0 : ∀ q ∈ Q3, ∃ x ∈ ({vN, aN} : Set N), Hstar.Adj x q := by
        intro q hq
        have hq_er := (Finset.mem_filter.mp hq).2
        have hq_ne_w₀ : q.1 ≠ w₀ := (Finset.mem_erase.mp hq_er).1
        have hq_notK₁ : q.1 ∉ K₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq_er).2).2
        have hq_ne_v : q.1 ≠ v := fun h => hq_notK₁ (h ▸ hMemK₁.1)
        have hq_ne_a : q.1 ≠ a := fun h => hq_notK₁ (h ▸ hMemK₁.2.1)
        have hq_ne_d : q.1 ≠ d := fun h => hq_notK₁ (h ▸ hMemK₁.2.2.2)
        have hqZ : q.1 ∈ Z := Finset.mem_erase.mpr ⟨hq_ne_w₀, Finset.mem_erase.mpr ⟨hq_ne_v, q.2⟩⟩
        refine ⟨aN, Set.mem_insert_of_mem vN rfl,
          ⟨fun h => hq_ne_a (congrArg Subtype.val h).symm, ?_⟩⟩
        by_cases hadj_aq : G.Adj a q.1
        · exact Or.inl hadj_aq
        · refine Or.inr (Or.inr ⟨hqZ, ?_⟩)
          change π q.1 = a
          dsimp only [π]; simp [hq_ne_a, hq_ne_d, hadj_aq]
      have ha1 : ∀ q ∈ Q3, ∃ x ∈ ({w₀N, bN} : Set N), Hstar.Adj x q := by
        intro q hq
        have hq_er := (Finset.mem_filter.mp hq).2
        have hq_ne_w₀ : q.1 ≠ w₀ := (Finset.mem_erase.mp hq_er).1
        have hqK₂ : q.1 ∈ K₂ := (Finset.mem_erase.mp hq_er).2
        exact ⟨w₀N, Set.mem_insert w₀N _,
          ⟨fun h => hq_ne_w₀ (congrArg Subtype.val h).symm,
           Or.inl (hK₂_cl hw₀K₂ hqK₂ hq_ne_w₀.symm)⟩⟩
      have ha2 : ∀ q ∈ Q3, ∃ x ∈ ({dN} : Set N), Hstar.Adj x q := by
        intro q hq
        have hq_er := (Finset.mem_filter.mp hq).2
        have hq_ne_w₀ : q.1 ≠ w₀ := (Finset.mem_erase.mp hq_er).1
        have hq_notK₁ : q.1 ∉ K₁ := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq_er).2).2
        have hq_ne_v : q.1 ≠ v := fun h => hq_notK₁ (h ▸ hMemK₁.1)
        have hq_ne_a : q.1 ≠ a := fun h => hq_notK₁ (h ▸ hMemK₁.2.1)
        have hq_ne_d : q.1 ≠ d := fun h => hq_notK₁ (h ▸ hMemK₁.2.2.2)
        have hqZ : q.1 ∈ Z := Finset.mem_erase.mpr ⟨hq_ne_w₀, Finset.mem_erase.mpr ⟨hq_ne_v, q.2⟩⟩
        refine ⟨dN, rfl, ⟨fun h => hq_ne_d (congrArg Subtype.val h).symm, ?_⟩⟩
        by_cases hadj_aq : G.Adj a q.1
        · refine Or.inr (Or.inr ⟨hqZ, ?_⟩)
          change π q.1 = d
          dsimp only [π]; simp [hq_ne_a, hq_ne_d, hadj_aq]
        · rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hdN q.2
            had hq_ne_a.symm hq_ne_d.symm with h1 | h2 | h3
          · exact False.elim (hnad h1)
          · exact False.elim (hadj_aq h2)
          · exact Or.inl h3
      have hMinor6 : HasCliqueMinor Hstar 6 := by
        have h := hasCliqueMinor_of_three_bags_and_clique ({vN, aN} : Set N) ({w₀N, bN} : Set N)
          ({dN} : Set N) hconn0 hconn1 hconn2 hdisj01 hdisj02 hdisj12
          hadj01 hadj02 hadj12 Q3 hQ3_cl hd0 hd1 hd2 ha0 ha1 ha2
        rwa [hQ3_card] at h
      exact hNo7 (hasCliqueMinor_seven_of_kempe_star_forest hCrit hdeg hv hw₀N
        hvw₀_ne hnvw₀ hπ_mem hπ_idem hMinor6)
    intro a haM b hbM hab
    by_contra hnab
    have hcard1 : ((M.erase a).erase b).card = 1 := by
      have hb_er : b ∈ M.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbM⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haM, hcardM]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard1
    have hd_er : d ∈ (M.erase a).erase b := hd_eq ▸ Finset.mem_singleton_self d
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_er).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).1
    have hdM : d ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).2
    by_cases had_adj : G.Adj a d
    · by_cases hbd_adj : G.Adj b d
      · have haN : a ∈ N := (Finset.mem_filter.mp haM).1
        have hbN : b ∈ N := (Finset.mem_filter.mp hbM).1
        have hdN : d ∈ N := (Finset.mem_filter.mp hdM).1
        have hva : G.Adj v a := (Finset.mem_filter.mp haM).2
        have hvb : G.Adj v b := (Finset.mem_filter.mp hbM).2
        have hvd : G.Adj v d := (Finset.mem_filter.mp hdM).2
        let Z : Finset V := (N.erase a).erase b
        have hvZ : v ∈ Z := Finset.mem_erase.mpr
          ⟨hvb.ne, Finset.mem_erase.mpr ⟨hva.ne, hv⟩⟩
        let π : V → V := fun _ => v
        have hπ_mem : ∀ z ∈ Z, π z ∈ Z := fun _ _ => hvZ
        have hπ_idem : ∀ z ∈ Z, π (π z) = π z := fun _ _ => rfl
        let Hstar := kempeStarGraph G u a b π
        let vN : N := ⟨v, hv⟩
        let aN : N := ⟨a, haN⟩
        let bN : N := ⟨b, hbN⟩
        let dN : N := ⟨d, hdN⟩
        have hda_star : Hstar.Adj dN aN := ⟨fun h => hda (congrArg Subtype.val h), Or.inl had_adj.symm⟩
        have hdb_star : Hstar.Adj dN bN := ⟨fun h => hdb (congrArg Subtype.val h), Or.inl hbd_adj.symm⟩
        have hconn0 : (Hstar.induce ({vN} : Set N)).Connected := induce_connected_singleton Hstar vN
        have hconn1 : (Hstar.induce ({dN, aN, bN} : Set N)).Connected := by
          refine induce_connected_of_anchor (x₀ := dN) (Set.mem_insert dN _) ?_
          intro x hx
          rcases Set.mem_insert_iff.mp hx with hxd | hx'
          · rw [hxd]
          · rcases Set.mem_insert_iff.mp hx' with hxa | hxb
            · rw [hxa]
              exact .single ⟨hda_star, Set.mem_insert dN _, Set.mem_insert_of_mem dN (Set.mem_insert aN _)⟩
            · rw [Set.mem_singleton_iff] at hxb; rw [hxb]
              exact .single ⟨hdb_star, Set.mem_insert dN _,
                Set.mem_insert_of_mem dN (Set.mem_insert_of_mem aN rfl)⟩
        have hdisj01 : Disjoint ({vN} : Set N) ({dN, aN, bN} : Set N) := by
          refine Set.disjoint_singleton_left.mpr (fun hmem => ?_)
          rcases Set.mem_insert_iff.mp hmem with h | h
          · exact hvd.ne (congrArg Subtype.val h)
          · rcases Set.mem_insert_iff.mp h with h | h
            · exact hva.ne (congrArg Subtype.val h)
            · rw [Set.mem_singleton_iff] at h
              exact hvb.ne (congrArg Subtype.val h)
        have hadj01 : ∃ x ∈ ({vN} : Set N), ∃ y ∈ ({dN, aN, bN} : Set N), Hstar.Adj x y :=
          ⟨vN, rfl, dN, Set.mem_insert dN _,
            ⟨fun h => hvd.ne (congrArg Subtype.val h), Or.inl hvd⟩⟩
        let Q4 : Finset N := Finset.univ.filter (fun w : N => w.1 ∈ K₂)
        have hQ4_card : Q4.card = 4 := by
          have hbij : Q4.card = K₂.card := by
            refine Finset.card_bij (fun (w : N) _ => w.1) ?_ ?_ ?_
            · intro w hw; exact (Finset.mem_filter.mp hw).2
            · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
            · intro x hx
              exact ⟨⟨x, (Finset.mem_sdiff.mp hx).1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
          rw [hbij, hK₂_card]
        have hQ4_cl : Hstar.IsClique (Q4 : Set N) := by
          intro x hx y hy hxy
          exact ⟨hxy, Or.inl (hK₂_cl (Finset.mem_filter.mp hx).2
            (Finset.mem_filter.mp hy).2 (fun h => hxy (Subtype.ext h)))⟩
        have hd0 : ∀ q ∈ Q4, q ∉ ({vN} : Set N) := by
          intro q hq hmem
          rw [Set.mem_singleton_iff] at hmem
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).2
            ((congrArg Subtype.val hmem).symm ▸ Finset.mem_insert_self v M)
        have hd1 : ∀ q ∈ Q4, q ∉ ({dN, aN, bN} : Set N) := by
          intro q hq hmem
          have hq_notK₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).2
          rcases Set.mem_insert_iff.mp hmem with h | h
          · exact hq_notK₁ ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_of_mem hdM)
          · rcases Set.mem_insert_iff.mp h with h | h
            · exact hq_notK₁ ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_of_mem haM)
            · rw [Set.mem_singleton_iff] at h
              exact hq_notK₁ ((congrArg Subtype.val h).symm ▸ Finset.mem_insert_of_mem hbM)
        have ha0 : ∀ q ∈ Q4, ∃ x ∈ ({vN} : Set N), Hstar.Adj x q := by
          intro q hq
          have hq_notK₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).2
          have hq_ne_v : q.1 ≠ v := fun h => hq_notK₁ (h ▸ Finset.mem_insert_self v M)
          have hq_ne_a : q.1 ≠ a := fun h => hq_notK₁ (h ▸ Finset.mem_insert_of_mem haM)
          have hq_ne_b : q.1 ≠ b := fun h => hq_notK₁ (h ▸ Finset.mem_insert_of_mem hbM)
          have hqZ : q.1 ∈ Z := Finset.mem_erase.mpr ⟨hq_ne_b, Finset.mem_erase.mpr ⟨hq_ne_a, q.2⟩⟩
          exact ⟨vN, rfl, ⟨fun h => hq_ne_v (congrArg Subtype.val h).symm,
            Or.inr (Or.inr ⟨hqZ, rfl⟩)⟩⟩
        have ha1 : ∀ q ∈ Q4, ∃ x ∈ ({dN, aN, bN} : Set N), Hstar.Adj x q := by
          intro q hq
          have hq_notK₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).2).2
          have hq_ne_a : q.1 ≠ a := fun h => hq_notK₁ (h ▸ Finset.mem_insert_of_mem haM)
          have hq_ne_b : q.1 ≠ b := fun h => hq_notK₁ (h ▸ Finset.mem_insert_of_mem hbM)
          rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hbN q.2
              hab hq_ne_a.symm hq_ne_b.symm with h1 | h2 | h3
          · exact False.elim (hnab h1)
          · exact ⟨aN, Set.mem_insert_of_mem dN (Set.mem_insert aN _),
              ⟨fun h => hq_ne_a (congrArg Subtype.val h).symm, Or.inl h2⟩⟩
          · exact ⟨bN, Set.mem_insert_of_mem dN (Set.mem_insert_of_mem aN rfl),
              ⟨fun h => hq_ne_b (congrArg Subtype.val h).symm, Or.inl h3⟩⟩
        have hMinor6 : HasCliqueMinor Hstar 6 := by
          have h := hasCliqueMinor_of_two_bags_and_clique ({vN} : Set N) ({dN, aN, bN} : Set N)
            hconn0 hconn1 hdisj01 hadj01 Q4 hQ4_cl hd0 hd1 ha0 ha1
          rwa [hQ4_card] at h
        exact hNo7 (hasCliqueMinor_seven_of_kempe_star_forest hCrit hdeg haN hbN
          hab hnab hπ_mem hπ_idem hMinor6)
      · exact False.elim (hCaseB hbM haM hdM hab.symm hdb.symm hda.symm
          (fun h => hnab h.symm) hbd_adj)
    · exact False.elim (hCaseB haM hbM hdM hab hda.symm hdb.symm hnab had_adj)
  have hK₁_cl : G.IsClique (K₁ : Set V) := by
    intro x hx y hy hxy
    simp only [K₁, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with hxv | hxM <;> rcases hy with hyv | hyM
    · exact False.elim (hxy (hxv.trans hyv.symm))
    · rw [hxv]; exact (Finset.mem_filter.mp hyM).2
    · rw [hyv]; exact (Finset.mem_filter.mp hxM).2.symm
    · exact hM_cl hxM hyM hxy
  exact ⟨hdisj, hunion, ⟨hK₁_cl, hK₁_card⟩, ⟨hK₂_cl, hK₂_card⟩⟩

/-- **Mader-Free Four-Clique Upgrade Theorem**: At any degree-`8` vertex `u` of an
`8`-minor-critical `K_7`-minor-free graph `G`, if `G.neighborFinset u` contains at least one
`4`-clique `W`, then `G.neighborFinset u` partitions into **two vertex-disjoint `4`-cliques**
`K₁` and `K₂` (and hence `u` lies in two `5`-cliques `insert u K₁` and `insert u K₂` meeting
only at `u`), proved completely without Mader's `7`-connectivity theorem. -/
theorem two_disjoint_four_cliques_of_four_clique_of_degree_eight
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u : V} (hdeg : G.degree u = 8)
    {W : Finset V} (hW_sub : W ⊆ G.neighborFinset u) (hW : G.IsNClique 4 W) :
    ∃ K₁ K₂ : Finset V,
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = G.neighborFinset u ∧
      G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ := by
  classical
  let N : Finset V := G.neighborFinset u
  let J : Finset V := N \ W
  have hWJ_disj : Disjoint W J := Finset.disjoint_left.mpr
    (fun _ hxW hxJ => (Finset.mem_sdiff.mp hxJ).2 hxW)
  have hWJ_union : W ∪ J = N := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hW_sub
  have hJ_card : J.card = 4 := by
    have h1 := Finset.card_union_of_disjoint hWJ_disj
    rw [hWJ_union, hW.card_eq] at h1
    have hN : N.card = G.degree u := rfl
    omega
  by_cases hJ_cl : G.IsClique (J : Set V)
  · exact ⟨W, J, hWJ_disj, hWJ_union, hW, ⟨hJ_cl, hJ_card⟩⟩
  · have hno_p3 : ∀ {x y z r : V},
        x ∈ J → y ∈ J → z ∈ J → r ∈ J →
        x ≠ y → x ≠ z → y ≠ z → r ≠ x → r ≠ y → r ≠ z →
        G.Adj y x → G.Adj y z → ¬ G.Adj x z → False := by
      intro x y z r hxJ hyJ hzJ hrJ hxy hxz hyz hrx hry hrz hyx_adj hyz_adj hnxz
      have hxN : x ∈ N := (Finset.mem_sdiff.mp hxJ).1
      have hyN : y ∈ N := (Finset.mem_sdiff.mp hyJ).1
      have hzN : z ∈ N := (Finset.mem_sdiff.mp hzJ).1
      have hrN : r ∈ N := (Finset.mem_sdiff.mp hrJ).1
      let Z : Finset V := (N.erase x).erase z
      have hrZ : r ∈ Z := Finset.mem_erase.mpr ⟨hrz, Finset.mem_erase.mpr ⟨hrx, hrN⟩⟩
      let π : V → V := fun _ => r
      have hπ_mem : ∀ w ∈ Z, π w ∈ Z := fun _ _ => hrZ
      have hπ_idem : ∀ w ∈ Z, π (π w) = π w := fun _ _ => rfl
      let Hstar := kempeStarGraph G u x z π
      let rN : N := ⟨r, hrN⟩
      let xN : N := ⟨x, hxN⟩
      let yN : N := ⟨y, hyN⟩
      let zN : N := ⟨z, hzN⟩
      have hyx_star : Hstar.Adj yN xN := ⟨fun h => hxy.symm (congrArg Subtype.val h), Or.inl hyx_adj⟩
      have hyz_star : Hstar.Adj yN zN := ⟨fun h => hyz (congrArg Subtype.val h), Or.inl hyz_adj⟩
      have hconn0 : (Hstar.induce ({rN} : Set N)).Connected := induce_connected_singleton Hstar rN
      have hconn1 : (Hstar.induce ({yN, xN, zN} : Set N)).Connected := by
        refine induce_connected_of_anchor (x₀ := yN) (Set.mem_insert yN _) ?_
        intro q hq
        rcases Set.mem_insert_iff.mp hq with hqy | hq'
        · rw [hqy]
        · rcases Set.mem_insert_iff.mp hq' with hqx | hqz
          · rw [hqx]
            exact .single ⟨hyx_star, Set.mem_insert yN _, Set.mem_insert_of_mem yN (Set.mem_insert xN _)⟩
          · rw [Set.mem_singleton_iff] at hqz; rw [hqz]
            exact .single ⟨hyz_star, Set.mem_insert yN _,
              Set.mem_insert_of_mem yN (Set.mem_insert_of_mem xN rfl)⟩
      have hdisj01 : Disjoint ({rN} : Set N) ({yN, xN, zN} : Set N) := by
        refine Set.disjoint_singleton_left.mpr (fun hmem => ?_)
        rcases Set.mem_insert_iff.mp hmem with h | h
        · exact hry (congrArg Subtype.val h)
        · rcases Set.mem_insert_iff.mp h with h | h
          · exact hrx (congrArg Subtype.val h)
          · rw [Set.mem_singleton_iff] at h
            exact hrz (congrArg Subtype.val h)
      have hadj01 : ∃ p ∈ ({rN} : Set N), ∃ q ∈ ({yN, xN, zN} : Set N), Hstar.Adj p q := by
        rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hxN hzN hrN
          hxz hrx.symm hrz.symm with h1 | h2 | h3
        · exact False.elim (hnxz h1)
        · exact ⟨rN, rfl, xN, Set.mem_insert_of_mem yN (Set.mem_insert xN _),
            ⟨fun h => hrx (congrArg Subtype.val h), Or.inl h2.symm⟩⟩
        · exact ⟨rN, rfl, zN, Set.mem_insert_of_mem yN (Set.mem_insert_of_mem xN rfl),
            ⟨fun h => hrz (congrArg Subtype.val h), Or.inl h3.symm⟩⟩
      let Q4 : Finset N := Finset.univ.filter (fun w : N => w.1 ∈ W)
      have hQ4_card : Q4.card = 4 := by
        have hbij : Q4.card = W.card := by
          refine Finset.card_bij (fun (w : N) _ => w.1) ?_ ?_ ?_
          · intro w hw; exact (Finset.mem_filter.mp hw).2
          · intro w₁ _ w₂ _ hEq; exact Subtype.ext hEq
          · intro w hw
            exact ⟨⟨w, hW_sub hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        rw [hbij, hW.card_eq]
      have hQ4_cl : Hstar.IsClique (Q4 : Set N) := by
        intro p hp q hq hpq
        exact ⟨hpq, Or.inl (hW.isClique (Finset.mem_filter.mp hp).2
          (Finset.mem_filter.mp hq).2 (fun h => hpq (Subtype.ext h)))⟩
      have hd0 : ∀ q ∈ Q4, q ∉ ({rN} : Set N) := by
        intro q hq hmem
        have hqW : q.1 ∈ W := (Finset.mem_filter.mp hq).2
        rw [Set.mem_singleton_iff] at hmem
        have hEq : q.1 = r := congrArg Subtype.val hmem
        rw [hEq] at hqW
        exact (Finset.mem_sdiff.mp hrJ).2 hqW
      have hd1 : ∀ q ∈ Q4, q ∉ ({yN, xN, zN} : Set N) := by
        intro q hq hmem
        have hqW : q.1 ∈ W := (Finset.mem_filter.mp hq).2
        rcases Set.mem_insert_iff.mp hmem with h | h
        · have hEq : q.1 = y := congrArg Subtype.val h
          rw [hEq] at hqW; exact (Finset.mem_sdiff.mp hyJ).2 hqW
        · rcases Set.mem_insert_iff.mp h with h | h
          · have hEq : q.1 = x := congrArg Subtype.val h
            rw [hEq] at hqW; exact (Finset.mem_sdiff.mp hxJ).2 hqW
          · rw [Set.mem_singleton_iff] at h
            have hEq : q.1 = z := congrArg Subtype.val h
            rw [hEq] at hqW; exact (Finset.mem_sdiff.mp hzJ).2 hqW
      have ha0 : ∀ q ∈ Q4, ∃ p ∈ ({rN} : Set N), Hstar.Adj p q := by
        intro q hq
        have hqW : q.1 ∈ W := (Finset.mem_filter.mp hq).2
        have hq_ne_r : q.1 ≠ r := fun h => (Finset.mem_sdiff.mp hrJ).2 (h ▸ hqW)
        have hq_ne_x : q.1 ≠ x := fun h => (Finset.mem_sdiff.mp hxJ).2 (h ▸ hqW)
        have hq_ne_z : q.1 ≠ z := fun h => (Finset.mem_sdiff.mp hzJ).2 (h ▸ hqW)
        have hqZ : q.1 ∈ Z := Finset.mem_erase.mpr ⟨hq_ne_z, Finset.mem_erase.mpr ⟨hq_ne_x, q.2⟩⟩
        exact ⟨rN, rfl, ⟨fun h => hq_ne_r (congrArg Subtype.val h).symm,
          Or.inr (Or.inr ⟨hqZ, rfl⟩)⟩⟩
      have ha1 : ∀ q ∈ Q4, ∃ p ∈ ({yN, xN, zN} : Set N), Hstar.Adj p q := by
        intro q hq
        have hqW : q.1 ∈ W := (Finset.mem_filter.mp hq).2
        have hq_ne_x : q.1 ≠ x := fun h => (Finset.mem_sdiff.mp hxJ).2 (h ▸ hqW)
        have hq_ne_z : q.1 ≠ z := fun h => (Finset.mem_sdiff.mp hzJ).2 (h ▸ hqW)
        rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hxN hzN q.2
          hxz hq_ne_x.symm hq_ne_z.symm with h1 | h2 | h3
        · exact False.elim (hnxz h1)
        · exact ⟨xN, Set.mem_insert_of_mem yN (Set.mem_insert xN _),
            ⟨fun h => hq_ne_x (congrArg Subtype.val h).symm, Or.inl h2⟩⟩
        · exact ⟨zN, Set.mem_insert_of_mem yN (Set.mem_insert_of_mem xN rfl),
            ⟨fun h => hq_ne_z (congrArg Subtype.val h).symm, Or.inl h3⟩⟩
      have hMinor6 : HasCliqueMinor Hstar 6 := by
        have h := hasCliqueMinor_of_two_bags_and_clique ({rN} : Set N) ({yN, xN, zN} : Set N)
          hconn0 hconn1 hdisj01 hadj01 Q4 hQ4_cl hd0 hd1 ha0 ha1
        rwa [hQ4_card] at h
      exact hNo7 (hasCliqueMinor_seven_of_kempe_star_forest hCrit hdeg hxN hzN
        hxz hnxz hπ_mem hπ_idem hMinor6)
    have hex_nonedge : ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hall
      apply hJ_cl
      intro x hx y hy hxy
      by_contra hnxy
      exact hall ⟨x, hx, y, hy, hxy, hnxy⟩
    obtain ⟨a, haJ, b, hbJ, hab, hnab⟩ := hex_nonedge
    have hJ'_card : ((J.erase a).erase b).card = 2 := by
      have hb_er : b ∈ J.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbJ⟩
      rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haJ, hJ_card]
    obtain ⟨c, d, hcd, hJ'_eq⟩ := Finset.card_eq_two.mp hJ'_card
    have hc_er : c ∈ (J.erase a).erase b := hJ'_eq ▸ Finset.mem_insert_self c {d}
    have hd_er : d ∈ (J.erase a).erase b :=
      hJ'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
    have hcJ : c ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).2
    have hdb : d ≠ b := (Finset.mem_erase.mp hd_er).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).1
    have hdJ : d ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_er).2).2
    have hJ_mem : ∀ w ∈ J, w = a ∨ w = b ∨ w = c ∨ w = d := by
      intro w hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      · by_cases hwb : w = b
        · exact Or.inr (Or.inl hwb)
        · have hw' : w ∈ (J.erase a).erase b :=
            Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwa, hw⟩⟩
          rw [hJ'_eq, Finset.mem_insert, Finset.mem_singleton] at hw'
          exact Or.inr (Or.inr hw')
    have hisolated_in_J : ∀ s ∈ J, (∀ t ∈ J, t ≠ s → ¬ G.Adj s t) →
        ∃ K₁ K₂ : Finset V,
          Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = N ∧ G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ := by
      intro s hsJ hiso
      have hsN : s ∈ N := (Finset.mem_sdiff.mp hsJ).1
      have hge3 := three_le_common_neighbors_of_degree_eight hCrit hNo7 hdeg hsN
      have hsub_W : N.filter (fun w => G.Adj s w) ⊆ W := by
        intro w hw
        obtain ⟨hwN, hadj⟩ := Finset.mem_filter.mp hw
        by_contra hw_notW
        have hwJ : w ∈ J := Finset.mem_sdiff.mpr ⟨hwN, hw_notW⟩
        exact hiso w hwJ hadj.ne.symm hadj
      have hlt4 : (N.filter (fun w => G.Adj s w)).card < 4 := by
        by_contra hge4
        have hEqW : N.filter (fun w => G.Adj s w) = W :=
          Finset.eq_of_subset_of_card_le hsub_W (by rw [hW.card_eq]; omega)
        have hs_notW : s ∉ W := (Finset.mem_sdiff.mp hsJ).2
        have hcl5 : G.IsClique ((insert s W : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hxs | hxW <;> rcases hy with hys | hyW
          · exact False.elim (hxy (hxs.trans hys.symm))
          · rw [hxs]; rw [← hEqW] at hyW; exact (Finset.mem_filter.mp hyW).2
          · rw [hys]; rw [← hEqW] at hxW; exact (Finset.mem_filter.mp hxW).2.symm
          · exact hW.isClique hxW hyW hxy
        have hcard5 : (insert s W).card = 5 := by
          rw [Finset.card_insert_of_notMem hs_notW, hW.card_eq]
        exact no_five_clique_in_neighborhood hCrit hNo7 u
          (Finset.insert_subset_iff.mpr ⟨hsN, hW_sub⟩) ⟨hcl5, hcard5⟩
      change 3 ≤ (N.filter (fun w => G.Adj s w)).card at hge3
      have hEq3 : (N.filter (fun w => G.Adj s w)).card = 3 := by omega
      have hres := two_disjoint_four_cliques_of_three_common_neighbors hCrit hNo7 hdeg hsN hEq3
      exact ⟨_, _, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩
    have hk2_k2 : ∀ {p₁ p₂ q₁ q₂ : V},
        p₁ ∈ J → p₂ ∈ J → q₁ ∈ J → q₂ ∈ J →
        G.Adj p₁ p₂ → G.Adj q₁ q₂ →
        ¬ G.Adj p₁ q₁ → ¬ G.Adj p₁ q₂ → ¬ G.Adj p₂ q₁ → ¬ G.Adj p₂ q₂ →
        (∀ w ∈ J, w = p₁ ∨ w = p₂ ∨ w = q₁ ∨ w = q₂) →
        ∃ K₁ K₂ : Finset V,
          Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = N ∧ G.IsNClique 4 K₁ ∧ G.IsNClique 4 K₂ := by
      intro p₁ p₂ q₁ q₂ hp₁J hp₂J hq₁J hq₂J hp_adj hq_adj hnp₁q₁ hnp₁q₂ hnp₂q₁ hnp₂q₂ hJ_cov
      have hp₁N : p₁ ∈ N := (Finset.mem_sdiff.mp hp₁J).1
      have hp₂N : p₂ ∈ N := (Finset.mem_sdiff.mp hp₂J).1
      have hq₁N : q₁ ∈ N := (Finset.mem_sdiff.mp hq₁J).1
      have hq₂N : q₂ ∈ N := (Finset.mem_sdiff.mp hq₂J).1
      have hp₁_ne_q₁ : p₁ ≠ q₁ := fun h => by rw [h] at hp_adj; exact hnp₂q₁ hp_adj.symm
      have hp₁_ne_q₂ : p₁ ≠ q₂ := fun h => by rw [h] at hp_adj; exact hnp₂q₂ hp_adj.symm
      have hp₂_ne_q₁ : p₂ ≠ q₁ := fun h => by rw [h] at hp_adj; exact hnp₁q₁ hp_adj
      have hp₂_ne_q₂ : p₂ ≠ q₂ := fun h => by rw [h] at hp_adj; exact hnp₁q₂ hp_adj
      let SA : Finset V := W.filter (fun w => ¬ (G.Adj w p₁ ∧ G.Adj w p₂))
      let SB : Finset V := W.filter (fun w => ¬ (G.Adj w q₁ ∧ G.Adj w q₂))
      have hSA_complete_q : ∀ w ∈ SA, G.Adj w q₁ ∧ G.Adj w q₂ := by
        intro w hw
        obtain ⟨hwW, hnotp⟩ := Finset.mem_filter.mp hw
        have hwN : w ∈ N := hW_sub hwW
        have hne_wp₁ : w ≠ p₁ := fun h => (Finset.mem_sdiff.mp hp₁J).2 (h ▸ hwW)
        have hne_wp₂ : w ≠ p₂ := fun h => (Finset.mem_sdiff.mp hp₂J).2 (h ▸ hwW)
        have hne_wq₁ : w ≠ q₁ := fun h => (Finset.mem_sdiff.mp hq₁J).2 (h ▸ hwW)
        have hne_wq₂ : w ≠ q₂ := fun h => (Finset.mem_sdiff.mp hq₂J).2 (h ▸ hwW)
        by_cases hwp₁ : G.Adj w p₁
        · have hnwp₂ : ¬ G.Adj w p₂ := fun h => hnotp ⟨hwp₁, h⟩
          have h1 : G.Adj w q₁ := by
            rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hwN hp₂N hq₁N
              hne_wp₂ hne_wq₁ hp₂_ne_q₁ with h | h | h
            · exact False.elim (hnwp₂ h)
            · exact h
            · exact False.elim (hnp₂q₁ h)
          have h2 : G.Adj w q₂ := by
            rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hwN hp₂N hq₂N
              hne_wp₂ hne_wq₂ hp₂_ne_q₂ with h | h | h
            · exact False.elim (hnwp₂ h)
            · exact h
            · exact False.elim (hnp₂q₂ h)
          exact ⟨h1, h2⟩
        · have h1 : G.Adj w q₁ := by
            rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hwN hp₁N hq₁N
              hne_wp₁ hne_wq₁ hp₁_ne_q₁ with h | h | h
            · exact False.elim (hwp₁ h)
            · exact h
            · exact False.elim (hnp₁q₁ h)
          have h2 : G.Adj w q₂ := by
            rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg hwN hp₁N hq₂N
              hne_wp₁ hne_wq₂ hp₁_ne_q₂ with h | h | h
            · exact False.elim (hwp₁ h)
            · exact h
            · exact False.elim (hnp₁q₂ h)
          exact ⟨h1, h2⟩
      have hSAB_disj : Disjoint SA SB := Finset.disjoint_left.mpr
        (fun w hwA hwB => (Finset.mem_filter.mp hwB).2 (hSA_complete_q w hwA))
      have hCA_le2 : (W.filter (fun w => G.Adj w p₁ ∧ G.Adj w p₂)).card ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ (W.filter (fun w => G.Adj w p₁ ∧ G.Adj w p₂)).card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3
        have hp₁_notT : p₁ ∉ T := fun h =>
          (Finset.mem_sdiff.mp hp₁J).2 (Finset.mem_filter.mp (hT_sub h)).1
        have hp₂_notT : p₂ ∉ insert p₁ T := by
          rw [Finset.mem_insert]
          rintro (hEq | h)
          · exact hp_adj.ne hEq.symm
          · exact (Finset.mem_sdiff.mp hp₂J).2 (Finset.mem_filter.mp (hT_sub h)).1
        let K5 : Finset V := insert p₂ (insert p₁ T)
        have hK5_card : K5.card = 5 := by
          rw [Finset.card_insert_of_notMem hp₂_notT, Finset.card_insert_of_notMem hp₁_notT, hT_card]
        have hK5_sub : K5 ⊆ N := Finset.insert_subset_iff.mpr ⟨hp₂N,
          Finset.insert_subset_iff.mpr ⟨hp₁N,
            fun w hw => hW_sub (Finset.mem_filter.mp (hT_sub hw)).1⟩⟩
        have hK5_cl : G.IsClique (K5 : Set V) := by
          intro x hx y hy hxy
          simp only [K5, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hxp₂ | hxp₁ | hxT <;> rcases hy with hyp₂ | hyp₁ | hyT
          · exact False.elim (hxy (hxp₂.trans hyp₂.symm))
          · rw [hxp₂, hyp₁]; exact hp_adj.symm
          · rw [hxp₂]; exact (Finset.mem_filter.mp (hT_sub hyT)).2.2.symm
          · rw [hxp₁, hyp₂]; exact hp_adj
          · exact False.elim (hxy (hxp₁.trans hyp₁.symm))
          · rw [hxp₁]; exact (Finset.mem_filter.mp (hT_sub hyT)).2.1.symm
          · rw [hyp₂]; exact (Finset.mem_filter.mp (hT_sub hxT)).2.2
          · rw [hyp₁]; exact (Finset.mem_filter.mp (hT_sub hxT)).2.1
          · exact hW.isClique (Finset.mem_filter.mp (hT_sub hxT)).1
              (Finset.mem_filter.mp (hT_sub hyT)).1 hxy
        exact no_five_clique_in_neighborhood hCrit hNo7 u hK5_sub ⟨hK5_cl, hK5_card⟩
      have hCB_le2 : (W.filter (fun w => G.Adj w q₁ ∧ G.Adj w q₂)).card ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ (W.filter (fun w => G.Adj w q₁ ∧ G.Adj w q₂)).card := by omega
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq h3
        have hq₁_notT : q₁ ∉ T := fun h =>
          (Finset.mem_sdiff.mp hq₁J).2 (Finset.mem_filter.mp (hT_sub h)).1
        have hq₂_notT : q₂ ∉ insert q₁ T := by
          rw [Finset.mem_insert]
          rintro (hEq | h)
          · exact hq_adj.ne hEq.symm
          · exact (Finset.mem_sdiff.mp hq₂J).2 (Finset.mem_filter.mp (hT_sub h)).1
        let K5 : Finset V := insert q₂ (insert q₁ T)
        have hK5_card : K5.card = 5 := by
          rw [Finset.card_insert_of_notMem hq₂_notT, Finset.card_insert_of_notMem hq₁_notT, hT_card]
        have hK5_sub : K5 ⊆ N := Finset.insert_subset_iff.mpr ⟨hq₂N,
          Finset.insert_subset_iff.mpr ⟨hq₁N,
            fun w hw => hW_sub (Finset.mem_filter.mp (hT_sub hw)).1⟩⟩
        have hK5_cl : G.IsClique (K5 : Set V) := by
          intro x hx y hy hxy
          simp only [K5, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with hxq₂ | hxq₁ | hxT <;> rcases hy with hyq₂ | hyq₁ | hyT
          · exact False.elim (hxy (hxq₂.trans hyq₂.symm))
          · rw [hxq₂, hyq₁]; exact hq_adj.symm
          · rw [hxq₂]; exact (Finset.mem_filter.mp (hT_sub hyT)).2.2.symm
          · rw [hxq₁, hyq₂]; exact hq_adj
          · exact False.elim (hxy (hxq₁.trans hyq₁.symm))
          · rw [hxq₁]; exact (Finset.mem_filter.mp (hT_sub hyT)).2.1.symm
          · rw [hyq₂]; exact (Finset.mem_filter.mp (hT_sub hxT)).2.2
          · rw [hyq₁]; exact (Finset.mem_filter.mp (hT_sub hxT)).2.1
          · exact hW.isClique (Finset.mem_filter.mp (hT_sub hxT)).1
              (Finset.mem_filter.mp (hT_sub hyT)).1 hxy
        exact no_five_clique_in_neighborhood hCrit hNo7 u hK5_sub ⟨hK5_cl, hK5_card⟩
      have hSA_ge2 : 2 ≤ SA.card := by
        let CA := W.filter (fun w => G.Adj w p₁ ∧ G.Adj w p₂)
        have hdisjA : Disjoint SA CA := Finset.disjoint_left.mpr
          (fun w hw1 hw2 => (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2)
        have hunA : SA ∪ CA = W := by
          ext w; simp only [SA, CA, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          · intro hw; by_cases hp : G.Adj w p₁ ∧ G.Adj w p₂
            · exact Or.inr ⟨hw, hp⟩
            · exact Or.inl ⟨hw, hp⟩
        have h1 := Finset.card_union_of_disjoint hdisjA
        rw [hunA, hW.card_eq] at h1
        have hCA_le : CA.card ≤ 2 := hCA_le2
        change 4 = SA.card + CA.card at h1; omega
      have hSB_ge2 : 2 ≤ SB.card := by
        let CB := W.filter (fun w => G.Adj w q₁ ∧ G.Adj w q₂)
        have hdisjB : Disjoint SB CB := Finset.disjoint_left.mpr
          (fun w hw1 hw2 => (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2)
        have hunB : SB ∪ CB = W := by
          ext w; simp only [SB, CB, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          · intro hw; by_cases hq : G.Adj w q₁ ∧ G.Adj w q₂
            · exact Or.inr ⟨hw, hq⟩
            · exact Or.inl ⟨hw, hq⟩
        have h1 := Finset.card_union_of_disjoint hdisjB
        rw [hunB, hW.card_eq] at h1
        have hCB_le : CB.card ≤ 2 := hCB_le2
        change 4 = SB.card + CB.card at h1; omega
      have hSAB_sub : SA ∪ SB ⊆ W := Finset.union_subset
        (fun _ hw => (Finset.mem_filter.mp hw).1)
        (fun _ hw => (Finset.mem_filter.mp hw).1)
      have hSAB_le4 : (SA ∪ SB).card ≤ 4 := by
        have := Finset.card_le_card hSAB_sub; rwa [hW.card_eq] at this
      have hSAB_card := Finset.card_union_of_disjoint hSAB_disj
      have hSA_card : SA.card = 2 := by omega
      have hSB_card : SB.card = 2 := by omega
      have hSAB_eq_W : SA ∪ SB = W :=
        Finset.eq_of_subset_of_card_le hSAB_sub (by rw [hW.card_eq]; omega)
      have hSB_complete_p : ∀ w ∈ SB, G.Adj w p₁ ∧ G.Adj w p₂ := by
        intro w hwB
        have hwW : w ∈ W := (Finset.mem_filter.mp hwB).1
        have hw_notA : w ∉ SA := Finset.disjoint_right.mp hSAB_disj hwB
        by_contra hnotp
        exact hw_notA (Finset.mem_filter.mpr ⟨hwW, hnotp⟩)
      let K₁ : Finset V := insert p₂ (insert p₁ SB)
      let K₂ : Finset V := insert q₂ (insert q₁ SA)
      have hp₁_notSB : p₁ ∉ SB := fun h => (Finset.mem_sdiff.mp hp₁J).2 (Finset.mem_filter.mp h).1
      have hp₂_not1 : p₂ ∉ insert p₁ SB := by
        rw [Finset.mem_insert]; rintro (hEq | h)
        · exact hp_adj.ne hEq.symm
        · exact (Finset.mem_sdiff.mp hp₂J).2 (Finset.mem_filter.mp h).1
      have hq₁_notSA : q₁ ∉ SA := fun h => (Finset.mem_sdiff.mp hq₁J).2 (Finset.mem_filter.mp h).1
      have hq₂_not1 : q₂ ∉ insert q₁ SA := by
        rw [Finset.mem_insert]; rintro (hEq | h)
        · exact hq_adj.ne hEq.symm
        · exact (Finset.mem_sdiff.mp hq₂J).2 (Finset.mem_filter.mp h).1
      have hK₁_card : K₁.card = 4 := by
        rw [Finset.card_insert_of_notMem hp₂_not1, Finset.card_insert_of_notMem hp₁_notSB, hSB_card]
      have hK₂_card : K₂.card = 4 := by
        rw [Finset.card_insert_of_notMem hq₂_not1, Finset.card_insert_of_notMem hq₁_notSA, hSA_card]
      have hK₁₂_disj : Disjoint K₁ K₂ := by
        refine Finset.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
        simp only [K₁, K₂, Finset.mem_insert] at hx₁ hx₂
        rcases hx₁ with hxp₂ | hxp₁ | hxSB <;> rcases hx₂ with hxq₂ | hxq₁ | hxSA
        · exact hp₂_ne_q₂ (hxp₂.symm.trans hxq₂)
        · exact hp₂_ne_q₁ (hxp₂.symm.trans hxq₁)
        · exact (Finset.mem_sdiff.mp hp₂J).2 (hxp₂ ▸ (Finset.mem_filter.mp hxSA).1)
        · exact hp₁_ne_q₂ (hxp₁.symm.trans hxq₂)
        · exact hp₁_ne_q₁ (hxp₁.symm.trans hxq₁)
        · exact (Finset.mem_sdiff.mp hp₁J).2 (hxp₁ ▸ (Finset.mem_filter.mp hxSA).1)
        · exact (Finset.mem_sdiff.mp hq₂J).2 (hxq₂ ▸ (Finset.mem_filter.mp hxSB).1)
        · exact (Finset.mem_sdiff.mp hq₁J).2 (hxq₁ ▸ (Finset.mem_filter.mp hxSB).1)
        · exact Finset.disjoint_left.mp hSAB_disj hxSA hxSB
      have hK₁₂_union : K₁ ∪ K₂ = N := by
        ext x
        simp only [K₁, K₂, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | rfl | hxB) | (rfl | rfl | hxA))
          · exact hp₂N
          · exact hp₁N
          · exact hW_sub (Finset.mem_filter.mp hxB).1
          · exact hq₂N
          · exact hq₁N
          · exact hW_sub (Finset.mem_filter.mp hxA).1
        · intro hxN
          by_cases hxW : x ∈ W
          · rw [← hSAB_eq_W, Finset.mem_union] at hxW
            rcases hxW with hxA | hxB
            · exact Or.inr (Or.inr (Or.inr hxA))
            · exact Or.inl (Or.inr (Or.inr hxB))
          · rcases hJ_cov x (Finset.mem_sdiff.mpr ⟨hxN, hxW⟩) with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl rfl)
      have hK₁_cl : G.IsClique (K₁ : Set V) := by
        intro x hx y hy hxy
        simp only [K₁, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with hxp₂ | hxp₁ | hxB <;> rcases hy with hyp₂ | hyp₁ | hyB
        · exact False.elim (hxy (hxp₂.trans hyp₂.symm))
        · rw [hxp₂, hyp₁]; exact hp_adj.symm
        · rw [hxp₂]; exact (hSB_complete_p y hyB).2.symm
        · rw [hxp₁, hyp₂]; exact hp_adj
        · exact False.elim (hxy (hxp₁.trans hyp₁.symm))
        · rw [hxp₁]; exact (hSB_complete_p y hyB).1.symm
        · rw [hyp₂]; exact (hSB_complete_p x hxB).2
        · rw [hyp₁]; exact (hSB_complete_p x hxB).1
        · exact hW.isClique (Finset.mem_filter.mp hxB).1 (Finset.mem_filter.mp hyB).1 hxy
      have hK₂_cl : G.IsClique (K₂ : Set V) := by
        intro x hx y hy hxy
        simp only [K₂, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with hxq₂ | hxq₁ | hxA <;> rcases hy with hyq₂ | hyq₁ | hyA
        · exact False.elim (hxy (hxq₂.trans hyq₂.symm))
        · rw [hxq₂, hyq₁]; exact hq_adj.symm
        · rw [hxq₂]; exact (hSA_complete_q y hyA).2.symm
        · rw [hxq₁, hyq₂]; exact hq_adj
        · exact False.elim (hxy (hxq₁.trans hyq₁.symm))
        · rw [hxq₁]; exact (hSA_complete_q y hyA).1.symm
        · rw [hyq₂]; exact (hSA_complete_q x hxA).2
        · rw [hyq₁]; exact (hSA_complete_q x hxA).1
        · exact hW.isClique (Finset.mem_filter.mp hxA).1 (Finset.mem_filter.mp hyA).1 hxy
      exact ⟨K₁, K₂, hK₁₂_disj, hK₁₂_union, ⟨hK₁_cl, hK₁_card⟩, ⟨hK₂_cl, hK₂_card⟩⟩
    have haN : a ∈ N := (Finset.mem_sdiff.mp haJ).1
    have hbN : b ∈ N := (Finset.mem_sdiff.mp hbJ).1
    have hcN : c ∈ N := (Finset.mem_sdiff.mp hcJ).1
    have hdN : d ∈ N := (Finset.mem_sdiff.mp hdJ).1
    have hca_or_cb : G.Adj c a ∨ G.Adj c b := by
      rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hbN hcN
        hab hca.symm hcb.symm with h1 | h2 | h3
      · exact False.elim (hnab h1)
      · exact Or.inl h2.symm
      · exact Or.inr h3.symm
    have hda_or_db : G.Adj d a ∨ G.Adj d b := by
      rcases adj_of_three_neighbors_of_degree_eight hCrit hdeg haN hbN hdN
        hab hda.symm hdb.symm with h1 | h2 | h3
      · exact False.elim (hnab h1)
      · exact Or.inl h2.symm
      · exact Or.inr h3.symm
    rcases hca_or_cb with hca_adj | hcb_adj <;> rcases hda_or_db with hda_adj | hdb_adj
    · have hncb : ¬ G.Adj c b := fun h =>
        hno_p3 haJ hcJ hbJ hdJ hca.symm hab hcb hda hcd.symm hdb hca_adj h hnab
      have hndb : ¬ G.Adj d b := fun h =>
        hno_p3 haJ hdJ hbJ hcJ hda.symm hab hdb hca hcd hcb hda_adj h hnab
      refine hisolated_in_J b hbJ (fun t htJ htb => ?_)
      rcases hJ_mem t htJ with hta | htb' | htc | htd
      · rw [hta]; exact fun h => hnab h.symm
      · exact False.elim (htb htb')
      · rw [htc]; exact fun h => hncb h.symm
      · rw [htd]; exact fun h => hndb h.symm
    · have hncb : ¬ G.Adj c b := fun h =>
        hno_p3 haJ hcJ hbJ hdJ hca.symm hab hcb hda hcd.symm hdb hca_adj h hnab
      have hnda : ¬ G.Adj d a := fun h =>
        hno_p3 haJ hdJ hbJ hcJ hda.symm hab hdb hca hcd hcb h hdb_adj hnab
      have hncd : ¬ G.Adj c d := fun h =>
        hno_p3 haJ hcJ hdJ hbJ hca.symm hda.symm hcd hab.symm hcb.symm hdb.symm
          hca_adj h (fun hEq => hnda hEq.symm)
      exact hk2_k2 haJ hcJ hbJ hdJ hca_adj.symm hdb_adj.symm hnab
        (fun h => hnda h.symm) hncb hncd
        (fun w hw => by
          rcases hJ_mem w hw with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr (Or.inr h4)))
    · have hnca : ¬ G.Adj c a := fun h =>
        hno_p3 haJ hcJ hbJ hdJ hca.symm hab hcb hda hcd.symm hdb h hcb_adj hnab
      have hndb : ¬ G.Adj d b := fun h =>
        hno_p3 haJ hdJ hbJ hcJ hda.symm hab hdb hca hcd hcb hda_adj h hnab
      have hndc : ¬ G.Adj d c := fun h =>
        hno_p3 haJ hdJ hcJ hbJ hda.symm hca.symm hcd.symm hab.symm hdb.symm hcb.symm
          hda_adj h (fun hEq => hnca hEq.symm)
      exact hk2_k2 haJ hdJ hbJ hcJ hda_adj.symm hcb_adj.symm hnab
        (fun h => hnca h.symm) hndb hndc
        (fun w hw => by
          rcases hJ_mem w hw with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact Or.inr (Or.inl h4))
    · have hnca : ¬ G.Adj c a := fun h =>
        hno_p3 haJ hcJ hbJ hdJ hca.symm hab hcb hda hcd.symm hdb h hcb_adj hnab
      have hnda : ¬ G.Adj d a := fun h =>
        hno_p3 haJ hdJ hbJ hcJ hda.symm hab hdb hca hcd hcb h hdb_adj hnab
      refine hisolated_in_J a haJ (fun t htJ hta => ?_)
      rcases hJ_mem t htJ with hta' | htb | htc | htd
      · exact False.elim (hta hta')
      · rw [htb]; exact hnab
      · rw [htc]; exact fun h => hnca h.symm
      · rw [htd]; exact fun h => hnda h.symm

end DegreeEightTwoDisjointFourCliques


section RamseyAndDegreeNineStructure

/-- **Ramsey Theorem `R(3, 3) = 6` for Simple Graphs**: Every finite vertex set `S` of cardinality
`6 ≤ S.card` contains either a `3`-clique or an independent set of cardinality `3`. -/
theorem ramsey_three_three_six {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : 6 ≤ S.card) :
    (∃ T ⊆ S, G.IsNClique 3 T) ∨
    (∃ I ⊆ S, I.card = 3 ∧ G.IsIndepSet (I : Set V)) := by
  have hpos : 0 < S.card := by omega
  obtain ⟨a, haS⟩ := Finset.card_pos.mp hpos
  let Sa : Finset V := S.erase a
  have hSa_card : 5 ≤ Sa.card := by
    rw [Finset.card_erase_of_mem haS]; omega
  let A : Finset V := Sa.filter (fun x => G.Adj a x)
  let B : Finset V := Sa.filter (fun x => ¬ G.Adj a x)
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr
    (fun x hxA hxB => (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2)
  have hAB_union : A ∪ B = Sa := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hadj : G.Adj a x
      · exact Or.inl ⟨hx, hadj⟩
      · exact Or.inr ⟨hx, hadj⟩
  have hAB_sum : A.card + B.card = Sa.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have h3 : 3 ≤ A.card ∨ 3 ≤ B.card := by omega
  rcases h3 with hA3 | hB3
  · by_cases hA_ind : G.IsIndepSet (A : Set V)
    · obtain ⟨I, hIA, hI_card⟩ := Finset.exists_subset_card_eq hA3
      refine Or.inr ⟨I, fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hIA hx)).1).2,
        hI_card, fun x hx y hy hxy => hA_ind (hIA hx) (hIA hy) hxy⟩
    · have hex_edge : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Adj x y := by
        by_contra hall
        apply hA_ind
        intro x hx y hy hxy hadj
        exact hall ⟨x, hx, y, hy, hxy, hadj⟩
      obtain ⟨x, hxA, y, hyA, hxy, hadj_xy⟩ := hex_edge
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hxA).1).1
      have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hyA).1).1
      have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hxA).1).2
      have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hyA).1).2
      have hax_adj : G.Adj a x := (Finset.mem_filter.mp hxA).2
      have hay_adj : G.Adj a y := (Finset.mem_filter.mp hyA).2
      let T : Finset V := insert a (insert x {y})
      have hx_noty : x ∉ ({y} : Finset V) := by simp [hxy]
      have ha_notxy : a ∉ (insert x {y} : Finset V) := by simp [hxa.symm, hya.symm]
      have hT_card : T.card = 3 := by
        rw [Finset.card_insert_of_notMem ha_notxy, Finset.card_insert_of_notMem hx_noty,
          Finset.card_singleton]
      have hT_sub : T ⊆ S := Finset.insert_subset_iff.mpr ⟨haS,
        Finset.insert_subset_iff.mpr ⟨hxS, Finset.singleton_subset_iff.mpr hyS⟩⟩
      have hT_cl : G.IsClique (T : Set V) := by
        intro p hp q hq hpq
        simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with hpa | hpx | hpy <;> rcases hq with hqa | hqx | hqy
        · exact False.elim (hpq (hpa.trans hqa.symm))
        · rw [hpa, hqx]; exact hax_adj
        · rw [hpa, hqy]; exact hay_adj
        · rw [hpx, hqa]; exact hax_adj.symm
        · exact False.elim (hpq (hpx.trans hqx.symm))
        · rw [hpx, hqy]; exact hadj_xy
        · rw [hpy, hqa]; exact hay_adj.symm
        · rw [hpy, hqx]; exact hadj_xy.symm
        · exact False.elim (hpq (hpy.trans hqy.symm))
      exact Or.inl ⟨T, hT_sub, ⟨hT_cl, hT_card⟩⟩
  · by_cases hB_cl : G.IsClique (B : Set V)
    · obtain ⟨T, hTB, hT_card⟩ := Finset.exists_subset_card_eq hB3
      refine Or.inl ⟨T, fun x hx => (Finset.mem_erase.mp (Finset.mem_filter.mp (hTB hx)).1).2,
        ⟨fun x hx y hy hxy => hB_cl (hTB hx) (hTB hy) hxy, hT_card⟩⟩
    · have hex_nonedge : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ G.Adj x y := by
        by_contra hall
        apply hB_cl
        intro x hx y hy hxy
        by_contra hnadj
        exact hall ⟨x, hx, y, hy, hxy, hnadj⟩
      obtain ⟨x, hxB, y, hyB, hxy, hnadj_xy⟩ := hex_nonedge
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).1
      have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).1
      have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hxB).1).2
      have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_filter.mp hyB).1).2
      have hnax : ¬ G.Adj a x := (Finset.mem_filter.mp hxB).2
      have hnay : ¬ G.Adj a y := (Finset.mem_filter.mp hyB).2
      let I : Finset V := insert a (insert x {y})
      have hx_noty : x ∉ ({y} : Finset V) := by simp [hxy]
      have ha_notxy : a ∉ (insert x {y} : Finset V) := by simp [hxa.symm, hya.symm]
      have hI_card : I.card = 3 := by
        rw [Finset.card_insert_of_notMem ha_notxy, Finset.card_insert_of_notMem hx_noty,
          Finset.card_singleton]
      have hI_sub : I ⊆ S := Finset.insert_subset_iff.mpr ⟨haS,
        Finset.insert_subset_iff.mpr ⟨hxS, Finset.singleton_subset_iff.mpr hyS⟩⟩
      have hI_ind : G.IsIndepSet (I : Set V) := by
        intro p hp q hq hpq
        simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with hpa | hpx | hpy <;> rcases hq with hqa | hqx | hqy
        · exact False.elim (hpq (hpa.trans hqa.symm))
        · rw [hpa, hqx]; exact hnax
        · rw [hpa, hqy]; exact hnay
        · rw [hpx, hqa]; exact fun h => hnax h.symm
        · exact False.elim (hpq (hpx.trans hqx.symm))
        · rw [hpx, hqy]; exact hnadj_xy
        · rw [hpy, hqa]; exact fun h => hnay h.symm
        · rw [hpy, hqx]; exact fun h => hnadj_xy h.symm
        · exact False.elim (hpq (hpy.trans hqy.symm))
      exact Or.inr ⟨I, hI_sub, hI_card, hI_ind⟩

/-- Handshake parity on any `Finset` `S`: the sum of inner degrees in `S` is even. -/
private lemma even_sum_inner_degrees {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 ∣ S.sum (fun x => (S.filter (fun y => G.Adj x y)).card) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have head_eq : ((insert a s).filter (fun y => G.Adj a y)).card =
        (s.filter (fun y => G.Adj a y)).card := by
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hya | hys, hadj⟩
        · rw [hya] at hadj
          exact False.elim (G.loopless.irrefl a hadj)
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

/-- **Degree-9 Closed-Neighborhood `4`-Clique Theorem** (Rolek–Song–Thomas Lemma 3.2(i)):
For every degree-`9` vertex `u` of an `8`-minor-critical graph `G`, `G.neighborFinset u`
contains a `3`-clique `T` (so `insert u T` is a `4`-clique in the closed neighborhood
`insert u (G.neighborFinset u)`). -/
theorem exists_four_clique_in_closed_neighborhood_of_degree_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) {u : V} (hdeg : G.degree u = 9) :
    ∃ K ⊆ insert u (G.neighborFinset u), u ∈ K ∧ G.IsNClique 4 K := by
  let N : Finset V := G.neighborFinset u
  have hno_indep4 : ∀ I ⊆ N, G.IsIndepSet (I : Set V) → I.card ≤ 3 := by
    intro I hI_sub hI_ind
    by_cases hne : I.Nonempty
    · have h := degree_add_two_ge_add_indep_of_minorCritical hCrit u hne hI_sub hI_ind
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  have hex_tri : ∃ T ⊆ N, G.IsNClique 3 T := by
    by_contra hno_tri
    simp only [not_exists, not_and] at hno_tri
    -- Every vertex `v ∈ N` must have inner degree `= 3` in `N`, else `|M_v| ≥ 4` gives an
    -- independent `4`-set or `|R_v| ≥ 6` contradicts `R(3, 3) = 6`!
    have hreg3 : ∀ v ∈ N, (N.filter (fun w => G.Adj v w)).card = 3 := by
      intro v hvN
      let Mv : Finset V := N.filter (fun w => G.Adj v w)
      let Rv : Finset V := (N.erase v).filter (fun w => ¬ G.Adj v w)
      have hMv_disj : Disjoint Mv Rv := Finset.disjoint_left.mpr
        (fun w hw1 hw2 => (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2)
      have hMv_union : Mv ∪ Rv = N.erase v := by
        ext w; simp only [Mv, Rv, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hwN, hadj⟩ | ⟨⟨hne, hwN⟩, _⟩)
          · exact ⟨hadj.ne.symm, hwN⟩
          · exact ⟨hne, hwN⟩
        · rintro ⟨hne, hwN⟩
          by_cases hadj : G.Adj v w
          · exact Or.inl ⟨hwN, hadj⟩
          · exact Or.inr ⟨⟨hne, hwN⟩, hadj⟩
      have hsum : Mv.card + Rv.card = 8 := by
        rw [← Finset.card_union_of_disjoint hMv_disj, hMv_union, Finset.card_erase_of_mem hvN]
        have hN : N.card = G.degree u := rfl
        omega
      have hMv_le3 : Mv.card ≤ 3 := by
        have hMv_ind : G.IsIndepSet (Mv : Set V) := by
          intro x hx y hy hxy hadj_xy
          have hxN := (Finset.mem_filter.mp hx).1
          have hyN := (Finset.mem_filter.mp hy).1
          have hvx := (Finset.mem_filter.mp hx).2
          have hvy := (Finset.mem_filter.mp hy).2
          let T : Finset V := insert v (insert x {y})
          have hx_noty : x ∉ ({y} : Finset V) := by simp [hxy]
          have hv_notxy : v ∉ (insert x {y} : Finset V) := by simp [hvx.ne, hvy.ne]
          have hT_card : T.card = 3 := by
            rw [Finset.card_insert_of_notMem hv_notxy, Finset.card_insert_of_notMem hx_noty,
              Finset.card_singleton]
          have hT_sub : T ⊆ N := Finset.insert_subset_iff.mpr ⟨hvN,
            Finset.insert_subset_iff.mpr ⟨hxN, Finset.singleton_subset_iff.mpr hyN⟩⟩
          have hT_cl : G.IsClique (T : Set V) := by
            intro p hp q hq hpq
            simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hp hq
            rcases hp with hpv | hpx | hpy <;> rcases hq with hqv | hqx | hqy
            · exact False.elim (hpq (hpv.trans hqv.symm))
            · rw [hpv, hqx]; exact hvx
            · rw [hpv, hqy]; exact hvy
            · rw [hpx, hqv]; exact hvx.symm
            · exact False.elim (hpq (hpx.trans hqx.symm))
            · rw [hpx, hqy]; exact hadj_xy
            · rw [hpy, hqv]; exact hvy.symm
            · rw [hpy, hqx]; exact hadj_xy.symm
            · exact False.elim (hpq (hpy.trans hqy.symm))
          exact hno_tri T hT_sub ⟨hT_cl, hT_card⟩
        exact hno_indep4 Mv (fun _ hw => (Finset.mem_filter.mp hw).1) hMv_ind
      have hRv_le5 : Rv.card ≤ 5 := by
        by_contra hgt
        have h6 : 6 ≤ Rv.card := by omega
        have hRv_sub : Rv ⊆ N := fun w hw =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
        rcases ramsey_three_three_six G h6 with ⟨T, hTR, hT_cl⟩ | ⟨I, hIR, hI_card, hI_ind⟩
        · exact hno_tri T (hTR.trans hRv_sub) hT_cl
        · have hv_notI : v ∉ I := fun hvI =>
            (Finset.mem_erase.mp (Finset.mem_filter.mp (hIR hvI)).1).1 rfl
          let I4 : Finset V := insert v I
          have hI4_sub : I4 ⊆ N := Finset.insert_subset_iff.mpr ⟨hvN, hIR.trans hRv_sub⟩
          have hI4_card : I4.card = 4 := by
            rw [Finset.card_insert_of_notMem hv_notI, hI_card]
          have hI4_ind : G.IsIndepSet (I4 : Set V) := by
            intro x hx y hy hxy
            simp only [I4, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
            rcases hx with hxv | hxI <;> rcases hy with hyv | hyI
            · exact False.elim (hxy (hxv.trans hyv.symm))
            · rw [hxv]; exact (Finset.mem_filter.mp (hIR hyI)).2
            · rw [hyv]; exact fun h => (Finset.mem_filter.mp (hIR hxI)).2 h.symm
            · exact hI_ind hxI hyI hxy
          have hle3 := hno_indep4 I4 hI4_sub hI4_ind
          omega
      change Mv.card = 3
      omega
    -- Handshake parity contradiction: `9 * 3 = 27` is odd!
    obtain ⟨m, hm⟩ := even_sum_inner_degrees G N
    have hsum27 : N.sum (fun v => (N.filter (fun w => G.Adj v w)).card) = 27 := by
      rw [Finset.sum_congr rfl hreg3, Finset.sum_const, smul_eq_mul]
      have hN : N.card = 9 := hdeg
      rw [hN]
    omega
  obtain ⟨T, hT_sub, hT⟩ := hex_tri
  have hu_notT : u ∉ T := fun huT =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hT_sub huT))
  refine ⟨insert u T, Finset.insert_subset_insert u hT_sub, Finset.mem_insert_self u T, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with hxu | hxT <;> rcases hy with hyu | hyT
    · exact False.elim (hxy (hxu.trans hyu.symm))
    · rw [hxu]; exact (G.mem_neighborFinset u y).mp (hT_sub hyT)
    · rw [hyu]; exact ((G.mem_neighborFinset u x).mp (hT_sub hxT)).symm
    · exact hT.isClique hxT hyT hxy
  · rw [Finset.card_insert_of_notMem hu_notT, hT.card_eq]

/-- **Degree-9 Exact Independence Number `α(G[N_G(u)]) = 3` Theorem** (Rolek–Song–Thomas
Lemma 3.2(ii)): At any degree-`9` vertex `u` of an `8`-minor-critical graph `G`, if
`G.neighborFinset u` contains no `4`-clique and has a vertex `v ∈ G.neighborFinset u` of inner
degree `((G.neighborFinset u).filter (G.Adj v)).card ≤ 4`, then `G.neighborFinset u` contains an
independent set `I` of exact Dirac cardinality `3` (while containing no independent `4`-set). -/
theorem exists_three_indep_of_degree_nine_no_four_clique
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) {u v : V} (hdeg : G.degree u = 9)
    (hno4 : ∀ W ⊆ G.neighborFinset u, ¬ G.IsNClique 4 W)
    (hv : v ∈ G.neighborFinset u)
    (hv_deg : ((G.neighborFinset u).filter (fun w => G.Adj v w)).card ≤ 4) :
    (∀ J ⊆ G.neighborFinset u, G.IsIndepSet (J : Set V) → J.card ≤ 3) ∧
    (∃ I ⊆ G.neighborFinset u, I.card = 3 ∧ G.IsIndepSet (I : Set V)) := by
  let N : Finset V := G.neighborFinset u
  have hno_indep4 : ∀ J ⊆ N, G.IsIndepSet (J : Set V) → J.card ≤ 3 := by
    intro J hJ_sub hJ_ind
    by_cases hne : J.Nonempty
    · have h := degree_add_two_ge_add_indep_of_minorCritical hCrit u hne hJ_sub hJ_ind
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
  refine ⟨hno_indep4, ?_⟩
  let Mv : Finset V := N.filter (fun w => G.Adj v w)
  let Rv : Finset V := (N.erase v).filter (fun w => ¬ G.Adj v w)
  have hMv_disj : Disjoint Mv Rv := Finset.disjoint_left.mpr
    (fun w hw1 hw2 => (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2)
  have hMv_union : Mv ∪ Rv = N.erase v := by
    ext w; simp only [Mv, Rv, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hwN, hadj⟩ | ⟨⟨hne, hwN⟩, _⟩)
      · exact ⟨hadj.ne.symm, hwN⟩
      · exact ⟨hne, hwN⟩
    · rintro ⟨hne, hwN⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨hwN, hadj⟩
      · exact Or.inr ⟨⟨hne, hwN⟩, hadj⟩
  have hsum : Mv.card + Rv.card = 8 := by
    rw [← Finset.card_union_of_disjoint hMv_disj, hMv_union, Finset.card_erase_of_mem hv]
    have hN : (G.neighborFinset u).card = 9 := hdeg
    change N.card - 1 = 8
    have hN' : N.card = 9 := hN
    rw [hN']
  have hMv_le : Mv.card ≤ 4 := hv_deg
  have hRv_ge4 : 4 ≤ Rv.card := by omega
  have hRv_sub : Rv ⊆ N := fun w hw =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
  have hRv_not_cl : ¬ G.IsClique (Rv : Set V) := by
    intro hcl
    obtain ⟨W, hWR, hW_card⟩ := Finset.exists_subset_card_eq hRv_ge4
    exact hno4 W (hWR.trans hRv_sub)
      ⟨fun x hx y hy hxy => hcl (hWR hx) (hWR hy) hxy, hW_card⟩
  have hex_nonedge : ∃ x ∈ Rv, ∃ y ∈ Rv, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall
    apply hRv_not_cl
    intro x hx y hy hxy
    by_contra hnadj
    exact hall ⟨x, hx, y, hy, hxy, hnadj⟩
  obtain ⟨x, hxR, y, hyR, hxy, hnadj_xy⟩ := hex_nonedge
  have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hxR).1).1
  have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hyR).1).1
  have hnvx : ¬ G.Adj v x := (Finset.mem_filter.mp hxR).2
  have hnvy : ¬ G.Adj v y := (Finset.mem_filter.mp hyR).2
  let I : Finset V := insert v (insert x {y})
  have hx_noty : x ∉ ({y} : Finset V) := by simp [hxy]
  have hv_notxy : v ∉ (insert x {y} : Finset V) := by simp [hxv.symm, hyv.symm]
  have hI_card : I.card = 3 := by
    rw [Finset.card_insert_of_notMem hv_notxy, Finset.card_insert_of_notMem hx_noty,
      Finset.card_singleton]
  have hI_sub : I ⊆ N := Finset.insert_subset_iff.mpr ⟨hv,
    Finset.insert_subset_iff.mpr ⟨hRv_sub hxR, Finset.singleton_subset_iff.mpr (hRv_sub hyR)⟩⟩
  have hI_ind : G.IsIndepSet (I : Set V) := by
    intro p hp q hq hpq
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with hpv | hpx | hpy <;> rcases hq with hqv | hqx | hqy
    · exact False.elim (hpq (hpv.trans hqv.symm))
    · rw [hpv, hqx]; exact hnvx
    · rw [hpv, hqy]; exact hnvy
    · rw [hpx, hqv]; exact fun h => hnvx h.symm
    · exact False.elim (hpq (hpx.trans hqx.symm))
    · rw [hpx, hqy]; exact hnadj_xy
    · rw [hpy, hqv]; exact fun h => hnvy h.symm
    · rw [hpy, hqx]; exact fun h => hnadj_xy h.symm
    · exact False.elim (hpq (hpy.trans hqy.symm))
  exact ⟨I, hI_sub, hI_card, hI_ind⟩

end RamseyAndDegreeNineStructure

end TruthMines.Results.HadwigerK7
