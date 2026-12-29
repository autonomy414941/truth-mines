module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import TruthMines.Results.HadwigerK7.CliqueMinors

/-!
# Structural and Kempe-Chain Obstructions for 8-Minor-Critical `K_7`-Minor-Free Graphs

Unconditional Lean 4 formalization of contraction-critical neighborhood, separator,
and multi-block Kempe star-forest obstructions for `K_7`-minor-free graphs:

1. `exists_coloring_contracting_finset` and `degree_add_two_ge_add_indep_of_minorCritical`:
   contracting any connected set of size `≥ 2` in a `k`-minor-critical graph produces a
   `(k - 1)`-coloring constant on that set and proper on all external edges; in particular,
   `k + |I| ≤ deg_G(u) + 2` for every nonempty independent subset `I ⊆ N_G(u)`.
2. `eight_le_degree_of_minorCritical_eight_no_k7`, `exists_nonadj_neighbors_of_degree_eight`,
   and `adj_of_three_neighbors_of_degree_eight`: every `8`-minor-critical `K_7`-minor-free
   graph has minimum degree `δ(G) ≥ 8`, and every degree-`8` vertex has exact neighborhood
   independence number `α(G[N_G(u)]) = 2`.
3. `not_isCliqueSeparator_of_minorCritical`, `not_isSplitSeparator_of_minorCritical`, and
   `component_boundary_not_clique_of_minorCritical`: Dirac clique-cutset and Albar–Gonçalves
   split-separator obstructions in `k`-minor-critical graphs.
4. `hasCliqueMinor_seven_of_kempe_star_forest`: for any degree-`8` vertex `u` in an
   `8`-minor-critical graph, any non-edge `{y₁, y₂}` in `N_G(u)`, and any idempotent
   star-forest hub map `π` on `Z = N_G(u) \ {y₁, y₂}`, a `K_6` minor in the Kempe-augmented
   neighborhood graph lifts via color-disjoint bicolored pre-chains to a `K_7` minor in `G`.
5. `not_isNClique_of_minorCritical_no_cliqueMinor`, `no_five_clique_in_neighborhood`, and
   `three_le_common_neighbors_of_degree_eight`: clique-separator exclusion rules out any
   `t`-clique in a `k`-minor-critical `K_{t+1}`-minor-free graph (`t < k`), in particular
   excluding `K_6` in `G` and `K_5` in `G[N_G(u)]` and forcing `deg_{G[N(u)]}(v) ≥ 3` at
   every degree-`8` vertex.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.HadwigerK7

open SimpleGraph

section ContractionColoringsAndDegrees

/-- Contracting any connected `Finset` `C` of cardinality `2 ≤ C.card` in a `k`-minor-critical
graph produces a `(k - 1)`-coloring `c : V → Fin (k - 1)` that is constant on `C` and proper
on every edge not having both endpoints inside `C`. -/
theorem exists_coloring_contracting_finset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hCrit : IsMinorCritical G k)
    {C : Finset V} (hC_card : 2 ≤ C.card) (hC_conn : (G.induce (C : Set V)).Connected) :
    ∃ (c : V → Fin (k - 1)) (c₀ : Fin (k - 1)),
      (∀ x ∈ C, c x = c₀) ∧
      (∀ x y : V, G.Adj x y → ¬ (x ∈ C ∧ y ∈ C) → c x ≠ c y) := by
  classical
  let R : Finset V := Finset.univ \ C
  have hCR : R.card + C.card = Fintype.card V := by
    have hsub : C ⊆ Finset.univ := Finset.subset_univ C
    simpa [R, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card hsub
  have hm : R.card + 1 < Fintype.card V := by omega
  let e : Option R ≃ Fin (R.card + 1) := by
    refine Fintype.equivFinOfCardEq ?_
    simp [Fintype.card_option, Fintype.card_coe]
  let P : Fin (R.card + 1) → Set V := fun i =>
    match e.symm i with
    | none => (C : Set V)
    | some r => {(r : V)}
  have hP_conn : ∀ i : Fin (R.card + 1), (G.induce (P i)).Connected := by
    intro i
    dsimp [P]
    cases e.symm i with
    | none => exact hC_conn
    | some r => exact induce_connected_singleton G (r : V)
  have hP_disj : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    dsimp [P]
    cases hi : e.symm i <;> cases hj : e.symm j
    · exfalso; exact hne (hi.trans hj.symm)
    · rename_i r
      rw [Set.disjoint_singleton_right]
      exact (Finset.mem_sdiff.mp r.2).2
    · rename_i r
      rw [Set.disjoint_singleton_left]
      exact (Finset.mem_sdiff.mp r.2).2
    · rename_i r₁ r₂
      rw [Set.disjoint_singleton]
      intro hEq
      apply hne
      rw [hi, hj]
      exact congrArg some (Subtype.ext hEq)
  obtain ⟨col⟩ := hCrit.quotient_critical hm P hP_conn hP_disj
  let idxOf (v : V) : Fin (R.card + 1) :=
    if hv : v ∈ C then e none
    else e (some ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩)
  have hmem_idx : ∀ v : V, v ∈ P (idxOf v) := by
    intro v
    dsimp [P, idxOf]
    split_ifs with hv
    · simp [hv]
    · simp
  refine ⟨fun v => col (idxOf v), col (e none), ?_, ?_⟩
  · intro x hx
    simp [idxOf, hx]
  · intro x y hadj hnotboth
    apply col.valid
    have hidx_ne : idxOf x ≠ idxOf y := by
      dsimp [idxOf]
      split_ifs with hx hy hy
      · exfalso; exact hnotboth ⟨hx, hy⟩
      · exact e.injective.ne (by simp)
      · exact e.injective.ne (by simp)
      · intro hEq
        have hsome := e.injective hEq
        injection hsome with hsub
        exact hadj.ne (congrArg Subtype.val hsub)
    exact ⟨hidx_ne, x, hmem_idx x, y, hmem_idx y, hadj⟩

/-- No vertex is isolated in a `k`-minor-critical graph with `2 ≤ k`. -/
theorem one_le_degree_of_minorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hCrit : IsMinorCritical G k) (u : V) : 1 ≤ G.degree u := by
  classical
  by_contra hdeg
  have hzero : G.degree u = 0 := by omega
  have hno_nbr : ∀ v : V, ¬ G.Adj u v := by
    intro v hadj
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
    rw [← G.card_neighborFinset_eq_degree u] at hzero
    omega
  let S : Set V := {x : V | x ≠ u}
  have hcard : Fintype.card S < Fintype.card V := by
    have hS : Fintype.card S = (Finset.univ.erase u).card := by
      convert Fintype.card_coe (Finset.univ.erase u) using 1
      apply Fintype.card_congr
      refine {
        toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  obtain ⟨col⟩ := hCrit.induce_colorable hcard
  have hc0 : 0 < k - 1 := by omega
  let c₀ : Fin (k - 1) := ⟨0, hc0⟩
  apply hCrit.not_colorable
  refine ⟨Coloring.mk (fun v => if hv : v = u then c₀ else col ⟨v, hv⟩) ?_⟩
  intro a b hadj
  by_cases ha : a = u
  · subst ha; exact False.elim (hno_nbr b hadj)
  · by_cases hb : b = u
    · subst hb; exact False.elim (hno_nbr a hadj.symm)
    · simp only [ha, hb, ↓reduceDIte]
      exact col.valid hadj

/-- **Duchet–Meyniel / Albar–Gonçalves Contraction-Critical Neighborhood Bound**:
In a `k`-minor-critical graph `G`, every nonempty independent subset `I ⊆ N_G(u)` satisfies
`k + I.card ≤ G.degree u + 2`. -/
theorem degree_add_two_ge_add_indep_of_minorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hCrit : IsMinorCritical G k) (u : V) {I : Finset V}
    (hI_nonempty : I.Nonempty) (hI_sub : I ⊆ G.neighborFinset u)
    (hI_indep : G.IsIndepSet (I : Set V)) :
    k + I.card ≤ G.degree u + 2 := by
  classical
  have hu_not_I : u ∉ I := by
    intro huI
    exact G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hI_sub huI))
  let C : Finset V := insert u I
  have hC_card : 2 ≤ C.card := by
    rw [Finset.card_insert_of_notMem hu_not_I]
    have := hI_nonempty.card_pos
    omega
  have hC_conn : (G.induce (C : Set V)).Connected := by
    refine induce_connected_of_anchor (x₀ := u) (by simp [C]) ?_
    intro w hw
    have hw' : w = u ∨ w ∈ I := by simpa [C] using hw
    rcases hw' with rfl | hwI
    · exact .refl
    · have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp (hI_sub hwI)
      exact .single ⟨hadj, by simp [C], hw⟩
  obtain ⟨c, c₀, hc_const, hc_proper⟩ := exists_coloring_contracting_finset hCrit hC_card hC_conn
  -- On `G - u`, `c` is a completely proper `(k - 1)`-coloring because `I` is an independent set!
  have hproper_off_u : ∀ x y : V, x ≠ u → y ≠ u → G.Adj x y → c x ≠ c y := by
    intro x y hxu hyu hadj
    apply hc_proper x y hadj
    rintro ⟨hxC, hyC⟩
    have hxI : x ∈ I := by
      rcases Finset.mem_insert.mp hxC with rfl | hxI
      · exact False.elim (hxu rfl)
      · exact hxI
    have hyI : y ∈ I := by
      rcases Finset.mem_insert.mp hyC with rfl | hyI
      · exact False.elim (hyu rfl)
      · exact hyI
    exact hI_indep hxI hyI hadj.ne hadj
  -- Count colors appearing on `N_G(u)`: all of `I` maps to `c₀`, plus `N_G(u) \ I`.
  let R : Finset V := G.neighborFinset u \ I
  have hN_colors_sub : (G.neighborFinset u).image c ⊆ insert c₀ (R.image c) := by
    intro col hcol
    rcases Finset.mem_image.mp hcol with ⟨w, hwN, rfl⟩
    by_cases hwI : w ∈ I
    · rw [hc_const w (Finset.mem_insert_of_mem hwI)]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_sdiff.mpr ⟨hwN, hwI⟩))
  -- Every color in `Fin (k - 1)` must appear on `N_G(u)`, otherwise `u` can receive the missing color.
  have hall_colors : (G.neighborFinset u).image c = Finset.univ := by
    by_contra hne
    have hlt : ((G.neighborFinset u).image c).card < (Finset.univ : Finset (Fin (k - 1))).card :=
      Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ _) hne)
    obtain ⟨col_u, _, hmissing⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    apply hCrit.not_colorable
    refine ⟨Coloring.mk (fun v => if v = u then col_u else c v) ?_⟩
    intro a b hadj
    by_cases ha : a = u
    · subst ha
      have hb : b ≠ a := hadj.ne.symm
      simp only [↓reduceIte, hb]
      intro hEq
      apply hmissing
      rw [hEq]
      exact Finset.mem_image_of_mem c ((G.mem_neighborFinset a b).mpr hadj)
    · by_cases hb : b = u
      · subst hb
        simp only [ha, ↓reduceIte]
        intro hEq
        apply hmissing
        rw [← hEq]
        exact Finset.mem_image_of_mem c ((G.mem_neighborFinset b a).mpr hadj.symm)
      · simp only [ha, hb, ↓reduceIte]
        exact hproper_off_u a b ha hb hadj
  have hcard_univ : k - 1 = ((G.neighborFinset u).image c).card := by
    rw [hall_colors, Finset.card_univ, Fintype.card_fin]
  have hcard_le : ((G.neighborFinset u).image c).card ≤ R.card + 1 := by
    calc ((G.neighborFinset u).image c).card
        ≤ (insert c₀ (R.image c)).card := Finset.card_le_card hN_colors_sub
      _ ≤ (R.image c).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hR_card : R.card + I.card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree u]
    exact Finset.card_sdiff_add_card_eq_card hI_sub
  omega

/-- Every `8`-minor-critical `K_7`-minor-free graph has minimum degree at least `8`. -/
theorem eight_le_degree_of_minorCritical_eight_no_k7 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNoK7 : ¬ HasCliqueMinor G 7) (u : V) :
    8 ≤ G.degree u := by
  classical
  have hdeg1 : 1 ≤ G.degree u := one_le_degree_of_minorCritical (by decide) hCrit u
  have hpos : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree u]; exact hdeg1
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
  have hdeg7 : 7 ≤ G.degree u := by
    have h1 := degree_add_two_ge_add_indep_of_minorCritical hCrit u
      (Finset.singleton_nonempty w₀) (Finset.singleton_subset_iff.mpr hw₀)
      (by
        intro x hx y hy hne
        rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact False.elim (hne (hx.trans hy.symm)))
    simp only [Finset.card_singleton] at h1
    omega
  by_contra hlt8
  have hdeg_eq : G.degree u = 7 := by omega
  -- If `deg(u) = 7`, then `N_G(u)` cannot contain any non-adjacent pair, so `{u} ∪ N_G(u)` is `K_8`.
  have hN_clique : G.IsClique (G.neighborFinset u : Set V) := by
    intro x hx y hy hxy
    by_contra hnotadj
    have hI_sub : ({x, y} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hx
      · rcases Finset.mem_singleton.mp hz' with rfl; exact hy
    have hI_indep : G.IsIndepSet (({x, y} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact False.elim (hab rfl)
      · exact hnotadj
      · exact fun h => hnotadj h.symm
      · exact False.elim (hab rfl)
    have h2 := degree_add_two_ge_add_indep_of_minorCritical hCrit u
      ⟨x, by simp⟩ hI_sub hI_indep
    rw [Finset.card_pair hxy, hdeg_eq] at h2
    omega
  let K8 : Finset V := insert u (G.neighborFinset u)
  have hu_not : u ∉ G.neighborFinset u := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  have hK8 : G.IsNClique 8 K8 := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [K8, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haN <;> rcases hb with rfl | hbN
      · exact False.elim (hab rfl)
      · exact (G.mem_neighborFinset a b).mp hbN
      · exact ((G.mem_neighborFinset b a).mp haN).symm
      · exact hN_clique haN hbN hab
    · rw [Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree u, hdeg_eq]
  exact hNoK7 (hasCliqueMinor_mono_le (by decide : 7 ≤ 8) (hasCliqueMinor_of_isNClique hK8))

/-- At any degree-`8` vertex `u` of a `K_7`-minor-free graph `G`, `N_G(u)` is not a clique. -/
theorem exists_nonadj_neighbors_of_degree_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hNoK7 : ¬ HasCliqueMinor G 7) {u : V} (hdeg : G.degree u = 8) :
    ∃ y₁ ∈ G.neighborFinset u, ∃ y₂ ∈ G.neighborFinset u, y₁ ≠ y₂ ∧ ¬ G.Adj y₁ y₂ := by
  by_contra hno
  simp only [not_exists, not_and, Classical.not_not] at hno
  let K9 : Finset V := insert u (G.neighborFinset u)
  have hu_not : u ∉ G.neighborFinset u := fun h => G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  have hK9 : G.IsNClique 9 K9 := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [K9, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haN <;> rcases hb with rfl | hbN
      · exact False.elim (hab rfl)
      · exact (G.mem_neighborFinset a b).mp hbN
      · exact ((G.mem_neighborFinset b a).mp haN).symm
      · exact hno a haN b hbN hab
    · rw [Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree u, hdeg]
  exact hNoK7 (hasCliqueMinor_mono_le (by decide : 7 ≤ 9) (hasCliqueMinor_of_isNClique hK9))

/-- At any degree-`8` vertex `u` of an `8`-minor-critical graph `G`, `G[N_G(u)]` has no
independent set of size `3` (`α(G[N_G(u)]) ≤ 2`). -/
theorem adj_of_three_neighbors_of_degree_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) {u : V} (hdeg : G.degree u = 8)
    {x y z : V} (hx : x ∈ G.neighborFinset u) (hy : y ∈ G.neighborFinset u)
    (hz : z ∈ G.neighborFinset u) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  by_contra hnone
  rcases not_or.mp hnone with ⟨hnxy, hrest⟩
  rcases not_or.mp hrest with ⟨hnxz, hnyz⟩
  let I : Finset V := {x, y, z}
  have hI_card : I.card = 3 := by
    have hx_not : x ∉ ({y, z} : Finset V) := by simp [hxy, hxz]
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_pair hyz]
  have hI_sub : I ⊆ G.neighborFinset u := by
    intro w hw
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hI_indep : G.IsIndepSet (I : Set V) := by
    intro a ha b hb hab
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · exact hnxy
    · exact hnxz
    · exact fun h => hnxy h.symm
    · exact False.elim (hab rfl)
    · exact hnyz
    · exact fun h => hnxz h.symm
    · exact fun h => hnyz h.symm
    · exact False.elim (hab rfl)
  have h3 := degree_add_two_ge_add_indep_of_minorCritical hCrit u ⟨x, by simp [I]⟩ hI_sub hI_indep
  rw [hI_card, hdeg] at h3
  omega

end ContractionColoringsAndDegrees

section CliqueCutsetAndSplitSeparators

/-- Any two injections `f g : S → α` from a finite type into a finite type differ by a
permutation `σ : Equiv.Perm α` satisfying `σ (g s) = f s` for all `s : S`. -/
lemma exists_perm_extending_two_injections {S α : Type*} [Fintype S] [Fintype α] [DecidableEq α]
    {f g : S → α} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm α, ∀ s : S, σ (g s) = f s := by
  classical
  let ef : S ≃ Set.range f := Equiv.ofInjective f hf
  let eg : S ≃ Set.range g := Equiv.ofInjective g hg
  let e_on : Set.range g ≃ Set.range f := eg.symm.trans ef
  have hcard_on : Fintype.card (Set.range g) = Fintype.card (Set.range f) :=
    Fintype.card_congr e_on
  have hcard_off : Fintype.card (↥(Set.range g)ᶜ) = Fintype.card (↥(Set.range f)ᶜ) := by
    have h₁ := Fintype.card_compl_set (Set.range g)
    have h₂ := Fintype.card_compl_set (Set.range f)
    omega
  let e_off : ↥(Set.range g)ᶜ ≃ ↥(Set.range f)ᶜ := Fintype.equivOfCardEq hcard_off
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl (· ∈ Set.range g)).symm.trans
      ((Equiv.sumCongr e_on e_off).trans (Equiv.sumCompl (· ∈ Set.range f)))
  refine ⟨σ, fun s => ?_⟩
  have hgs : g s ∈ Set.range g := ⟨s, rfl⟩
  have hsub : (⟨g s, hgs⟩ : Set.range g) = eg s := by
    ext; simp [eg]
  dsimp [σ]
  rw [Equiv.sumCompl_symm_apply_of_pos hgs]
  have hfs : e_on ⟨g s, hgs⟩ = ⟨f s, ⟨s, rfl⟩⟩ := by
    simp [e_on, hsub, ef]
  rw [Equiv.sumCongr_apply, Sum.map_inl, hfs, Equiv.sumCompl_apply_inl]

/-- **Dirac Clique-Cutset Obstruction**: In a `k`-minor-critical graph `G`, no proper
separation `(A, B)` (`A ∪ B = Set.univ`, `A \ B` and `B \ A` both nonempty, no edge
between `A \ B` and `B \ A`) can have a clique intersection `A ∩ B`. -/
theorem not_isCliqueSeparator_of_minorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hCrit : IsMinorCritical G k)
    {A B : Set V} (hcov : A ∪ B = Set.univ)
    (hAB : (A \ B).Nonempty) (hBA : (B \ A).Nonempty)
    (hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hClique : G.IsClique (A ∩ B)) : False := by
  classical
  have hcardA : Fintype.card A < Fintype.card V := by
    obtain ⟨b₀, _, hbA⟩ := hBA
    exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun hsurj => by obtain ⟨⟨a, ha⟩, rfl⟩ := hsurj b₀; exact hbA ha)
  have hcardB : Fintype.card B < Fintype.card V := by
    obtain ⟨a₀, _, haB⟩ := hAB
    exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun hsurj => by obtain ⟨⟨b, hb⟩, rfl⟩ := hsurj a₀; exact haB hb)
  obtain ⟨colA⟩ := hCrit.induce_colorable hcardA
  obtain ⟨colB⟩ := hCrit.induce_colorable hcardB
  let S : Set V := A ∩ B
  let fA : S → Fin (k - 1) := fun s => colA ⟨s.1, s.2.1⟩
  let fB : S → Fin (k - 1) := fun s => colB ⟨s.1, s.2.2⟩
  have hfA : Function.Injective fA := by
    intro s₁ s₂ hEq
    by_contra hne
    have hval : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    have hadj : (G.induce A).Adj ⟨s₁.1, s₁.2.1⟩ ⟨s₂.1, s₂.2.1⟩ := hClique s₁.2 s₂.2 hval
    exact colA.valid hadj hEq
  have hfB : Function.Injective fB := by
    intro s₁ s₂ hEq
    by_contra hne
    have hval : s₁.1 ≠ s₂.1 := fun h => hne (Subtype.ext h)
    have hadj : (G.induce B).Adj ⟨s₁.1, s₁.2.2⟩ ⟨s₂.1, s₂.2.2⟩ := hClique s₁.2 s₂.2 hval
    exact colB.valid hadj hEq
  obtain ⟨σ, hσ⟩ := exists_perm_extending_two_injections hfA hfB
  have hmemB : ∀ v : V, v ∉ A → v ∈ B := by
    intro v hvA
    have : v ∈ A ∪ B := hcov.symm ▸ Set.mem_univ v
    rcases this with hvA' | hvB
    · exact False.elim (hvA hvA')
    · exact hvB
  let c (v : V) : Fin (k - 1) :=
    if hvA : v ∈ A then colA ⟨v, hvA⟩ else σ (colB ⟨v, hmemB v hvA⟩)
  have hc_on_B : ∀ (v : V) (hvB : v ∈ B), c v = σ (colB ⟨v, hvB⟩) := by
    intro v hvB
    dsimp [c]
    split_ifs with hvA
    · exact (hσ ⟨v, ⟨hvA, hvB⟩⟩).symm
    · rfl
  apply hCrit.not_colorable
  refine ⟨Coloring.mk c ?_⟩
  intro x y hadj
  by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
  · rw [hc_on_B x hxB, hc_on_B y hyB]
    have hadjB : (G.induce B).Adj ⟨x, hxB⟩ ⟨y, hyB⟩ := hadj
    exact σ.injective.ne (colB.valid hadjB)
  · have hyA : y ∈ A := by
      by_contra h; exact hyB (hmemB y h)
    have hxA : x ∈ A := by
      by_contra hxA
      exact hcross y ⟨hyA, hyB⟩ x ⟨hxB, hxA⟩ hadj.symm
    simp only [c, hxA, hyA, ↓reduceDIte]
    have hadjA : (G.induce A).Adj ⟨x, hxA⟩ ⟨y, hyA⟩ := hadj
    exact colA.valid hadjA
  · have hxA : x ∈ A := by
      by_contra h; exact hxB (hmemB x h)
    have hyA : y ∈ A := by
      by_contra hyA
      exact hcross x ⟨hxA, hxB⟩ y ⟨hyB, hyA⟩ hadj
    simp only [c, hxA, hyA, ↓reduceDIte]
    have hadjA : (G.induce A).Adj ⟨x, hxA⟩ ⟨y, hyA⟩ := hadj
    exact colA.valid hadjA
  · have hxA : x ∈ A := by by_contra h; exact hxB (hmemB x h)
    have hyA : y ∈ A := by by_contra h; exact hyB (hmemB y h)
    simp only [c, hxA, hyA, ↓reduceDIte]
    have hadjA : (G.induce A).Adj ⟨x, hxA⟩ ⟨y, hyA⟩ := hadj
    exact colA.valid hadjA

/-- **Albar–Gonçalves Split-Separator Obstruction**: In a `k`-minor-critical graph `G`, no
proper separation `(A, B)` can have separator `S = A ∩ B = K ∪ I` (`Disjoint K I`, `K` a clique,
`I` an independent set) when connected subsets `C_A ⊆ A \ B` and `C_B ⊆ B \ A` each send an
edge to every vertex of `I` and every vertex of `K` is adjacent to at least one vertex of
`I ∪ C_A` and at least one vertex of `I ∪ C_B` (in particular whenever `I` is maximal independent
in `S`!). -/
theorem not_isSplitSeparator_of_minorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hCrit : IsMinorCritical G k)
    {A B K I C_A C_B : Set V}
    (hcov : A ∪ B = Set.univ)
    (hAB_sub_A : C_A ⊆ A \ B) (hBA_sub_B : C_B ⊆ B \ A)
    (hCA_conn : (G.induce C_A).Connected) (hCB_conn : (G.induce C_B).Connected)
    (hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hsep : A ∩ B = K ∪ I) (hKI_disj : Disjoint K I)
    (hK_clique : G.IsClique K) (hI_indep : G.IsIndepSet I)
    (hI_max : ∀ x ∈ K, ∃ y ∈ I, G.Adj x y)
    (hdomA : ∀ y ∈ I, ∃ a ∈ C_A, G.Adj y a)
    (hdomB : ∀ y ∈ I, ∃ b ∈ C_B, G.Adj y b) : False := by
  classical
  have hCA_ne : C_A.Nonempty := ((induce_connected_iff G C_A).mp hCA_conn).1
  have hCB_ne : C_B.Nonempty := ((induce_connected_iff G C_B).mp hCB_conn).1
  by_cases hI_empty : I = ∅
  · subst hI_empty
    rw [Set.union_empty] at hsep
    exact not_isCliqueSeparator_of_minorCritical hCrit hcov
      (hCA_ne.mono hAB_sub_A) (hCB_ne.mono hBA_sub_B) hcross (hsep ▸ hK_clique)
  · have hI_ne : I.Nonempty := Set.nonempty_iff_ne_empty.mpr hI_empty
    -- Build side-A quotient: singletons of `A \ I`, plus one merged bag `C_B ∪ I`.
    have hCBI_conn : (G.induce (C_B ∪ I)).Connected := by
      obtain ⟨⟨b₀, hb₀⟩, hCB_reach⟩ := (induce_connected_iff G C_B).mp hCB_conn
      refine induce_connected_of_anchor (Set.mem_union_left I hb₀) ?_
      intro w hw
      rcases hw with hwCB | hwI
      · exact reflTransGen_adjInSet_mono (S' := C_B ∪ I) le_rfl Set.subset_union_left
          (hCB_reach b₀ hb₀ w hwCB)
      · obtain ⟨b₁, hb₁, hadj⟩ := hdomB w hwI
        have h₁ := reflTransGen_adjInSet_mono (S' := C_B ∪ I) le_rfl Set.subset_union_left
          (hCB_reach b₀ hb₀ b₁ hb₁)
        exact h₁.tail ⟨hadj.symm, Set.mem_union_left I hb₁, Set.mem_union_right C_B hwI⟩
    have hCAI_conn : (G.induce (C_A ∪ I)).Connected := by
      obtain ⟨⟨a₀, ha₀⟩, hCA_reach⟩ := (induce_connected_iff G C_A).mp hCA_conn
      refine induce_connected_of_anchor (Set.mem_union_left I ha₀) ?_
      intro w hw
      rcases hw with hwCA | hwI
      · exact reflTransGen_adjInSet_mono (S' := C_A ∪ I) le_rfl Set.subset_union_left
          (hCA_reach a₀ ha₀ w hwCA)
      · obtain ⟨a₁, ha₁, hadj⟩ := hdomA w hwI
        have h₁ := reflTransGen_adjInSet_mono (S' := C_A ∪ I) le_rfl Set.subset_union_left
          (hCA_reach a₀ ha₀ a₁ ha₁)
        exact h₁.tail ⟨hadj.symm, Set.mem_union_left I ha₁, Set.mem_union_right C_A hwI⟩
    -- Helper constructing a coloring on one side (`X = A` with outer `C_B`, or `X = B` with outer `C_A`)
    have hSideCol : ∀ (X C_out : Set V),
        X ∩ (C_out ∪ I) = I →
        (C_out \ X).Nonempty →
        K ⊆ X \ I →
        (G.induce (C_out ∪ I)).Connected →
        ∃ (cX : X → Fin (k - 1)) (cI : Fin (k - 1)),
          (∀ x : X, x.1 ∈ I → cX x = cI) ∧
          (∀ x : X, x.1 ∈ K → cX x ≠ cI) ∧
          (∀ x y : X, G.Adj x.1 y.1 → cX x ≠ cX y) := by
      intro X C_out hXI hCout_ne hK_sub hOut_conn
      let R_X : Set V := X \ I
      have hcard_lt : Fintype.card R_X + 1 < Fintype.card V := by
        obtain ⟨y₀, hy₀⟩ := hI_ne
        obtain ⟨z₀, _, hz₀X⟩ := hCout_ne
        have hy₀X : y₀ ∈ X := by
          have : y₀ ∈ X ∩ (C_out ∪ I) := hXI.symm ▸ hy₀
          exact this.1
        have hyz_ne : y₀ ≠ z₀ := fun hEq => hz₀X (hEq ▸ hy₀X)
        let keep : Finset V := (Finset.univ.erase y₀).erase z₀
        have hle : Fintype.card R_X ≤ keep.card := by
          let f : R_X → keep := fun r => ⟨r.1, Finset.mem_erase.mpr
            ⟨fun hEq => hz₀X (hEq ▸ r.2.1),
             Finset.mem_erase.mpr ⟨fun hEq => r.2.2 (hEq ▸ hy₀), Finset.mem_univ _⟩⟩⟩
          have hf : Function.Injective f := fun _ _ h =>
            Subtype.ext (congrArg (fun z : keep => (z : V)) h)
          simpa [Fintype.card_coe] using Fintype.card_le_of_injective f hf
        have hkeep : keep.card + 2 = Fintype.card V := by
          have hz_mem : z₀ ∈ Finset.univ.erase y₀ :=
            Finset.mem_erase.mpr ⟨hyz_ne.symm, Finset.mem_univ z₀⟩
          rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem (Finset.mem_univ y₀),
            Finset.card_univ]
          have : 2 ≤ Fintype.card V := by
            have h1 : ({y₀, z₀} : Finset V).card ≤ (Finset.univ : Finset V).card :=
              Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_pair hyz_ne, Finset.card_univ] at h1
            exact h1
          omega
        omega
      let eX : Option R_X ≃ Fin (Fintype.card R_X + 1) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_option])
      let PX : Fin (Fintype.card R_X + 1) → Set V := fun i =>
        match eX.symm i with
        | none => C_out ∪ I
        | some r => {(r : V)}
      have hPX_conn : ∀ i, (G.induce (PX i)).Connected := by
        intro i; dsimp [PX]
        cases eX.symm i with
        | none => exact hOut_conn
        | some r => exact induce_connected_singleton G (r : V)
      have hPX_disj : Pairwise (fun i j => Disjoint (PX i) (PX j)) := by
        intro i j hij
        have hne : eX.symm i ≠ eX.symm j := eX.symm.injective.ne hij
        dsimp [PX]
        cases hi : eX.symm i <;> cases hj : eX.symm j
        · exfalso; exact hne (hi.trans hj.symm)
        · rename_i r
          rw [Set.disjoint_singleton_right]
          intro hmem
          have : r.1 ∈ X ∩ (C_out ∪ I) := ⟨r.2.1, hmem⟩
          rw [hXI] at this
          exact r.2.2 this
        · rename_i r
          rw [Set.disjoint_singleton_left]
          intro hmem
          have : r.1 ∈ X ∩ (C_out ∪ I) := ⟨r.2.1, hmem⟩
          rw [hXI] at this
          exact r.2.2 this
        · rename_i r₁ r₂
          rw [Set.disjoint_singleton]
          intro hEq; apply hne; rw [hi, hj]
          exact congrArg some (Subtype.ext hEq)
      obtain ⟨colQ⟩ := hCrit.quotient_critical hcard_lt PX hPX_conn hPX_disj
      let idxX (x : X) : Fin (Fintype.card R_X + 1) :=
        if hxI : x.1 ∈ I then eX none else eX (some ⟨x.1, ⟨x.2, hxI⟩⟩)
      have hmem_PX : ∀ x : X, x.1 ∈ PX (idxX x) := by
        intro x; dsimp [PX, idxX]
        split_ifs with hxI
        · simp [hxI]
        · simp
      refine ⟨fun x => colQ (idxX x), colQ (eX none), ?_, ?_, ?_⟩
      · intro x hxI; simp [idxX, hxI]
      · intro x hxK
        have hxR := hK_sub hxK
        have hx_not_I : x.1 ∉ I := hxR.2
        simp only [idxX, hx_not_I, ↓reduceDIte]
        obtain ⟨y, hyI, hadj_xy⟩ := hI_max x.1 hxK
        apply colQ.valid
        refine ⟨eX.injective.ne (by simp), x.1, ?_, y, ?_, hadj_xy⟩
        · simp [PX]
        · simp [PX, hyI]
      · intro x y hadj
        apply colQ.valid
        have hne_idx : idxX x ≠ idxX y := by
          dsimp [idxX]
          split_ifs with hxI hyI hyI
          · exfalso; exact hI_indep hxI hyI hadj.ne hadj
          · exact eX.injective.ne (by simp)
          · exact eX.injective.ne (by simp)
          · intro hEq
            have hsome := eX.injective hEq
            injection hsome with hsub
            have hval : x.1 = y.1 := congrArg (fun z : R_X => (z : V)) hsub
            exact hadj.ne hval
        exact ⟨hne_idx, x.1, hmem_PX x, y.1, hmem_PX y, hadj⟩
    -- Apply `hSideCol` to `(A, C_B)` and `(B, C_A)`!
    have hI_sub_AB : I ⊆ A ∩ B := hsep.symm ▸ Set.subset_union_right
    have hK_sub_AB : K ⊆ A ∩ B := hsep.symm ▸ Set.subset_union_left
    have hAI : A ∩ (C_B ∪ I) = I := by
      ext v; constructor
      · rintro ⟨hvA, hvCB | hvI⟩
        · exact False.elim ((hBA_sub_B hvCB).2 hvA)
        · exact hvI
      · intro hvI; exact ⟨(hI_sub_AB hvI).1, Or.inr hvI⟩
    have hBI : B ∩ (C_A ∪ I) = I := by
      ext v; constructor
      · rintro ⟨hvB, hvCA | hvI⟩
        · exact False.elim ((hAB_sub_A hvCA).2 hvB)
        · exact hvI
      · intro hvI; exact ⟨(hI_sub_AB hvI).2, Or.inr hvI⟩
    have hK_sub_AI : K ⊆ A \ I := fun v hvK =>
      ⟨(hK_sub_AB hvK).1, Set.disjoint_left.mp hKI_disj hvK⟩
    have hK_sub_BI : K ⊆ B \ I := fun v hvK =>
      ⟨(hK_sub_AB hvK).2, Set.disjoint_left.mp hKI_disj hvK⟩
    have hCB_out : (C_B \ A).Nonempty :=
      hCB_ne.mono (fun x hx => ⟨hx, (hBA_sub_B hx).2⟩)
    have hCA_out : (C_A \ B).Nonempty :=
      hCA_ne.mono (fun x hx => ⟨hx, (hAB_sub_A hx).2⟩)
    obtain ⟨cA, cIA, hcA_I, hcA_K, hcA_prop⟩ :=
      hSideCol A C_B hAI hCB_out hK_sub_AI hCBI_conn
    obtain ⟨cB, cIB, hcB_I, hcB_K, hcB_prop⟩ :=
      hSideCol B C_A hBI hCA_out hK_sub_BI hCAI_conn
    -- Permute colors on `B` so `Option K` (`none ↦ cI`, `some x ↦ c(x)`) matches `A`!
    let fA : Option K → Fin (k - 1)
      | none => cIA
      | some x => cA ⟨x.1, (hK_sub_AB x.2).1⟩
    let fB : Option K → Fin (k - 1)
      | none => cIB
      | some x => cB ⟨x.1, (hK_sub_AB x.2).2⟩
    have hfA : Function.Injective fA := by
      intro p q hEq
      cases p <;> cases q
      · rfl
      · rename_i y; exact False.elim (hcA_K ⟨y.1, (hK_sub_AB y.2).1⟩ y.2 hEq.symm)
      · rename_i x; exact False.elim (hcA_K ⟨x.1, (hK_sub_AB x.2).1⟩ x.2 hEq)
      · rename_i x y
        by_contra hne
        have hxy : x.1 ≠ y.1 := fun h => hne (congrArg some (Subtype.ext h))
        exact hcA_prop _ _ (hK_clique x.2 y.2 hxy) hEq
    have hfB : Function.Injective fB := by
      intro p q hEq
      cases p <;> cases q
      · rfl
      · rename_i y; exact False.elim (hcB_K ⟨y.1, (hK_sub_AB y.2).2⟩ y.2 hEq.symm)
      · rename_i x; exact False.elim (hcB_K ⟨x.1, (hK_sub_AB x.2).2⟩ x.2 hEq)
      · rename_i x y
        by_contra hne
        have hxy : x.1 ≠ y.1 := fun h => hne (congrArg some (Subtype.ext h))
        exact hcB_prop _ _ (hK_clique x.2 y.2 hxy) hEq
    obtain ⟨σ, hσ⟩ := exists_perm_extending_two_injections hfA hfB
    have hmemB : ∀ v : V, v ∉ A → v ∈ B := by
      intro v hvA
      rcases (hcov.symm ▸ Set.mem_univ v) with hvA' | hvB
      · exact False.elim (hvA hvA')
      · exact hvB
    let c (v : V) : Fin (k - 1) :=
      if hvA : v ∈ A then cA ⟨v, hvA⟩ else σ (cB ⟨v, hmemB v hvA⟩)
    have hc_on_B : ∀ (v : V) (hvB : v ∈ B), c v = σ (cB ⟨v, hvB⟩) := by
      intro v hvB
      dsimp [c]
      split_ifs with hvA
      · have hvAB : v ∈ A ∩ B := ⟨hvA, hvB⟩
        rw [hsep] at hvAB
        rcases hvAB with hvK | hvI
        · exact (hσ (some ⟨v, hvK⟩)).symm
        · rw [hcA_I ⟨v, hvA⟩ hvI, hcB_I ⟨v, hvB⟩ hvI]
          exact (hσ none).symm
      · rfl
    apply hCrit.not_colorable
    refine ⟨Coloring.mk c ?_⟩
    intro x y hadj
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · rw [hc_on_B x hxB, hc_on_B y hyB]
      exact σ.injective.ne (hcB_prop ⟨x, hxB⟩ ⟨y, hyB⟩ hadj)
    · have hyA : y ∈ A := by by_contra h; exact hyB (hmemB y h)
      have hxA : x ∈ A := by
        by_contra hxA; exact hcross y ⟨hyA, hyB⟩ x ⟨hxB, hxA⟩ hadj.symm
      simp only [c, hxA, hyA, ↓reduceDIte]
      exact hcA_prop ⟨x, hxA⟩ ⟨y, hyA⟩ hadj
    · have hxA : x ∈ A := by by_contra h; exact hxB (hmemB x h)
      have hyA : y ∈ A := by
        by_contra hyA; exact hcross x ⟨hxA, hxB⟩ y ⟨hyB, hyA⟩ hadj
      simp only [c, hxA, hyA, ↓reduceDIte]
      exact hcA_prop ⟨x, hxA⟩ ⟨y, hyA⟩ hadj
    · have hxA : x ∈ A := by by_contra h; exact hxB (hmemB x h)
      have hyA : y ∈ A := by by_contra h; exact hyB (hmemB y h)
      simp only [c, hxA, hyA, ↓reduceDIte]
      exact hcA_prop ⟨x, hxA⟩ ⟨y, hyA⟩ hadj

/-- **Component Boundary Non-Clique Theorem**: For any vertex `u` in a `k`-minor-critical
graph `G` and any nonempty subset `C ⊆ (insert u (G.neighborSet u))ᶜ` that is closed under
`G`-adjacency outside `insert u (G.neighborSet u)`, the neighborhood boundary
`S := {z ∈ G.neighborSet u | ∃ x ∈ C, G.Adj x z}` cannot be a clique. -/
theorem component_boundary_not_clique_of_minorCritical {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hCrit : IsMinorCritical G k) (u : V)
    {C : Set V} (hC_ne : C.Nonempty)
    (hC_disj : ∀ x ∈ C, x ≠ u ∧ ¬ G.Adj u x)
    (hC_closed : ∀ x ∈ C, ∀ y : V, y ≠ u → ¬ G.Adj u y → G.Adj x y → y ∈ C) :
    ¬ G.IsClique {z : V | G.Adj u z ∧ ∃ x ∈ C, G.Adj x z} := by
  intro hClique
  let S : Set V := {z : V | G.Adj u z ∧ ∃ x ∈ C, G.Adj x z}
  let A : Set V := Cᶜ
  let B : Set V := C ∪ S
  have hcov : A ∪ B = Set.univ := by
    ext v; simp only [A, B, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    by_cases hv : v ∈ C
    · exact Or.inr (Or.inl hv)
    · exact Or.inl hv
  have hu_in_AB : u ∈ A \ B := by
    refine ⟨fun huC => (hC_disj u huC).1 rfl, ?_⟩
    rintro (huC | huS)
    · exact (hC_disj u huC).1 rfl
    · exact G.loopless.irrefl u huS.1
  have hBA_eq : B \ A = C := by
    ext v; simp only [A, B, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Classical.not_not]
    constructor
    · rintro ⟨_, hvC⟩; exact hvC
    · intro hvC; exact ⟨Or.inl hvC, hvC⟩
  have hAB_inter : A ∩ B = S := by
    ext v; simp only [A, B, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    constructor
    · rintro ⟨hvnotC, hvC | hvS⟩
      · exact False.elim (hvnotC hvC)
      · exact hvS
    · intro hvS
      refine ⟨fun hvC => (hC_disj v hvC).2 hvS.1, Or.inr hvS⟩
  have hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b := by
    intro a ⟨ha_notC, ha_notB⟩ b hb hadj
    rw [hBA_eq] at hb
    by_cases hau : a = u
    · subst hau; exact (hC_disj b hb).2 hadj
    · by_cases hadj_ua : G.Adj u a
      · exact ha_notB (Or.inr ⟨hadj_ua, b, hb, hadj.symm⟩)
      · exact ha_notC (hC_closed b hb a hau hadj_ua hadj.symm)
  exact not_isCliqueSeparator_of_minorCritical hCrit hcov ⟨u, hu_in_AB⟩
    (hBA_eq.symm ▸ hC_ne) hcross (hAB_inter.symm ▸ hClique)

end CliqueCutsetAndSplitSeparators


section KempeStarForestMinors

/-- Two vertices `x, y` are linked by a single `(a, b)`-Kempe step in `G₀` under coloring `c`
if `G₀.Adj x y` and both `c x` and `c y` belong to `{a, b}`. -/
def KempeRel {W α : Type*} (G₀ : SimpleGraph W) (c : W → α) (a b : α) (x y : W) : Prop :=
  G₀.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)

/-- Reflexive-transitive `(a, b)`-Kempe reachability in `G₀`. -/
def InKempeChain {W α : Type*} (G₀ : SimpleGraph W) (c : W → α) (a b : α) (r w : W) : Prop :=
  Relation.ReflTransGen (KempeRel G₀ c a b) r w

lemma inKempeChain_color {W α : Type*} {G₀ : SimpleGraph W} {c : W → α} {a b : α} {r w : W}
    (hr : c r = a ∨ c r = b) (h : InKempeChain G₀ c a b r w) :
    c w = a ∨ c w = b := by
  cases h with
  | refl => exact hr
  | tail _ hstep => exact hstep.2.2

private lemma reflTransGen_mono {W : Type*} {R S : W → W → Prop}
    (h : ∀ p q : W, R p q → S p q) {x y : W}
    (hxy : Relation.ReflTransGen R x y) : Relation.ReflTransGen S x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail m q' _ hs ih => exact ih.tail (h m q' hs)

/-- Swapping colors `a` and `b` on a subset `D : Set W` and leaving all other vertices unchanged. -/
def kempeSwap {W α : Type*} (D : Set W) [DecidablePred (· ∈ D)] [DecidableEq α]
    (c : W → α) (a b : α) (w : W) : α :=
  if w ∈ D then
    if c w = a then b else if c w = b then a else c w
  else c w

lemma kempeSwap_eq_of_ne {W α : Type*} (D : Set W) [DecidablePred (· ∈ D)] [DecidableEq α]
    (c : W → α) {a b : α} {w : W} (ha : c w ≠ a) (hb : c w ≠ b) :
    kempeSwap D c a b w = c w := by
  dsimp [kempeSwap]
  by_cases hw : w ∈ D
  · simp [hw, ha, hb]
  · simp [hw]

/-- **Kempe Swap Validity**: Swapping `(a, b)` on the full `(a, b)`-Kempe component of any root
`r` (`c r = a ∨ c r = b`) preserves properness of the coloring `c` on `G₀`. -/
theorem kempeSwap_proper {W α : Type*} [DecidableEq α] {G₀ : SimpleGraph W}
    {c : W → α} (hc : ∀ ⦃x y : W⦄, G₀.Adj x y → c x ≠ c y)
    {a b : α} {r : W} (hr : c r = a ∨ c r = b)
    [DecidablePred (· ∈ {w : W | InKempeChain G₀ c a b r w})] :
    ∀ ⦃x y : W⦄, G₀.Adj x y →
      kempeSwap {w : W | InKempeChain G₀ c a b r w} c a b x ≠
      kempeSwap {w : W | InKempeChain G₀ c a b r w} c a b y := by
  intro x y hadj
  let D : Set W := {w : W | InKempeChain G₀ c a b r w}
  have hne : c x ≠ c y := hc hadj
  by_cases hxD : x ∈ D <;> by_cases hyD : y ∈ D
  · have hcx : c x = a ∨ c x = b := inKempeChain_color hr hxD
    have hcy : c y = a ∨ c y = b := inKempeChain_color hr hyD
    change kempeSwap D c a b x ≠ kempeSwap D c a b y
    dsimp [kempeSwap]
    simp only [hxD, hyD, ↓reduceIte]
    rcases hcx with hxa | hxb <;> rcases hcy with hya | hyb
    · exact False.elim (hne (hxa.trans hya.symm))
    · have hab : a ≠ b := by rw [← hxa, ← hyb]; exact hne
      simp [hxa, hyb, hab.symm]
    · have hab : a ≠ b := by rw [← hya, ← hxb]; exact hne.symm
      simp [hxb, hya, hab, hab.symm]
    · exact False.elim (hne (hxb.trans hyb.symm))
  · have hcx : c x = a ∨ c x = b := inKempeChain_color hr hxD
    have hnya : c y ≠ a := fun hya => hyD (hxD.tail ⟨hadj, hcx, Or.inl hya⟩)
    have hnyb : c y ≠ b := fun hyb => hyD (hxD.tail ⟨hadj, hcx, Or.inr hyb⟩)
    change kempeSwap D c a b x ≠ kempeSwap D c a b y
    dsimp [kempeSwap]
    simp only [hxD, hyD, ↓reduceIte]
    rcases hcx with hxa | hxb
    · simp [hxa, hnyb.symm]
    · by_cases hba : b = a
      · subst hba; simp [hxb, hnya.symm]
      · simp [hxb, hba, hnya.symm]
  · have hcy : c y = a ∨ c y = b := inKempeChain_color hr hyD
    have hnxa : c x ≠ a := fun hxa => hxD (hyD.tail ⟨hadj.symm, hcy, Or.inl hxa⟩)
    have hnxb : c x ≠ b := fun hxb => hxD (hyD.tail ⟨hadj.symm, hcy, Or.inr hxb⟩)
    change kempeSwap D c a b x ≠ kempeSwap D c a b y
    dsimp [kempeSwap]
    simp only [hxD, hyD, ↓reduceIte]
    rcases hcy with hya | hyb
    · simp [hya, hnxb]
    · by_cases hba : b = a
      · subst hba; simp [hyb, hnxa]
      · simp [hyb, hba, hnxa]
  · change kempeSwap D c a b x ≠ kempeSwap D c a b y
    dsimp [kempeSwap]
    simp only [hxD, hyD, ↓reduceIte]
    exact hne

/-- **First-Hit Avoiding Pre-Chain Lemma**: Any `R`-walk from `r ∉ T` to `t₀ ∈ T` yields a
`T`-disjoint internally `R`-reachable subset `C` containing `r` with a direct `R`-step from
some `w ∈ C` into `T`. -/
lemma exists_avoiding_prechain {W : Type*} {R : W → W → Prop} {r t₀ : W} {T : Set W}
    (hrT : r ∉ T) (ht₀ : t₀ ∈ T) (hpath : Relation.ReflTransGen R r t₀) :
    ∃ (C : Set W) (t : W),
      r ∈ C ∧ Disjoint C T ∧ t ∈ T ∧
      (∀ w ∈ C, Relation.ReflTransGen (fun p q => R p q ∧ p ∈ C ∧ q ∈ C) r w) ∧
      (∃ w ∈ C, R w t) := by
  have haux : ∀ {x : W}, Relation.ReflTransGen R r x →
      (∃ C : Set W, r ∈ C ∧ x ∈ C ∧ Disjoint C T ∧
        ∀ w ∈ C, Relation.ReflTransGen (fun p q => R p q ∧ p ∈ C ∧ q ∈ C) r w) ∨
      (∃ (C : Set W) (t : W), r ∈ C ∧ Disjoint C T ∧ t ∈ T ∧
        (∀ w ∈ C, Relation.ReflTransGen (fun p q => R p q ∧ p ∈ C ∧ q ∈ C) r w) ∧
        (∃ w ∈ C, R w t)) := by
    intro x hx
    induction hx with
    | refl =>
      refine Or.inl ⟨{r}, Set.mem_singleton r, Set.mem_singleton r,
        Set.disjoint_singleton_left.mpr hrT, ?_⟩
      intro w hw; rw [Set.mem_singleton_iff] at hw; rw [hw]
    | @tail b c _ hbc ih =>
      rcases ih with ⟨C, hrC, hbC, hdisj, hreach⟩ | hdone
      · by_cases hcT : c ∈ T
        · exact Or.inr ⟨C, c, hrC, hdisj, hcT, hreach, ⟨b, hbC, hbc⟩⟩
        · refine Or.inl ⟨insert c C, Set.mem_insert_of_mem c hrC, Set.mem_insert c C,
            Set.disjoint_insert_left.mpr ⟨hcT, hdisj⟩, ?_⟩
          have hlift : ∀ w ∈ C,
              Relation.ReflTransGen (fun p q => R p q ∧ p ∈ insert c C ∧ q ∈ insert c C) r w := by
            intro w hw
            refine reflTransGen_mono (fun p q hstep => ?_) (hreach w hw)
            exact ⟨hstep.1, Set.mem_insert_of_mem c hstep.2.1, Set.mem_insert_of_mem c hstep.2.2⟩
          intro w hw
          rcases Set.mem_insert_iff.mp hw with hwc | hwC
          · rw [hwc]
            exact (hlift b hbC).tail
              ⟨hbc, Set.mem_insert_of_mem c hbC, Set.mem_insert c C⟩
          · exact hlift w hwC
      · exact Or.inr hdone
  rcases haux hpath with ⟨C, _, ht₀C, hdisj, _⟩ | hdone
  · exact False.elim (Set.disjoint_left.mp hdisj ht₀C ht₀)
  · exact hdone

/-- The Kempe-augmented neighborhood graph on `G.neighborFinset u` associated to a pair
`y₁, y₂` and a star-forest hub map `π : V → V` on `Z = ((G.neighborFinset u).erase y₁).erase y₂`. -/
def kempeStarGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u y₁ y₂ : V) (π : V → V) :
    SimpleGraph (G.neighborFinset u) where
  Adj w₁ w₂ :=
    let Z := ((G.neighborFinset u).erase y₁).erase y₂
    w₁ ≠ w₂ ∧ (G.Adj w₁.1 w₂.1 ∨ (w₁.1 ∈ Z ∧ π w₁.1 = w₂.1) ∨ (w₂.1 ∈ Z ∧ π w₂.1 = w₁.1))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, hadj | h₁ | h₂⟩
    · exact ⟨hne.symm, Or.inl hadj.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr h₁)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h₂)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper extracting the bicolored avoiding pre-chains and color separation at a degree-`k`
vertex `u` of a `k`-minor-critical graph `G`. -/
private lemma exists_kempe_prechains_of_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hCrit : IsMinorCritical G k) (hk : 3 ≤ k)
    {u y₁ y₂ : V} (hdeg : G.degree u = k)
    (hy₁ : y₁ ∈ G.neighborFinset u) (hy₂ : y₂ ∈ G.neighborFinset u)
    (hne_y : y₁ ≠ y₂) (hnadj_y : ¬ G.Adj y₁ y₂)
    {π : V → V}
    (hπ_mem : ∀ z ∈ ((G.neighborFinset u).erase y₁).erase y₂,
      π z ∈ ((G.neighborFinset u).erase y₁).erase y₂) :
    let Z := ((G.neighborFinset u).erase y₁).erase y₂
    ∃ (c_full : V → Fin (k - 1)) (α₀ : Fin (k - 1)) (chainOf : V → Set V),
      c_full y₁ = α₀ ∧ c_full y₂ = α₀ ∧
      (∀ z ∈ Z, c_full z ≠ α₀) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, c_full z₁ = c_full z₂ → z₁ = z₂) ∧
      (∀ {z : V}, z ∈ Z → π z ≠ z →
        π z ∈ chainOf z ∧ z ∉ chainOf z ∧ u ∉ chainOf z ∧
        (∀ w ∈ chainOf z, c_full w = c_full (π z) ∨ c_full w = c_full z) ∧
        (∀ w ∈ chainOf z, Relation.ReflTransGen (AdjInSet G (chainOf z)) (π z) w) ∧
        (∃ w ∈ chainOf z, G.Adj w z)) := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := (N.erase y₁).erase y₂
  have hu_ne_y₁ : u ≠ y₁ := ((G.mem_neighborFinset u y₁).mp hy₁).ne
  have hu_ne_y₂ : u ≠ y₂ := ((G.mem_neighborFinset u y₂).mp hy₂).ne
  let C₀ : Finset V := {u, y₁, y₂}
  have hC₀_card : 2 ≤ C₀.card := by
    have hy₁_not : y₁ ∉ ({y₂} : Finset V) := by simp [hne_y]
    have hu_not : u ∉ ({y₁, y₂} : Finset V) := by simp [hu_ne_y₁, hu_ne_y₂]
    have hcard : C₀.card = 3 := by
      simp [C₀, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hy₁_not]
    omega
  have hC₀_conn : (G.induce (C₀ : Set V)).Connected := by
    refine induce_connected_of_anchor (x₀ := u) (by simp [C₀]) ?_
    intro w hw
    simp only [C₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with hwu | hwy₁ | hwy₂
    · rw [hwu]
    · rw [hwy₁]; exact .single ⟨(G.mem_neighborFinset u y₁).mp hy₁, by simp [C₀], by simp [C₀]⟩
    · rw [hwy₂]; exact .single ⟨(G.mem_neighborFinset u y₂).mp hy₂, by simp [C₀], by simp [C₀]⟩
  obtain ⟨c_full, α₀, hc_const, hc_ext⟩ :=
    exists_coloring_contracting_finset hCrit hC₀_card hC₀_conn
  let W₀ : Set V := ({u}ᶜ : Set V)
  let G₀ : SimpleGraph W₀ := G.induce W₀
  let c₀ : W₀ → Fin (k - 1) := fun w => c_full w.1
  have hc₀_prop : ∀ ⦃x y : W₀⦄, G₀.Adj x y → c₀ x ≠ c₀ y := by
    intro x y hadj
    apply hc_ext x.1 y.1 hadj
    rintro ⟨hxC, hyC⟩
    simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hxC hyC
    rcases hxC with hx_u | hx_y₁ | hx_y₂
    · exact x.2 hx_u
    · rcases hyC with hy_u | hy_y₁ | hy_y₂
      · exact y.2 hy_u
      · exact hadj.ne (Subtype.ext (hx_y₁.trans hy_y₁.symm))
      · have hadj' : G.Adj x.1 y.1 := hadj
        rw [hx_y₁, hy_y₂] at hadj'; exact hnadj_y hadj'
    · rcases hyC with hy_u | hy_y₁ | hy_y₂
      · exact y.2 hy_u
      · have hadj' : G.Adj x.1 y.1 := hadj
        rw [hx_y₂, hy_y₁] at hadj'; exact hnadj_y hadj'.symm
      · exact hadj.ne (Subtype.ext (hx_y₂.trans hy_y₂.symm))
  have hcy₁ : c_full y₁ = α₀ := hc_const y₁ (by simp [C₀])
  have hcy₂ : c_full y₂ = α₀ := hc_const y₂ (by simp [C₀])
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
  let S₁ : Finset V := N.erase y₂
  have hS₁_card : S₁.card = k - 1 := by
    rw [Finset.card_erase_of_mem hy₂]
    change G.degree u - 1 = k - 1; omega
  have hfS₁_surj : Function.Surjective (fun s : S₁ => c_full s.1) := by
    intro β
    obtain ⟨w, hwN, hwβ⟩ := hsurj_N β
    by_cases hwy₂ : w = y₂
    · refine ⟨⟨y₁, Finset.mem_erase.mpr ⟨hne_y, hy₁⟩⟩, ?_⟩
      dsimp only
      rw [hcy₁, ← hcy₂, ← hwy₂, hwβ]
    · exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwy₂, hwN⟩⟩, hwβ⟩
  have hfS₁_inj : Function.Injective (fun s : S₁ => c_full s.1) := by
    have hcard_eq : Fintype.card S₁ = Fintype.card (Fin (k - 1)) := by
      rw [Fintype.card_coe, hS₁_card, Fintype.card_fin]
    let eS := Equiv.ofBijective _
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfS₁_surj, hcard_eq⟩)
    exact eS.injective
  have hcZ_ne_α₀ : ∀ z ∈ Z, c_full z ≠ α₀ := by
    intro z hz hEq
    have hz₁ : z ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzS₁ : z ∈ S₁ := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hz).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2⟩
    have hy₁S₁ : y₁ ∈ S₁ := Finset.mem_erase.mpr ⟨hne_y, hy₁⟩
    have hsub := hfS₁_inj (a₁ := ⟨z, hzS₁⟩) (a₂ := ⟨y₁, hy₁S₁⟩) (hEq.trans hcy₁.symm)
    exact hz₁ (congrArg Subtype.val hsub)
  have hcZ_inj : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, c_full z₁ = c_full z₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hz₁S₁ : z₁ ∈ S₁ := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hz₁).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz₁).2).2⟩
    have hz₂S₁ : z₂ ∈ S₁ := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hz₂).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hz₂).2).2⟩
    exact congrArg Subtype.val (hfS₁_inj (a₁ := ⟨z₁, hz₁S₁⟩) (a₂ := ⟨z₂, hz₂S₁⟩) hEq)
  have hmem_W₀_of_N : ∀ w ∈ N, w ∈ W₀ := fun w hw hwu =>
    G.loopless.irrefl u (hwu ▸ (G.mem_neighborFinset u w).mp hw)
  have hZ_sub_N : Z ⊆ N := fun z hz => (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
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
      by_cases hwy₁ : w = y₁
      · have h1 : c₀ wW ≠ c_full z := by
          change c_full w ≠ c_full z; rw [hwy₁]
          exact fun hEq => hcZ_ne_α₀ z hz (hEq.symm.trans hcy₁)
        have h2 : c₀ wW ≠ c_full h := by
          change c_full w ≠ c_full h; rw [hwy₁]
          exact fun hEq => hcZ_ne_α₀ h hh (hEq.symm.trans hcy₁)
        change kempeSwap D c₀ (c_full z) (c_full h) wW ≠ c_full z
        rw [kempeSwap_eq_of_ne D c₀ h1 h2]; exact h1
      · by_cases hwy₂ : w = y₂
        · have h1 : c₀ wW ≠ c_full z := by
            change c_full w ≠ c_full z; rw [hwy₂]
            exact fun hEq => hcZ_ne_α₀ z hz (hEq.symm.trans hcy₂)
          have h2 : c₀ wW ≠ c_full h := by
            change c_full w ≠ c_full h; rw [hwy₂]
            exact fun hEq => hcZ_ne_α₀ h hh (hEq.symm.trans hcy₂)
          change kempeSwap D c₀ (c_full z) (c_full h) wW ≠ c_full z
          rw [kempeSwap_eq_of_ne D c₀ h1 h2]; exact h1
        · have hwZ : w ∈ Z := Finset.mem_erase.mpr ⟨hwy₂, Finset.mem_erase.mpr ⟨hwy₁, hw⟩⟩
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
        reflTransGen_mono (fun _ _ hs => hs.1) (hreachW xW hxCW)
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
    hcy₁, hcy₂, hcZ_ne_α₀, hcZ_inj, ?_⟩
  intro z hz hne
  have hcond : z ∈ Z ∧ π z ≠ z := ⟨hz, hne⟩
  dsimp only
  split_ifs
  exact Classical.choose_spec (hpre z hz hne)

/-- **Multi-Block Kempe Star-Forest Minor Lift Theorem**: Let `u` be a vertex of degree `k`
(`3 ≤ k`) in a `k`-minor-critical graph `G`, let `y₁ ≠ y₂` be non-adjacent neighbors of `u`,
and let `π : V → V` be an idempotent star-forest hub map on
`Z = ((G.neighborFinset u).erase y₁).erase y₂` (`∀ z ∈ Z, π z ∈ Z ∧ π (π z) = π z`).
Then every `K_r` minor of `kempeStarGraph G u y₁ y₂ π` lifts to a `K_{r+1}` minor of `G`. -/
theorem hasCliqueMinor_of_kempe_star_forest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hCrit : IsMinorCritical G k) (hk : 3 ≤ k)
    {u y₁ y₂ : V} (hdeg : G.degree u = k)
    (hy₁ : y₁ ∈ G.neighborFinset u) (hy₂ : y₂ ∈ G.neighborFinset u)
    (hne_y : y₁ ≠ y₂) (hnadj_y : ¬ G.Adj y₁ y₂)
    {π : V → V}
    (hπ_mem : ∀ z ∈ ((G.neighborFinset u).erase y₁).erase y₂,
      π z ∈ ((G.neighborFinset u).erase y₁).erase y₂)
    (hπ_idem : ∀ z ∈ ((G.neighborFinset u).erase y₁).erase y₂, π (π z) = π z)
    (hMinor : HasCliqueMinor (kempeStarGraph G u y₁ y₂ π) r) :
    HasCliqueMinor G (r + 1) := by
  classical
  let N : Finset V := G.neighborFinset u
  let Z : Finset V := (N.erase y₁).erase y₂
  have hmem_W₀_of_N : ∀ w ∈ N, w ≠ u := fun w hw hwu =>
    G.loopless.irrefl u (hwu ▸ (G.mem_neighborFinset u w).mp hw)
  obtain ⟨c_full, α₀, chainOf, hcy₁, hcy₂, hcZ_ne_α₀, hcZ_inj, hchain_spec⟩ :=
    exists_kempe_prechains_of_degree_eq hCrit hk hdeg hy₁ hy₂ hne_y hnadj_y hπ_mem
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
    have hsplit : ∀ w : N, (w.1 = y₁ ∨ w.1 = y₂) ∨ w.1 ∈ Z := by
      intro w
      by_cases h1 : w.1 = y₁
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : w.1 = y₂
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, w.2⟩⟩)
    have hy_nonhub : ∀ w : N, (w.1 = y₁ ∨ w.1 = y₂) → B w = {w.1} ∧ c_full w.1 = α₀ := by
      intro w hw_y
      rcases hw_y with h1 | h2
      · refine ⟨hB_nonhub (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h.1).2).1 h1), ?_⟩
        rw [h1]; exact hcy₁
      · refine ⟨hB_nonhub (fun h => (Finset.mem_erase.mp h.1).1 h2), ?_⟩
        rw [h2]; exact hcy₂
    rcases hsplit w₁ with h₁Y | h₁Z <;> rcases hsplit w₂ with h₂Y | h₂Z
    · obtain ⟨hB₁, _⟩ := hy_nonhub w₁ h₁Y
      obtain ⟨hB₂, _⟩ := hy_nonhub w₂ h₂Y
      rw [hB₁, Set.mem_singleton_iff] at hx₁
      rw [hB₂, Set.mem_singleton_iff] at hx₂
      exact hw_ne (hx₁.symm.trans hx₂)
    · obtain ⟨hB₁, hc₁⟩ := hy_nonhub w₁ h₁Y
      rw [hB₁, Set.mem_singleton_iff] at hx₁
      obtain ⟨z, hzZ, _, hcz, _⟩ := hB_color w₂ h₂Z x hx₂
      exact hcZ_ne_α₀ z hzZ (hcz.symm.trans (hx₁.symm ▸ hc₁))
    · obtain ⟨hB₂, hc₂⟩ := hy_nonhub w₂ h₂Y
      rw [hB₂, Set.mem_singleton_iff] at hx₂
      obtain ⟨z, hzZ, _, hcz, _⟩ := hB_color w₁ h₁Z x hx₁
      exact hcZ_ne_α₀ z hzZ (hcz.symm.trans (hx₂.symm ▸ hc₂))
    · obtain ⟨z₁, hz₁Z, hπ₁, hcz₁, hleaf₁⟩ := hB_color w₁ h₁Z x hx₁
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
  have hstar_le : ∀ {w₁ w₂ : N}, (kempeStarGraph G u y₁ y₂ π).Adj w₁ w₂ →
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
          Relation.ReflTransGen (AdjInSet (kempeStarGraph G u y₁ y₂ π) (M.branch a)) x y →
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

/-- Specialization of `hasCliqueMinor_of_kempe_star_forest` to `8`-minor-critical graphs at
degree-`8` vertices (`k = 8, r = 6`). -/
theorem hasCliqueMinor_seven_of_kempe_star_forest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hCrit : IsMinorCritical G 8)
    {u y₁ y₂ : V} (hdeg : G.degree u = 8)
    (hy₁ : y₁ ∈ G.neighborFinset u) (hy₂ : y₂ ∈ G.neighborFinset u)
    (hne_y : y₁ ≠ y₂) (hnadj_y : ¬ G.Adj y₁ y₂)
    {π : V → V}
    (hπ_mem : ∀ z ∈ ((G.neighborFinset u).erase y₁).erase y₂,
      π z ∈ ((G.neighborFinset u).erase y₁).erase y₂)
    (hπ_idem : ∀ z ∈ ((G.neighborFinset u).erase y₁).erase y₂, π (π z) = π z)
    (hMinor : HasCliqueMinor (kempeStarGraph G u y₁ y₂ π) 6) :
    HasCliqueMinor G 7 :=
  hasCliqueMinor_of_kempe_star_forest hCrit (by decide) hdeg hy₁ hy₂ hne_y hnadj_y
    hπ_mem hπ_idem hMinor

end KempeStarForestMinors


section DegreeEightStructuralConsequences

/-- **Maximal Clique Obstruction in Minor-Critical Graphs**: For `t < k`, a `k`-minor-critical
graph `G` with no `K_{t+1}` minor cannot contain a `t`-clique. -/
theorem not_isNClique_of_minorCritical_no_cliqueMinor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k t : ℕ} (hCrit : IsMinorCritical G k)
    (hNo : ¬ HasCliqueMinor G (t + 1)) (htk : t < k)
    {Q : Finset V} (hQ : G.IsNClique t Q) : False := by
  classical
  have hex_out : ∃ x₀ : V, x₀ ∉ Q := by
    by_contra hnot
    simp only [not_exists, Classical.not_not] at hnot
    have hcard_le : Fintype.card V ≤ t := by
      have hsub : (Finset.univ : Finset V) ⊆ Q := fun x _ => hnot x
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hQ.card_eq] at hle
      exact hle
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    apply hCrit.not_colorable
    refine ⟨Coloring.mk (fun v => ⟨(eV v).1, by have := (eV v).2; omega⟩) ?_⟩
    intro x y hadj hEq
    have hval : (eV x).1 = (eV y).1 := congrArg (fun a : Fin (k - 1) => a.1) hEq
    have hfin : eV x = eV y := Fin.ext hval
    exact hadj.ne (eV.injective hfin)
  obtain ⟨x₀, hx₀⟩ := hex_out
  let Qc : Set V := (Q : Set V)ᶜ
  have hx₀Qc : x₀ ∈ Qc := hx₀
  let C : Set V := {y : V | y ∈ Qc ∧ Relation.ReflTransGen (AdjInSet G Qc) x₀ y}
  have hx₀C : x₀ ∈ C := ⟨hx₀Qc, Relation.ReflTransGen.refl⟩
  have hC_conn : (G.induce C).Connected := by
    refine induce_connected_of_anchor hx₀C ?_
    intro y hy
    have hlift : ∀ {z : V}, Relation.ReflTransGen (AdjInSet G Qc) x₀ z →
        z ∈ Qc → Relation.ReflTransGen (AdjInSet G C) x₀ z := by
      intro z hz
      induction hz with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail m q' hxm hstep ih =>
        intro hq'
        exact (ih hstep.2.1).tail ⟨hstep.1, ⟨hstep.2.1, hxm⟩, ⟨hq', hxm.tail hstep⟩⟩
    exact hlift hy.2 hy.1
  have hC_closed : ∀ x ∈ C, ∀ y : V, y ∉ Q → G.Adj x y → y ∈ C := by
    intro x hx y hyQ hadj
    exact ⟨hyQ, hx.2.tail ⟨hadj, hx.1, hyQ⟩⟩
  let S : Set V := {q : V | q ∈ Q ∧ ∃ x ∈ C, G.Adj x q}
  have hex_miss : ∃ q₀ ∈ Q, q₀ ∉ S := by
    by_contra hnot
    simp only [not_exists, not_and, Classical.not_not] at hnot
    let eQ : Fin t ≃ Q := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, hQ.card_eq])
    apply hNo
    refine ⟨{
      branch := Fin.cases C (fun i => {(eQ i : V)})
      connected := fun i => Fin.cases hC_conn (fun a => induce_connected_singleton G (eQ a).1) i
      disjoint := ?_
      adjacent := ?_
    }⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (hij rfl)
        · intro b _
          exact Set.disjoint_singleton_right.mpr (fun hmem => hmem.1 (eQ b).2)
      · intro a j
        refine Fin.cases ?_ ?_ j
        · intro _
          exact Set.disjoint_singleton_left.mpr (fun hmem => hmem.1 (eQ a).2)
        · intro b hij
          have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
          exact Set.disjoint_singleton.mpr (fun hEq => hab (eQ.injective (Subtype.ext hEq)))
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro j
        refine Fin.cases ?_ ?_ j
        · intro hij; exact False.elim (hij rfl)
        · intro b _
          obtain ⟨_, x, hxC, hadj⟩ := hnot (eQ b).1 (eQ b).2
          exact ⟨x, hxC, (eQ b).1, Set.mem_singleton _, hadj⟩
      · intro a j
        refine Fin.cases ?_ ?_ j
        · intro _
          obtain ⟨_, x, hxC, hadj⟩ := hnot (eQ a).1 (eQ a).2
          exact ⟨(eQ a).1, Set.mem_singleton _, x, hxC, hadj.symm⟩
        · intro b hij
          have hab : a ≠ b := fun h => hij (congrArg Fin.succ h)
          have hval : (eQ a : V) ≠ (eQ b : V) := fun hEq => hab (eQ.injective (Subtype.ext hEq))
          exact ⟨(eQ a).1, Set.mem_singleton _, (eQ b).1, Set.mem_singleton _,
            hQ.isClique (eQ a).2 (eQ b).2 hval⟩
  obtain ⟨q₀, hq₀Q, hq₀S⟩ := hex_miss
  let A : Set V := Cᶜ
  let B : Set V := C ∪ S
  have hcov : A ∪ B = Set.univ := by
    ext v; simp only [A, B, Set.mem_univ, iff_true, Set.mem_union, Set.mem_compl_iff]
    by_cases hv : v ∈ C
    · exact Or.inr (Or.inl hv)
    · exact Or.inl hv
  have hq₀_AB : q₀ ∈ A \ B := by
    refine ⟨fun hqC => hqC.1 hq₀Q, ?_⟩
    rintro (hqC | hqS)
    · exact hqC.1 hq₀Q
    · exact hq₀S hqS
  have hx₀_BA : x₀ ∈ B \ A := by
    simp only [A, B, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, Classical.not_not]
    exact ⟨Or.inl hx₀C, hx₀C⟩
  have hcross : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b := by
    intro a ⟨ha_notC, ha_notB⟩ b ⟨_, hb_notA⟩ hadj
    have hbC : b ∈ C := by
      simp only [A, Set.mem_compl_iff, Classical.not_not] at hb_notA
      exact hb_notA
    by_cases haQ : a ∈ Q
    · exact ha_notB (Or.inr ⟨haQ, b, hbC, hadj.symm⟩)
    · exact ha_notC (hC_closed b hbC a haQ hadj.symm)
  have hAB_clique : G.IsClique (A ∩ B) := by
    intro x hx y hy hxy
    have hxS : x ∈ S := by
      rcases hx.2 with hxC | hxS
      · exact False.elim (hx.1 hxC)
      · exact hxS
    have hyS : y ∈ S := by
      rcases hy.2 with hyC | hyS
      · exact False.elim (hy.1 hyC)
      · exact hyS
    exact hQ.isClique hxS.1 hyS.1 hxy
  exact not_isCliqueSeparator_of_minorCritical hCrit hcov ⟨q₀, hq₀_AB⟩ ⟨x₀, hx₀_BA⟩
    hcross hAB_clique

/-- In any `8`-minor-critical `K_7`-minor-free graph `G`, no vertex neighborhood `G.neighborFinset u`
contains a `5`-clique. -/
theorem no_five_clique_in_neighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    (u : V) {K : Finset V} (hK_sub : K ⊆ G.neighborFinset u)
    (hK : G.IsNClique 5 K) : False := by
  have hu_notK : u ∉ K := fun huK =>
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (hK_sub huK))
  have hQ : G.IsNClique 6 (insert u K) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hxu | hxK <;> rcases hy with hyu | hyK
      · exact False.elim (hxy (hxu.trans hyu.symm))
      · rw [hxu]; exact (G.mem_neighborFinset u y).mp (hK_sub hyK)
      · rw [hyu]; exact ((G.mem_neighborFinset u x).mp (hK_sub hxK)).symm
      · exact hK.isClique hxK hyK hxy
    · rw [Finset.card_insert_of_notMem hu_notK, hK.card_eq]
  exact not_isNClique_of_minorCritical_no_cliqueMinor hCrit hNo7 (by decide : 6 < 8) hQ

/-- At every degree-`8` vertex `u` of an `8`-minor-critical `K_7`-minor-free graph `G`, every
neighbor `v ∈ G.neighborFinset u` is adjacent to at least `3` vertices of `G.neighborFinset u`
(`δ(G[N_G(u)]) ≥ 3`). -/
theorem three_le_common_neighbors_of_degree_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hCrit : IsMinorCritical G 8) (hNo7 : ¬ HasCliqueMinor G 7)
    {u v : V} (hdeg : G.degree u = 8) (hv : v ∈ G.neighborFinset u) :
    3 ≤ ((G.neighborFinset u).filter (fun w => G.Adj v w)).card := by
  let Nv : Finset V := (G.neighborFinset u).erase v
  let M : Finset V := (G.neighborFinset u).filter (fun w => G.Adj v w)
  let R : Finset V := Nv.filter (fun w => ¬ G.Adj v w)
  have hdisj : Disjoint M R := Finset.disjoint_left.mpr (fun w hwM hwR =>
    (Finset.mem_filter.mp hwR).2 (Finset.mem_filter.mp hwM).2)
  have hunion : M ∪ R = Nv := by
    ext w
    simp only [M, R, Nv, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hwN, hadj⟩ | ⟨⟨hne, hwN⟩, _⟩)
      · exact ⟨hadj.ne.symm, hwN⟩
      · exact ⟨hne, hwN⟩
    · rintro ⟨hne, hwN⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨hwN, hadj⟩
      · exact Or.inr ⟨⟨hne, hwN⟩, hadj⟩
  have hsum : M.card + R.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
    change G.degree u - 1 = 7; omega
  have hR_clique : G.IsClique (R : Set V) := by
    intro x hx y hy hxy
    simp only [R, Nv, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at hx hy
    have h3 := adj_of_three_neighbors_of_degree_eight hCrit hdeg
      hv hx.1.2 hy.1.2 hx.1.1.symm hy.1.1.symm hxy
    rcases h3 with hadj_vx | hadj_vy | hadj_xy
    · exact False.elim (hx.2 hadj_vx)
    · exact False.elim (hy.2 hadj_vy)
    · exact hadj_xy
  have hR_le : R.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ R.card := by omega
    obtain ⟨K, hKR, hKcard⟩ := Finset.exists_subset_card_eq h5
    have hKN : K ⊆ G.neighborFinset u := fun w hw =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp (hKR hw)).1).2
    have hK_cl : G.IsClique (K : Set V) := fun x hx y hy hxy =>
      hR_clique (hKR hx) (hKR hy) hxy
    exact no_five_clique_in_neighborhood hCrit hNo7 u hKN ⟨hK_cl, hKcard⟩
  change 3 ≤ M.card
  omega

end DegreeEightStructuralConsequences

end TruthMines.Results.HadwigerK7
