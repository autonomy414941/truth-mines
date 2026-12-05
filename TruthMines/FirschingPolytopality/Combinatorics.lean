import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation
import TruthMines.FirschingPolytopality.Data

open scoped BigOperators

/-!
# Combinatorial Structure of Firsching's Neighborly 3-Sphere `F374225`

This module verifies in the Lean kernel (without `native_decide`) that `f374225Facets` is a
2-neighborly closed 3-pseudomanifold on 12 vertices with a connected dual facet graph:

* `f374225Facets_card`: there are exactly `54` facets, each of cardinality `4`;
* `f374225_two_neighborly` and `f374225Edges_card`: every pair of distinct vertices lies in a
  facet, giving all `66 = C(12, 2)` edges;
* `ridge_in_exactly_two_facets` and `f374225Ridges_card`: every 3-element ridge contained in at
  least one facet lies in **exactly two** facets, giving `108` ridges;
* `f374225_facet_graph_connected`: any two facets are connected by a sequence of ridge-adjacent
  facets (verified via an explicit BFS spanning tree rooted at facet `0`).
-/

namespace TruthMines.FirschingPolytopality

/-! ### Cardinality and vertex-membership helpers -/

/-- Computable vertex membership in a 4-tuple. -/
def tupleHas (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (v : Fin 12) : Bool :=
  (v == t.1) || (v == t.2.1) || (v == t.2.2.1) || (v == t.2.2.2)

lemma tupleHas_eq_true_iff (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) (v : Fin 12) :
    tupleHas t v = true ↔ v ∈ quadFinset t := by
  unfold tupleHas quadFinset
  simp [or_assoc]

/-- The 54 mapped facet `Finset`s are pairwise distinct. -/
lemma f374225FacetTuples_map_nodup : (f374225FacetTuples.map quadFinset).Nodup := by
  rw [List.nodup_map_iff_inj_on f374225FacetTuples_nodup]
  intro t₁ ht₁ t₂ ht₂ heq
  obtain ⟨h1a, h1b, h1c⟩ := f374225FacetTuples_strict t₁ ht₁
  obtain ⟨h2a, h2b, h2c⟩ := f374225FacetTuples_strict t₂ ht₂
  rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
  exact eq_of_quadFinset_eq h1a h1b h1c h2a h2b h2c heq

/-- `F374225` has exactly `54` facets. -/
theorem f374225Facets_card : f374225Facets.card = 54 := by
  unfold f374225Facets
  rw [List.toFinset_card_of_nodup f374225FacetTuples_map_nodup, List.length_map,
    f374225FacetTuples_length]

/-- Every facet of `F374225` has cardinality `4`. -/
theorem card_eq_four_of_mem_f374225Facets {F : Finset (Fin 12)} (hF : F ∈ f374225Facets) :
    F.card = 4 := by
  unfold f374225Facets at hF
  rw [List.mem_toFinset, List.mem_map] at hF
  obtain ⟨t, ht_mem, rfl⟩ := hF
  obtain ⟨h1, h2, h3⟩ := f374225FacetTuples_strict t ht_mem
  unfold quadFinset
  have h12 : t.1 ≠ t.2.1 := ne_of_lt h1
  have h13 : t.1 ≠ t.2.2.1 := ne_of_lt (lt_trans h1 h2)
  have h14 : t.1 ≠ t.2.2.2 := ne_of_lt (lt_trans (lt_trans h1 h2) h3)
  have h23 : t.2.1 ≠ t.2.2.1 := ne_of_lt h2
  have h24 : t.2.1 ≠ t.2.2.2 := ne_of_lt (lt_trans h2 h3)
  have h34 : t.2.2.1 ≠ t.2.2.2 := ne_of_lt h3
  simp [h12, h13, h14, h23, h24, h34]

/-! ### 2-neighborliness and the 66 edges -/

private lemma all_pairs_in_some_tuple :
    ∀ u : Fin 12, ∀ v : Fin 12, u < v →
      (f374225FacetTuples.any (fun t ↦ tupleHas t u && tupleHas t v)) = true := by
  decide

/-- `F374225` is 2-neighborly: every pair of distinct vertices lies in some facet. -/
theorem f374225_two_neighborly :
    ∀ u v : Fin 12, u ≠ v → ∃ F ∈ f374225Facets, u ∈ F ∧ v ∈ F := by
  intro u v huv
  have hpair : ∃ t ∈ f374225FacetTuples, tupleHas t u = true ∧ tupleHas t v = true := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have h := all_pairs_in_some_tuple u v hlt
      rw [List.any_eq_true] at h
      obtain ⟨t, ht, hboth⟩ := h
      rw [Bool.and_eq_true] at hboth
      exact ⟨t, ht, hboth⟩
    · have h := all_pairs_in_some_tuple v u hgt
      rw [List.any_eq_true] at h
      obtain ⟨t, ht, hboth⟩ := h
      rw [Bool.and_eq_true] at hboth
      exact ⟨t, ht, hboth.2, hboth.1⟩
  obtain ⟨t, ht, hu, hv⟩ := hpair
  refine ⟨quadFinset t, ?_, (tupleHas_eq_true_iff t u).mp hu, (tupleHas_eq_true_iff t v).mp hv⟩
  unfold f374225Facets
  rw [List.mem_toFinset]
  exact List.mem_map_of_mem ht

/-- Every vertex of `Fin 12` lies in at least one facet of `F374225`. -/
theorem vertex_mem_some_facet (v : Fin 12) : ∃ F ∈ f374225Facets, v ∈ F := by
  by_cases hv : v = 0
  · subst hv
    obtain ⟨F, hF, h0, _⟩ := f374225_two_neighborly 0 1 (by decide)
    exact ⟨F, hF, h0⟩
  · obtain ⟨F, hF, hvF, _⟩ := f374225_two_neighborly v 0 hv
    exact ⟨F, hF, hvF⟩

/-- The set of 2-element edges contained in facets of `F374225`. -/
def f374225Edges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin 12))).filter
    (fun E ↦ ∃ F ∈ f374225Facets, E ⊆ F)

/-- Every 2-element subset of `Fin 12` is an edge of `F374225`. -/
theorem f374225Edges_eq_powersetCard :
    f374225Edges = Finset.powersetCard 2 (Finset.univ : Finset (Fin 12)) := by
  ext E
  simp only [f374225Edges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, and_iff_left_iff_imp]
  intro hcard
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨F, hF, hu, hv⟩ := f374225_two_neighborly u v huv
  refine ⟨F, hF, ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

/-- `F374225` has all `66 = C(12, 2)` edges. -/
theorem f374225Edges_card : f374225Edges.card = 66 := by
  rw [f374225Edges_eq_powersetCard, Finset.card_powersetCard, Finset.card_fin]
  decide

/-! ### Closed 3-pseudomanifold (ridge diamond property) and 108 ridges -/

/-- Number of facets in `f374225FacetTuples` containing all three vertices `a, b, c`. -/
def ridgeCountInt (a b c : Fin 12) : ℕ :=
  (f374225FacetTuples.filter (fun t ↦ tupleHas t a && tupleHas t b && tupleHas t c)).length

private lemma ridgeCountInt_zero_or_two :
    ∀ a : Fin 12, ∀ b : Fin 12, a < b → ∀ c : Fin 12, b < c →
      ridgeCountInt a b c = 0 ∨ ridgeCountInt a b c = 2 := by
  decide

private lemma filter_card_eq_ridgeCountInt {a b c : Fin 12} :
    (f374225Facets.filter (fun F ↦ ({a, b, c} : Finset (Fin 12)) ⊆ F)).card =
      ridgeCountInt a b c := by
  unfold ridgeCountInt
  have hpred : ∀ t : Fin 12 × Fin 12 × Fin 12 × Fin 12,
      (tupleHas t a && tupleHas t b && tupleHas t c) = true ↔
        ({a, b, c} : Finset (Fin 12)) ⊆ quadFinset t := by
    intro t
    rw [Bool.and_eq_true, Bool.and_eq_true, tupleHas_eq_true_iff, tupleHas_eq_true_iff,
      tupleHas_eq_true_iff]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩ x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro hsub
      exact ⟨⟨hsub (by simp), hsub (by simp)⟩, hsub (by simp)⟩
  have hmap :
      (f374225Facets.filter (fun F ↦ ({a, b, c} : Finset (Fin 12)) ⊆ F)) =
        ((f374225FacetTuples.filter
          (fun t ↦ tupleHas t a && tupleHas t b && tupleHas t c)).map quadFinset).toFinset := by
    ext F
    simp only [f374225Facets, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hsub⟩
      exact ⟨t, ⟨ht, (hpred t).mpr hsub⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, (hpred t).mp hp⟩
  rw [hmap]
  have hnodup :
      ((f374225FacetTuples.filter
        (fun t ↦ tupleHas t a && tupleHas t b && tupleHas t c)).map quadFinset).Nodup := by
    have hsub := f374225FacetTuples_map_nodup
    rw [List.nodup_map_iff_inj_on (f374225FacetTuples_nodup.filter _)]
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' := (List.mem_filter.mp ht₁).1
    have ht₂' := (List.mem_filter.mp ht₂).1
    exact (List.nodup_map_iff_inj_on f374225FacetTuples_nodup).mp hsub t₁ ht₁' t₂ ht₂' heq
  rw [List.toFinset_card_of_nodup hnodup, List.length_map]

/-- Closed 3-pseudomanifold property: every 3-element ridge contained in some facet of `F374225`
belongs to **exactly two** facets of `F374225`. -/
theorem ridge_in_exactly_two_facets :
    ∀ R : Finset (Fin 12), R.card = 3 → (∃ F ∈ f374225Facets, R ⊆ F) →
      (f374225Facets.filter (fun F ↦ R ⊆ F)).card = 2 := by
  intro R hR ⟨F, hF, hRF⟩
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_strict_triple_of_card_three hR
  rw [filter_card_eq_ridgeCountInt]
  have hpos : 0 < (f374225Facets.filter (fun G ↦ ({a, b, c} : Finset (Fin 12)) ⊆ G)).card :=
    Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hRF⟩⟩
  rw [filter_card_eq_ridgeCountInt] at hpos
  rcases ridgeCountInt_zero_or_two a b hab c hbc with h0 | h2
  · omega
  · exact h2

/-- The set of 3-element ridges of `F374225`. -/
def f374225Ridges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin 12))).filter
    (fun R ↦ ∃ F ∈ f374225Facets, R ⊆ F)

/-- `F374225` has exactly `108` ridges (by double counting `2 · |ridges| = 4 · |facets| = 216`). -/
theorem f374225Ridges_card : f374225Ridges.card = 108 := by
  -- Double count pairs `(R, F)` with `R ∈ f374225Ridges`, `F ∈ f374225Facets`, `R ⊆ F`.
  have h1 : ∑ R ∈ f374225Ridges, (f374225Facets.filter (fun F ↦ R ⊆ F)).card =
      2 * f374225Ridges.card := by
    have hterm : ∀ R ∈ f374225Ridges, (f374225Facets.filter (fun F ↦ R ⊆ F)).card = 2 := by
      intro R hR
      rw [f374225Ridges, Finset.mem_filter, Finset.mem_powersetCard] at hR
      exact ridge_in_exactly_two_facets R hR.1.2 hR.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ F ∈ f374225Facets, (f374225Ridges.filter (fun R ↦ R ⊆ F)).card =
      4 * f374225Facets.card := by
    have hterm : ∀ F ∈ f374225Facets, (f374225Ridges.filter (fun R ↦ R ⊆ F)).card = 4 := by
      intro F hF
      have heq : f374225Ridges.filter (fun R ↦ R ⊆ F) = Finset.powersetCard 3 F := by
        ext R
        simp only [f374225Ridges, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        constructor
        · rintro ⟨⟨hcard, _⟩, hRF⟩
          exact ⟨hRF, hcard⟩
        · rintro ⟨hRF, hcard⟩
          exact ⟨⟨hcard, ⟨F, hF, hRF⟩⟩, hRF⟩
      rw [heq, Finset.card_powersetCard, card_eq_four_of_mem_f374225Facets hF]
      decide
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble :
      ∑ R ∈ f374225Ridges, (f374225Facets.filter (fun F ↦ R ⊆ F)).card =
      ∑ F ∈ f374225Facets, (f374225Ridges.filter (fun R ↦ R ⊆ F)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [h1, h2, f374225Facets_card] at hdouble
  omega

/-! ### Connectedness of the dual facet-ridge graph -/

/-- Two distinct facets of `F374225` are ridge-adjacent if they share a 3-element ridge. -/
def RidgeAdjacent (F G : Finset (Fin 12)) : Prop :=
  F ∈ f374225Facets ∧ G ∈ f374225Facets ∧ F ≠ G ∧ (F ∩ G).card = 3

private def facetAt (i : Fin 54) : Fin 12 × Fin 12 × Fin 12 × Fin 12 :=
  f374225FacetTuples.get (i.cast f374225FacetTuples_length.symm)

private def bfsParent : Fin 54 → Fin 54 :=
  fun i ↦
    let arr : Array ℕ :=
      #[0, 0, 0, 1, 5, 7, 14, 15, 9, 6, 11, 12, 17, 0, 13, 1, 2, 3,
        20, 21, 24, 24, 25, 22, 0, 1, 28, 30, 2, 28, 3, 25, 7, 36, 39, 19,
        20, 36, 6, 21, 33, 44, 43, 12, 31, 46, 14, 50, 29, 48, 16, 28, 53, 17]
    ⟨arr.getD i.val 0 % 54, Nat.mod_lt _ (by decide)⟩

private def bfsDepth : Fin 54 → ℕ :=
  fun i ↦
    let arr : Array ℕ :=
      #[0, 1, 1, 2, 5, 4, 3, 3, 5, 4, 6, 5, 4, 1, 2, 2, 2, 3,
        3, 3, 2, 2, 3, 4, 1, 2, 3, 4, 2, 3, 3, 3, 4, 4, 4, 4,
        3, 4, 4, 3, 5, 5, 6, 5, 4, 4, 3, 4, 4, 5, 3, 3, 5, 4]
    arr.getD i.val 0

private def tupleOverlapCount (t₁ t₂ : Fin 12 × Fin 12 × Fin 12 × Fin 12) : ℕ :=
  (if tupleHas t₂ t₁.1 then 1 else 0) +
  (if tupleHas t₂ t₁.2.1 then 1 else 0) +
  (if tupleHas t₂ t₁.2.2.1 then 1 else 0) +
  (if tupleHas t₂ t₁.2.2.2 then 1 else 0)

private lemma bfs_tree_valid :
    ∀ i : Fin 54,
      (i = 0 ∧ bfsDepth i = 0) ∨
      (i ≠ 0 ∧ bfsDepth (bfsParent i) < bfsDepth i ∧
        tupleOverlapCount (facetAt i) (facetAt (bfsParent i)) = 3) := by
  decide

private lemma inter_card_eq_tupleOverlapCount {t₁ t₂ : Fin 12 × Fin 12 × Fin 12 × Fin 12}
    (h1 : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2.1 ∧ t₁.2.2.1 < t₁.2.2.2) :
    (quadFinset t₁ ∩ quadFinset t₂).card = tupleOverlapCount t₁ t₂ := by
  have h12 : t₁.1 ≠ t₁.2.1 := ne_of_lt h1.1
  have h13 : t₁.1 ≠ t₁.2.2.1 := ne_of_lt (lt_trans h1.1 h1.2.1)
  have h14 : t₁.1 ≠ t₁.2.2.2 := ne_of_lt (lt_trans (lt_trans h1.1 h1.2.1) h1.2.2)
  have h23 : t₁.2.1 ≠ t₁.2.2.1 := ne_of_lt h1.2.1
  have h24 : t₁.2.1 ≠ t₁.2.2.2 := ne_of_lt (lt_trans h1.2.1 h1.2.2)
  have h34 : t₁.2.2.1 ≠ t₁.2.2.2 := ne_of_lt h1.2.2
  have hfilter : quadFinset t₁ ∩ quadFinset t₂ =
      (quadFinset t₁).filter (fun x ↦ x ∈ quadFinset t₂) := by
    ext x; simp [Finset.mem_inter, Finset.mem_filter]
  rw [hfilter, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hite : ∀ v : Fin 12,
      (if v ∈ quadFinset t₂ then (1 : ℕ) else 0) = (if tupleHas t₂ v then 1 else 0) := by
    intro v
    by_cases hv : tupleHas t₂ v = true
    · have hv' : v ∈ quadFinset t₂ := (tupleHas_eq_true_iff t₂ v).mp hv
      simp [hv, hv']
    · have hv' : v ∉ quadFinset t₂ := fun h ↦ hv ((tupleHas_eq_true_iff t₂ v).mpr h)
      have hv_f : tupleHas t₂ v = false := Bool.eq_false_iff.mpr hv
      simp [hv_f, hv']
  simp_rw [hite]
  unfold quadFinset tupleOverlapCount
  rw [Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
  omega

private lemma facetAt_mem (i : Fin 54) : quadFinset (facetAt i) ∈ f374225Facets := by
  unfold f374225Facets facetAt
  rw [List.mem_toFinset]
  exact List.mem_map_of_mem (List.get_mem _ _)

private lemma ridgeAdjacent_symm {F G : Finset (Fin 12)} (h : RidgeAdjacent F G) :
    RidgeAdjacent G F :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.inter_comm]; exact h.2.2.2⟩

private lemma facetAt_connected_to_root :
    ∀ d : ℕ, ∀ i : Fin 54, bfsDepth i ≤ d →
      Relation.ReflTransGen RidgeAdjacent (quadFinset (facetAt i)) (quadFinset (facetAt 0)) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    rcases bfs_tree_valid i with ⟨rfl, _⟩ | ⟨_, hlt, _⟩
    · exact Relation.ReflTransGen.refl
    · omega
  | succ d ih =>
    intro i hi
    rcases bfs_tree_valid i with ⟨rfl, _⟩ | ⟨hne, hlt, hov⟩
    · exact Relation.ReflTransGen.refl
    · have hstep : RidgeAdjacent (quadFinset (facetAt i)) (quadFinset (facetAt (bfsParent i))) := by
        have hstrict := f374225FacetTuples_strict (facetAt i) (List.get_mem _ _)
        have hinter : (quadFinset (facetAt i) ∩ quadFinset (facetAt (bfsParent i))).card = 3 := by
          rw [inter_card_eq_tupleOverlapCount hstrict, hov]
        have hne_set : quadFinset (facetAt i) ≠ quadFinset (facetAt (bfsParent i)) := by
          intro heq
          rw [heq, Finset.inter_self, card_eq_four_of_mem_f374225Facets (facetAt_mem _)] at hinter
          omega
        exact ⟨facetAt_mem i, facetAt_mem (bfsParent i), hne_set, hinter⟩
      exact Relation.ReflTransGen.head hstep (ih (bfsParent i) (by omega))

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hsym _ _ hstep) ih

/-- The dual facet-ridge graph of `F374225` is connected. -/
theorem f374225_facet_graph_connected :
    ∀ F ∈ f374225Facets, ∀ G ∈ f374225Facets, Relation.ReflTransGen RidgeAdjacent F G := by
  have hmem_idx : ∀ F ∈ f374225Facets, ∃ i : Fin 54, F = quadFinset (facetAt i) := by
    intro F hF
    unfold f374225Facets at hF
    rw [List.mem_toFinset, List.mem_map] at hF
    obtain ⟨t, ht, rfl⟩ := hF
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨k.cast f374225FacetTuples_length, by simp [facetAt]⟩
  intro F hF G hG
  obtain ⟨i, rfl⟩ := hmem_idx F hF
  obtain ⟨j, rfl⟩ := hmem_idx G hG
  have hi := facetAt_connected_to_root (bfsDepth i) i le_rfl
  have hj := facetAt_connected_to_root (bfsDepth j) j le_rfl
  exact Relation.ReflTransGen.trans hi (reflTransGen_symm (fun _ _ ↦ ridgeAdjacent_symm) hj)

end TruthMines.FirschingPolytopality
