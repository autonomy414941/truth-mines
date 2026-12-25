module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import TruthMines.Core.Probability.StatMech.RandomCluster.ClusterCount

/-!
# The Ursell function of a finite graph

The Ursell function of a finite graph `H` is the sum of `(-1) ^ |C|` over all sets `C` of edges of
`H` for which the graph with the same vertices and the edges `C` is connected (`ursell`). It gives
the coefficients of the cluster expansion.

* `ursell_sign_nonneg`, `abs_ursell`: for a graph with `n ≥ 1` vertices, `(-1) ^ (n + 1) ursell H`
  is nonnegative.
* `sum_ursell_mul_eq`: for a vertex `v`, the sum of the Ursell functions of `H` on the sets `S ∋ v`
  for which `H` has no edge off `S` is `1` if `H` has no edges and `0` otherwise.

The sign is proved by deletion and contraction. The contraction of an edge is replaced by a set `A`
of edges which are always present, so all graphs have the same vertices.

References: A. D. Scott, A. D. Sokal, *The repulsive lattice gas, the independent-set polynomial,
and the Lovász local lemma*, J. Stat. Phys. 118 (2005) 1151–1261, Proposition 2.8 (the sign);
S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press,
2017, Chapter 5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset

variable {ι κ : Type*}

open Classical in
/-- The Ursell function of a finite graph: the sum of `(-1) ^ |C|` over the sets `C` of edges which
connect all vertices. -/
noncomputable def ursell [Fintype ι] (H : SimpleGraph ι) : ℤ :=
  ∑ C ∈ H.edgeFinset.powerset with
    (SimpleGraph.fromEdgeSet ((C : Finset (Sym2 ι)) : Set (Sym2 ι))).Connected, (-1) ^ #C

@[simp]
theorem ursell_of_isEmpty [Fintype ι] [IsEmpty ι] (H : SimpleGraph ι) : ursell H = 0 := by
  classical
  exact sum_eq_zero fun _ hC ↦ absurd (mem_filter.1 hC).2.nonempty (not_nonempty_iff.2 ‹_›)

/-- The Ursell function of a graph which is not connected vanishes. -/
theorem connected_of_ursell_ne_zero [Fintype ι] {H : SimpleGraph ι} (h : ursell H ≠ 0) :
    H.Connected := by
  classical
  obtain ⟨C, hC, -⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hC, hconn⟩ := mem_filter.1 hC
  refine hconn.mono fun x y hxy ↦ ?_
  exact SimpleGraph.mem_edgeFinset.1 (mem_powerset.1 hC (SimpleGraph.fromEdgeSet_adj _ |>.1 hxy).1)

theorem openGraph_top (A : Set (Sym2 ι)) :
    openGraph (⊤ : SimpleGraph ι) A = SimpleGraph.fromEdgeSet A := top_inf_eq _

/-- A graph is connected if the cluster of one vertex contains all vertices. -/
theorem connected_fromEdgeSet_iff (A : Set (Sym2 ι)) (v : ι) :
    (SimpleGraph.fromEdgeSet A).Connected ↔ cluster ⊤ A v = Set.univ := by
  rw [← openGraph_top, Set.eq_univ_iff_forall]
  refine ⟨fun h y ↦ h.preconnected v y, fun h ↦ ?_⟩
  exact SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨v, h⟩

/-! ## The sign -/

section Sign

/-- The number of connected components of the graph with the edges `A`. -/
private noncomputable def comps (A : Set (Sym2 ι)) : ℕ := clusterCount (⊤ : SimpleGraph ι) .univ A

private theorem comps_eq_one_iff [Finite ι] [Nonempty ι] (A : Set (Sym2 ι)) :
    comps A = 1 ↔ (SimpleGraph.fromEdgeSet A).Connected := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  rw [connected_fromEdgeSet_iff A v, comps, clusterCount, Set.ncard_eq_one]
  constructor
  · rintro ⟨C, hC⟩
    have h (x : ι) : cluster ⊤ A x = C := by
      simpa [hC] using Set.mem_image_of_mem (cluster ⊤ A) (Set.mem_univ x)
    refine Set.eq_univ_of_forall fun x ↦ ?_
    rw [h v, ← h x]
    exact self_mem_cluster A x
  · intro h
    refine ⟨Set.univ, Set.eq_singleton_iff_unique_mem.2 ⟨⟨v, trivial, h⟩, ?_⟩⟩
    rintro _ ⟨x, -, rfl⟩
    rw [cluster_eq_of_mem (h ▸ Set.mem_univ x : x ∈ cluster ⊤ A v), h]

private theorem comps_empty [Fintype ι] : comps (∅ : Set (Sym2 ι)) = Fintype.card ι := by
  have h (x : ι) : cluster (⊤ : SimpleGraph ι) ∅ x = {x} :=
    (cluster_subset (S := {x}) (Set.mem_singleton x) fun _ _ _ _ _ h ↦
      absurd h (Set.notMem_empty _)).antisymm (Set.singleton_subset_iff.2 (self_mem_cluster _ x))
  rw [comps, clusterCount, funext h, Set.ncard_image_of_injective _ Set.singleton_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card]

open Classical in
private theorem sign_aux [Finite ι] (E : Finset (Sym2 ι)) (A : Set (Sym2 ι)) :
    0 ≤ (-1 : ℤ) ^ (comps A + 1) *
      ∑ C ∈ E.powerset, if comps (A ∪ C) = 1 then (-1 : ℤ) ^ #C else 0 := by
  induction E using Finset.induction_on generalizing A with
  | empty =>
    rw [powerset_empty, sum_singleton, coe_empty, Set.union_empty]
    split_ifs with h
    · simp [h]
    · simp
  | insert e E he ih =>
    have h₁ : ∑ C ∈ E.powerset, (if comps (A ∪ (insert e C : Finset (Sym2 ι))) = 1 then
        (-1 : ℤ) ^ #(insert e C) else 0) =
        -∑ C ∈ E.powerset, if comps (insert e A ∪ C) = 1 then (-1 : ℤ) ^ #C else 0 := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun C hC ↦ ?_
      rw [card_insert_of_notMem fun h ↦ he (mem_powerset.1 hC h), coe_insert, Set.union_insert,
        Set.insert_union, pow_succ]
      split_ifs <;> simp
    rw [sum_powerset_insert he, h₁]
    have h₂ (B : Set (Sym2 ι)) := clusterCount_eq_insert_add (G := (⊤ : SimpleGraph ι))
      (Set.toFinite Set.univ) (e := e) (fun _ _ ↦ trivial) B
    by_cases hj : JoinsClusters ⊤ A e
    · have h₃ : comps A = comps (insert e A) + 1 := by simpa [hj, comps] using h₂ A
      have h₄ := ih A
      have h₅ := ih (insert e A)
      rw [h₃, pow_succ] at h₄ ⊢
      linarith
    · have h₃ (C : Finset (Sym2 ι)) : comps (A ∪ C) = comps (insert e A ∪ C) := by
        have := h₂ (A ∪ C)
        rwa [ite_eq_right fun h ↦ hj (h.anti Set.subset_union_left), add_zero, ← Set.insert_union]
          at this
      simp [h₃]

/-- **The sign of the Ursell function.** -/
theorem ursell_sign_nonneg [Fintype ι] (H : SimpleGraph ι) :
    0 ≤ (-1) ^ (Fintype.card ι + 1) * ursell H := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    have := sign_aux H.edgeFinset ∅
    simp only [comps_empty, Set.empty_union, comps_eq_one_iff] at this
    rwa [ursell, sum_filter]

theorem abs_ursell [Fintype ι] (H : SimpleGraph ι) :
    |ursell H| = (-1) ^ (Fintype.card ι + 1) * ursell H := by
  rw [← abs_of_nonneg (ursell_sign_nonneg H), abs_mul, abs_neg_one_pow, one_mul]

end Sign

/-! ## The decomposition by the component of a vertex -/

section Decomposition

variable [Fintype ι] [Fintype κ]

open Classical in
/-- The Ursell function of the graph induced on the range of `f`, as a sum over sets of edges of the
large graph. -/
theorem ursell_comap (H : SimpleGraph ι) (f : κ ↪ ι) (k : κ) :
    ursell (H.comap f) = ∑ C ∈ {e ∈ H.edgeFinset | ∀ x ∈ e, x ∈ Set.range f}.powerset with
      cluster ⊤ ((C : Finset (Sym2 ι)) : Set (Sym2 ι)) (f k) = Set.range f, (-1) ^ #C := by
  have hE : {e ∈ H.edgeFinset | ∀ x ∈ e, x ∈ Set.range f} =
      (H.comap f).edgeFinset.map f.sym2Map := by
    ext e
    induction e with | _ x y
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, mem_map]
    constructor
    · rintro ⟨h, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
      exact ⟨s(a, b), h, rfl⟩
    · rintro ⟨e, he, h⟩
      induction e with | _ a b
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact ⟨he.symm, ⟨b, rfl⟩, ⟨a, rfl⟩⟩
  have hc (C : Finset (Sym2 κ)) : cluster ⊤ (C.map f.sym2Map : Set (Sym2 ι)) (f k) =
      f '' cluster ⊤ (C : Set (Sym2 κ)) k := by
    refine (cluster_subset (S := f '' cluster ⊤ (C : Set (Sym2 κ)) k)
      ⟨k, self_mem_cluster _ k, rfl⟩ ?_).antisymm ?_
    · rintro _ - ⟨a, ha, rfl⟩ b hab h
      obtain ⟨e, he, h⟩ := mem_map.1 (mem_coe.1 h)
      induction e with | _ c d
      rcases Sym2.eq_iff.1 (show s(f c, f d) = s(f a, b) from h) with ⟨h', rfl⟩ | ⟨rfl, h'⟩
      · obtain rfl := f.injective h'
        exact ⟨d, mem_cluster_of_adj ha (fun h ↦ hab (h ▸ rfl)) he, rfl⟩
      · obtain rfl := f.injective h'
        exact ⟨c, mem_cluster_of_adj ha (fun h ↦ hab (h ▸ rfl)) (Sym2.eq_swap ▸ he), rfl⟩
    · refine Set.image_subset_iff.2 (cluster_subset (self_mem_cluster _ _) ?_)
      intro a _ ha b hab h
      exact mem_cluster_of_adj ha (fun h ↦ hab (f.injective h)) (mem_map_of_mem f.sym2Map h)
  have hp : ((H.comap f).edgeFinset.map f.sym2Map).powerset =
      (H.comap f).edgeFinset.powerset.map (mapEmbedding f.sym2Map).toEmbedding := by
    ext C
    simp [subset_map_iff, eq_comm]
  rw [hE, hp, sum_filter, sum_map, ursell, sum_filter]
  refine sum_congr rfl fun C _ ↦ ?_
  have : (cluster ⊤ (C.map f.sym2Map : Set (Sym2 ι)) (f k) = Set.range f) ↔
      (SimpleGraph.fromEdgeSet (C : Set (Sym2 κ))).Connected := by
    rw [hc, connected_fromEdgeSet_iff _ k, ← Set.image_univ, f.injective.image_injective.eq_iff]
  change _ = if cluster ⊤ ((C.map f.sym2Map : Finset (Sym2 ι)) : Set (Sym2 ι)) (f k) =
    Set.range f then (-1) ^ #(C.map f.sym2Map) else 0
  simp only [this, card_map]

theorem ursell_congr (H : SimpleGraph ι) (e : κ ≃ ι) : ursell (H.comap e) = ursell H := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl h =>
    have := e.symm.isEmpty
    simp
  | inr h =>
    obtain ⟨k⟩ := h
    refine (ursell_comap H e.toEmbedding k).trans ?_
    simp [ursell, connected_fromEdgeSet_iff _ (e k)]

open Classical in
/-- **Decomposition by the component of a vertex.** -/
theorem sum_ursell_mul_eq (H : SimpleGraph ι) (v : ι) :
    ∑ S : Finset ι with v ∈ S, ursell (H.comap (Subtype.val : {i // i ∈ S} → ι)) *
      (if H.comap (Subtype.val : {i // i ∉ S} → ι) = ⊥ then 1 else 0) =
      if H = ⊥ then 1 else 0 := by
  have h₀ (E : Finset (Sym2 ι)) : ∑ C ∈ E.powerset, (-1 : ℤ) ^ #C = if E = ∅ then 1 else 0 :=
    sum_powerset_neg_one_pow_card
  have h₁ : (if H = ⊥ then 1 else 0 : ℤ) = ∑ C ∈ H.edgeFinset.powerset, (-1 : ℤ) ^ #C := by
    rw [h₀]
    simp [SimpleGraph.edgeFinset_eq_empty]
  rw [h₁, ← sum_fiberwise_of_maps_to (s := H.edgeFinset.powerset)
    (t := {S : Finset ι | v ∈ S}) (g := fun C ↦ univ.filter (· ∈ cluster ⊤ (C : Set (Sym2 ι)) v))
    (fun C _ ↦ by simp [self_mem_cluster])]
  refine sum_congr rfl fun S hS ↦ ?_
  have hv : v ∈ S := (mem_filter.1 hS).2
  have h₃ : (if H.comap (Subtype.val : {i // i ∉ S} → ι) = ⊥ then 1 else 0 : ℤ) =
      ∑ C ∈ {e ∈ H.edgeFinset | ∀ x ∈ e, x ∉ S}.powerset, (-1 : ℤ) ^ #C := by
    rw [h₀]
    congr 1
    rw [eq_iff_iff, filter_eq_empty_iff, SimpleGraph.eq_bot_iff_forall_not_adj]
    constructor
    · intro h e he hS
      induction e with | _ x y
      exact h ⟨x, hS x (by simp)⟩ ⟨y, hS y (by simp)⟩ (by simpa using he)
    · intro h x y hxy
      refine h (x := s(x.1, y.1)) (by simpa using hxy) fun z hz ↦ ?_
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [x.2, y.2]
  have hr : Set.range (Function.Embedding.subtype (· ∈ S)) = (S : Set ι) := by
    ext; simp
  have h₂ : ursell (H.comap (Subtype.val : {i // i ∈ S} → ι)) =
      ∑ C ∈ {e ∈ H.edgeFinset | ∀ x ∈ e, x ∈ S}.powerset with
        cluster ⊤ ((C : Finset (Sym2 ι)) : Set (Sym2 ι)) v = S, (-1) ^ #C := by
    have h := ursell_comap H (Function.Embedding.subtype (· ∈ S)) ⟨v, hv⟩
    simp only [hr, mem_coe] at h
    exact h
  refine (congrArg₂ (· * ·) h₂ h₃).trans ?_
  rw [sum_mul_sum, ← sum_product']
  have hC {C : Finset (Sym2 ι)} : univ.filter (· ∈ cluster ⊤ (C : Set (Sym2 ι)) v) = S ↔
      cluster ⊤ (C : Set (Sym2 ι)) v = S := by
    simp [Finset.ext_iff, Set.ext_iff]
  refine sum_nbij' (fun D ↦ D.1 ∪ D.2)
    (fun C ↦ ({e ∈ C | ∀ x ∈ e, x ∈ S}, {e ∈ C | ∀ x ∈ e, x ∉ S})) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨C₁, C₂⟩ hD
    simp only [mem_product, mem_filter, mem_powerset, subset_iff] at hD
    obtain ⟨⟨h₄, h₅⟩, h₆⟩ := hD
    simp only [mem_filter, mem_powerset, hC]
    refine ⟨union_subset (fun e he ↦ (h₄ he).1) fun e he ↦ (h₆ he).1, h₅ ▸ cluster_congr ?_⟩
    intro a ha b _
    rw [h₅, mem_coe] at ha
    simp only [mem_coe, mem_union]
    exact (or_iff_left fun h ↦ (h₆ h).2 a (by simp) ha).symm
  · intro C hCS
    simp only [mem_filter, mem_powerset, hC] at hCS
    simp only [mem_product, mem_filter, mem_powerset]
    refine ⟨⟨filter_subset_filter _ hCS.1, hCS.2 ▸ cluster_congr ?_⟩, filter_subset_filter _ hCS.1⟩
    intro a ha b hab
    simp only [mem_coe, mem_filter]
    refine (and_iff_left_of_imp fun h z hz ↦ ?_).symm
    rw [← mem_coe, ← hCS.2]
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [ha, mem_cluster_of_adj ha hab h]
  · rintro ⟨C₁, C₂⟩ hD
    simp only [mem_product, mem_filter, mem_powerset, subset_iff] at hD
    obtain ⟨⟨h₄, -⟩, h₆⟩ := hD
    simp only [Prod.mk.injEq, Finset.ext_iff, mem_filter, mem_union]
    refine ⟨fun e ↦ ⟨fun ⟨h, h'⟩ ↦ h.resolve_right fun h ↦ ?_, fun h ↦ ⟨.inl h, (h₄ h).2⟩⟩,
      fun e ↦ ⟨fun ⟨h, h'⟩ ↦ h.resolve_left fun h ↦ ?_, fun h ↦ ⟨.inr h, (h₆ h).2⟩⟩⟩
    · exact (h₆ h).2 _ e.out_fst_mem (h' _ e.out_fst_mem)
    · exact h' _ e.out_fst_mem ((h₄ h).2 _ e.out_fst_mem)
  · intro C hCS
    simp only [mem_filter, mem_powerset, hC] at hCS
    ext e
    simp only [mem_union, mem_filter, ← and_or_left]
    refine and_iff_left_of_imp fun he ↦ ?_
    induction e with | _ x y
    have hxy : x ≠ y := (SimpleGraph.mem_edgeFinset.1 (hCS.1 he) : H.Adj x y).ne
    have h₄ : x ∈ S ↔ y ∈ S := by
      rw [← mem_coe, ← mem_coe, ← hCS.2]
      exact ⟨fun h ↦ mem_cluster_of_adj h hxy he,
        fun h ↦ mem_cluster_of_adj h hxy.symm (Sym2.eq_swap ▸ he)⟩
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    tauto
  · rintro ⟨C₁, C₂⟩ hD
    simp only [mem_product, mem_filter, mem_powerset, subset_iff] at hD
    rw [← pow_add, card_union_of_disjoint]
    exact disjoint_left.2 fun e h h' ↦ (hD.2 h').2 _ e.out_fst_mem ((hD.1.1 h).2 _ e.out_fst_mem)

end Decomposition

end TruthMines.Core.Probability.StatMech
