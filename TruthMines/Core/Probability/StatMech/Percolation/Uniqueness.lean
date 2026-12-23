module

public import TruthMines.Core.Probability.StatMech.Percolation.BasePoint
public import TruthMines.Core.Probability.StatMech.Percolation.ClusterMerging
public import TruthMines.Core.Probability.StatMech.Percolation.Lattice
public import TruthMines.Core.Probability.StatMech.Resampling

/-!
# Uniqueness of the infinite cluster

Let `G` be a connected, locally finite, vertex-transitive graph which is amenable: for every `ε > 0`
there is a finite set `Λ ≠ ∅` of vertices with at most `ε |Λ|` vertices outside `Λ` adjacent to `Λ`.
Then for every `p ∈ [0, 1]` there is almost surely at most one infinite open cluster
(`ae_cluster_eq_of_infinite`). The graph `ℤ^d` is an example
(`integerLattice_ae_cluster_eq_of_infinite`). If `θ(p) > 0`, there is almost surely an infinite
cluster by the zero-one law (`ae_exists_infinite_cluster`).

Proof of uniqueness. If the endpoints of an edge which meets `Λ` lie in distinct infinite clusters
without this edge, then these clusters meet the outer boundary of `Λ`. The Aizenman–Kesten–Newman
inequality bounds the mean number of such edges by a small multiple of `|Λ|`, so by transitivity
every single edge has this property with probability `0`. If there were two infinite clusters with
positive probability, one could open the edges of a path between them one by one. By insertion
tolerance some edge of the path would have the property with positive probability.

References: M. Aizenman, H. Kesten and C. M. Newman, *Comm. Math. Phys.* 111 (1987) 505–531;
R. M. Burton and M. Keane, *Comm. Math. Phys.* 121 (1989) 501–505, for another proof;
G. Grimmett, *Percolation*, 2nd ed., Section 8.2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V} {x y z : V}

variable (G) in
/-- The vertices `x` and `y` lie in two distinct infinite clusters. -/
def distinctInfinite (x y : V) : Set (Set (Sym2 V)) :=
  {ω | (cluster G ω x).Infinite ∧ (cluster G ω y).Infinite ∧ y ∉ cluster G ω x}

/-- Automorphisms map distinct infinite clusters to distinct infinite clusters. -/
theorem mem_distinctInfinite_map (φ : G ≃g G) {ω : Set (Sym2 V)} :
    ω ∈ distinctInfinite G (φ x) (φ y) ↔ Sym2.map φ ⁻¹' ω ∈ distinctInfinite G x y := by
  have hc (z : V) : (cluster G ω (φ z)).Infinite ↔ (cluster G (Sym2.map φ ⁻¹' ω) z).Infinite := by
    rw [← Set.infinite_image_iff (s := cluster G (Sym2.map φ ⁻¹' _) z) φ.injective.injOn]
    refine iff_of_eq (congrArg _ (Set.ext fun a ↦ ?_))
    obtain ⟨a, rfl⟩ := φ.surjective a
    rw [mem_cluster_map, φ.injective.mem_set_image]
  exact and_congr (hc x) (and_congr (hc y) (not_congr (mem_cluster_map φ)))

section LocallyFinite

variable [G.LocallyFinite]

/-! ## The outer boundary -/

variable (G) in
open Classical in
/-- The vertices outside `Λ` with a neighbour in `Λ`. -/
noncomputable def outerBoundary (Λ : Finset V) : Finset V :=
  (Λ.biUnion fun x ↦ G.neighborFinset x) \ Λ

@[simp]
theorem mem_outerBoundary {Λ : Finset V} : y ∈ outerBoundary G Λ ↔ y ∉ Λ ∧ ∃ x ∈ Λ, G.Adj x y := by
  classical
  simp [outerBoundary, and_comm]

/-- An infinite cluster which meets `Λ` reaches the outer boundary through edges meeting `Λ`. -/
theorem exists_mem_outerBoundary {Λ : Finset V} {ω : Set (Sym2 V)} (hx : x ∈ Λ)
    (hinf : (cluster G ω x).Infinite) :
    ∃ a ∈ outerBoundary G Λ, a ∈ cluster G (ω ∩ edgesMeeting G Λ) x := by
  by_contra! h
  have hsub : cluster G (ω ∩ edgesMeeting G Λ) x ⊆ Λ :=
    cluster_subset hx fun a ha haΛ b hab ho ↦ by
      by_contra hb
      exact h b (mem_outerBoundary.2 ⟨hb, a, haΛ, hab⟩) (mem_cluster_of_adj ha hab ho)
  refine hinf (Λ.finite_toSet.subset fun y hy ↦ hsub ?_)
  exact cluster_subset (S := cluster G (ω ∩ edgesMeeting G Λ) x) (self_mem_cluster _ x)
    (fun a _ ha b hab ho ↦ mem_cluster_of_adj ha hab
      ⟨ho, mem_edgesMeeting.2 ⟨hab, a, hsub ha, by simp⟩⟩) hy

theorem distinctInfinite_subset_mergeEvent {Λ : Finset V} (hx : x ∈ Λ) (hxy : G.Adj x y) :
    {ω | ω \ {s(x, y)} ∈ distinctInfinite G x y} ⊆
      mergeEvent G (edgesMeeting G Λ) (outerBoundary G Λ) s(x, y) := by
  rintro ω ⟨h₁, h₂, h₃⟩
  refine ⟨x, y, rfl, exists_mem_outerBoundary hx h₁, ?_,
    fun h ↦ h₃ (cluster_mono Set.inter_subset_left x h)⟩
  by_cases hy : y ∈ Λ
  · exact exists_mem_outerBoundary hy h₂
  · exact ⟨y, mem_outerBoundary.2 ⟨hy, x, hx, hxy⟩, self_mem_cluster _ y⟩

/-! ## Measurability -/

theorem measurableSet_mem_cluster (x y : V) : MeasurableSet {ω | y ∈ cluster G ω x} := by
  have h : {ω | y ∈ cluster G ω x} = ⋃ n, {ω | ConnectedIn G ω (graphBall G x n) x y} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hy ↦ exists_connectedIn_of_mem_cluster (S := fun n ↦ (graphBall G x n : Set V))
      (fun m n hmn z hz ↦ ?_) (fun z hz ↦ ?_) hy,
      fun ⟨n, hn⟩ ↦ mem_cluster_iff.2 (hn.mono subset_rfl (Set.subset_univ _))⟩
    · rw [SetLike.mem_coe, mem_graphBall] at hz ⊢
      exact hz.trans_le (by exact_mod_cast hmn)
    · have hr : G.Reachable x z := SimpleGraph.Reachable.mono inf_le_left hz
      refine ⟨G.dist x z + 1, ?_⟩
      rw [SetLike.mem_coe, mem_graphBall, ← hr.coe_dist_eq_edist]
      exact_mod_cast Nat.lt_succ_self _
  rw [h]
  exact .iUnion fun n ↦ measurableSet_connectedIn _ x y

theorem measurableSet_distinctInfinite (x y : V) : MeasurableSet (distinctInfinite G x y) :=
  (measurableSet_infinite_cluster x).inter
    ((measurableSet_infinite_cluster y).inter (measurableSet_mem_cluster x y).compl)

omit [G.LocallyFinite] in
private theorem measurable_sdiff_singleton (e : Sym2 V) :
    Measurable fun ω : Set (Sym2 V) ↦ ω \ {e} :=
  measurable_set_iff.2 fun i ↦ by
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact (measurable_set_mem i).and measurable_const

/-! ## No edge joins two infinite clusters -/

/-- The property of an edge to join two distinct infinite clusters is invariant under
automorphisms. -/
private theorem measure_distinctInfinite_map (φ : G ≃g G) (x y : V) (p : I) :
    setBer(G.edgeSet, p) {ω | ω \ {s(φ x, φ y)} ∈ distinctInfinite G (φ x) (φ y)} =
      setBer(G.edgeSet, p) {ω | ω \ {s(x, y)} ∈ distinctInfinite G x y} := by
  refine Eq.trans ?_ (setBernoulli_preimage_automorphism φ
    ((measurable_sdiff_singleton s(x, y)) (measurableSet_distinctInfinite x y)) p)
  congr 1
  ext ω
  have hω : Sym2.map φ ⁻¹' (ω \ {s(φ x, φ y)}) = Sym2.map φ ⁻¹' ω \ {s(x, y)} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, ← Sym2.map_mk,
      (Sym2.map.injective φ.injective).eq_iff]
  exact (mem_distinctInfinite_map φ).trans (by rw [hω]; rfl)

/-- On an amenable vertex-transitive graph the endpoints of an edge almost surely do not lie in
distinct infinite clusters after the edge is closed. -/
theorem measure_sdiff_mem_distinctInfinite (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hxy : G.Adj x y) :
    setBer(G.edgeSet, p) {ω | ω \ {s(x, y)} ∈ distinctInfinite G x y} = 0 := by
  classical
  choose φ hφ using htrans x
  rw [← measureReal_eq_zero_iff]
  set d := setBer(G.edgeSet, p).real {ω | ω \ {s(x, y)} ∈ distinctInfinite G x y}
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  let D : ℝ := G.degree x
  have hD : 0 ≤ D := Nat.cast_nonneg _
  obtain ⟨C, hC, hsum⟩ := exists_sum_mergeEvent_le (G := G) hp0 hp1
    (δ := ε / (8 * (D + 1))) (by positivity)
  obtain ⟨Λ, hΛ, hbd⟩ := hG (ε / (4 * (C + 1))) (by positivity)
  let F := edgesMeeting G Λ
  let m (e : Sym2 V) := setBer(G.edgeSet, p).real (mergeEvent G F (outerBoundary G Λ) e)
  -- The number of edges which meet `Λ`.
  have hF : (F.card : ℝ) ≤ D * Λ.card := by
    have h : F.card ≤ Λ.card * G.degree x := by
      refine Finset.card_biUnion_le_card_mul Λ (fun x ↦ G.incidenceFinset x) _ fun z _ ↦ ?_
      rw [SimpleGraph.card_incidenceFinset_eq_degree]
      have := (φ z).degree_eq x
      rw [hφ z] at this
      exact this.le
    rw [mul_comm]
    change (F.card : ℝ) ≤ Λ.card * (G.degree x : ℝ)
    exact_mod_cast h
  -- Every vertex `z ∈ Λ` has an edge `ψ z` of the same type as `s(x, y)`.
  let ψ (z : V) : Sym2 V := s(z, φ z y)
  have hadj (z : V) : G.Adj z (φ z y) := by
    have := (φ z).map_adj_iff.2 hxy
    rwa [hφ z] at this
  have hψF (z : V) (hz : z ∈ Λ) : ψ z ∈ F := mem_edgesMeeting.2 ⟨hadj z, z, hz, by simp [ψ]⟩
  have hd (z : V) (hz : z ∈ Λ) : d ≤ m (ψ z) := by
    have h := measure_distinctInfinite_map (φ z) x y p
    rw [hφ z] at h
    refine le_trans (le_of_eq ?_) (measureReal_mono
      (distinctInfinite_subset_mergeEvent hz (hadj z)))
    exact congrArg ENNReal.toReal h.symm
  have hfib (e : Sym2 V) : (Λ.filter fun z ↦ ψ z = e).card ≤ 2 := by
    induction e with | _ a b
    refine (Finset.card_le_card fun z hz ↦ ?_).trans (Finset.card_le_two (a := a) (b := b))
    have hz := (Finset.mem_filter.1 hz).2
    have : z ∈ s(a, b) := hz ▸ Sym2.mem_mk_left _ _
    simpa using this
  have h₁ : Λ.card * d ≤ 2 * ∑ e ∈ F, m e := by
    calc Λ.card * d = ∑ z ∈ Λ, d := by simp
      _ ≤ ∑ z ∈ Λ, m (ψ z) := Finset.sum_le_sum hd
      _ = ∑ e ∈ F, ∑ z ∈ Λ with ψ z = e, m (ψ z) :=
          (Finset.sum_fiberwise_of_maps_to hψF _).symm
      _ ≤ ∑ e ∈ F, 2 * m e := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.1 hz).2], Finset.sum_const,
            nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib e) measureReal_nonneg
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h₂ := hsum F (outerBoundary G Λ) (edgesMeeting_subset Λ)
  have hn : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ.card_pos
  have h₃ : 2 * (ε / (8 * (D + 1))) * F.card ≤ ε / 4 * Λ.card := by
    calc _ ≤ 2 * (ε / (8 * (D + 1))) * (D * Λ.card) := by gcongr
      _ = ε / 4 * Λ.card * (D / (D + 1)) := by field_simp; ring
      _ ≤ ε / 4 * Λ.card * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = _ := mul_one _
  have h₄ : C * (outerBoundary G Λ).card ≤ ε / 4 * Λ.card := by
    calc _ ≤ C * (ε / (4 * (C + 1)) * Λ.card) := by gcongr
      _ = ε / 4 * Λ.card * (C / (C + 1)) := by field_simp
      _ ≤ ε / 4 * Λ.card * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
      _ = _ := mul_one _
  refine le_of_mul_le_mul_left ?_ hn
  linarith

/-! ## Uniqueness -/

theorem countable_of_connected (hconn : G.Connected) : Countable V := by
  obtain ⟨o⟩ := hconn.nonempty
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n ↦
    (graphBall G o n).countable_toSet).mono fun z _ ↦ Set.mem_iUnion.2 ⟨G.dist o z + 1, ?_⟩)
  rw [SetLike.mem_coe, mem_graphBall, ← (hconn o z).coe_dist_eq_edist]
  exact_mod_cast Nat.lt_succ_self _

private theorem measure_distinctInfinite (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (p : I) (x y : V) : setBer(G.edgeSet, p) (distinctInfinite G x y) = 0 := by
  rcases p.2.1.eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := Subtype.ext h0.symm
    exact measure_mono_null (fun ω hω ↦ hω.1) ((measureReal_eq_zero_iff).1 (theta_zero (G := G) x))
  rcases p.2.2.eq_or_lt with h1 | h1
  · obtain rfl : p = 1 := Subtype.ext h1
    rw [setBernoulli_one, Measure.dirac_apply' _ (measurableSet_distinctInfinite x y),
      Set.indicator_of_notMem]
    refine fun h ↦ h.2.2 ((hconn x y).mono fun a b hab ↦ openGraph_adj.2 ⟨hab, hab⟩)
  -- Open the first edge `s(a, b)` of a path from `x` to `y`.
  obtain ⟨w⟩ := hconn x y
  induction w with
  | nil =>
    refine measure_mono_null (fun ω hω ↦ ?_) measure_empty
    exact hω.2.2 (self_mem_cluster ω _)
  | @cons a b c hab w ih =>
    refine measure_mono_null (t := {ω | ω \ {s(a, b)} ∈ distinctInfinite G a b} ∪
      {ω | insert s(a, b) ω ∈ distinctInfinite G b c}) ?_ (measure_union_null
      (measure_sdiff_mem_distinctInfinite htrans hG h0 h1 hab)
      (measure_insert_mem_eq_zero (measurableSet_distinctInfinite b c) hab h0 ih))
    rintro ω ⟨ha, hc, hac⟩
    have hsub (v : V) : cluster G ω v ⊆ cluster G (insert s(a, b) ω) v :=
      cluster_mono (Set.subset_insert _ _) v
    have hab' : b ∈ cluster G (insert s(a, b) ω) a :=
      mem_cluster_of_adj (self_mem_cluster _ a) hab (Set.mem_insert _ _)
    by_cases h : c ∈ cluster G (insert s(a, b) ω) a
    · -- The edge joins the two infinite clusters.
      have hbc := (cluster_insert_subset h).resolve_left hac
      have hba : b ∉ cluster G ω a := fun hb ↦ hac (mem_cluster_trans hb hbc)
      have hω : ω \ {s(a, b)} = ω := Set.sdiff_singleton_eq_self fun ho ↦
        hba (mem_cluster_of_adj (self_mem_cluster ω a) hab ho)
      refine .inl ?_
      rw [Set.mem_ofPred_eq, hω]
      exact ⟨ha, cluster_eq_of_mem hbc ▸ hc, hba⟩
    · exact .inr ⟨cluster_eq_of_mem hab' ▸ ha.mono (hsub a), hc.mono (hsub c),
        fun hbc ↦ h (mem_cluster_trans hab' hbc)⟩

/-- **Uniqueness of the infinite cluster** (Aizenman–Kesten–Newman, Burton–Keane). On a connected,
locally finite, vertex-transitive and amenable graph, two infinite open clusters are almost surely
equal, for every `p`. -/
theorem ae_cluster_eq_of_infinite (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (p : I) : ∀ᵐ ω ∂setBer(G.edgeSet, p), ∀ x y, (cluster G ω x).Infinite →
      (cluster G ω y).Infinite → cluster G ω x = cluster G ω y := by
  have := countable_of_connected hconn
  refine ae_all_iff.2 fun x ↦ ae_all_iff.2 fun y ↦ ?_
  refine (measure_eq_zero_iff_ae_notMem.1 (measure_distinctInfinite hconn htrans hG p x y)).mono
    fun ω hω hx hy ↦ ?_
  by_contra h
  exact hω ⟨hx, hy, fun hxy ↦ h (cluster_eq_of_mem hxy).symm⟩

omit [G.LocallyFinite] in
/-- Opening finitely many edges does not create an infinite cluster if there was none. -/
private theorem finite_cluster_union {ω D : Set (Sym2 V)} (hD : D.Finite)
    (h : ∀ x, (cluster G ω x).Finite) : ∀ x, (cluster G (D ∪ ω) x).Finite := by
  induction D, hD using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert e D _ _ ih =>
    intro v
    induction e with | _ a b
    refine ((ih v).union ((ih a).union (ih b))).subset (cluster_subset
      (.inl (self_mem_cluster _ v)) fun c _ hc z hcz ho ↦ ?_)
    rcases ho with (ho | ho) | ho
    · rcases Sym2.eq_iff.1 ho with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inr (.inr (self_mem_cluster _ z))
      · exact .inr (.inl (self_mem_cluster _ z))
    · exact hc.imp (mem_cluster_of_adj · hcz (.inl ho))
        (.imp (mem_cluster_of_adj · hcz (.inl ho)) (mem_cluster_of_adj · hcz (.inl ho)))
    · exact hc.imp (mem_cluster_of_adj · hcz (.inr ho))
        (.imp (mem_cluster_of_adj · hcz (.inr ho)) (mem_cluster_of_adj · hcz (.inr ho)))

/-- **Existence.** If `θ(p) > 0`, then almost surely there is an infinite open cluster. -/
theorem ae_exists_infinite_cluster [Countable V] {p : I} (h : 0 < theta G x p) :
    ∀ᵐ ω ∂setBer(G.edgeSet, p), ∃ y, (cluster G ω y).Infinite := by
  let A : Set (Set (Sym2 V)) := {ω | ∃ y, (cluster G ω y).Infinite}
  have hA : MeasurableSet A := by
    have : A = ⋃ y, {ω | (cluster G ω y).Infinite} := by ext; simp [A]
    exact this ▸ .iUnion measurableSet_infinite_cluster
  have h01 := measure_eq_zero_or_one_of_finite_symmDiff (u := G.edgeSet) hA (fun ω ω' hfin hω ↦ by
    by_contra h'
    obtain ⟨y, hy⟩ := hω
    have h' : ∀ x, (cluster G ω' x).Finite := by simpa [A] using h'
    refine hy ((finite_cluster_union hfin h' y).subset (cluster_mono (fun e he ↦ ?_) y))
    by_cases he' : e ∈ ω'
    · exact .inr he'
    · exact .inl (.inl ⟨he, he'⟩)) p
  refine (prob_compl_eq_zero_iff hA).2 (h01.resolve_left fun h0 ↦ h.ne' ?_)
  exact (measureReal_eq_zero_iff).2 (measure_mono_null (fun ω hω ↦ (⟨x, hω⟩ : ω ∈ A)) h0)

end LocallyFinite

/-! ## The lattice `ℤ^d` -/

variable {ι : Type*} [Fintype ι]

/-- The outer boundary of a large box in `ℤ^d` is small compared with the box. -/
theorem tendsto_card_outerBoundary_cube_div : Filter.Tendsto
    (fun n ↦ ((outerBoundary (integerLattice ι) (cube ι n)).card / (cube ι n).card : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (1 + 2 * (1 / ((2 * n : ℕ) + 1 : ℝ))) ^ Fintype.card ι - 1)
      Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_id.const_mul_atTop' two_pos)
    simpa using (((h.const_mul 2).const_add 1).pow (Fintype.card ι)).sub_const 1
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
  have hsub : cube ι n ⊆ cube ι (n + 1) := cube_mono n.le_succ
  have hbd : outerBoundary (integerLattice ι) (cube ι n) ⊆ cube ι (n + 1) \ cube ι n := by
    intro y hy
    obtain ⟨hy, x, hx, hxy⟩ := mem_outerBoundary.1 hy
    exact Finset.mem_sdiff.2 ⟨mem_cube_succ_of_adj hxy hx, hy⟩
  have h₁ : ((outerBoundary (integerLattice ι) (cube ι n)).card : ℝ) ≤
      (cube ι (n + 1)).card - (cube ι n).card := by
    rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
    exact_mod_cast Finset.card_le_card hbd
  have h₂ : ((cube ι (n + 1)).card : ℝ) =
      (1 + 2 * (1 / ((2 * n : ℕ) + 1 : ℝ))) ^ Fintype.card ι * (cube ι n).card := by
    rw [card_cube, card_cube]
    push_cast
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hpos : (0 : ℝ) < (cube ι n).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, by simp⟩
  rw [div_le_iff₀ hpos]
  linarith

/-- The lattice `ℤ^d` is amenable: it has finite sets whose outer boundary is small compared with
their size. -/
theorem integerLattice_exists_outerBoundary_le {ε : ℝ} (hε : 0 < ε) : ∃ Λ : Finset (ι → ℤ),
    Λ.Nonempty ∧ (outerBoundary (integerLattice ι) Λ).card ≤ ε * Λ.card := by
  obtain ⟨n, hn⟩ := ((tendsto_card_outerBoundary_cube_div (ι := ι)).eventually_le_const hε).exists
  have hne : (cube ι n).Nonempty := ⟨0, by simp⟩
  exact ⟨cube ι n, hne, (div_le_iff₀ (by exact_mod_cast hne.card_pos)).1 hn⟩

/-- **Uniqueness of the infinite cluster on `ℤ^d`.** For every `d` and every `p`, two infinite
open clusters of Bernoulli bond percolation on `ℤ^d` are almost surely equal. -/
theorem integerLattice_ae_cluster_eq_of_infinite (p : I) :
    ∀ᵐ ω ∂setBer((integerLattice ι).edgeSet, p), ∀ x y,
      (cluster (integerLattice ι) ω x).Infinite → (cluster (integerLattice ι) ω y).Infinite →
        cluster (integerLattice ι) ω x = cluster (integerLattice ι) ω y :=
  ae_cluster_eq_of_infinite integerLattice_connected integerLattice_transitive
    (fun _ ↦ integerLattice_exists_outerBoundary_le) p

end TruthMines.Core.Probability.StatMech
