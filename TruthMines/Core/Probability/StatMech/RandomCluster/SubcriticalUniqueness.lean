module

public import TruthMines.Core.Probability.StatMech.Potts.Decomposition
public import TruthMines.Core.Probability.StatMech.Potts.PhaseTransition
public import TruthMines.Core.Probability.StatMech.RandomCluster.ParameterUniqueness

/-!
# Uniqueness of the random-cluster measure in the subcritical phase

Let `G` be a locally finite graph with countably many vertices, and let `q ≥ 1`. If the wired
random-cluster measure in infinite volume has no infinite cluster, it is equal to the free one
(`infiniteRandomCluster_free_eq_wired_of_theta`). On a vertex-transitive graph this holds for all
`p < p_c(q)` (`infiniteRandomCluster_free_eq_wired_of_lt`). If the two measures are equal, then
random-cluster measures on finite sets of edges have no other limit, whatever configurations are
used as boundary conditions (`eq_infiniteRandomCluster_of_tendsto`).

Proof. Let `Λ` be a finite set of vertices, and let `C` be the set of the vertices of `Λ` which are
not joined to the outside of `Λ`. The event that `C` is a given set is determined by the edges which
do not lie within `C`, and all edges which leave `C` are closed. By the spatial Markov property the
edges within `C` have the law of the random-cluster measure with the free boundary condition, which
is dominated by the free measure in infinite volume. So for an edge `e` with endpoint `x ∈ Λ`

`φ¹ (e is open) ≤ φ¹ (x is joined to the outside of Λ) + φ⁰ (e is open)`

(`infiniteRandomCluster_mem_le`). As `Λ` increases, the first term on the right tends to the
probability that the cluster of `x` is infinite.

References: M. Aizenman, J. T. Chayes, L. Chayes and C. M. Newman, *J. Stat. Phys.* 50 (1988) 1–40,
Theorem A.2; G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Section 5.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ U C : Finset V} {p : I} {q : ℝ}
  {ω ω' : Set (Sym2 V)} {x : V}

open Classical in
variable (G) in
/-- The vertices of `Λ` which are not joined to the outside of `Λ` by open edges. -/
noncomputable def innerVertices (Λ : Finset V) (ω : Set (Sym2 V)) : Finset V :=
  Λ.filter fun x ↦ ¬Escapes G ω Set.univ Λ x

omit [G.LocallyFinite] in
theorem mem_innerVertices :
    x ∈ innerVertices G Λ ω ↔ x ∈ Λ ∧ ¬Escapes G ω Set.univ Λ x := by
  classical
  simp [innerVertices]

omit [G.LocallyFinite] in
/-- Open edges with one endpoint in `innerVertices G Λ ω` have both endpoints there. -/
private theorem mem_innerVertices_of_adj {a b : V} (ha : a ∈ innerVertices G Λ ω)
    (hab : G.Adj a b) (ho : s(a, b) ∈ ω) : b ∈ innerVertices G Λ ω := by
  by_contra hb
  refine (mem_innerVertices.1 ha).2 (Escapes.head
    (.of_adj (openGraph_adj.2 ⟨hab, ho⟩) (Set.mem_univ a) (Set.mem_univ b)) ?_)
  by_cases hbΛ : b ∈ Λ
  · exact by_contra fun h ↦ hb (mem_innerVertices.2 ⟨hbΛ, h⟩)
  · exact ⟨b, hbΛ, .refl (Set.mem_univ b)⟩

/-- An open edge which is not in `edgesWithin G C` has no endpoint in `C`, for
`C = innerVertices G Λ ω`. -/
private theorem mem_edgesWithin_innerVertices {a b : V} (ha : a ∈ innerVertices G Λ ω)
    (hab : G.Adj a b) (ho : s(a, b) ∈ ω) : s(a, b) ∈ edgesWithin G (innerVertices G Λ ω) := by
  refine mem_edgesWithin.2 ⟨hab, fun z hz ↦ ?_⟩
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  exacts [ha, mem_innerVertices_of_adj ha hab ho]

/-- The set of the vertices which are not joined to the outside is determined by the edges which do
not lie within this set. -/
theorem dependsOn_innerVertices (Λ C : Finset V) :
    DependsOn (coordEvent {ω | innerVertices G Λ ω = C}) (edgesWithin G C : Set (Sym2 V))ᶜ := by
  refine dependsOn_coordEvent_of_imp fun ω ω' H hω ↦ ?_
  obtain rfl : innerVertices G Λ ω = C := hω
  set C := innerVertices G Λ ω
  ext v
  constructor
  · intro hv
    by_contra hvC
    obtain ⟨hvΛ, hv'⟩ := mem_innerVertices.1 hv
    have he : Escapes G ω Set.univ Λ v := by_contra fun h ↦ hvC (mem_innerVertices.2 ⟨hvΛ, h⟩)
    refine hv' (he.transfer fun a _ b hab ho _ hb ↦ (H _ fun h ↦ ?_).1 ho)
    exact (mem_innerVertices.1 ((mem_edgesWithin.1 h).2 b (by simp))).2 hb
  · intro hv
    refine mem_innerVertices.2 ⟨(mem_innerVertices.1 hv).1, fun ⟨y, hy, hvy⟩ ↦ hy ?_⟩
    have hsub : cluster G ω' v ⊆ C := cluster_subset hv fun a _ ha b hab ho ↦ by
      by_cases h : s(a, b) ∈ edgesWithin G C
      · exact (mem_edgesWithin.1 h).2 b (by simp)
      · exact mem_innerVertices_of_adj ha hab ((H _ h).2 ho)
    exact (mem_innerVertices.1 (hsub (mem_cluster_iff.2 hvy))).1

/-- Given the set `C` of the vertices which are not joined to the outside, the edges within `C` have
the free boundary condition. -/
theorem measureReal_randomCluster_innerVertices (hq : 0 < q) (Λ : Finset V) (ω : Set (Sym2 V))
    {e : Sym2 V} (he : e ∈ edgesWithin G (innerVertices G Λ ω)) :
    (randomCluster G (edgesWithin G (innerVertices G Λ ω)) p q ω).real {ω | e ∈ ω} =
      (randomCluster G (edgesWithin G (innerVertices G Λ ω)) p q ∅).real {ω | e ∈ ω} := by
  set C := innerVertices G Λ ω
  have hw (s : Finset (Sym2 V)) : clusterWeight G (edgesWithin G C) p q ω s =
      clusterWeight G (edgesWithin G C) p q ∅ s := by
    rw [clusterWeight, clusterWeight, clusterCount, clusterCount]
    congr 3
    refine Set.image_congr fun x ⟨e, he, hx⟩ ↦ ?_
    have hxC : x ∈ C := (mem_edgesWithin.1 he).2 x hx
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (cluster_mono (fun a ha ↦ ?_) x)
    · refine (cluster_subset (S := {y | y ∈ C ∧ y ∈ cluster G (merge (edgesWithin G C) s ∅) x})
        ⟨hxC, self_mem_cluster _ x⟩ (fun a _ ⟨haC, ha⟩ b hab ho ↦ ?_) hy).2
      have h : s(a, b) ∈ edgesWithin G C := by
        by_contra h
        simp only [merge, Set.mem_ofPred_eq, h] at ho
        exact h (mem_edgesWithin_innerVertices haC hab (by simpa using ho))
      refine ⟨(mem_edgesWithin.1 h).2 b (by simp), mem_cluster_of_adj ha hab ?_⟩
      simpa [merge, h] using ho
    · simp only [merge, Set.mem_ofPred_eq] at ha ⊢
      tauto
  have hm := measurableSet_of_dependsOn (dependsOn_mem e)
  rw [measureReal_randomCluster hq hm, measureReal_randomCluster hq hm, partitionFunction,
    partitionFunction]
  have hb : boundaryEvent (edgesWithin G C) ω {ω | e ∈ ω} =
      boundaryEvent (edgesWithin G C) ∅ {ω | e ∈ ω} := by
    ext s
    simp [boundaryEvent, merge, he]
  rw [hb, funext hw]

variable [Countable V]

/-- The wired and the free measure give an edge at `x` the same probability to be open, up to the
probability that `x` is joined to the outside of `Λ`. -/
theorem infiniteRandomCluster_mem_le (hq : 1 ≤ q) (p : I) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hx : x ∈ e) (hxΛ : x ∈ Λ) :
    (infiniteRandomCluster G p q G.edgeSet).real {ω | e ∈ ω} ≤
      (infiniteRandomCluster G p q G.edgeSet).real {ω | Escapes G ω Set.univ Λ x} +
        (infiniteRandomCluster G p q ∅).real {ω | e ∈ ω} := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have h₁ := isInfiniteVolumeLimit (G := G) hq p (.inr rfl)
  have hm := measurableSet_of_dependsOn (dependsOn_mem e)
  have hE : DependsOn (coordEvent {ω | Escapes G ω Set.univ Λ x}) (edgesMeeting G Λ) :=
    (dependsOn_escapes Λ Set.univ x).mono fun _ h ↦ h.1
  refine le_of_tendsto_of_tendsto (h₁.tendsto _ _ (dependsOn_mem e))
    ((h₁.tendsto _ _ hE).add_const _)
    ((eventually_ge_atTop ((edgesMeeting G Λ).subtype (· ∈ G.edgeSet))).mono fun D hD ↦ ?_)
  have hsub : edgesMeeting G Λ ⊆ edgePairs D := fun a ha ↦
    (mem_edgePairs (edgesMeeting_subset Λ ha)).2 (hD (by simpa using ha))
  set μ := randomCluster G (edgePairs D) p q G.edgeSet
  have : IsProbabilityMeasure μ := isProbabilityMeasure_randomCluster hq₀
  let B (C : Finset V) : Set (Set (Sym2 V)) := {ω | innerVertices G Λ ω = C}
  let P := Λ.powerset.filter fun C ↦ x ∈ C
  have hBm (C : Finset V) : MeasurableSet (B C) := by
    have : B C = ⋂ y, {ω | y ∈ innerVertices G Λ ω ↔ y ∈ C} := by
      ext ω; simp [B, Finset.ext_iff]
    rw [this]
    refine .iInter fun y ↦ ?_
    simp only [mem_innerVertices]
    exact ((MeasurableSet.const _).inter (measurableSet_escapes Λ _ y).compl).iff (.const _)
  have hcover : {ω | e ∈ ω} ⊆ {ω | Escapes G ω Set.univ Λ x} ∪ ⋃ C ∈ P, {ω | e ∈ ω} ∩ B C := by
    intro ω hω
    by_cases h : Escapes G ω Set.univ Λ x
    · exact .inl h
    · refine .inr (Set.mem_biUnion (x := innerVertices G Λ ω) ?_ ⟨hω, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun y hy ↦ (mem_innerVertices.1 hy).1,
        mem_innerVertices.2 ⟨hxΛ, h⟩⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset V)) B := fun C _ C' _ hne ↦
    Set.disjoint_left.2 fun ω h h' ↦ hne (h.symm.trans h')
  have hterm (C : Finset V) (hC : C ∈ P) : μ.real ({ω | e ∈ ω} ∩ B C) ≤
      (infiniteRandomCluster G p q ∅).real {ω | e ∈ ω} * μ.real (B C) := by
    obtain ⟨hCΛ, hxC⟩ := Finset.mem_filter.1 hC
    have hEF : edgesWithin G C ⊆ edgePairs D :=
      (edgesWithin_subset_edgesMeeting (Finset.mem_powerset.1 hCΛ)).trans hsub
    rw [← setIntegral_randomCluster_volume hq₀ hEF hm (hBm C) (dependsOn_innerVertices Λ C)]
    by_cases heC : e ∈ edgesWithin G C
    · rw [setIntegral_congr_fun (hBm C) (g := fun _ ↦
        (randomCluster G (edgesWithin G C) p q ∅).real {ω | e ∈ ω}) fun ω hω ↦ ?_,
        setIntegral_const, smul_eq_mul, mul_comm]
      · exact mul_le_mul_of_nonneg_right (randomCluster_free_le_infinite hq p
          (fun a ha ↦ (mem_edgesWithin.1 ha).1) (dependsOn_mem e) (isUpperSet_mem e))
            measureReal_nonneg
      · obtain rfl : innerVertices G Λ ω = C := hω
        exact measureReal_randomCluster_innerVertices hq₀ Λ ω heC
    · rw [setIntegral_congr_fun (hBm C) (g := fun _ ↦ 0) fun ω hω ↦ ?_, setIntegral_const,
        smul_zero]
      · exact mul_nonneg measureReal_nonneg measureReal_nonneg
      · -- The edge `e` is closed, because otherwise it would lie within `C`.
        obtain rfl : innerVertices G Λ ω = C := hω
        have heω : e ∉ ω := fun ho ↦ heC <| by
          induction e with | _ a b
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact mem_edgesWithin_innerVertices hxC he ho
          · rw [Sym2.eq_swap] at ho ⊢
            exact mem_edgesWithin_innerVertices hxC (SimpleGraph.Adj.symm he) ho
        dsimp only
        rw [measureReal_randomCluster hq₀ hm]
        have : boundaryEvent (edgesWithin G (innerVertices G Λ ω)) ω {ω | e ∈ ω} = ∅ := by
          ext s; simp [boundaryEvent, merge, heC, heω]
        simp [this]
  calc μ.real {ω | e ∈ ω} ≤ μ.real {ω | Escapes G ω Set.univ Λ x} +
        ∑ C ∈ P, μ.real ({ω | e ∈ ω} ∩ B C) :=
        (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
    _ ≤ μ.real {ω | Escapes G ω Set.univ Λ x} +
        ∑ C ∈ P, (infiniteRandomCluster G p q ∅).real {ω | e ∈ ω} * μ.real (B C) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← measureReal_biUnion_finset hdisj fun C _ ↦ hBm C]
        exact add_le_add le_rfl (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one)

/-- **Uniqueness without percolation.** If the wired random-cluster measure has almost surely no
infinite cluster, it is equal to the free random-cluster measure. -/
theorem infiniteRandomCluster_free_eq_wired_of_theta (hq : 1 ≤ q)
    (h : ∀ x, randomClusterTheta G G.edgeSet x p q = 0) :
    infiniteRandomCluster G p q ∅ = infiniteRandomCluster G p q G.edgeSet := by
  have := (isInfiniteVolumeLimit (G := G) hq p (.inr rfl)).isProbabilityMeasure
  refine infiniteRandomCluster_free_eq_wired_of_forall_mem hq fun e he ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e := ⟨_, e.out_fst_mem⟩
  have hlim := (tendsto_measureReal_escapes (G := G) (infiniteRandomCluster G p q G.edgeSet)
    x).add_const ((infiniteRandomCluster G p q ∅).real {ω | e ∈ ω})
  rw [← randomClusterTheta, h x, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop {x}).mono fun Λ hΛ ↦
    infiniteRandomCluster_mem_le hq p he hx (Finset.singleton_subset_iff.1 hΛ))

omit [G.LocallyFinite] in
/-- If the free and the wired random-cluster measure are equal, then this is the only limit of
random-cluster measures on finite sets of edges which increase to all edges, with any
configurations as boundary conditions. -/
theorem eq_infiniteRandomCluster_of_tendsto (hq : 1 ≤ q)
    (h : infiniteRandomCluster G p q ∅ = infiniteRandomCluster G p q G.edgeSet) {κ : Type*}
    {L : Filter κ} [L.NeBot] {E : κ → Finset G.edgeSet} (hE : Tendsto E L atTop)
    {η : κ → Set (Sym2 V)} (hη : ∀ k, η k ⊆ G.edgeSet) {μ : Measure (Set (Sym2 V))}
    [IsProbabilityMeasure μ]
    (hμ : ∀ (F : Finset (Sym2 V)) (A : Set (Set (Sym2 V))), DependsOn (coordEvent A) F →
      Tendsto (fun k ↦ (randomCluster G (edgePairs (E k)) p q (η k)).real A) L (𝓝 (μ.real A))) :
    μ = infiniteRandomCluster G p q ∅ := by
  have := (isInfiniteVolumeLimit (G := G) hq p (.inl rfl)).isProbabilityMeasure
  have key {A : Set (Set (Sym2 V))} (hAm : MeasurableSet A) (hA : IsUpperSet A) :
      μ.real A = (infiniteRandomCluster G p q ∅).real A := by
    have := infiniteRandomCluster_mem_Icc_of_tendsto hq hE hη hμ hAm hA
    rw [← h, Set.Icc_self] at this
    exact this
  exact measure_eq_of_le_of_forall_mem (fun F A hAF hA ↦
    (key (measurableSet_of_dependsOn hAF) hA).le) fun e ↦
      key (measurableSet_of_dependsOn (dependsOn_mem e)) (isUpperSet_mem e)

/-- **Uniqueness of the random-cluster measure in the subcritical phase.** On a countable, locally
finite, vertex-transitive graph the free and the wired random-cluster measure are equal for
`p < p_c(q)`, where `p_c(q)` is the critical probability of the wired measure. -/
theorem infiniteRandomCluster_free_eq_wired_of_lt
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V)
    (hp : (p : ℝ) < randomClusterCriticalProbability G G.edgeSet o q) :
    infiniteRandomCluster G p q ∅ = infiniteRandomCluster G p q G.edgeSet :=
  infiniteRandomCluster_free_eq_wired_of_theta hq fun x ↦ by
    obtain ⟨φ, rfl⟩ := htrans o x
    rw [randomClusterTheta_automorphism hq (.inr rfl)]
    exact randomClusterTheta_eq_zero_of_lt hq (.inr rfl) hp

omit [G.LocallyFinite] in
/-- For `p = 1` all edges are open. -/
theorem infiniteRandomCluster_mem_one (hq : 1 ≤ q) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : (infiniteRandomCluster G 1 q ∅).real {ω | e ∈ ω} = 1 := by
  have := (isInfiniteVolumeLimit (G := G) hq 1 (.inl rfl)).isProbabilityMeasure
  refine measureReal_le_one.antisymm ?_
  have hq₀ : 0 < q := one_pos.trans_le hq
  refine le_trans (le_of_eq ?_) (randomCluster_free_le_infinite (E := {e}) hq 1 (by simpa using he)
    (dependsOn_mem e) fun _ _ h h' ↦ h h')
  classical
  rw [measureReal_randomCluster hq₀ (measurableSet_of_dependsOn (dependsOn_mem e)), eq_comm,
    div_eq_one_iff_eq (partitionFunction_pos hq₀).ne', partitionFunction]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  by_cases h : e ∈ s
  · exact Set.indicator_of_mem (by simp [boundaryEvent, merge, h]) _
  · rw [Set.indicator_of_notMem (by simp [boundaryEvent, merge, h]), clusterWeight, traceWeight]
    simp [h]

end TruthMines.Core.Probability.StatMech
