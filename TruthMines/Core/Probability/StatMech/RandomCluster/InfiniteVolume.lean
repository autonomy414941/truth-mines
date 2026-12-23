module

public import TruthMines.Core.Probability.StatMech.LocalConvergence
public import TruthMines.Core.Probability.StatMech.RandomCluster.SpatialMarkov

/-!
# Random-cluster measures in infinite volume

Let `G` be a graph with countably many vertices, and let `q ≥ 1`. As the finite set `E` of edges
increases to the set of all edges of `G`, the random-cluster measures on `E` with the free boundary
condition `∅` converge on all events which depend on finitely many edges, and so do those with the
wired boundary condition `G.edgeSet` (`exists_isInfiniteVolumeLimit`). The limits are the free and
the wired random-cluster measures `infiniteRandomCluster G p q ∅` and
`infiniteRandomCluster G p q G.edgeSet`. This file proves for all measurable increasing events:

* `infiniteRandomCluster_fkg`: positive association;
* `infiniteRandomCluster_le_of_le` and `infiniteRandomCluster_le_of_odds_le`: the comparison
  inequalities in `p`, `q` and the boundary condition;
* `infiniteRandomCluster_mem_Icc_of_tendsto`: every limit of random-cluster measures with arbitrary
  boundary conditions lies between the free and the wired measure;
* `infiniteRandomCluster_automorphism`: invariance under automorphisms of `G`;
* `infiniteRandomCluster_one`: for `q = 1` both measures are Bernoulli percolation.

The boundary conditions are configurations of `G`. Two infinite clusters of a boundary condition
count as different clusters.

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Theorem 4.19 (a)–(c), Theorem
4.17 (c) for positive association, and Proposition 4.28 (a) for the comparison inequalities. Part
(d) of Theorem 4.19, tail-triviality, is not proved here.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} {p p₁ p₂ : I} {q q₁ q₂ : ℝ}
  {ξ ξ₁ ξ₂ : Set (Sym2 V)} {A B : Set (Set (Sym2 V))} {μ : Measure (Set (Sym2 V))}

/-- A finite set of edges of `G` as a set of pairs of vertices. -/
def edgePairs (E : Finset G.edgeSet) : Finset (Sym2 V) := E.map (.subtype _)

theorem edgePairs_subset (E : Finset G.edgeSet) : ↑(edgePairs E) ⊆ G.edgeSet := fun e he ↦ by
  obtain ⟨e, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 he)
  exact e.2

theorem mem_edgePairs {E : Finset G.edgeSet} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ edgePairs E ↔ ⟨e, he⟩ ∈ E := by
  simp [edgePairs, he]

theorem edgePairs_mono {E F : Finset G.edgeSet} (h : E ⊆ F) : edgePairs E ⊆ edgePairs F :=
  Finset.map_subset_map.2 h

variable (G) in
/-- The law `μ` is the limit of the random-cluster measures with boundary condition `ξ` over all
finite sets of edges of `G`. -/
structure IsInfiniteVolumeLimit (p : I) (q : ℝ) (ξ : Set (Sym2 V))
    (μ : Measure (Set (Sym2 V))) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  tendsto : ∀ (F : Finset (Sym2 V)) (A : Set (Set (Sym2 V))), DependsOn (coordEvent A) F →
    Tendsto (fun E : Finset G.edgeSet ↦ (randomCluster G (edgePairs E) p q ξ).real A) atTop
      (𝓝 (μ.real A))

open Classical in
variable (G) in
/-- The random-cluster measure in infinite volume with boundary condition `ξ`. For `q ≥ 1` it exists
if `ξ = ∅` (free) or `ξ = G.edgeSet` (wired). It is defined as `0` if there is no limit. -/
noncomputable def infiniteRandomCluster (p : I) (q : ℝ) (ξ : Set (Sym2 V)) :
    Measure (Set (Sym2 V)) :=
  if h : ∃ μ, IsInfiniteVolumeLimit G p q ξ μ then h.choose else 0

/-! ## Existence -/

theorem IsInfiniteVolumeLimit.eq {ν : Measure (Set (Sym2 V))}
    (hμ : IsInfiniteVolumeLimit G p q ξ μ) (hν : IsInfiniteVolumeLimit G p q ξ ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact measure_ext_of_subset fun K ↦ tendsto_nhds_unique
    (hμ.tendsto K _ (dependsOn_subset K)) (hν.tendsto K _ (dependsOn_subset K))

section Countable

variable [Countable V]

/-- **The free and the wired random-cluster measure exist** for `q ≥ 1`. -/
theorem exists_isInfiniteVolumeLimit (hq : 1 ≤ q) (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) :
    ∃ μ, IsInfiniteVolumeLimit G p q ξ μ := by
  have hprob (E : Finset G.edgeSet) :=
    isProbabilityMeasure_randomCluster (G := G) (E := edgePairs E) (p := p) (ξ := ξ)
      (one_pos.trans_le hq)
  obtain ⟨μ, h₁, h₂⟩ := exists_measure_tendsto (L := atTop) hprob fun K ↦ by
    have hm := measurableSet_of_dependsOn (dependsOn_subset K)
    have hu : IsUpperSet {ω : Set (Sym2 V) | ↑K ⊆ ω} := fun _ _ h h' ↦ h'.trans h
    rcases hξ with rfl | rfl
    · refine ⟨_, tendsto_atTop_ciSup (fun E F hEF ↦ randomCluster_free_le hq
        (edgePairs_mono hEF) hm hu) ⟨1, ?_⟩⟩
      rintro _ ⟨E, rfl⟩
      have := hprob E
      exact measureReal_le_one
    · refine ⟨_, tendsto_atTop_ciInf (fun E F hEF ↦ randomCluster_le_wired hq
        (edgePairs_mono hEF) (edgePairs_subset F) subset_rfl hm hu) ⟨0, ?_⟩⟩
      rintro _ ⟨E, rfl⟩
      exact measureReal_nonneg
  exact ⟨μ, h₁, h₂⟩

theorem isInfiniteVolumeLimit (hq : 1 ≤ q) (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) :
    IsInfiniteVolumeLimit G p q ξ (infiniteRandomCluster G p q ξ) := by
  have h := exists_isInfiniteVolumeLimit hq p hξ
  rw [infiniteRandomCluster, dite_eq_left h]
  exact h.choose_spec

/-- The free measure on a finite set of edges is dominated by the free measure in infinite
volume. -/
theorem randomCluster_free_le_infinite (hq : 1 ≤ q) (p : I) {E F : Finset (Sym2 V)}
    (hE : ↑E ⊆ G.edgeSet) (hAF : DependsOn (coordEvent A) F) (hA : IsUpperSet A) :
    (randomCluster G E p q ∅).real A ≤ (infiniteRandomCluster G p q ∅).real A := by
  classical
  refine ge_of_tendsto ((isInfiniteVolumeLimit hq p (.inl rfl)).tendsto F A hAF)
    ((eventually_ge_atTop (E.subtype (· ∈ G.edgeSet))).mono fun D hD ↦ ?_)
  refine randomCluster_free_le hq (fun e he ↦ ?_) (measurableSet_of_dependsOn hAF) hA
  exact (mem_edgePairs (hE he)).2 (hD (by simpa using he))

/-- The wired measure on a finite set of edges dominates the wired measure in infinite volume. -/
theorem infinite_le_randomCluster_wired (hq : 1 ≤ q) (p : I) {E F : Finset (Sym2 V)}
    (hE : ↑E ⊆ G.edgeSet) (hAF : DependsOn (coordEvent A) F) (hA : IsUpperSet A) :
    (infiniteRandomCluster G p q G.edgeSet).real A ≤ (randomCluster G E p q G.edgeSet).real A := by
  classical
  refine le_of_tendsto ((isInfiniteVolumeLimit hq p (.inr rfl)).tendsto F A hAF)
    ((eventually_ge_atTop (E.subtype (· ∈ G.edgeSet))).mono fun D hD ↦ ?_)
  refine randomCluster_le_wired hq (fun e he ↦ ?_) (edgePairs_subset D) subset_rfl
    (measurableSet_of_dependsOn hAF) hA
  exact (mem_edgePairs (hE he)).2 (hD (by simpa using he))

/-- Pairs of vertices which are not edges of `G` are almost surely closed. -/
theorem infiniteRandomCluster_mem_eq_zero (hq : 1 ≤ q) (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    {e : Sym2 V} (he : e ∉ G.edgeSet) : (infiniteRandomCluster G p q ξ).real {ω | e ∈ ω} = 0 := by
  have h := isInfiniteVolumeLimit (G := G) hq p hξ
  have hd := dependsOn_mem e
  refine tendsto_nhds_unique (h.tendsto _ _ hd) (tendsto_const_nhds.congr fun E ↦ ?_)
  rw [measureReal_randomCluster (one_pos.trans_le hq) (measurableSet_of_dependsOn hd)]
  have h₁ : e ∉ edgePairs E := fun h ↦ he (edgePairs_subset E h)
  have h₂ : e ∉ ξ := by rcases hξ with rfl | rfl <;> simp [he]
  have : boundaryEvent (edgePairs E) ξ {ω | e ∈ ω} = ∅ := by
    ext s
    simp [boundaryEvent, merge, h₁, h₂]
  simp [this]

/-! ## Positive association and comparison -/

/-- **Positive association** of the free and the wired random-cluster measure. -/
theorem infiniteRandomCluster_fkg (hq : 1 ≤ q) (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (infiniteRandomCluster G p q ξ).real A * (infiniteRandomCluster G p q ξ).real B ≤
      (infiniteRandomCluster G p q ξ).real (A ∩ B) := by
  have h := isInfiniteVolumeLimit hq p hξ
  have := h.isProbabilityMeasure
  refine measureReal_mul_le_of_local (fun F A B hAF hBF hA hB ↦ ?_) hAm hBm hA hB
  have hAB : DependsOn (coordEvent (A ∩ B)) F := by
    simpa using dependsOn_coordEvent_inter hAF hBF
  exact le_of_tendsto_of_tendsto' ((h.tendsto F A hAF).mul (h.tendsto F B hBF))
    (h.tendsto F _ hAB) fun E ↦ randomCluster_fkg hq (measurableSet_of_dependsOn hAF)
      (measurableSet_of_dependsOn hBF) hA hB

private theorem le_of_finite (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hξ₁ : ξ₁ = ∅ ∨ ξ₁ = G.edgeSet)
    (hξ₂ : ξ₂ = ∅ ∨ ξ₂ = G.edgeSet) (h : ∀ (E : Finset (Sym2 V)) (A : Set (Set (Sym2 V))),
      MeasurableSet A → IsUpperSet A →
        (randomCluster G E p₁ q₁ ξ₁).real A ≤ (randomCluster G E p₂ q₂ ξ₂).real A)
    (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (infiniteRandomCluster G p₁ q₁ ξ₁).real A ≤ (infiniteRandomCluster G p₂ q₂ ξ₂).real A := by
  have h₁ := isInfiniteVolumeLimit hq₁ p₁ hξ₁
  have h₂ := isInfiniteVolumeLimit hq₂ p₂ hξ₂
  have := h₁.isProbabilityMeasure
  have := h₂.isProbabilityMeasure
  exact measureReal_le_of_local (fun F A hAF hA ↦ le_of_tendsto_of_tendsto' (h₁.tendsto F A hAF)
    (h₂.tendsto F A hAF) fun E ↦ h _ A (measurableSet_of_dependsOn hAF) hA) hAm hA

/-- **Comparison** in infinite volume: the measure increases stochastically if `p` increases, `q`
decreases and the boundary condition increases. -/
theorem infiniteRandomCluster_le_of_le (hp : p₁ ≤ p₂) (hq₂ : 1 ≤ q₂) (hq : q₂ ≤ q₁)
    (hξ₁ : ξ₁ = ∅ ∨ ξ₁ = G.edgeSet) (hξ₂ : ξ₂ = ∅ ∨ ξ₂ = G.edgeSet) (hξ : ξ₁ ⊆ ξ₂)
    (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (infiniteRandomCluster G p₁ q₁ ξ₁).real A ≤ (infiniteRandomCluster G p₂ q₂ ξ₂).real A :=
  le_of_finite (hq₂.trans hq) hq₂ hξ₁ hξ₂ (fun _ _ hAm hA ↦ randomCluster_le_of_le hp
    (one_pos.trans_le hq₂) hq (hq₂.trans hq) hξ hAm hA) hAm hA

/-- **Comparison** in infinite volume: the measure increases stochastically if `q` and
`p / (q (1 - p))` increase, here without division, and the boundary condition increases. -/
theorem infiniteRandomCluster_le_of_odds_le (hq₁ : 1 ≤ q₁) (hq : q₁ ≤ q₂)
    (hp : p₁ * (1 - p₂) * q₂ ≤ (1 - p₁) * p₂ * q₁) (hξ₁ : ξ₁ = ∅ ∨ ξ₁ = G.edgeSet)
    (hξ₂ : ξ₂ = ∅ ∨ ξ₂ = G.edgeSet) (hξ : ξ₁ ⊆ ξ₂) (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (infiniteRandomCluster G p₁ q₁ ξ₁).real A ≤ (infiniteRandomCluster G p₂ q₂ ξ₂).real A :=
  le_of_finite hq₁ (hq₁.trans hq) hξ₁ hξ₂ (fun _ _ hAm hA ↦ randomCluster_le_of_odds_le
    (one_pos.trans_le hq₁) hq (hq₁.trans hq) hp hξ hAm hA) hAm hA

/-- **Extremality.** Let `μ` be a limit of random-cluster measures on finite sets of edges which
increase to all edges, with arbitrary boundary conditions. Then `μ` lies between the free and the
wired measure. -/
theorem infiniteRandomCluster_mem_Icc_of_tendsto (hq : 1 ≤ q) {κ : Type*} {L : Filter κ} [L.NeBot]
    {E : κ → Finset G.edgeSet} (hE : Tendsto E L atTop) {η : κ → Set (Sym2 V)}
    (hη : ∀ k, η k ⊆ G.edgeSet) [IsProbabilityMeasure μ]
    (hμ : ∀ (F : Finset (Sym2 V)) (A : Set (Set (Sym2 V))), DependsOn (coordEvent A) F →
      Tendsto (fun k ↦ (randomCluster G (edgePairs (E k)) p q (η k)).real A) L (𝓝 (μ.real A)))
    (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    μ.real A ∈ Set.Icc ((infiniteRandomCluster G p q ∅).real A)
      ((infiniteRandomCluster G p q G.edgeSet).real A) := by
  have h₀ := isInfiniteVolumeLimit (G := G) hq p (.inl rfl)
  have h₁ := isInfiniteVolumeLimit (G := G) hq p (.inr rfl)
  have := h₀.isProbabilityMeasure
  have := h₁.isProbabilityMeasure
  have hq₀ : 0 < q := one_pos.trans_le hq
  constructor
  · refine measureReal_le_of_local (fun F A hAF hA ↦ ?_) hAm hA
    exact le_of_tendsto_of_tendsto' ((h₀.tendsto F A hAF).comp hE) (hμ F A hAF) fun k ↦
      randomCluster_le_of_le le_rfl hq₀ le_rfl hq (Set.empty_subset _)
        (measurableSet_of_dependsOn hAF) hA
  · refine measureReal_le_of_local (fun F A hAF hA ↦ ?_) hAm hA
    exact le_of_tendsto_of_tendsto' (hμ F A hAF) ((h₁.tendsto F A hAF).comp hE) fun k ↦
      randomCluster_le_of_le le_rfl hq₀ le_rfl hq (hη k) (measurableSet_of_dependsOn hAF) hA

/-! ## Bernoulli percolation -/

/-- For `q = 1` the random-cluster measures in infinite volume are Bernoulli percolation. -/
theorem infiniteRandomCluster_one (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) :
    infiniteRandomCluster G p 1 ξ = setBer(G.edgeSet, p) := by
  classical
  refine (isInfiniteVolumeLimit le_rfl p hξ).eq ⟨inferInstance, fun F A hA ↦ ?_⟩
  have hξG : ξ ⊆ G.edgeSet := by rcases hξ with rfl | rfl <;> simp
  let E₀ : Finset G.edgeSet := F.subtype (· ∈ G.edgeSet)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop E₀).mono fun E hE ↦ ?_)
  change _ = (randomCluster G (edgePairs E) p 1 ξ).real A
  rw [measureReal_randomCluster_one (edgePairs_subset E) (measurableSet_of_dependsOn hA)]
  refine measureReal_congr ?_
  filter_upwards [setBernoulli_ae_subset (u := G.edgeSet) (p := p)] with ω hω
  refine propext (dependsOn_coordEvent_iff.1 hA fun e he ↦ ?_)
  by_cases heG : e ∈ G.edgeSet
  · have : e ∈ edgePairs E := (mem_edgePairs heG).2 (hE (by simpa [E₀] using he))
    simp [merge, this]
  · have h₁ : e ∉ edgePairs E := fun h ↦ heG (edgePairs_subset E h)
    have h₂ : e ∉ ω := fun h ↦ heG (hω h)
    have h₃ : e ∉ ξ := fun h ↦ heG (hξG h)
    simp [merge, h₁, h₂, h₃]

/-! ## Automorphisms -/

variable {G' : SimpleGraph V}

/-- The action of an isomorphism on pairs of vertices. -/
private def pairMap (φ : G ≃g G') : Sym2 V ↪ Sym2 V := ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩

omit [Countable V] in
private theorem clusterCount_map (φ : G ≃g G') (Λ : Set V) (ω : Set (Sym2 V)) :
    clusterCount G' (φ '' Λ) ω = clusterCount G Λ (Sym2.map φ ⁻¹' ω) := by
  have h (x : V) : cluster G' ω (φ x) = φ '' cluster G (Sym2.map φ ⁻¹' ω) x := by
    ext y
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [mem_cluster_map, φ.injective.mem_set_image]
  rw [clusterCount, clusterCount, Set.image_image, Set.image_congr fun x _ ↦ h x,
    ← Set.image_image (fun C ↦ φ '' C), Set.ncard_image_of_injective _ φ.injective.image_injective]

omit [Countable V] in
/-- An isomorphism of graphs maps random-cluster measures to random-cluster measures. -/
theorem measureReal_randomCluster_map (hq : 0 < q) (φ : G ≃g G') (E : Finset (Sym2 V))
    (hA : MeasurableSet A) :
    (randomCluster G' (E.map ⟨Sym2.map φ, Sym2.map.injective φ.injective⟩) p q ξ).real
        {ω | Sym2.map φ ⁻¹' ω ∈ A} =
      (randomCluster G E p q (Sym2.map φ ⁻¹' ξ)).real A := by
  change (randomCluster G' (E.map (pairMap φ)) p q ξ).real _ = _
  have hT : Measurable fun ω : Set (Sym2 V) ↦ Sym2.map φ ⁻¹' ω :=
    measurable_set_iff.2 fun e ↦ measurable_set_mem _
  have hmem (e : Sym2 V) (s : Finset (Sym2 V)) : Sym2.map φ e ∈ s.map (pairMap φ) ↔ e ∈ s :=
    Finset.mem_map' (pairMap φ)
  have hmerge (s : Finset (Sym2 V)) : Sym2.map φ ⁻¹' merge (E.map (pairMap φ))
      (s.map (pairMap φ) : Finset (Sym2 V)) ξ = merge E s (Sym2.map φ ⁻¹' ξ) := by
    ext e
    simp only [merge, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe, hmem]
  have hend : endpoints (E.map (pairMap φ)) = φ '' endpoints E := by
    ext x
    constructor
    · rintro ⟨_, he, hx⟩
      obtain ⟨e, he', rfl⟩ := Finset.mem_map.1 he
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 (show x ∈ Sym2.map φ e from hx)
      exact ⟨y, ⟨e, he', hy⟩, rfl⟩
    · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
      exact ⟨_, Finset.mem_map_of_mem _ he, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩
  have hw (s : Finset (Sym2 V)) : clusterWeight G' (E.map (pairMap φ)) p q ξ (s.map (pairMap φ)) =
      clusterWeight G E p q (Sym2.map φ ⁻¹' ξ) s := by
    rw [clusterWeight, clusterWeight, hend, clusterCount_map, hmerge, traceWeight, traceWeight,
      Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun e _ ↦ by congr 1; exact propext (hmem e s)
  have hsum (g : Finset (Sym2 V) → ℝ) : ∑ s ∈ (E.map (pairMap φ)).powerset, g s =
      ∑ s ∈ E.powerset, g (s.map (pairMap φ)) := by
    refine (Finset.sum_bij (fun s _ ↦ s.map (pairMap φ)) (fun s hs ↦ ?_)
      (fun s _ t _ h ↦ Finset.map_injective _ h) (fun t ht ↦ ?_) fun s _ ↦ rfl).symm
    · exact Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.mem_powerset.1 hs))
    · obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 ht)
      exact ⟨u, Finset.mem_powerset.2 hu, rfl⟩
  have hA' : MeasurableSet {ω : Set (Sym2 V) | Sym2.map φ ⁻¹' ω ∈ A} := hT hA
  rw [measureReal_randomCluster hq hA', measureReal_randomCluster hq hA, partitionFunction,
    partitionFunction, hsum, hsum]
  simp only [hw]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have : s.map (pairMap φ) ∈ boundaryEvent (E.map (pairMap φ)) ξ {ω | Sym2.map φ ⁻¹' ω ∈ A} ↔
      s ∈ boundaryEvent E (Sym2.map φ ⁻¹' ξ) A := by
    simp only [boundaryEvent, Set.mem_ofPred_eq, hmerge]
  by_cases h : s ∈ boundaryEvent E (Sym2.map φ ⁻¹' ξ) A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (this.2 h), hw]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt this.1 h)]

/-- **Automorphisms of the graph preserve** the free and the wired random-cluster measure. -/
theorem infiniteRandomCluster_automorphism (hq : 1 ≤ q) (p : I) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    (φ : G ≃g G) (hA : MeasurableSet A) :
    (infiniteRandomCluster G p q ξ).real {ω | Sym2.map φ ⁻¹' ω ∈ A} =
      (infiniteRandomCluster G p q ξ).real A := by
  have h := isInfiniteVolumeLimit hq p hξ
  have hprob := h.isProbabilityMeasure
  have hT : Measurable fun ω : Set (Sym2 V) ↦ Sym2.map φ ⁻¹' ω :=
    measurable_set_iff.2 fun e ↦ measurable_set_mem _
  have hξφ : Sym2.map φ ⁻¹' ξ = ξ := by
    rcases hξ with rfl | rfl
    · rfl
    · ext e; induction e; simp [φ.map_adj_iff]
  let f := φ.mapEdgeSet
  have hf : Tendsto (fun E : Finset G.edgeSet ↦ E.map f.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun B ↦ ⟨B.map f.symm.toEmbedding, fun E hE b hb ↦
      Finset.mem_map.2 ⟨f.symm b, hE (Finset.mem_map_of_mem _ hb), by simp⟩⟩
  have hpairs (E : Finset G.edgeSet) :
      edgePairs (E.map f.toEmbedding) = (edgePairs E).map (pairMap φ) := by
    rw [edgePairs, edgePairs, Finset.map_map, Finset.map_map]
    rfl
  have key : IsInfiniteVolumeLimit G p q ξ ((infiniteRandomCluster G p q ξ).map
      fun ω ↦ Sym2.map φ ⁻¹' ω) := by
    refine ⟨(isProbabilityMeasure_map_iff hT.aemeasurable).2 hprob, fun F A hA ↦ ?_⟩
    have hAm := measurableSet_of_dependsOn hA
    have hA' : DependsOn (coordEvent {ω | Sym2.map φ ⁻¹' ω ∈ A}) (F.map (pairMap φ)) :=
      dependsOn_coordEvent_iff.2 fun ω ω' H ↦ dependsOn_coordEvent_iff.1 hA fun e he ↦
        H _ (Finset.mem_coe.2 (Finset.mem_map_of_mem (pairMap φ) he))
    rw [map_measureReal_apply hT hAm]
    refine ((h.tendsto _ _ hA').comp hf).congr fun E ↦ ?_
    rw [Function.comp_apply, hpairs]
    exact (measureReal_randomCluster_map (one_pos.trans_le hq) φ _ hAm).trans (by rw [hξφ])
  conv_rhs => rw [← key.eq h, map_measureReal_apply hT hA]
  rfl

end Countable

end TruthMines.Core.Probability.StatMech
