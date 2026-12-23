module

public import TruthMines.Core.Probability.StatMech.Potts.PhaseTransition
public import TruthMines.Core.Probability.StatMech.RandomCluster.InfiniteVolume

/-!
# Wired random-cluster measures on finite sets of vertices

Let `G` be a locally finite graph. There are two notions of the wired random-cluster measure on the
edges which meet a finite set `Λ` of vertices. Either all edges of `G` off this set are open, or all
vertices off `Λ` are identified, by means of the additional edges of `wiredGraph G Λ`. The two
notions agree if the complement of `Λ` is connected, but not on a tree, for example.

This file treats both at once. A wiring (`IsWiring`) is a choice of a graph `H Λ` with the edges of
`G` and possibly additional edges for every `Λ`, which decreases in `Λ` and is equivariant under the
automorphisms of `G`. In the measure `volumeMeasure G H Λ p q` all edges of `H Λ` which are not
edges of `G` meeting `Λ` are open. The examples are `H Λ = G` (`isWiring_const`) and
`H Λ = wiredGraph G Λ` (`isWiring_wiredGraph`).

For `q ≥ 1` the measures decrease in `Λ` (`volumeMeasure_anti`). So the probability that the cluster
of `x` leaves `Λ` has a limit as `Λ` increases, the infimum over `Λ`. The limit along balls is the
same, also if the event refers to a smaller ball than the measure (`tendsto_ballEscape`). For
`H Λ = G` the limit is the probability that the cluster of `x` is infinite, for the wired measure in
infinite volume (`iInf_volumeMeasure_const_eq`).

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Sections 4.2 and 4.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} {H : Finset V → SimpleGraph V} {Λ Λ' Λ₀ : Finset V}
  {p p₁ p₂ : I} {q : ℝ} {x o : V} {A : Set (Set (Sym2 V))} {m n : ℕ}

variable (G) in
/-- A choice of a graph `H Λ ≥ G` for every finite set `Λ` of vertices, which decreases in `Λ` and
is equivariant under automorphisms. -/
structure IsWiring (H : Finset V → SimpleGraph V) : Prop where
  le : ∀ Λ, G ≤ H Λ
  anti : Antitone H
  map_adj_iff : ∀ (φ : G ≃g G) (Λ : Finset V) (x y : V),
    (H (Λ.map φ.toEquiv.toEmbedding)).Adj (φ x) (φ y) ↔ (H Λ).Adj x y

/-- The wiring without additional edges. -/
theorem isWiring_const : IsWiring G fun _ ↦ G :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun φ _ _ _ ↦ φ.map_adj_iff⟩

/-- The wiring which identifies all vertices off `Λ`. -/
theorem isWiring_wiredGraph : IsWiring G (wiredGraph G) := by
  refine ⟨le_wiredGraph, fun _ _ h ↦ wiredGraph_anti h, fun φ Λ x y ↦ ?_⟩
  have h (z : V) : φ z ∈ Λ.map φ.toEquiv.toEmbedding ↔ z ∈ Λ :=
    Finset.mem_map' φ.toEquiv.toEmbedding
  simp only [wiredGraph, h, φ.map_adj_iff, ne_eq, φ.injective.eq_iff]

variable [G.LocallyFinite]

variable (G) in
/-- The random-cluster measure on the edges of `G` which meet `Λ`, if all other edges of `H Λ` are
open. -/
noncomputable def volumeMeasure (H : Finset V → SimpleGraph V) (Λ : Finset V) (p : I) (q : ℝ) :
    Measure (Set (Sym2 V)) :=
  randomCluster (H Λ) (edgesMeeting G Λ) p q (H Λ).edgeSet

private theorem edgesMeeting_subset_of_subset (h : Λ ⊆ Λ') :
    edgesMeeting G Λ ⊆ edgesMeeting G Λ' := fun e he ↦ by
  obtain ⟨h₁, y, hy, hye⟩ := mem_edgesMeeting.1 he
  exact mem_edgesMeeting.2 ⟨h₁, y, h hy, hye⟩

/-- The probabilities of increasing events increase with `p`. -/
theorem volumeMeasure_mono (hq : 1 ≤ q) (hp : p₁ ≤ p₂) (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (volumeMeasure G H Λ p₁ q).real A ≤ (volumeMeasure G H Λ p₂ q).real A :=
  randomCluster_le_of_le hp (one_pos.trans_le hq) le_rfl hq subset_rfl hAm hA

/-! ## Balls -/

omit [G.LocallyFinite] in
private theorem mem_map_iff (φ : G ≃g G) (z : V) :
    φ z ∈ Λ.map φ.toEquiv.toEmbedding ↔ z ∈ Λ := Finset.mem_map' φ.toEquiv.toEmbedding

theorem mem_graphBall_iff_dist (hconn : G.Connected) {y : V} :
    y ∈ graphBall G x n ↔ G.dist x y < n := by
  rw [mem_graphBall, ← (hconn x y).coe_dist_eq_edist, Nat.cast_lt]

theorem graphBall_mono (x : V) : Monotone (graphBall G x) := fun m n h y hy ↦
  mem_graphBall.2 ((mem_graphBall.1 hy).trans_le (by exact_mod_cast h))

theorem edgesMeeting_graphBall_mono (x : V) : Monotone fun n ↦ edgesMeeting G (graphBall G x n) :=
  fun _ _ h ↦ edgesMeeting_subset_of_subset (graphBall_mono x h)

private theorem graphBall_map (hconn : G.Connected) (φ : G ≃g G) (x : V) (n : ℕ) :
    graphBall G (φ x) n = (graphBall G x n).map φ.toEquiv.toEmbedding := by
  ext y
  obtain ⟨y, rfl⟩ := φ.surjective y
  rw [mem_map_iff, mem_graphBall_iff_dist hconn, mem_graphBall_iff_dist hconn,
    dist_map φ (hconn x y)]

theorem tendsto_graphBall (hconn : G.Connected) (x : V) :
    Tendsto (graphBall G x) atTop atTop :=
  tendsto_atTop_finset_of_monotone (graphBall_mono x) fun y ↦
    ⟨G.dist x y + 1, (mem_graphBall_iff_dist hconn).2 (Nat.lt_succ_self _)⟩

section Countable

variable [Countable V]

/-- **Monotonicity in the volume.** The probabilities of increasing events decrease as `Λ`
increases. -/
theorem volumeMeasure_anti (hH : IsWiring G H) (hq : 1 ≤ q) (h : Λ ⊆ Λ') (hAm : MeasurableSet A)
    (hA : IsUpperSet A) : (volumeMeasure G H Λ' p q).real A ≤ (volumeMeasure G H Λ p q).real A := by
  have hE (Λ₁ Λ₂ : Finset V) : ↑(edgesMeeting G Λ₁) ⊆ (H Λ₂).edgeSet :=
    (edgesMeeting_subset Λ₁).trans (SimpleGraph.edgeSet_mono (hH.le Λ₂))
  rw [volumeMeasure, ← randomCluster_of_le (hH.anti h) (hE _ _) subset_rfl]
  exact randomCluster_le_wired hq (edgesMeeting_subset_of_subset h) (hE _ _)
    (SimpleGraph.edgeSet_mono (hH.anti h)) hAm hA

omit [Countable V] in
/-- **Automorphisms** map the measures and the escape events to each other. -/
private theorem volumeMeasure_map (hH : IsWiring G H) (hq : 0 < q) (φ : G ≃g G)
    (Λ Λ₀ : Finset V) (x : V) :
    (volumeMeasure G H (Λ.map φ.toEquiv.toEmbedding) p q).real
        {ω | Escapes G ω Set.univ (Λ₀.map φ.toEquiv.toEmbedding) (φ x)} =
      (volumeMeasure G H Λ p q).real {ω | Escapes G ω Set.univ Λ₀ x} := by
  let ψ : H Λ ≃g H (Λ.map φ.toEquiv.toEmbedding) :=
    { toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ hH.map_adj_iff φ Λ a b }
  have hevent : {ω | Escapes G ω Set.univ (Λ₀.map φ.toEquiv.toEmbedding) (φ x)} =
      {ω | Sym2.map ψ ⁻¹' ω ∈ {ω | Escapes G ω Set.univ Λ₀ x}} := by
    ext ω
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨y, rfl⟩ := φ.surjective y
      exact ⟨y, fun h ↦ hy ((mem_map_iff φ y).2 h), hxy.comap φ fun _ _ ↦ trivial⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨φ y, fun h ↦ hy ((mem_map_iff φ y).1 h), hxy.map φ fun _ _ ↦ trivial⟩
  have hE : edgesMeeting G (Λ.map φ.toEquiv.toEmbedding) =
      (edgesMeeting G Λ).map ⟨Sym2.map ψ, Sym2.map.injective ψ.injective⟩ := by
    have hmem (e : Sym2 V) : Sym2.map φ e ∈ edgesMeeting G (Λ.map φ.toEquiv.toEmbedding) ↔
        e ∈ edgesMeeting G Λ := by
      induction e with | _ a b
      simp only [mem_edgesMeeting, Sym2.map_mk, SimpleGraph.mem_edgeSet, φ.map_adj_iff,
        Sym2.mem_iff]
      refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl | rfl⟩
        exacts [⟨a, (mem_map_iff φ a).1 hz, .inl rfl⟩, ⟨b, (mem_map_iff φ b).1 hz, .inr rfl⟩]
      · rintro ⟨z, hz, rfl | rfl⟩
        exacts [⟨_, (mem_map_iff φ _).2 hz, .inl rfl⟩, ⟨_, (mem_map_iff φ _).2 hz, .inr rfl⟩]
    ext e
    obtain ⟨e, rfl⟩ : ∃ e', Sym2.map φ e' = e := by
      induction e with | _ a b
      obtain ⟨a, rfl⟩ := φ.surjective a
      obtain ⟨b, rfl⟩ := φ.surjective b
      exact ⟨s(a, b), rfl⟩
    rw [hmem]
    exact (Finset.mem_map' (⟨Sym2.map ψ, Sym2.map.injective ψ.injective⟩ : Sym2 V ↪ Sym2 V)).symm
  have hξ : Sym2.map ψ ⁻¹' (H (Λ.map φ.toEquiv.toEmbedding)).edgeSet = (H Λ).edgeSet := by
    ext e
    induction e with | _ a b
    exact hH.map_adj_iff φ Λ a b
  rw [volumeMeasure, hE, hevent, measureReal_randomCluster_map hq ψ _
    (measurableSet_escapes Λ₀ _ x), hξ, volumeMeasure]

variable (G) in
/-- The probability that `o` is joined to distance `n`, for the measure on the ball of radius `m`.
-/
noncomputable def ballEscape (H : Finset V → SimpleGraph V) (o : V) (m n : ℕ) (p : I) (q : ℝ) : ℝ :=
  (volumeMeasure G H (graphBall G o m) p q).real {ω | Escapes G ω Set.univ (graphBall G o n) o}

omit [Countable V] in
theorem ballEscape_mem_Icc (hq : 0 < q) : ballEscape G H o m n p q ∈ Set.Icc (0 : ℝ) 1 :=
  have : IsProbabilityMeasure (volumeMeasure G H (graphBall G o m) p q) :=
    isProbabilityMeasure_randomCluster hq
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- The probability decreases as the volume and the distance increase. -/
theorem ballEscape_anti (hH : IsWiring G H) (hq : 1 ≤ q) {m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    ballEscape G H o m' n' p q ≤ ballEscape G H o m n p q := by
  have : IsProbabilityMeasure (volumeMeasure G H (graphBall G o m') p q) :=
    isProbabilityMeasure_randomCluster (one_pos.trans_le hq)
  exact (measureReal_mono (setOf_escapes_anti (graphBall_mono o hn) o)).trans
    (volumeMeasure_anti hH hq (graphBall_mono o hm) (measurableSet_escapes _ _ o)
      isUpperSet_escapes)

omit [Countable V] in
/-- On a vertex-transitive graph the probability does not depend on the vertex. -/
theorem ballEscape_eq (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 0 < q) (x o : V) :
    ballEscape G H x m n p q = ballEscape G H o m n p q := by
  obtain ⟨φ, rfl⟩ := htrans o x
  rw [ballEscape, graphBall_map hconn, graphBall_map hconn, volumeMeasure_map hH hq, ballEscape]

/-! ## The limit -/

/-- The probability that the cluster of `x` leaves `Λ`, for the measure on `Λ`, decreases in `Λ`. -/
theorem antitone_volumeMeasure_escapes (hH : IsWiring G H) (hq : 1 ≤ q) (x : V) (p : I) :
    Antitone fun Λ ↦ (volumeMeasure G H Λ p q).real {ω | Escapes G ω Set.univ Λ x} :=
  fun Λ Λ' h ↦ by
    have : IsProbabilityMeasure (volumeMeasure G H Λ' p q) :=
      isProbabilityMeasure_randomCluster (one_pos.trans_le hq)
    exact (measureReal_mono (setOf_escapes_anti h x)).trans
      (volumeMeasure_anti hH hq h (measurableSet_escapes Λ _ x) isUpperSet_escapes)

omit [Countable V] in
theorem bddBelow_volumeMeasure_escapes (x : V) (p : I) : BddBelow
    (Set.range fun Λ ↦ (volumeMeasure G H Λ p q).real {ω | Escapes G ω Set.univ Λ x}) :=
  ⟨0, by rintro _ ⟨Λ, rfl⟩; exact measureReal_nonneg⟩

/-- The probabilities for balls have the same limit as those for all finite sets of vertices, also
if the ball in the event is smaller than the volume. -/
theorem tendsto_ballEscape (hH : IsWiring G H) (hconn : G.Connected) (hq : 1 ≤ q) (o : V) (p : I) :
    Tendsto (fun n ↦ ballEscape G H o (2 * n) n p q) atTop
      (𝓝 (⨅ Λ, (volumeMeasure G H Λ p q).real {ω | Escapes G ω Set.univ Λ o})) := by
  have h := (tendsto_atTop_ciInf (antitone_volumeMeasure_escapes hH hq o p)
    (bddBelow_volumeMeasure_escapes o p)).comp (tendsto_graphBall hconn o)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h.comp (tendsto_id.const_mul_atTop' (zero_lt_two (α := ℕ)))) h (fun n ↦ ?_) fun n ↦ ?_
  · exact ballEscape_anti hH hq le_rfl (Nat.le_mul_of_pos_left n two_pos)
  · exact ballEscape_anti hH hq (Nat.le_mul_of_pos_left n two_pos) le_rfl

/-- If all edges off the volume are open, the limit is the probability that the cluster is infinite
for the wired random-cluster measure in infinite volume. -/
theorem iInf_volumeMeasure_const_eq (hq : 1 ≤ q) (x : V) (p : I) :
    ⨅ Λ, (volumeMeasure G (fun _ ↦ G) Λ p q).real {ω | Escapes G ω Set.univ Λ x} =
      randomClusterTheta G G.edgeSet x p q := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hlim := isInfiniteVolumeLimit (G := G) hq p (.inr rfl)
  have := hlim.isProbabilityMeasure
  have hbdd := bddBelow_volumeMeasure_escapes (G := G) (H := fun _ ↦ G) (q := q) x p
  have hθ := tendsto_measureReal_escapes (G := G) (infiniteRandomCluster G p q G.edgeSet) x
  have hdep (Λ : Finset V) : DependsOn (coordEvent {ω | Escapes G ω Set.univ Λ x})
      (edgesMeeting G Λ) := (dependsOn_escapes Λ Set.univ x).mono fun _ h ↦ h.1
  apply le_antisymm
  · refine ge_of_tendsto' hθ fun Λ₀ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    -- Take a volume for which the probability is close to its limit.
    obtain ⟨E, hE⟩ := eventually_atTop.1 ((hlim.tendsto _ _ (hdep Λ₀)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε)))
    let Λ := Λ₀ ∪ (edgePairs E).biUnion Sym2.toFinset
    refine (ciInf_le hbdd Λ).trans ?_
    have hprob : IsProbabilityMeasure (volumeMeasure G (fun _ ↦ G) Λ p q) :=
      isProbabilityMeasure_randomCluster hq₀
    have hsub : E ⊆ (edgesMeeting G Λ).subtype (· ∈ G.edgeSet) := fun e he ↦ by
      rw [Finset.mem_subtype, mem_edgesMeeting]
      refine ⟨e.2, _, Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨e, (mem_edgePairs e.2).2 he, Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1)⟩),
        Sym2.out_fst_mem e.1⟩
    have hpairs : edgePairs ((edgesMeeting G Λ).subtype (· ∈ G.edgeSet)) = edgesMeeting G Λ :=
      Finset.subtype_map_of_mem fun e he ↦ edgesMeeting_subset Λ he
    have := hE _ hsub
    rw [hpairs] at this
    exact (measureReal_mono (setOf_escapes_anti Finset.subset_union_left x)).trans this.le
  · refine le_ciInf fun Λ ↦ le_trans (measureReal_mono fun ω hω ↦ ?_)
      (infinite_le_randomCluster_wired hq p (edgesMeeting_subset Λ) (hdep Λ) isUpperSet_escapes)
    obtain ⟨y, hy, hyΛ⟩ := Set.Infinite.exists_notMem_finset hω Λ
    exact ⟨y, hyΛ, mem_cluster_iff.1 hy⟩

end Countable

end TruthMines.Core.Probability.StatMech
