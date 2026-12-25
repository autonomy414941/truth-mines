module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.LeftRightLim
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness
public import TruthMines.Core.Probability.StatMech.RandomCluster.PhaseTransition

/-!
# Uniqueness of the random-cluster measure for all but countably many parameters

Let `G` be a locally finite, vertex-transitive graph with countably many vertices which is amenable:
for every `ε > 0` there is a finite set `Λ ≠ ∅` of vertices with at most `ε |Λ|` vertices outside
`Λ` adjacent to `Λ`. Let `q ≥ 1`. Then for all but countably many `p` the free and the wired
random-cluster measure in infinite volume are equal (`countable_free_ne_wired`). Hence they have the
same critical probability (`randomClusterCriticalProbability_free_eq_wired`). The graph `ℤ^d` is an
example.

Proof. Let `0 < p₁ < p₂ < 1`, and let `E` be the set of edges which meet `Λ`. The numbers of
clusters for the free and the wired boundary condition on `E` differ by at most the number `K` of
vertices in the outer boundary of `Λ`. By `1 + x ≤ exp x`, the mean number of open edges for the
wired measure at `p₁` exceeds that for the free measure at `p₂` by at most `K log q / t`, where `exp
t` is the ratio of the odds of `p₂` and `p₁` (`mul_sum_sub_sum_le`). So in infinite volume, the mean
number of open edges at a vertex satisfies `H¹(p₁) ≤ H⁰(p₂)` (`openDegree_wired_le_free`). At every
point where the increasing function `H⁰` is continuous, `H⁰ = H¹`. There every edge has the same
probability for both measures. One of the measures dominates the other one, so they are equal.

The classical proof uses the differentiability of the convex pressure function at the same points.

References: G. Grimmett, *Ann. Probab.* 23 (1995) 1461–1510; G. Grimmett, *The Random-Cluster
Model*, Springer, 2006, Section 4.5, Theorems 4.60 and 4.63.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} {p p₁ p₂ : I} {q : ℝ} {ξ : Set (Sym2 V)}

/-! ## The free and the wired number of clusters -/

section Count

/-- A larger configuration has fewer clusters. -/
theorem clusterCount_anti {Λ : Set V} (hΛ : Λ.Finite) {ω ω' : Set (Sym2 V)} (h : ω ⊆ ω') :
    clusterCount G Λ ω' ≤ clusterCount G Λ ω := by
  let f : Set V → Set V := fun C ↦ ⋃ x ∈ C, cluster G ω' x
  have hf (x : V) : f (cluster G ω x) = cluster G ω' x := by
    refine (Set.iUnion₂_subset fun y hy ↦ ?_).antisymm
      (Set.subset_iUnion₂_of_subset x (self_mem_cluster ω x) subset_rfl)
    rw [cluster_eq_of_mem (cluster_mono h x hy)]
  have : cluster G ω' '' Λ = f '' (cluster G ω '' Λ) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ ↦ (hf x).symm
  rw [clusterCount, clusterCount, this]
  exact Set.ncard_image_le (hΛ.image _)

variable [G.LocallyFinite]

/-- Edges off the set of edges meeting `Λ` lower the number of clusters by at most the number of
points in the outer boundary of `Λ`. -/
private theorem clusterCount_free_le (Λ : Finset V) (s : Finset (Sym2 V)) :
    clusterCount G (endpoints (edgesMeeting G Λ)) (merge (edgesMeeting G Λ) s ∅) ≤
      clusterCount G (endpoints (edgesMeeting G Λ)) (merge (edgesMeeting G Λ) s G.edgeSet) +
        (outerBoundary G Λ).card := by
  set E := edgesMeeting G Λ
  set ω := merge E s ∅
  set ω' := merge E s G.edgeSet
  have hωE {e : Sym2 V} (he : e ∈ ω) : e ∈ E := by
    by_contra h
    simp [ω, merge, h] at he
  have hsub : cluster G ω '' endpoints E ⊆
      cluster G ω' '' endpoints E ∪ cluster G ω '' (outerBoundary G Λ : Set V) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : ∃ a ∈ outerBoundary G Λ, a ∈ cluster G ω x
    · obtain ⟨a, ha, hax⟩ := h
      exact .inr ⟨a, ha, cluster_eq_of_mem hax⟩
    · push Not at h
      -- The cluster stays in `Λ`.
      have hΛ : cluster G ω x ⊆ Λ := by
        have hmem {a : V} (ha : a ∈ cluster G ω x) (hE : a ∈ endpoints E) : a ∈ Λ := by
          by_contra haΛ
          obtain ⟨e, he, hae⟩ := hE
          obtain ⟨heG, y, hy, hye⟩ := mem_edgesMeeting.1 he
          have hya : y ≠ a := fun h ↦ haΛ (h ▸ hy)
          rw [(Sym2.mem_and_mem_iff hya).1 ⟨hye, hae⟩] at heG
          exact h a (mem_outerBoundary.2 ⟨haΛ, y, hy, heG⟩) ha
        refine cluster_subset (hmem (self_mem_cluster ω x) hx) fun a ha _ b hab ho ↦ ?_
        exact hmem (mem_cluster_of_adj ha hab ho) ⟨_, hωE ho, by simp⟩
      refine .inl ⟨x, hx, cluster_congr fun a ha b hab ↦ ?_⟩
      have : s(a, b) ∈ E := mem_edgesMeeting.2 ⟨hab, a, hΛ ha, by simp⟩
      simp [ω, ω', merge, this]
  calc _ ≤ (cluster G ω' '' endpoints E ∪ cluster G ω '' (outerBoundary G Λ : Set V)).ncard :=
        Set.ncard_le_ncard hsub (((endpoints_finite E).image _).union
          ((Finset.finite_toSet _).image _))
    _ ≤ (cluster G ω' '' endpoints E).ncard +
        (cluster G ω '' (outerBoundary G Λ : Set V)).ncard := Set.ncard_union_le _ _
    _ ≤ _ := by
        refine Nat.add_le_add_left ?_ _
        exact (Set.ncard_image_le (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)

end Count

/-! ## The mean number of open edges at two parameters -/

section Mean

variable {α : Type*} {S : Finset α} {W F m : α → ℝ}

/-- Jensen's inequality for the exponential function and a finite sum. -/
private theorem sum_mul_exp_le (hW : ∀ s ∈ S, 0 ≤ W s) (hS : 0 < ∑ s ∈ S, W s) (t : ℝ) :
    (∑ s ∈ S, W s) * Real.exp (t * ((∑ s ∈ S, W s * m s) / ∑ s ∈ S, W s)) ≤
      ∑ s ∈ S, W s * Real.exp (t * m s) := by
  set a := (∑ s ∈ S, W s * m s) / ∑ s ∈ S, W s with ha
  have h₁ : ∑ s ∈ S, W s * m s = a * ∑ s ∈ S, W s := by rw [ha, div_mul_cancel₀ _ hS.ne']
  calc (∑ s ∈ S, W s) * Real.exp (t * a)
      = ∑ s ∈ S, W s * (Real.exp (t * a) * (t * (m s - a) + 1)) := by
        have : ∀ s ∈ S, W s * (Real.exp (t * a) * (t * (m s - a) + 1)) =
            Real.exp (t * a) * t * (W s * m s) + Real.exp (t * a) * (1 - t * a) * W s :=
          fun s _ ↦ by ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          h₁]
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left ?_ (hW s hs)
        calc Real.exp (t * a) * (t * (m s - a) + 1)
            ≤ Real.exp (t * a) * Real.exp (t * (m s - a)) :=
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
          _ = Real.exp (t * m s) := by rw [← Real.exp_add]; ring_nf

/-- Comparison of the means of `m` for two weights `W` and `F`. -/
private theorem exp_mul_mean_sub_le (hW : ∀ s ∈ S, 0 ≤ W s) (hF : ∀ s ∈ S, 0 ≤ F s)
    (hWS : 0 < ∑ s ∈ S, W s) (hFS : 0 < ∑ s ∈ S, F s) {t c M : ℝ} (hc : 0 < c)
    (h₁ : ∀ s ∈ S, c * (W s * Real.exp (t * m s)) ≤ F s)
    (h₂ : ∀ s ∈ S, F s * Real.exp (-t * m s) ≤ c * M * W s) :
    Real.exp (t * ((∑ s ∈ S, W s * m s) / ∑ s ∈ S, W s -
      (∑ s ∈ S, F s * m s) / ∑ s ∈ S, F s)) ≤ M := by
  set a := (∑ s ∈ S, W s * m s) / ∑ s ∈ S, W s
  set b := (∑ s ∈ S, F s * m s) / ∑ s ∈ S, F s
  have k₁ : c * ((∑ s ∈ S, W s) * Real.exp (t * a)) ≤ ∑ s ∈ S, F s :=
    (mul_le_mul_of_nonneg_left (sum_mul_exp_le hW hWS t) hc.le).trans
      (Finset.mul_sum S _ c ▸ Finset.sum_le_sum h₁)
  have k₂ : (∑ s ∈ S, F s) * Real.exp (-t * b) ≤ c * M * ∑ s ∈ S, W s :=
    (sum_mul_exp_le hF hFS (-t)).trans (Finset.mul_sum S _ (c * M) ▸ Finset.sum_le_sum h₂)
  have k₃ := (mul_le_mul_of_nonneg_right k₁ (Real.exp_pos (-t * b)).le).trans k₂
  have k₄ : Real.exp (t * (a - b)) = Real.exp (t * a) * Real.exp (-t * b) := by
    rw [← Real.exp_add]; ring_nf
  have hcW : 0 < c * ∑ s ∈ S, W s := mul_pos hc hWS
  rw [k₄]
  refine le_of_mul_le_mul_left ?_ hcW
  linarith

end Mean

/-- The logarithm of the ratio of the odds of `p₂` and `p₁`. -/
noncomputable def logOddsRatio (p₁ p₂ : I) : ℝ := Real.log (p₂ * (1 - p₁) / (p₁ * (1 - p₂)))

theorem logOddsRatio_pos (h₀ : 0 < (p₁ : ℝ)) (h : (p₁ : ℝ) < p₂) (h₁ : (p₂ : ℝ) < 1) :
    0 < logOddsRatio p₁ p₂ := by
  refine Real.log_pos ((one_lt_div (mul_pos h₀ (by linarith))).2 ?_)
  nlinarith

/-- Change of the parameter in the weight of a configuration. -/
private theorem traceWeight_eq (h₀ : 0 < (p₁ : ℝ)) (h : (p₁ : ℝ) < p₂) (h₁ : (p₂ : ℝ) < 1)
    {E s : Finset (Sym2 V)} (hs : s ⊆ E) : traceWeight E s p₂ =
      ((1 - p₂) / (1 - p₁)) ^ E.card *
        (traceWeight E s p₁ * Real.exp (logOddsRatio p₁ p₂ * s.card)) := by
  classical
  have hp₁ : (0 : ℝ) < 1 - p₁ := by linarith
  have hp₂ : (0 : ℝ) < 1 - p₂ := by linarith
  have hr : 0 < (p₂ * (1 - p₁) / (p₁ * (1 - p₂)) : ℝ) := by
    have := h₀.trans h
    positivity
  have hexp : Real.exp (logOddsRatio p₁ p₂ * s.card) =
      ∏ e ∈ E, if e ∈ s then (p₂ * (1 - p₁) / (p₁ * (1 - p₂)) : ℝ) else 1 := by
    rw [mul_comm, Real.exp_nat_mul, logOddsRatio, Real.exp_log hr, Finset.prod_ite_mem,
      Finset.prod_const, Finset.inter_eq_right.2 hs]
  rw [hexp, traceWeight, traceWeight, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  split_ifs <;> field_simp

section Finite

/-- The mean number of open edges under a random-cluster measure. -/
private theorem sum_measureReal_mem (hq : 0 < q) (E : Finset (Sym2 V)) :
    ∑ e ∈ E, (randomCluster G E p q ξ).real {ω | e ∈ ω} =
      (∑ s ∈ E.powerset, clusterWeight G E p q ξ s * s.card) /
        ∑ s ∈ E.powerset, clusterWeight G E p q ξ s := by
  classical
  have h (e : Sym2 V) := measureReal_randomCluster (G := G) (E := E) (p := p) (ξ := ξ) hq
    (measurableSet_of_dependsOn (dependsOn_mem e))
  simp only [h, ← Finset.sum_div]
  rw [Finset.sum_comm, partitionFunction]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have : ∀ e ∈ E, (boundaryEvent E ξ {ω | e ∈ ω}).indicator (clusterWeight G E p q ξ) s =
      if e ∈ s then clusterWeight G E p q ξ s else 0 := fun e he ↦ by
    simp [Set.indicator, boundaryEvent, merge, he]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (Finset.mem_powerset.1 hs), Finset.sum_const, nsmul_eq_mul, mul_comm]

variable [G.LocallyFinite] in
/-- The mean number of open edges for the wired measure at `p₁` exceeds that for the free measure at
`p₂ > p₁` by at most a constant times the number of points in the outer boundary. -/
theorem mul_sum_sub_sum_le (hq : 1 ≤ q) (h₀ : 0 < (p₁ : ℝ)) (h : (p₁ : ℝ) < p₂)
    (h₁ : (p₂ : ℝ) < 1) (Λ : Finset V) :
    logOddsRatio p₁ p₂ *
        (∑ e ∈ edgesMeeting G Λ,
            (randomCluster G (edgesMeeting G Λ) p₁ q G.edgeSet).real {ω | e ∈ ω} -
          ∑ e ∈ edgesMeeting G Λ, (randomCluster G (edgesMeeting G Λ) p₂ q ∅).real {ω | e ∈ ω}) ≤
      (outerBoundary G Λ).card * Real.log q := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  set E := edgesMeeting G Λ
  set K := (outerBoundary G Λ).card
  set c : ℝ := ((1 - p₂) / (1 - p₁)) ^ E.card
  have hc : 0 < c := pow_pos (div_pos (by linarith) (by linarith)) _
  rw [sum_measureReal_mem hq₀, sum_measureReal_mem hq₀, ← Real.log_rpow hq₀,
    Real.le_log_iff_exp_le (Real.rpow_pos_of_pos hq₀ _), Real.rpow_natCast]
  refine exp_mul_mean_sub_le (c := c) (fun s _ ↦ clusterWeight_nonneg hq₀ s)
    (fun s _ ↦ clusterWeight_nonneg hq₀ s) (partitionFunction_pos hq₀) (partitionFunction_pos hq₀)
    hc (fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hs := Finset.mem_powerset.1 hs
    have hk : clusterCount G (endpoints E) (merge E s G.edgeSet) ≤
        clusterCount G (endpoints E) (merge E s ∅) :=
      clusterCount_anti (endpoints_finite E) fun e he ↦ he.imp id fun h ↦ absurd h.2 (by simp)
    rw [clusterWeight, clusterWeight, traceWeight_eq h₀ h h₁ hs]
    calc _ = c * (traceWeight E s p₁ * Real.exp (logOddsRatio p₁ p₂ * s.card)) *
          q ^ clusterCount G (endpoints E) (merge E s G.edgeSet) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hk) (mul_nonneg hc.le
          (mul_nonneg (traceWeight_nonneg E s p₁.2) (Real.exp_pos _).le))
  · have hs := Finset.mem_powerset.1 hs
    have hk := clusterCount_free_le (G := G) Λ s
    have hexp : Real.exp (logOddsRatio p₁ p₂ * s.card) * Real.exp (-logOddsRatio p₁ p₂ * s.card) =
        1 := by rw [← Real.exp_add]; simp
    rw [clusterWeight, clusterWeight, traceWeight_eq h₀ h h₁ hs]
    calc _ = c * traceWeight E s p₁ * q ^ clusterCount G (endpoints E) (merge E s ∅) *
          (Real.exp (logOddsRatio p₁ p₂ * s.card) * Real.exp (-logOddsRatio p₁ p₂ * s.card)) := by
          ring
      _ ≤ c * traceWeight E s p₁ *
          q ^ (clusterCount G (endpoints E) (merge E s G.edgeSet) + K) := by
          rw [hexp, mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hk)
            (mul_nonneg hc.le (traceWeight_nonneg E s p₁.2))
      _ = _ := by rw [pow_add]; ring

end Finite

/-! ## The mean number of open edges at a vertex -/

section Degree

variable [G.LocallyFinite]

theorem isUpperSet_mem (e : Sym2 V) : IsUpperSet {ω : Set (Sym2 V) | e ∈ ω} :=
  fun _ _ h he ↦ h he

variable (G) in
/-- The mean number of open edges at the vertex `x` in infinite volume. -/
noncomputable def openDegree (ξ : Set (Sym2 V)) (x : V) (p : I) (q : ℝ) : ℝ :=
  ∑ e ∈ G.incidenceFinset x, (infiniteRandomCluster G p q ξ).real {ω | e ∈ ω}

variable [Countable V]

/-- The mean number of open edges at a vertex is increasing in `p`. -/
theorem openDegree_mono (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (x : V) :
    Monotone fun p ↦ openDegree G ξ x p q := fun _ _ hp ↦
  Finset.sum_le_sum fun e _ ↦ infiniteRandomCluster_le_of_le hp hq le_rfl hξ hξ subset_rfl
    (measurableSet_of_dependsOn (dependsOn_mem e)) (isUpperSet_mem e)

/-- The mean number of open edges at a vertex is invariant under automorphisms of the graph. -/
theorem openDegree_map (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (φ : G ≃g G) (x : V) (p : I) :
    openDegree G ξ (φ x) p q = openDegree G ξ x p q := by
  refine (Finset.sum_bij (fun e _ ↦ Sym2.map φ e) (fun e he ↦ ?_)
    (fun e _ e' _ h ↦ Sym2.map.injective φ.injective h) (fun e he ↦ ?_) fun e _ ↦ ?_).symm
  · rw [SimpleGraph.mem_incidenceFinset] at he ⊢
    refine ⟨?_, Sym2.mem_map.2 ⟨x, he.2, rfl⟩⟩
    have := he.1
    induction e
    simpa [φ.map_adj_iff] using this
  · rw [SimpleGraph.mem_incidenceFinset] at he
    refine ⟨Sym2.map φ.symm e, ?_, ?_⟩
    · rw [SimpleGraph.mem_incidenceFinset]
      refine ⟨?_, Sym2.mem_map.2 ⟨φ x, he.2, by simp⟩⟩
      have := he.1
      induction e
      simpa [φ.symm.map_adj_iff] using this
    · induction e; simp
  · exact infiniteRandomCluster_automorphism hq p hξ φ
      (A := {ω | e ∈ ω}) (measurableSet_of_dependsOn (dependsOn_mem e)) |>.symm

/-- On an amenable vertex-transitive graph, the mean number of open edges at a vertex for the wired
measure at `p₁` is at most that for the free measure at `p₂ > p₁`. -/
theorem openDegree_wired_le_free (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hq : 1 ≤ q) (h₀ : 0 < (p₁ : ℝ)) (h : (p₁ : ℝ) < p₂) (h₁ : (p₂ : ℝ) < 1) (o : V) :
    openDegree G G.edgeSet o p₁ q ≤ openDegree G ∅ o p₂ q := by
  classical
  have ht := logOddsRatio_pos h₀ h h₁
  set t := logOddsRatio p₁ p₂
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq
  have hP₁ := (isInfiniteVolumeLimit (G := G) hq p₁ (.inr rfl)).isProbabilityMeasure
  have hP₂ := (isInfiniteVolumeLimit (G := G) hq p₂ (.inl rfl)).isProbabilityMeasure
  let D : Sym2 V → ℝ := fun e ↦ (infiniteRandomCluster G p₁ q G.edgeSet).real {ω | e ∈ ω} -
    (infiniteRandomCluster G p₂ q ∅).real {ω | e ∈ ω}
  have hD (e : Sym2 V) : -1 ≤ D e := by
    have h₁ : 0 ≤ (infiniteRandomCluster G p₁ q G.edgeSet).real {ω | e ∈ ω} := measureReal_nonneg
    have h₂ : (infiniteRandomCluster G p₂ q ∅).real {ω | e ∈ ω} ≤ 1 := measureReal_le_one
    simp only [D]
    linarith
  set δ := openDegree G G.edgeSet o p₁ q - openDegree G ∅ o p₂ q with hδ
  have hδx (x : V) : ∑ e ∈ G.incidenceFinset x, D e = δ := by
    obtain ⟨φ, rfl⟩ := htrans o x
    rw [hδ, ← openDegree_map hq (.inr rfl) φ o p₁, ← openDegree_map hq (.inl rfl) φ o p₂,
      openDegree, openDegree, ← Finset.sum_sub_distrib]
  let C : ℝ := 2 * Real.log q / t + G.degree o
  -- The bound for a finite set of vertices.
  have key (Λ : Finset V) : Λ.card * δ ≤ (outerBoundary G Λ).card * C := by
    set E := edgesMeeting G Λ
    set B := outerBoundary G Λ
    have hEG := edgesMeeting_subset (G := G) Λ
    have k₁ : ∑ e ∈ E, D e ≤ B.card * Real.log q / t := by
      rw [le_div_iff₀ ht, mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (mul_sum_sub_sum_le hq h₀ h h₁ Λ)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun e _ ↦ sub_le_sub
        (infinite_le_randomCluster_wired hq p₁ hEG (dependsOn_mem e) (isUpperSet_mem e))
        (randomCluster_free_le_infinite hq p₂ hEG (dependsOn_mem e) (isUpperSet_mem e))
    -- Each edge in `E` has two endpoints in `Λ ∪ B`.
    have k₂ : ∀ e ∈ E, ((Λ.filter (· ∈ e)).card : ℝ) + (B.filter (· ∈ e)).card = 2 := by
      intro e he
      obtain ⟨heG, x, hx, hxe⟩ := mem_edgesMeeting.1 he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
      have hxy : G.Adj x y := heG
      have hd : Disjoint (Λ.filter (· ∈ s(x, y))) (B.filter (· ∈ s(x, y))) :=
        Finset.disjoint_filter_filter (Finset.disjoint_left.2 fun a ha hB ↦
          (mem_outerBoundary.1 hB).1 ha)
      have : Λ.filter (· ∈ s(x, y)) ∪ B.filter (· ∈ s(x, y)) = {x, y} := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨by tauto, ?_⟩
        rintro (rfl | rfl)
        · exact .inl ⟨hx, .inl rfl⟩
        · by_cases ha : a ∈ Λ
          · exact .inl ⟨ha, .inr rfl⟩
          · exact .inr ⟨mem_outerBoundary.2 ⟨ha, x, hx, hxy⟩, .inr rfl⟩
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hd, this, Finset.card_pair hxy.ne]
      norm_num
    have hswap (S : Finset V) (f : Sym2 V → ℝ) : ∑ e ∈ E, ((S.filter (· ∈ e)).card : ℝ) * f e =
        ∑ x ∈ S, ∑ e ∈ E.filter (x ∈ ·), f e := by
      simp only [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    have k₃ : ∑ e ∈ E, ((Λ.filter (· ∈ e)).card : ℝ) * D e = Λ.card * δ := by
      rw [hswap, Finset.sum_congr rfl fun x hx ↦ ?_, Finset.sum_const, nsmul_eq_mul]
      rw [← hδx x]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e
      simp only [E, Finset.mem_filter, mem_edgesMeeting, SimpleGraph.mem_incidenceFinset]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, x, hx, h.2⟩, h.2⟩⟩
    have k₄ : ∑ e ∈ E, ((B.filter (· ∈ e)).card : ℝ) ≤ B.card * G.degree o := by
      have := hswap B fun _ ↦ 1
      simp only [mul_one] at this
      rw [this, ← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x _ ↦ ?_
      obtain ⟨φ, rfl⟩ := htrans o x
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le, ← φ.degree_eq o,
        ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      exact SimpleGraph.mem_incidenceFinset.2 ⟨hEG he.1, he.2⟩
    calc Λ.card * δ = ∑ e ∈ E, ((Λ.filter (· ∈ e)).card : ℝ) * D e := k₃.symm
      _ ≤ ∑ e ∈ E, (2 * D e + (B.filter (· ∈ e)).card) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          have h₁ := k₂ e he
          have h₂ : (0 : ℝ) ≤ (B.filter (· ∈ e)).card := by positivity
          nlinarith [hD e]
      _ = 2 * ∑ e ∈ E, D e + ∑ e ∈ E, ((B.filter (· ∈ e)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (B.card * Real.log q / t) + B.card * G.degree o := by linarith
      _ = B.card * C := by simp only [C]; ring
  have hC : 0 ≤ C := by positivity
  -- Let the boundary become relatively small.
  have hδ₀ : δ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨Λ, hΛ, hB⟩ := hG (ε / (C + 1)) (by positivity)
    have hΛ' : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ.card_pos
    have h₁ : Λ.card * δ ≤ Λ.card * (ε / (C + 1) * C) :=
      (key Λ).trans ((mul_le_mul_of_nonneg_right hB hC).trans_eq (by ring))
    have h₂ : ε / (C + 1) * C ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith [le_of_mul_le_mul_left h₁ hΛ']
  linarith

end Degree

/-! ## Uniqueness -/

section Uniqueness

variable [Countable V] [G.LocallyFinite]

omit [G.LocallyFinite] in
/-- If every edge is open with the same probability for the free and the wired random-cluster
measure, the two measures are equal. -/
theorem infiniteRandomCluster_free_eq_wired_of_forall_mem (hq : 1 ≤ q)
    (h : ∀ e ∈ G.edgeSet, (infiniteRandomCluster G p q G.edgeSet).real {ω | e ∈ ω} ≤
      (infiniteRandomCluster G p q ∅).real {ω | e ∈ ω}) :
    infiniteRandomCluster G p q ∅ = infiniteRandomCluster G p q G.edgeSet := by
  have := (isInfiniteVolumeLimit (G := G) hq p (.inl rfl)).isProbabilityMeasure
  have := (isInfiniteVolumeLimit (G := G) hq p (.inr rfl)).isProbabilityMeasure
  have hdom {A : Set (Set (Sym2 V))} (hAm : MeasurableSet A) (hA : IsUpperSet A) :
      (infiniteRandomCluster G p q ∅).real A ≤ (infiniteRandomCluster G p q G.edgeSet).real A :=
    infiniteRandomCluster_le_of_le le_rfl hq le_rfl (.inl rfl) (.inr rfl) (Set.empty_subset _)
      hAm hA
  refine measure_eq_of_le_of_forall_mem (fun F A hAF hA ↦ hdom (measurableSet_of_dependsOn hAF) hA)
    fun e ↦ ?_
  by_cases he : e ∈ G.edgeSet
  · exact (hdom (measurableSet_of_dependsOn (dependsOn_mem e)) (isUpperSet_mem e)).antisymm (h e he)
  · rw [infiniteRandomCluster_mem_eq_zero hq p (.inl rfl) he,
      infiniteRandomCluster_mem_eq_zero hq p (.inr rfl) he]

/-- **Uniqueness of the random-cluster measure for all but countably many `p`.** On an amenable,
vertex-transitive, locally finite graph and for `q ≥ 1`, the free and the wired random-cluster
measure in infinite volume are equal for all `p` outside a countable set. -/
theorem countable_free_ne_wired (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hq : 1 ≤ q) :
    {p : I | infiniteRandomCluster G p q ∅ ≠ infiniteRandomCluster G p q G.edgeSet}.Countable := by
  obtain ⟨Λ, ⟨o, -⟩, -⟩ := hG 1 one_pos
  have hmono := openDegree_mono (G := G) hq (.inl rfl) o
  refine ((hmono.countable_not_continuousAt.insert 1).insert 0).mono fun p hp ↦ ?_
  by_contra hcon
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hp₀, hp₁, hcont⟩ := hcon
  refine hp ?_
  have hp₀' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 fun h ↦ hp₀ (Subtype.ext h.symm)
  have hp₁' : p < 1 := lt_of_le_of_ne p.2.2 hp₁
  -- The mean number of open edges at a vertex is the same for both measures.
  have hle : openDegree G G.edgeSet o p q ≤ openDegree G ∅ o p q := by
    have : (𝓝[>] p).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hp₁'⟩
    have hlim : Tendsto (fun r ↦ openDegree G ∅ o r q) (𝓝[>] p) (𝓝 (openDegree G ∅ o p q)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hp₁'] with r hr
    exact openDegree_wired_le_free htrans hG hq hp₀' hr.1 hr.2 o
  have hdom (e : Sym2 V) : (infiniteRandomCluster G p q ∅).real {ω | e ∈ ω} ≤
      (infiniteRandomCluster G p q G.edgeSet).real {ω | e ∈ ω} :=
    infiniteRandomCluster_le_of_le le_rfl hq le_rfl (.inl rfl) (.inr rfl) (Set.empty_subset _)
      (measurableSet_of_dependsOn (dependsOn_mem e)) (isUpperSet_mem e)
  refine infiniteRandomCluster_free_eq_wired_of_forall_mem hq fun e he ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e := ⟨_, e.out_fst_mem⟩
  obtain ⟨φ, rfl⟩ := htrans o x
  have hsum : openDegree G ∅ (φ o) p q = openDegree G G.edgeSet (φ o) p q := by
    refine le_antisymm (Finset.sum_le_sum fun e _ ↦ hdom e) ?_
    rwa [openDegree_map hq (.inl rfl), openDegree_map hq (.inr rfl)]
  exact ((Finset.sum_eq_sum_iff_of_le fun e _ ↦ hdom e).1 hsum e
    (SimpleGraph.mem_incidenceFinset.2 ⟨he, hx⟩)).ge

/-- On an amenable, vertex-transitive, locally finite graph, the free and the wired random-cluster
measure have the same critical probability. -/
theorem randomClusterCriticalProbability_free_eq_wired
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hq : 1 ≤ q) (x : V) : randomClusterCriticalProbability G ∅ x q =
      randomClusterCriticalProbability G G.edgeSet x q := by
  refine le_antisymm ?_ (randomClusterCriticalProbability_wired_le_free hq x)
  by_contra! hlt
  -- Between the two values there is a `p` for which the measures are equal.
  have hdense := ((countable_free_ne_wired htrans hG hq).image ((↑) : I → ℝ)).dense_compl ℝ
  obtain ⟨r, hr, hr'⟩ := hdense.exists_between hlt
  have h₀ := randomClusterCriticalProbability_nonneg (G := G) G.edgeSet x q
  have h₁ : randomClusterCriticalProbability G ∅ x q ≤ 1 :=
    randomClusterCriticalProbability_le_of_forall zero_le_one fun p _ ↦ p.2.2
  let p : I := ⟨r, h₀.trans hr'.1.le, hr'.2.le.trans h₁⟩
  have heq : infiniteRandomCluster G p q ∅ = infiniteRandomCluster G p q G.edgeSet := by
    by_contra hne
    exact hr ⟨p, hne, rfl⟩
  have h₂ := randomClusterTheta_eq_zero_of_lt (p := p) hq (.inl rfl) hr'.2
  rw [randomClusterTheta, heq] at h₂
  exact (randomClusterTheta_pos_of_lt (p := p) hr'.1).ne' h₂

end Uniqueness

/-! ## The integer lattice -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- On `ℤ^d` and for `q ≥ 1`, the free and the wired random-cluster measure are equal for all but
countably many `p`. -/
theorem integerLattice_countable_free_ne_wired (hq : 1 ≤ q) :
    {p : I | infiniteRandomCluster (integerLattice ι) p q ∅ ≠
      infiniteRandomCluster (integerLattice ι) p q (integerLattice ι).edgeSet}.Countable :=
  countable_free_ne_wired integerLattice_transitive
    (fun _ ↦ integerLattice_exists_outerBoundary_le) hq

/-- On `ℤ^d` and for `q ≥ 1`, the free and the wired random-cluster measure have the same critical
probability. -/
theorem integerLattice_randomClusterCriticalProbability_free_eq_wired (hq : 1 ≤ q) :
    randomClusterCriticalProbability (integerLattice ι) ∅ 0 q =
      randomClusterCriticalProbability (integerLattice ι) (integerLattice ι).edgeSet 0 q :=
  randomClusterCriticalProbability_free_eq_wired integerLattice_transitive
    (fun _ ↦ integerLattice_exists_outerBoundary_le) hq 0

end Lattice

end TruthMines.Core.Probability.StatMech
