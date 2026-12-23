module

public import TruthMines.Core.Probability.StatMech.RandomCluster.ClusterExploration
public import TruthMines.Core.Probability.StatMech.RandomCluster.Derivative
public import TruthMines.Core.Probability.StatMech.RandomCluster.OutsideWiring
public import TruthMines.Core.Probability.StatMech.RandomCluster.ParameterUniqueness
public import TruthMines.Core.Probability.StatMech.SharpThreshold

/-!
# Sharpness of the phase transition for the random-cluster model

Let `G` be a connected, locally finite, vertex-transitive graph with countably many vertices, and
let `q ≥ 1`. Let `p_c(q)` be the critical probability of the wired random-cluster model, and
`θ¹(p, q)` the probability that the cluster of the vertex `o` is infinite for the wired measure in
infinite volume. Here and in the statements below, wired means that all edges off the finite volume
are open. Then

* for `p < p_c(q)` there is `c > 0` such that for all `n ≥ 1`, for the wired measure on the ball of
  radius `n`, the open cluster of `o` reaches distance `n` with probability at most `exp (-c n)`
  (`randomCluster_exp_decay_of_lt`);
* for `p > p_c(q)` we have `θ¹(p, q) ≥ 1 - exp (-(p - p_c(q)) / 2)`
  (`one_sub_exp_le_randomClusterTheta`).

On `ℤ^d` the first statement holds in infinite volume for the free and the wired measure, and the
second one also for the free measure (`integerLattice_randomCluster_sharpness`). For `q = 1` this is
the theorem of Menshikov and of Aizenman and Barsky.

Both statements are first proved for every wiring of the outside (`IsWiring`), in particular if all
vertices off the ball are identified (`exists_escape_le_exp`, `one_sub_exp_le_iInf_escape`). There
`p_c(q)` is not used. Let `θ_H(p)` be the limit, as the volume increases, of the probability that
`o` is joined to the outside, for the measures with the wiring `H`. If `θ_H(p₂) = 0`, the decay is
exponential for every `p₁ < p₂`, and if `θ_H(p₁) > 0`, then `θ_H(p₂) ≥ 1 - exp (-(p₂ - p₁) / 2)` for
every `p₂ > p₁`. So the critical value belongs to the wiring. If all vertices off the volume are
identified, it can be smaller than `p_c(q)`, for example on the 3-regular tree for large `q`. The
two critical values agree if the volumes can be chosen with connected complements, as on `ℤ^d` for
`d ≥ 2`.

Proof. Let `θ n` be the probability that `o` is joined to distance `n` for the measure on the ball
of radius `2 n`. For `k < n` a decision tree explores the clusters which meet the sphere of radius
`k` around `o`. It reads an edge only if an endpoint `z` is joined to this sphere, hence to distance
`|k - dist o z|` from `z`. By monotonicity in the volume and transitivity, the sum of these
probabilities over `k < n` is at most `4 (θ 0 + … + θ (n - 1))`. So the OSSS inequality, summed over
`k`, and the formula for the derivative in `p` give

`n θ n (1 - θ n) ≤ 2 (θ 0 + … + θ (n - 1)) (θ n)'`

(`isThresholdFamily_ballEscape`), and the statements follow from `SharpThreshold.lean`.

References: H. Duminil-Copin, A. Raoufi and V. Tassion, *Sharp phase transition for the
random-cluster and Potts models via decision trees*, Ann. of Math. 189 (2019) 75–99, Theorem 1.2 and
Section 3. There the edges can have weights, and the lower bound is `c (p - p_c)` for `p` close to
`p_c`, with a constant `c > 0` which is not specified.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

/-! ## Two sums -/

section Sums

variable {f : ℕ → ℝ}

private theorem sum_half_le (hf₀ : ∀ n, 0 ≤ f n) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (k / 2) ≤ 2 * ∑ k ∈ Finset.range n, f k := by
  have h (n : ℕ) : ∑ k ∈ Finset.range (2 * n), f (k / 2) = 2 * ∑ k ∈ Finset.range n, f k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h₁ : 2 * n / 2 = n := by omega
      have h₂ : (2 * n + 1) / 2 = n := by omega
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, h₁, h₂,
        Finset.sum_range_succ _ n]
      ring
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ ↦ hf₀ _).trans_eq (h n)

private theorem sum_natAbs_sub_le (hf₀ : ∀ n, 0 ≤ f n) (hf : Antitone f) (n d : ℕ) :
    ∑ k ∈ Finset.range n, f ((k : ℤ) - d).natAbs ≤ 2 * ∑ k ∈ Finset.range n, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ d ≤ k), two_mul]
  refine add_le_add ?_ ?_
  · calc _ = ∑ k ∈ Finset.range n with d ≤ k, f (k - d) := Finset.sum_congr rfl fun k hk ↦ by
          have := (Finset.mem_filter.1 hk).2
          congr 1
          omega
      _ = ∑ j ∈ ((Finset.range n).filter (d ≤ ·)).image (· - d), f j := by
          refine (Finset.sum_image fun a ha b hb hab ↦ ?_).symm
          have ha := (Finset.mem_filter.1 ha).2
          have hb := (Finset.mem_filter.1 hb).2
          omega
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ hf₀ _
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
          have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
          exact Finset.mem_range.2 (by omega)
  · have h : (Finset.range n).filter (fun k ↦ ¬d ≤ k) = Finset.range (min n d) := by
      ext k; simp
    rw [h]
    calc _ ≤ ∑ k ∈ Finset.range (min n d), f (min n d - 1 - k) := Finset.sum_le_sum fun k hk ↦ by
          have := Finset.mem_range.1 hk
          exact hf (by omega)
      _ = ∑ k ∈ Finset.range (min n d), f k := Finset.sum_range_reflect f _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_left _ _)) fun _ _ _ ↦ hf₀ _

end Sums

/-! ## The differential inequality -/

variable {V : Type*} [Countable V] {G : SimpleGraph V} [G.LocallyFinite]
  {H : Finset V → SimpleGraph V} {p p₁ p₂ : I} {q : ℝ} {o : V} {n : ℕ}

omit [Countable V] in
/-- If `z` is close to `o`, then for the measure on a ball around `o` the vertex `z` is joined to
distance `|k - dist o z|` with small probability, on average over `k`. -/
private theorem sum_escape_le [Countable V] (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) {z : V} (hz : G.dist o z ≤ n) :
    ∑ k ∈ Finset.range n, (volumeMeasure G H (graphBall G o (2 * n)) p q).real
        {ω | Escapes G ω Set.univ (graphBall G z ((k : ℤ) - G.dist o z).natAbs) z} ≤
      4 * ∑ k ∈ Finset.range n, ballEscape G H o (2 * k) k p q := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  let f : ℕ → ℝ := fun k ↦ ballEscape G H o (2 * k) k p q
  have hf₀ (k : ℕ) : 0 ≤ f k := (ballEscape_mem_Icc hq₀).1
  have hf : Antitone f := fun k l h ↦ ballEscape_anti hH hq (Nat.mul_le_mul_left 2 h) h
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (volumeMeasure G H (graphBall G o (2 * n)) p q).real
        {ω | Escapes G ω Set.univ (graphBall G z ((k : ℤ) - G.dist o z).natAbs) z} ≤
      f (((k : ℤ) - G.dist o z).natAbs / 2) := by
    have hk := Finset.mem_range.1 hk
    set m := ((k : ℤ) - G.dist o z).natAbs
    have hm : m ≤ n := by omega
    have hsub : graphBall G z (2 * (m / 2)) ⊆ graphBall G o (2 * n) := fun y hy ↦ by
      rw [mem_graphBall_iff_dist hconn] at hy ⊢
      have := hconn.dist_triangle (u := o) (v := z) (w := y)
      omega
    have : IsProbabilityMeasure (volumeMeasure G H (graphBall G z (2 * (m / 2))) p q) :=
      isProbabilityMeasure_randomCluster hq₀
    refine (volumeMeasure_anti hH hq hsub (measurableSet_escapes _ _ z) isUpperSet_escapes).trans
      ((measureReal_mono (setOf_escapes_anti (graphBall_mono z (Nat.div_le_self m 2)) z)).trans_eq
        ?_)
    exact ballEscape_eq hH hconn htrans hq₀ z o
  calc _ ≤ ∑ k ∈ Finset.range n, f (((k : ℤ) - G.dist o z).natAbs / 2) := Finset.sum_le_sum hterm
    _ ≤ 2 * ∑ k ∈ Finset.range n, f (k / 2) :=
        sum_natAbs_sub_le (f := fun k ↦ f (k / 2)) (fun _ ↦ hf₀ _)
          (fun _ _ h ↦ hf (Nat.div_le_div_right h)) n (G.dist o z)
    _ ≤ 2 * (2 * ∑ k ∈ Finset.range n, f k) :=
        mul_le_mul_of_nonneg_left (sum_half_le hf₀ n) zero_le_two
    _ = _ := by ring

open Classical in
variable (G) in
/-- The sum over the edges of the covariances with the event that `o` is joined to distance `n`, for
the measure on the ball of radius `2 n`. -/
private noncomputable def sumEdgeCov (H : Finset V → SimpleGraph V) (o : V) (n : ℕ) (p : I)
    (q : ℝ) : ℝ :=
  ∑ e ∈ edgesMeeting G (graphBall G o (2 * n)), edgeCov (H (graphBall G o (2 * n)))
    (edgesMeeting G (graphBall G o (2 * n))) p q (H (graphBall G o (2 * n))).edgeSet
    {ω | Escapes G ω Set.univ (graphBall G o n) o} e

omit [Countable V] in
/-- The event that `o` is joined to distance `n` only depends on the edges at the ball. -/
private theorem merge_mem_escapes_iff {E : Finset (Sym2 V)} [DecidableEq (Sym2 V)]
    (hE : edgesMeeting G (graphBall G o n) ⊆ E) (ξ : Set (Sym2 V)) (s : Finset (Sym2 V)) :
    merge E s ξ ∈ {ω | Escapes G ω Set.univ (graphBall G o n) o} ↔
      Escapes G ((s ∩ edgesMeeting G (graphBall G o n) : Finset (Sym2 V)) : Set (Sym2 V)) Set.univ
        (graphBall G o n) o :=
  dependsOn_coordEvent_iff.1 (dependsOn_escapes (graphBall G o n) Set.univ o) fun e he ↦ by
    have he : e ∈ edgesMeeting G (graphBall G o n) := he.1
    simp [merge, hE he, he]

/-- **The OSSS inequality, summed over the explorations from spheres.** -/
private theorem mul_ballEscape_le (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (o : V) (n : ℕ) :
    n * (ballEscape G H o (2 * n) n p q * (1 - ballEscape G H o (2 * n) n p q)) ≤
      8 * (∑ k ∈ Finset.range n, ballEscape G H o (2 * k) k p q) * sumEdgeCov G H o n p q := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  set Λ := graphBall G o (2 * n)
  set E := edgesMeeting G Λ with hE
  set F := edgesMeeting G (graphBall G o n)
  set A : Set (Set (Sym2 V)) := {ω | Escapes G ω Set.univ (graphBall G o n) o}
  set S := ∑ k ∈ Finset.range n, ballEscape G H o (2 * k) k p q
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ (ballEscape_mem_Icc hq₀).1
  have hFE : F ⊆ E := edgesMeeting_graphBall_mono o (Nat.le_mul_of_pos_left n two_pos)
  let T : ℕ → DecisionTree (Sym2 V) := fun k ↦ clusterTree G F {x | G.dist o x = k}
  let w := clusterWeight (H Λ) E p q (H Λ).edgeSet
  let r : ℕ → Sym2 V → ℝ := fun k e ↦ weightedMean E w fun s ↦ coordIndicator e ((T k).queries s)
  have hw (s : Finset (Sym2 V)) : 0 < w s := clusterWeight_pos hp hq₀ s
  -- The tree determines the event.
  have hdet (k : ℕ) (hk : k ∈ Finset.range n) :
      (T k).Determines E (eventIndicator E (H Λ).edgeSet A) := fun s _ t _ hst ↦ by
    have h := escapes_iff_of_queries (F := F) hconn (Finset.mem_range.1 hk).le hst
    rw [← merge_mem_escapes_iff hFE (H Λ).edgeSet, ← merge_mem_escapes_iff hFE (H Λ).edgeSet] at h
    by_cases hs : s ∈ boundaryEvent E (H Λ).edgeSet A
    · have ht : t ∈ boundaryEvent E (H Λ).edgeSet A := h.1 hs
      simp [eventIndicator, hs, ht]
    · have ht : t ∉ boundaryEvent E (H Λ).edgeSet A := fun ht ↦ hs (h.2 ht)
      simp [eventIndicator, hs, ht]
  -- The probability that the edge is read, summed over the spheres.
  have hread (e : Sym2 V) : ∑ k ∈ Finset.range n, r k e ≤ 8 * S := by
    by_cases heF : e ∈ F
    · obtain ⟨heG, y, hy, hye⟩ := mem_edgesMeeting.1 heF
      have hdist (z : V) (hz : z ∈ e) : G.dist o z ≤ n := by
        have h₁ := (mem_graphBall_iff_dist hconn).1 hy
        rcases eq_or_ne y z with rfl | hyz
        · exact h₁.le
        · rw [(Sym2.mem_and_mem_iff hyz).1 ⟨hye, hz⟩] at heG
          have h₂ := hconn.dist_triangle (u := o) (v := y) (w := z)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 heG] at h₂
          omega
      induction e with | _ a b
      let B : ℕ → V → Set (Set (Sym2 V)) := fun k z ↦
        {ω | Escapes G ω Set.univ (graphBall G z ((k : ℤ) - G.dist o z).natAbs) z}
      have hBm (k : ℕ) (z : V) : MeasurableSet (B k z) := measurableSet_escapes _ _ z
      have hle (k : ℕ) : r k s(a, b) ≤ (volumeMeasure G H Λ p q).real (B k a) +
          (volumeMeasure G H Λ p q).real (B k b) := by
        refine le_trans ?_ (measureReal_union_le (B k a) (B k b))
        rw [volumeMeasure,
          measureReal_randomCluster_eq_weightedMean hq₀ ((hBm k a).union (hBm k b))]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left ?_ (hw s).le) (Finset.sum_nonneg fun s _ ↦ (hw s).le)
        change coordIndicator s(a, b) ((T k).queries s) ≤
          eventIndicator E (H Λ).edgeSet (B k a ∪ B k b) s
        by_cases hs : s(a, b) ∈ (T k).queries s
        · have hsub : ((s ∩ F : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ merge E s (H Λ).edgeSet :=
            fun e he ↦ .inl ⟨hFE (Finset.mem_inter.1 he).2, (Finset.mem_inter.1 he).1⟩
          obtain ⟨z, hz, hesc⟩ := exists_escapes_of_queries hconn hs hsub
          have hmem : s ∈ boundaryEvent E (H Λ).edgeSet (B k a ∪ B k b) := by
            rcases Sym2.mem_iff.1 hz with rfl | rfl
            exacts [.inl hesc, .inr hesc]
          rw [coordIndicator, ite_eq_left hs, eventIndicator, Set.indicator_of_mem hmem]
          rfl
        · rw [coordIndicator, ite_eq_right hs]
          exact (eventIndicator_mem_Icc s).1
      calc _ ≤ ∑ k ∈ Finset.range n, ((volumeMeasure G H Λ p q).real (B k a) +
            (volumeMeasure G H Λ p q).real (B k b)) := Finset.sum_le_sum fun k _ ↦ hle k
        _ ≤ 4 * S + 4 * S := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (sum_escape_le hH hconn htrans hq (hdist a (by simp)))
              (sum_escape_le hH hconn htrans hq (hdist b (by simp)))
        _ = 8 * S := by ring
    · have h (k : ℕ) : r k e = 0 := by
        have h₁ (s : Finset (Sym2 V)) : coordIndicator e ((T k).queries s) = 0 :=
          ite_eq_right fun h ↦ heF (exists_mem_cluster_of_queries h).1
        simp [r, h₁, weightedMean]
      simp only [h, Finset.sum_const_zero]
      positivity
  calc _ = ∑ k ∈ Finset.range n, ballEscape G H o (2 * n) n p q *
        (1 - ballEscape G H o (2 * n) n p q) := by simp
    _ ≤ ∑ k ∈ Finset.range n, ∑ e ∈ E, r k e * edgeCov (H Λ) E p q (H Λ).edgeSet A e :=
        Finset.sum_le_sum fun k hk ↦ measureReal_mul_one_sub_le hq hp (measurableSet_escapes _ _ o)
          isUpperSet_escapes (isReduced_clusterTree hFE) (hdet k hk)
    _ = ∑ e ∈ E, (∑ k ∈ Finset.range n, r k e) * edgeCov (H Λ) E p q (H Λ).edgeSet A e := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_mul]
    _ ≤ ∑ e ∈ E, 8 * S * edgeCov (H Λ) E p q (H Λ).edgeSet A e :=
        Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right (hread e)
          (edgeCov_nonneg hq hp isUpperSet_escapes e)
    _ = _ := by rw [← Finset.mul_sum, sumEdgeCov]

omit [Countable V] in
/-- With positive probability `o` is not joined to distance `n ≥ 1`. -/
private theorem ballEscape_lt_one (hq : 0 < q) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) : ballEscape G H o m n p q < 1 := by
  classical
  have hE : edgesMeeting G (graphBall G o n) ⊆ edgesMeeting G (graphBall G o m) :=
    edgesMeeting_graphBall_mono o hnm
  rw [ballEscape, volumeMeasure, measureReal_randomCluster hq (measurableSet_escapes _ _ o),
    div_lt_one (partitionFunction_pos hq), partitionFunction]
  have hw := clusterWeight_pos (G := H (graphBall G o m))
    (E := edgesMeeting G (graphBall G o m)) (ξ := (H (graphBall G o m)).edgeSet) hp hq
  refine Finset.sum_lt_sum (fun s _ ↦ Set.indicator_le_self' (fun s _ ↦ (hw s).le) s)
    ⟨∅, Finset.empty_mem_powerset _, ?_⟩
  rw [Set.indicator_of_notMem]
  · exact hw ∅
  · intro h
    have h := (merge_mem_escapes_iff hE _ ∅).1 h
    rw [Finset.empty_inter, Finset.coe_empty] at h
    have h' : (∅ : Set (Sym2 V)) ∈ far G o n := by rw [far_eq]; exact h
    exact empty_notMem_far o (far_antitone o hn h')

/-- **The differential inequality.** The probabilities that `o` is joined to distance `n`, for the
measure on the ball of radius `2 n`, form a threshold family as functions of `p`. -/
private theorem isThresholdFamily_ballEscape (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V) :
    IsThresholdFamily
      (fun n t ↦ ballEscape G H o (2 * n) n (Set.projIcc 0 1 zero_le_one t) q)
      fun n t ↦ sumEdgeCov G H o n (Set.projIcc 0 1 zero_le_one t) q / (t * (1 - t)) := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hproj {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      ((Set.projIcc 0 1 zero_le_one t : I) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rwa [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self ht)]
  refine ⟨fun t _ ↦ ?_, fun n hn t ht ↦ ?_, fun n t _ ↦ (ballEscape_mem_Icc hq₀).1,
    fun t _ m n h ↦ ballEscape_anti hH hq (Nat.mul_le_mul_left 2 h) h, fun n t ht ↦ ?_,
    fun n t ht ↦ ?_⟩
  · have : IsProbabilityMeasure (volumeMeasure G H (graphBall G o (2 * 0))
        (Set.projIcc 0 1 zero_le_one t) q) := isProbabilityMeasure_randomCluster hq₀
    have h : {ω | Escapes G ω Set.univ (graphBall G o 0) o} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ ⟨o, by simp, .refl trivial⟩
    rw [ballEscape, h, probReal_univ]
  · exact ballEscape_lt_one hq₀ (hproj ht) hn (Nat.le_mul_of_pos_left n two_pos)
  · exact hasDerivAt_measureReal_randomCluster hq₀ (measurableSet_escapes _ _ o) ht
  · refine (mul_ballEscape_le hH hconn htrans hq (hproj ht) o n).trans ?_
    have hS : 0 ≤ ∑ k ∈ Finset.range n,
        ballEscape G H o (2 * k) k (Set.projIcc 0 1 zero_le_one t) q :=
      Finset.sum_nonneg fun k _ ↦ (ballEscape_mem_Icc hq₀).1
    have hC : 0 ≤ sumEdgeCov G H o n (Set.projIcc 0 1 zero_le_one t) q :=
      Finset.sum_nonneg fun e _ ↦ edgeCov_nonneg hq (hproj ht) isUpperSet_escapes e
    have ht' : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
    have h : 4 * sumEdgeCov G H o n (Set.projIcc 0 1 zero_le_one t) q ≤
        sumEdgeCov G H o n (Set.projIcc 0 1 zero_le_one t) q / (t * (1 - t)) := by
      rw [le_div_iff₀ ht']
      nlinarith [sq_nonneg (2 * t - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h hS]

/-! ## Sharpness for a general wiring of the outside -/

/-- **Exponential decay.** If the probability of a connection from `o` to the outside of `Λ` tends
to zero as `Λ` increases, for the parameter `p₂`, then at every `p₁ < p₂` it decays exponentially in
the radius of a ball. -/
theorem exists_escape_le_exp (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V) (hp : p₁ < p₂)
    (h₀ : ⨅ Λ, (volumeMeasure G H Λ p₂ q).real {ω | Escapes G ω Set.univ Λ o} = 0) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ballEscape G H o n n p₁ q ≤ Real.exp (-c * n) := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hp' : (p₁ : ℝ) < p₂ := hp
  obtain ⟨t, ht₁, ht₂⟩ := exists_between hp'
  obtain ⟨a, ha₁, ha₂⟩ := exists_between ht₂
  obtain ⟨b, hb₁, hb₂⟩ := exists_between ha₂
  have ht₀ : 0 < t := p₁.2.1.trans_lt ht₁
  have hb₃ : b < 1 := hb₂.trans_le p₂.2.2
  have hmem {x : ℝ} (hx₀ : t ≤ x) (hx₁ : x ≤ b) : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨ht₀.trans_le hx₀, hx₁.trans_lt hb₃⟩
  have hproj {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) = x := by
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx)]
  have hfam := isThresholdFamily_ballEscape hH hconn htrans hq o
  rcases hfam.exp_decay_or_le_lim (hmem ha₁.le hb₁.le) with h | h
  · obtain ⟨c, hc, h⟩ := h t ⟨ht₀, ha₁⟩
    set P : I := Set.projIcc 0 1 zero_le_one t
    have hP : ((P : I) : ℝ) = t := hproj (hmem le_rfl (ha₁.trans hb₁).le)
    have hle : p₁ ≤ P := Subtype.coe_le_coe.1 (hP.symm ▸ ht₁.le)
    have h₁ : ballEscape G H o 1 1 P q < 1 :=
      ballEscape_lt_one hq₀ (hP.symm ▸ hmem le_rfl (ha₁.trans hb₁).le) le_rfl le_rfl
    -- The bound at `n = 1`.
    set r := max (ballEscape G H o 1 1 P q) (1 / 2)
    have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr₁ : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr₀ (max_lt h₁ (by norm_num)))
    refine ⟨min (c / 3) (-Real.log r), lt_min (by positivity) hr₁, fun n hn ↦ ?_⟩
    refine (volumeMeasure_mono hq hle (measurableSet_escapes _ _ o) isUpperSet_escapes).trans ?_
    change ballEscape G H o n n P q ≤ _
    rcases hn.eq_or_lt with rfl | hn
    · refine (le_max_left _ (1 / 2)).trans ?_
      change r ≤ _
      calc r = Real.exp (Real.log r) := (Real.exp_log hr₀).symm
        _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          rw [Nat.cast_one, mul_one]
          linarith [min_le_right (c / 3) (-Real.log r)]
    · have hn' : 1 ≤ n / 2 := by omega
      refine (ballEscape_anti hH hq (Nat.mul_div_le n 2) (Nat.div_le_self n 2)).trans
        ((h (n / 2) hn').trans (Real.exp_le_exp.2 ?_))
      have h₃ : (n : ℝ) ≤ 3 * (n / 2 : ℕ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      have h₄ : min (c / 3) (-Real.log r) * n ≤ c / 3 * (3 * (n / 2 : ℕ)) :=
        mul_le_mul (min_le_left _ _) h₃ n.cast_nonneg (by positivity)
      linarith
  · -- The other case contradicts the assumption at `p₂`.
    exfalso
    have hb := hmem (ha₁.trans hb₁).le le_rfl
    have h₁ := h b ⟨hb₁, hb₃⟩ _ (tendsto_ballEscape hH hconn hq o _)
    have h₂ : ⨅ Λ, (volumeMeasure G H Λ (Set.projIcc 0 1 zero_le_one b) q).real
        {ω | Escapes G ω Set.univ Λ o} ≤ 0 := by
      refine le_of_le_of_eq ?_ h₀
      refine ciInf_mono (bddBelow_volumeMeasure_escapes o _) fun Λ ↦ volumeMeasure_mono hq ?_
        (measurableSet_escapes _ _ o) isUpperSet_escapes
      exact Subtype.coe_le_coe.1 ((hproj hb).trans_le hb₂.le)
    have h₃ : Real.exp (-((b - a) / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith

/-- **The lower bound.** If the limit of the probability of a connection from `o` to the outside of
`Λ` is positive for the parameter `p₁`, then at every `p₂ > p₁` it is at least
`1 - exp (-(p₂ - p₁) / 2)`. -/
theorem one_sub_exp_le_iInf_escape (hH : IsWiring G H) (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V) (hp : p₁ < p₂)
    (h₀ : 0 < ⨅ Λ, (volumeMeasure G H Λ p₁ q).real {ω | Escapes G ω Set.univ Λ o}) :
    1 - Real.exp (-((p₂ - p₁) / 2)) ≤
      ⨅ Λ, (volumeMeasure G H Λ p₂ q).real {ω | Escapes G ω Set.univ Λ o} := by
  have hp' : (p₁ : ℝ) < p₂ := hp
  have hproj {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) = x := by
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx)]
  have hfam := isThresholdFamily_ballEscape hH hconn htrans hq o
  -- The bound for parameters `a < t` between `p₁` and `p₂`.
  have key (a t : ℝ) (ha : p₁ < a) (hat : a < t) (ht : t < p₂) : 1 - Real.exp (-((t - a) / 2)) ≤
      ⨅ Λ, (volumeMeasure G H Λ p₂ q).real {ω | Escapes G ω Set.univ Λ o} := by
    have ht₁ : t < 1 := ht.trans_le p₂.2.2
    have ha₀ : 0 < a := p₁.2.1.trans_lt ha
    rcases hfam.exp_decay_or_le_lim ⟨ha₀, hat.trans ht₁⟩ with h | h
    · exfalso
      obtain ⟨b, hb₁, hb₂⟩ := exists_between ha
      have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨p₁.2.1.trans_lt hb₁, (hb₂.trans hat).trans ht₁⟩
      obtain ⟨c, hc, h⟩ := h b ⟨hb.1, hb₂⟩
      have h₁ := tendsto_ballEscape hH hconn hq o (Set.projIcc 0 1 zero_le_one b)
      have h₂ : Tendsto (fun n : ℕ ↦ Real.exp (-c * n)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))
      have h₃ := le_of_tendsto_of_tendsto h₁ h₂ ((eventually_ge_atTop 1).mono fun n hn ↦ h n hn)
      refine (h₀.trans_le (le_trans ?_ h₃)).false
      refine ciInf_mono (bddBelow_volumeMeasure_escapes o _) fun Λ ↦ volumeMeasure_mono hq ?_
        (measurableSet_escapes _ _ o) isUpperSet_escapes
      exact Subtype.coe_le_coe.1 (hb₁.le.trans_eq (hproj hb).symm)
    · have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha₀.trans hat, ht₁⟩
      refine (h t ⟨hat, ht₁⟩ _ (tendsto_ballEscape hH hconn hq o _)).trans ?_
      refine ciInf_mono (bddBelow_volumeMeasure_escapes o _) fun Λ ↦ volumeMeasure_mono hq ?_
        (measurableSet_escapes _ _ o) isUpperSet_escapes
      exact Subtype.coe_le_coe.1 ((hproj ht').trans_le ht.le)
  -- Let `a` tend to `p₁` and `t` tend to `p₂`.
  have hlim : Tendsto (fun δ : ℝ ↦ 1 - Real.exp (-(((p₂ - δ) - (p₁ + δ)) / 2))) (𝓝[>] 0)
      (𝓝 (1 - Real.exp (-((p₂ - p₁) / 2)))) := by
    have : Continuous fun δ : ℝ ↦ 1 - Real.exp (-(((p₂ - δ) - (p₁ + δ)) / 2)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (p₂ - p₁) / 2 by linarith)] with δ hδ
  exact key _ _ (by linarith [hδ.1]) (by linarith [hδ.2]) (by linarith [hδ.1])

/-! ## Sharpness for the wired random-cluster measure -/

omit [Countable V] [G.LocallyFinite] in
private theorem exists_lt_theta_eq_zero {ξ : Set (Sym2 V)}
    (hp : (p : ℝ) < randomClusterCriticalProbability G ξ o q) :
    ∃ p' : I, p < p' ∧ randomClusterTheta G ξ o p' q = 0 := by
  have hne : ((↑) '' {p : I | randomClusterTheta G ξ o p q = 0} : Set ℝ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [randomClusterCriticalProbability, h, Real.sSup_empty] at hp
    exact hp.not_ge p.2.1
  obtain ⟨_, ⟨p', hp', rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hp
  exact ⟨p', hlt, hp'⟩

/-- **Exponential decay in the subcritical phase** of the random-cluster model with `q ≥ 1`
(Duminil-Copin–Raoufi–Tassion). For `p < p_c(q)` the probability that the open cluster of `o`
reaches distance `n`, for the wired measure on the ball of radius `n`, is at most `exp (-c n)`. -/
theorem randomCluster_exp_decay_of_lt (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V)
    (hp : (p : ℝ) < randomClusterCriticalProbability G G.edgeSet o q) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → (randomCluster G (edgesMeeting G (graphBall G o n)) p q
      G.edgeSet).real (far G o n) ≤ Real.exp (-c * n) := by
  obtain ⟨p', hpp', hp'⟩ := exists_lt_theta_eq_zero hp
  obtain ⟨c, hc, h⟩ := exists_escape_le_exp isWiring_const hconn htrans hq o hpp'
    ((iInf_volumeMeasure_const_eq hq o p').trans hp')
  exact ⟨c, hc, fun n hn ↦ by rw [far_eq]; exact h n hn⟩

/-- **Exponential decay in infinite volume** below the critical probability, for the free and the
wired random-cluster measure with `q ≥ 1`. -/
theorem infiniteRandomCluster_exp_decay_of_lt (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) {ξ : Set (Sym2 V)}
    (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (o : V)
    (hp : (p : ℝ) < randomClusterCriticalProbability G G.edgeSet o q) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      (infiniteRandomCluster G p q ξ).real (far G o n) ≤ Real.exp (-c * n) := by
  obtain ⟨c, hc, h⟩ := randomCluster_exp_decay_of_lt hconn htrans hq o hp
  have hup (n : ℕ) : IsUpperSet (far G o n) := by rw [far_eq]; exact isUpperSet_escapes
  refine ⟨c, hc, fun n hn ↦ le_trans ?_ ((infinite_le_randomCluster_wired hq p
    (edgesMeeting_subset _) (dependsOn_far o n) (hup n)).trans (h n hn))⟩
  refine infiniteRandomCluster_le_of_le le_rfl hq le_rfl hξ (.inr rfl) ?_
    (measurableSet_of_dependsOn (dependsOn_far o n)) (hup n)
  rcases hξ with rfl | rfl
  exacts [Set.empty_subset _, subset_rfl]

/-- **The mean-field lower bound in the supercritical phase** of the random-cluster model with
`q ≥ 1` (Duminil-Copin–Raoufi–Tassion): for `p > p_c(q)` the percolation probability of the wired
measure is at least `1 - exp (-(p - p_c(q)) / 2)`. -/
theorem one_sub_exp_le_randomClusterTheta (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (hq : 1 ≤ q) (o : V)
    (hp : randomClusterCriticalProbability G G.edgeSet o q < p) :
    1 - Real.exp (-((p - randomClusterCriticalProbability G G.edgeSet o q) / 2)) ≤
      randomClusterTheta G G.edgeSet o p q := by
  set pc := randomClusterCriticalProbability G G.edgeSet o q
  have hpc : 0 ≤ pc := randomClusterCriticalProbability_nonneg _ o q
  have hlim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-((p - x) / 2))) (𝓝[>] pc)
      (𝓝 (1 - Real.exp (-((p - pc) / 2)))) := by
    have : Continuous fun x : ℝ ↦ 1 - Real.exp (-((p - x) / 2)) := by fun_prop
    exact (this.tendsto pc).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with x hx
  let p' : I := ⟨x, hpc.trans hx.1.le, hx.2.le.trans p.2.2⟩
  have h := one_sub_exp_le_iInf_escape (p₁ := p') (p₂ := p) isWiring_const hconn htrans hq o hx.2
    (by rw [iInf_volumeMeasure_const_eq hq]; exact randomClusterTheta_pos_of_lt hx.1)
  rwa [iInf_volumeMeasure_const_eq hq] at h

/-- On an amenable graph the lower bound also holds for the free random-cluster measure. -/
theorem one_sub_exp_le_randomClusterTheta_free (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hq : 1 ≤ q) (o : V) (hp : randomClusterCriticalProbability G G.edgeSet o q < p) :
    1 - Real.exp (-((p - randomClusterCriticalProbability G G.edgeSet o q) / 2)) ≤
      randomClusterTheta G ∅ o p q := by
  set pc := randomClusterCriticalProbability G G.edgeSet o q
  have hpc : 0 ≤ pc := randomClusterCriticalProbability_nonneg _ o q
  refine le_of_forall_lt fun a ha ↦ ?_
  have hcont : Continuous fun x : ℝ ↦ 1 - Real.exp (-((x - pc) / 2)) := by fun_prop
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (hcont.continuousAt.eventually_const_lt ha)
    ⟨pc, hp⟩
  -- There is a parameter between `p_c` and `p` for which the free and the wired measure are equal.
  have hdense := ((countable_free_ne_wired htrans hG hq).image ((↑) : I → ℝ)).dense_compl ℝ
  obtain ⟨r, hr, hr₁, hr₂⟩ := hdense.exists_between (max_lt hl hp)
  let p' : I := ⟨r, hpc.trans ((le_max_right _ _).trans hr₁.le), hr₂.le.trans p.2.2⟩
  have heq : infiniteRandomCluster G p' q ∅ = infiniteRandomCluster G p' q G.edgeSet := by
    by_contra hne
    exact hr ⟨p', hne, rfl⟩
  calc a < 1 - Real.exp (-((r - pc) / 2)) := hl' ⟨(le_max_left _ _).trans_lt hr₁, hr₂.le⟩
    _ ≤ randomClusterTheta G G.edgeSet o p' q :=
      one_sub_exp_le_randomClusterTheta (p := p') hconn htrans hq o
        ((le_max_right _ _).trans_lt hr₁)
    _ = randomClusterTheta G ∅ o p' q := by rw [randomClusterTheta, randomClusterTheta, heq]
    _ ≤ _ := randomClusterTheta_mono hq (.inl rfl) o (Subtype.coe_le_coe.1 hr₂.le)

/-! ## The integer lattice -/

section Lattice

variable {ι : Type*} [Fintype ι]

/-- The ball of radius `n + 1` lies in the cube `[-n, n]^d`. -/
theorem graphBall_subset_cube (n : ℕ) : graphBall (integerLattice ι) 0 (n + 1) ⊆ cube ι n :=
  fun y hy ↦ mem_cube.2 fun i ↦ by
    have h₁ := (mem_graphBall_iff_dist integerLattice_connected).1 hy
    have h₂ := abs_sub_le_dist 0 y i
    rw [Pi.zero_apply, sub_zero] at h₂
    omega

/-- **Sharpness of the phase transition for the random-cluster model on `ℤ^d`** with `q ≥ 1`
(Duminil-Copin–Raoufi–Tassion, Theorem 1.2). For `p < p_c(q)` the probability that the origin is
connected to a vertex with some coordinate of absolute value at least `n` is at most `exp (-c n)`,
for the free and the wired measure in infinite volume. For `p > p_c(q)` the percolation probability
of both measures is at least `1 - exp (-(p - p_c(q)) / 2)`. -/
theorem integerLattice_randomCluster_sharpness (hq : 1 ≤ q) {ξ : Set (Sym2 (ι → ℤ))}
    (hξ : ξ = ∅ ∨ ξ = (integerLattice ι).edgeSet) :
    (∀ p : I, (p : ℝ) < randomClusterCriticalProbability (integerLattice ι) ξ 0 q →
      ∃ c > 0, ∀ n : ℕ, 1 ≤ n → (infiniteRandomCluster (integerLattice ι) p q ξ).real
        {ω | ∃ y ∈ cluster (integerLattice ι) ω 0, ∃ i, (n : ℤ) ≤ |y i|} ≤ Real.exp (-c * n)) ∧
    (∀ p : I, randomClusterCriticalProbability (integerLattice ι) ξ 0 q < p →
      1 - Real.exp (-((p - randomClusterCriticalProbability (integerLattice ι) ξ 0 q) / 2)) ≤
        randomClusterTheta (integerLattice ι) ξ 0 p q) := by
  have hc : randomClusterCriticalProbability (integerLattice ι) ξ 0 q =
      randomClusterCriticalProbability (integerLattice ι) (integerLattice ι).edgeSet 0 q := by
    rcases hξ with rfl | rfl
    exacts [integerLattice_randomClusterCriticalProbability_free_eq_wired hq, rfl]
  rw [hc]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨c, hc, h⟩ := infiniteRandomCluster_exp_decay_of_lt integerLattice_connected
      integerLattice_transitive hq hξ 0 hp
    have := (isInfiniteVolumeLimit (G := integerLattice ι) hq p hξ).isProbabilityMeasure
    refine ⟨c, hc, fun n hn ↦ (measureReal_mono ?_).trans (h n hn)⟩
    rintro ω ⟨y, hy, i, hi⟩
    have := abs_sub_le_dist 0 y i
    rw [Pi.zero_apply, sub_zero] at this
    exact ⟨y, hy, by exact_mod_cast hi.trans this⟩
  · rcases hξ with rfl | rfl
    · exact one_sub_exp_le_randomClusterTheta_free integerLattice_connected
        integerLattice_transitive (fun _ ↦ integerLattice_exists_outerBoundary_le) hq 0 hp
    · exact one_sub_exp_le_randomClusterTheta integerLattice_connected integerLattice_transitive
        hq 0 hp

end Lattice

end TruthMines.Core.Probability.StatMech
