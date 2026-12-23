module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TruthMines.Core.Probability.StatMech.LocalConvergence
public import TruthMines.Core.Probability.StatMech.Percolation.Uniqueness

/-!
# The Burton–Keane theorem

Let `G` be a connected, locally finite, vertex-transitive graph which is amenable: for every `ε > 0`
there is a finite set `Λ ≠ ∅` of vertices whose outer boundary has at most `ε |Λ|` points. Let `μ`
be the law of a random set of open edges which is invariant under the automorphisms of `G` and
strongly insertion-tolerant: there is a constant `C` such that opening a given edge increases the
probability of every event at most by the factor `C`. Then there is almost surely at most one
infinite open cluster (`ae_cluster_eq_of_invariant`). The edges are not required to be independent.
For Bernoulli percolation see `Percolation/Uniqueness.lean`.

This hypothesis is stronger than insertion tolerance, which only says that `μ(ω ∈ A) = 0` implies
`μ(ω ∪ {e} ∈ A) = 0`. It holds for the random-cluster measures with `p > 0`.

Proof. A furcation at `x` is the event that all edges near `x` are open and that closing them leaves
at least three infinite clusters which meet a neighbourhood of `x`.

* If `N` is a set of furcations with large distances from each other in a volume `Λ`, then `|N|` is
  at most the size of the outer boundary of `Λ` (`card_le_card_of_furcation`). Burton and Keane
  prove this by induction. Here every furcation gives a nonzero function on the boundary, and these
  functions are orthogonal to each other.
* So furcations have probability `0` on amenable graphs, and by insertion tolerance there are almost
  surely at most two infinite clusters.
* If there are exactly two, opening a path between them leaves one. The event that there are at
  least two infinite clusters is invariant. So it can be approximated by events which only depend on
  edges far away from the path. Hence it has probability `0`. No ergodicity is needed.

References: R. M. Burton and M. Keane, *Comm. Math. Phys.* 121 (1989) 501–505; R. Lyons and
Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016, Section 7.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory

variable {V : Type*} {G : SimpleGraph V} {ω : Set (Sym2 V)} {x y : V}

/-! ## The counting argument -/

section Counting

variable {E : V → Set (Sym2 V)}

/-- Let `E x` and `E y` be disjoint sets of open edges which connect `x` and `y` with all their
endpoints. A path in the cluster of `x` first meets `E x` or `E y`. So each of its points is joined
to `y` off `E x` or to `x` off `E y`. -/
private theorem mem_cluster_sdiff_or (hx : E x ⊆ ω) (hy : E y ⊆ ω) (hd : Disjoint (E x) (E y))
    (hcx : ∀ e ∈ E x, ∀ v ∈ e, v ∈ cluster G (E x) x)
    (hcy : ∀ e ∈ E y, ∀ v ∈ e, v ∈ cluster G (E y) y) {s : V} (hs : s ∈ cluster G ω x) :
    s ∈ cluster G (ω \ E x) y ∨ s ∈ cluster G (ω \ E y) x := by
  refine cluster_subset (S := {s | s ∈ cluster G (ω \ E x) y ∨ s ∈ cluster G (ω \ E y) x})
    (.inr (self_mem_cluster _ x)) (fun a _ ha b hab ho ↦ ?_) hs
  have hbx (h : s(a, b) ∈ E x) : b ∈ cluster G (ω \ E y) x :=
    cluster_mono (Set.subset_sdiff.2 ⟨hx, hd⟩) x (hcx _ h b (by simp))
  have hby (h : s(a, b) ∈ E y) : b ∈ cluster G (ω \ E x) y :=
    cluster_mono (Set.subset_sdiff.2 ⟨hy, hd.symm⟩) y (hcy _ h b (by simp))
  by_cases h₁ : s(a, b) ∈ E x
  · exact .inr (hbx h₁)
  by_cases h₂ : s(a, b) ∈ E y
  · exact .inl (hby h₂)
  · exact ha.imp (mem_cluster_of_adj · hab ⟨ho, h₁⟩) (mem_cluster_of_adj · hab ⟨ho, h₂⟩)

/-- If closing the edges in `D` splits the cluster of `x` into at least three clusters which meet
`S`, there is a function with sum `0` on `S` which is constant on the clusters off `D`, vanishes
off the cluster of `x` and at a given point `r`, but does not vanish on `S`. -/
private theorem exists_weight {D : Set (Sym2 V)} {S : Finset V} {a : Fin 3 → V}
    (ha : ∀ i, a i ∈ cluster G ω x)
    (hne : ∀ i j, i ≠ j → a j ∉ cluster G (ω \ D) (a i))
    (hS : ∀ i, ∃ s ∈ S, s ∈ cluster G (ω \ D) (a i)) (r : V) :
    ∃ h : V → ℝ, (∀ s t, t ∈ cluster G (ω \ D) s → h t = h s) ∧ (∀ s ∉ cluster G ω x, h s = 0) ∧
      h r = 0 ∧ ∑ s ∈ S, h s = 0 ∧ ∃ s ∈ S, h s ≠ 0 := by
  classical
  -- Two of the three clusters do not contain `r`.
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i ≠ j ∧ r ∉ cluster G (ω \ D) (a i) ∧
      r ∉ cluster G (ω \ D) (a j) := by
    have key (i j : Fin 3) (hij : i ≠ j) (h : r ∈ cluster G (ω \ D) (a i)) :
        r ∉ cluster G (ω \ D) (a j) := fun h' ↦
      hne i j hij (mem_cluster_trans h (mem_cluster_comm.1 h'))
    by_cases h0 : r ∈ cluster G (ω \ D) (a 0)
    · exact ⟨1, 2, by decide, key 0 1 (by decide) h0, key 0 2 (by decide) h0⟩
    by_cases h1 : r ∈ cluster G (ω \ D) (a 1)
    · exact ⟨0, 2, by decide, h0, key 1 2 (by decide) h1⟩
    · exact ⟨0, 1, by decide, h0, h1⟩
  let B (i : Fin 3) : Finset V := S.filter (· ∈ cluster G (ω \ D) (a i))
  have hB (i : Fin 3) : (0 : ℝ) < (B i).card := by
    obtain ⟨s, hs, hs'⟩ := hS i
    exact_mod_cast Finset.card_pos.2 ⟨s, Finset.mem_filter.2 ⟨hs, hs'⟩⟩
  have hsub (i : Fin 3) : cluster G (ω \ D) (a i) ⊆ cluster G ω x := fun s hs ↦
    mem_cluster_trans (ha i) (cluster_mono Set.sdiff_subset _ hs)
  refine ⟨fun s ↦ (if s ∈ cluster G (ω \ D) (a i) then ((B j).card : ℝ) else 0) -
    if s ∈ cluster G (ω \ D) (a j) then ((B i).card : ℝ) else 0, fun s t hst ↦ ?_, fun s hs ↦ ?_,
    ?_, ?_, ?_⟩
  · have h (i : Fin 3) : t ∈ cluster G (ω \ D) (a i) ↔ s ∈ cluster G (ω \ D) (a i) :=
      ⟨fun h ↦ mem_cluster_trans h (mem_cluster_comm.1 hst), fun h ↦ mem_cluster_trans h hst⟩
    simp only [h]
  · simp [fun i ↦ mt (@hsub i s) hs]
  · simp [hi, hj]
  · rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change ((B i).card : ℝ) * (B j).card - (B j).card * (B i).card = 0
    ring
  · obtain ⟨s, hs, hs'⟩ := hS i
    refine ⟨s, hs, ?_⟩
    have : s ∉ cluster G (ω \ D) (a j) := fun h ↦
      hne i j hij (mem_cluster_trans hs' (mem_cluster_comm.1 h))
    simp only [hs', this, ite_true, ite_false, sub_zero]
    exact (hB j).ne'

/-- **The counting argument of Burton and Keane.** Let `E x`, for `x ∈ N`, be disjoint sets of open
edges which connect `x` with all their endpoints. Suppose that for every `x ∈ N`, closing `E x`
splits the cluster of `x` into at least three clusters which meet `S`. Then `|N| ≤ |S|`. -/
theorem card_le_card_of_furcation {N S : Finset V} (hE : ∀ x ∈ N, E x ⊆ ω)
    (hd : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (E x) (E y))
    (hc : ∀ x ∈ N, ∀ e ∈ E x, ∀ v ∈ e, v ∈ cluster G (E x) x)
    (hN : ∀ x ∈ N, ∃ a : Fin 3 → V, (∀ i, a i ∈ cluster G ω x) ∧
      (∀ i j, i ≠ j → a j ∉ cluster G (ω \ E x) (a i)) ∧
      ∀ i, ∃ s ∈ S, s ∈ cluster G (ω \ E x) (a i)) : N.card ≤ S.card := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  choose! a ha hne hS using hN
  -- Choose a point of `S` in every cluster.
  let r (C : Set V) : V := if h : ∃ s ∈ S, s ∈ C then h.choose else x₀
  have hr (x) (hx : x ∈ N) : r (cluster G ω x) ∈ cluster G ω x := by
    obtain ⟨s, hs, hsa⟩ := hS x hx 0
    have h : ∃ s ∈ S, s ∈ cluster G ω x :=
      ⟨s, hs, mem_cluster_trans (ha x hx 0) (cluster_mono Set.sdiff_subset _ hsa)⟩
    simp only [r, dite_eq_left h]
    exact h.choose_spec.2
  have hw (x : N) := exists_weight (ha x x.2) (hne x x.2) (hS x x.2) (r (cluster G ω x))
  choose h hconst hoff hroot hsum hne using hw
  have horth (x y : N) (hxy : x ≠ y) : ∑ s ∈ S, h x s * h y s = 0 := by
    have hxy' : (x : V) ≠ y := fun h ↦ hxy (Subtype.ext h)
    by_cases hC : (y : V) ∈ cluster G ω x
    · have hCeq := cluster_eq_of_mem hC
      have key (s : V) (hs : s ∈ cluster G ω x) : (h x s - h x y) * (h y s - h y x) = 0 := by
        rcases mem_cluster_sdiff_or (hE x x.2) (hE y y.2) (hd x x.2 y y.2 hxy') (hc x x.2)
          (hc y y.2) hs with h' | h'
        · rw [hconst x _ _ h', sub_self, zero_mul]
        · rw [hconst y _ _ h', sub_self, mul_zero]
      have h0 := key _ (hr x x.2)
      rw [hroot x, ← hCeq, hroot y] at h0
      have h1 (s : V) : h x s * h y s = h x y * h y s + h y x * h x s := by
        by_cases hs : s ∈ cluster G ω x
        · linarith [key s hs]
        · rw [hoff x s hs, hoff y s (hCeq ▸ hs)]
          ring
      rw [Finset.sum_congr rfl fun s _ ↦ h1 s, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum, hsum, mul_zero, mul_zero, add_zero]
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : s ∈ cluster G ω x
      · rw [hoff y s fun hs' ↦ hC (mem_cluster_trans hs (mem_cluster_comm.1 hs')), mul_zero]
      · rw [hoff x s hs, zero_mul]
  -- Nonzero orthogonal vectors are linearly independent.
  let v (x : N) : EuclideanSpace ℝ S := WithLp.toLp 2 fun s ↦ h x s
  have hv : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun x hx ↦ ?_) fun x y hxy ↦ ?_
    · obtain ⟨s, hs, hs'⟩ := hne x
      exact hs' (congrArg (fun u : EuclideanSpace ℝ S ↦ u ⟨s, hs⟩) hx)
    · rw [← horth y x hxy.symm, ← Finset.sum_coe_sort]
      simp [v, PiLp.inner_apply]
  simpa using hv.fintype_card_le_finrank

end Counting

/-! ## Balls and thickened volumes -/

section Volumes

variable [G.LocallyFinite]

theorem mem_graphBall_succ_iff {n : ℕ} :
    y ∈ graphBall G x (n + 1) ↔ ∃ w : G.Walk x y, w.length ≤ n := by
  rw [mem_graphBall, Nat.cast_succ, ENat.lt_natCast_add_one_iff]
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ (SimpleGraph.edist_le w).trans (by exact_mod_cast hw)⟩
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (h.trans_lt (ENat.natCast_lt_top n)).ne
  exact ⟨w, by exact_mod_cast hw.trans_le h⟩

/-- The edges which meet a ball connect its center with all their endpoints. -/
theorem mem_cluster_edgesMeeting_graphBall {n : ℕ} (hy : y ∈ graphBall G x (n + 1)) :
    y ∈ cluster G (edgesMeeting G (graphBall G x n)) x := by
  classical
  induction n generalizing y with
  | zero =>
    obtain ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
    rw [SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)]
    exact self_mem_cluster _ _
  | succ n ih =>
    obtain ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
    generalize hw' : w.reverse = w'
    have hl : w'.length ≤ n + 1 := by rw [← hw', SimpleGraph.Walk.length_reverse]; exact hw
    cases w' with
    | nil => exact self_mem_cluster _ _
    | @cons _ z _ h w' =>
      have hz : z ∈ graphBall G x (n + 1) := mem_graphBall_succ_iff.2 ⟨w'.reverse, by
        rw [SimpleGraph.Walk.length_reverse]
        simpa using hl⟩
      refine mem_cluster_of_adj (cluster_mono (fun e he ↦ ?_) x (ih hz)) h.symm
        (mem_edgesMeeting.2 ⟨h.symm, z, hz, by simp⟩)
      obtain ⟨he, v, hv, hve⟩ := mem_edgesMeeting.1 he
      refine mem_edgesMeeting.2 ⟨he, v, mem_graphBall.2 ((mem_graphBall.1 hv).trans ?_), hve⟩
      exact_mod_cast Nat.lt_succ_self n

theorem mem_graphBall_succ_of_mem_edgesMeeting {n : ℕ} {e : Sym2 V} {v : V}
    (he : e ∈ edgesMeeting G (graphBall G x n)) (hv : v ∈ e) : v ∈ graphBall G x (n + 1) := by
  obtain ⟨heG, u, hu, hue⟩ := mem_edgesMeeting.1 he
  rcases n with _ | n
  · simp at hu
  obtain ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hu
  rcases eq_or_ne u v with rfl | huv
  · exact mem_graphBall_succ_iff.2 ⟨w, by omega⟩
  · rw [(Sym2.mem_and_mem_iff huv).1 ⟨hue, hv⟩, SimpleGraph.mem_edgeSet] at heG
    exact mem_graphBall_succ_iff.2 ⟨w.concat heG, by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- A finite set `Λ` of vertices can be enlarged such that it contains all paths of length `n` from
`Λ`, and its outer boundary grows at most by a constant factor. -/
theorem exists_thickening {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (n : ℕ) (Λ : Finset V) :
    ∃ Λ' : Finset V, (∀ x ∈ Λ, ∀ y, ∀ w : G.Walk x y, w.length ≤ n → y ∈ Λ') ∧
      (outerBoundary G Λ').card ≤ D ^ n * (outerBoundary G Λ).card := by
  classical
  induction n generalizing Λ with
  | zero =>
    refine ⟨Λ, fun x hx y w hw ↦ ?_, by simp⟩
    rwa [← SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hw)]
  | succ n ih =>
    obtain ⟨Λ', h₁, h₂⟩ := ih (Λ ∪ outerBoundary G Λ)
    refine ⟨Λ', fun x hx y w hw ↦ ?_, h₂.trans ?_⟩
    · cases w with
      | nil => exact h₁ x (Finset.mem_union_left _ hx) x .nil (Nat.zero_le _)
      | @cons _ z _ h w =>
        refine h₁ z (Finset.mem_union.2 ?_) y w (by simpa using hw)
        exact or_iff_not_imp_left.2 fun hz ↦ mem_outerBoundary.2 ⟨hz, x, hx, h⟩
    · rw [pow_succ, mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      have hsub : outerBoundary G (Λ ∪ outerBoundary G Λ) ⊆
          (outerBoundary G Λ).biUnion fun x ↦ G.neighborFinset x := fun y hy ↦ by
        obtain ⟨hy, x, hx, hxy⟩ := mem_outerBoundary.1 hy
        rw [Finset.mem_union, not_or] at hy
        refine Finset.mem_biUnion.2 ⟨x, ?_, by simpa using hxy⟩
        exact (Finset.mem_union.1 hx).resolve_left fun hx ↦ hy.2 (mem_outerBoundary.2
          ⟨hy.1, x, hx, hxy⟩)
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ D
        fun x _ ↦ ?_).trans_eq (mul_comm _ _))
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact hD x

/-- A finite set `Λ` of vertices contains a set of points with mutual distances at least `n` which
has at least `|Λ| / b` elements, if the balls of radius `n` have at most `b` elements. -/
theorem exists_separated {n b : ℕ} (hn : n ≠ 0) (hb : ∀ x, (graphBall G x n).card ≤ b)
    (Λ : Finset V) : ∃ N ⊆ Λ, (∀ x ∈ N, ∀ y ∈ N, x ≠ y → y ∉ graphBall G x n) ∧
      Λ.card ≤ N.card * b := by
  classical
  let P : Finset (Finset V) := Λ.powerset.filter fun N ↦
    ∀ x ∈ N, ∀ y ∈ N, x ≠ y → y ∉ graphBall G x n
  obtain ⟨N, hN⟩ := P.exists_maximal ⟨∅, by simp [P]⟩
  obtain ⟨hNΛ, hsep⟩ := Finset.mem_filter.1 hN.prop
  rw [Finset.mem_powerset] at hNΛ
  refine ⟨N, hNΛ, hsep, ?_⟩
  refine (Finset.card_le_card (t := N.biUnion fun x ↦ graphBall G x n) fun y hy ↦ ?_).trans
    (Finset.card_biUnion_le_card_mul _ _ b fun x _ ↦ hb x)
  by_contra hy'
  simp only [Finset.mem_biUnion, not_exists, not_and] at hy'
  have hself (x : V) : x ∈ graphBall G x n := by
    rw [mem_graphBall, SimpleGraph.edist_self]
    exact_mod_cast Nat.pos_of_ne_zero hn
  have hins : insert y N ∈ P := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hy hNΛ), ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact absurd rfl huv
    · intro h
      refine hy' v hv' ?_
      rwa [mem_graphBall, SimpleGraph.edist_comm, ← mem_graphBall]
    · exact hy' u hu'
    · exact hsep u hu' v hv' huv
  exact hy' y (hN.le_of_ge hins (Finset.subset_insert y N) (Finset.mem_insert_self y N)) (hself y)

end Volumes

/-! ## Furcations -/

section Furcation

variable [G.LocallyFinite]

variable (G) in
/-- All edges which meet the ball of radius `n` around `x` are open, and closing them splits the
cluster of `x` into several clusters, of which at least three are infinite. -/
def furcationEvent (x : V) (n : ℕ) : Set (Set (Sym2 V)) :=
  {ω | ↑(edgesMeeting G (graphBall G x n)) ⊆ ω ∧ ∃ a : Fin 3 → V,
    (∀ i, a i ∈ graphBall G x (n + 1)) ∧
      ∀ i j, i ≠ j → ω \ edgesMeeting G (graphBall G x n) ∈ distinctInfinite G (a i) (a j)}

/-- The number of furcations with large distances from each other is at most the size of the outer
boundary of a volume which contains their neighbourhoods. -/
private theorem card_filter_furcationEvent_le {N Λ' : Finset V} {n : ℕ} [DecidablePred
    fun x ↦ ω ∈ furcationEvent G x n] (hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y →
      y ∉ graphBall G x (2 * n + 1)) (hΛ' : ∀ x ∈ N, graphBall G x (n + 1) ⊆ Λ') :
    (N.filter fun x ↦ ω ∈ furcationEvent G x n).card ≤ (outerBoundary G Λ').card := by
  refine card_le_card_of_furcation (G := G) (ω := ω)
    (E := fun x ↦ ↑(edgesMeeting G (graphBall G x n))) (fun x hx ↦ (Finset.mem_filter.1 hx).2.1)
    (fun x hx y hy hxy ↦ ?_) (fun x _ e he v hv ↦ mem_cluster_edgesMeeting_graphBall
      (mem_graphBall_succ_of_mem_edgesMeeting he hv)) fun x hx ↦ ?_
  · refine Set.disjoint_left.2 fun e he he' ↦ ?_
    have hv := Sym2.out_fst_mem e
    obtain ⟨w₁, h₁⟩ := mem_graphBall_succ_iff.1 (mem_graphBall_succ_of_mem_edgesMeeting he hv)
    obtain ⟨w₂, h₂⟩ := mem_graphBall_succ_iff.1 (mem_graphBall_succ_of_mem_edgesMeeting he' hv)
    refine hsep x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy
      (mem_graphBall_succ_iff.2 ⟨w₁.append w₂.reverse, ?_⟩)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  · obtain ⟨hxN, hE, a, ha, hinf⟩ := Finset.mem_filter.1 hx
    refine ⟨a, fun i ↦ cluster_mono hE x (mem_cluster_edgesMeeting_graphBall (ha i)),
      fun i j hij ↦ (hinf i j hij).2.2, fun i ↦ ?_⟩
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨s, hs, hs'⟩ := exists_mem_outerBoundary (hΛ' x hxN (ha i)) (hinf i j hj.symm).1
    exact ⟨s, hs, cluster_mono Set.inter_subset_left _ hs'⟩

private theorem measurable_sdiff (D : Set (Sym2 V)) : Measurable fun ω : Set (Sym2 V) ↦ ω \ D :=
  measurable_set_iff.2 fun i ↦ (measurable_set_mem i).and measurable_const

private theorem measurable_union (D : Set (Sym2 V)) : Measurable fun ω : Set (Sym2 V) ↦ ω ∪ D :=
  measurable_set_iff.2 fun i ↦ (measurable_set_mem i).or measurable_const

private theorem measurableSet_furcationEvent [Countable V] (x : V) (n : ℕ) :
    MeasurableSet (furcationEvent G x n) := by
  refine (measurableSet_of_dependsOn (dependsOn_subset _)).inter (measurableSet_setOfPred.2 ?_)
  refine .exists fun a ↦ measurable_const.and (.forall fun i ↦ .forall fun j ↦ .imp
    measurable_const (measurableSet_setOfPred.1 ?_))
  exact measurable_sdiff _ (measurableSet_distinctInfinite (a i) (a j))

/-- Automorphisms map furcations to furcations. -/
private theorem furcationEvent_map (φ : G ≃g G) (x : V) (n : ℕ) :
    {ω | Sym2.map φ ⁻¹' ω ∈ furcationEvent G x n} ⊆ furcationEvent G (φ x) n := by
  have hball {y : V} {n : ℕ} (hy : y ∈ graphBall G x (n + 1)) : φ y ∈ graphBall G (φ x) (n + 1) :=
    let ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
    mem_graphBall_succ_iff.2 ⟨w.map φ.toHom, by simpa using hw⟩
  have hball' {y : V} {n : ℕ} (hy : φ y ∈ graphBall G (φ x) n) : y ∈ graphBall G x n := by
    rcases n with _ | n
    · simp at hy
    obtain ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
    have h (z : V) : φ.symm.toHom (φ z) = z := φ.symm_apply_apply z
    exact mem_graphBall_succ_iff.2 ⟨(w.map φ.symm.toHom).copy (h x) (h y), by simpa using hw⟩
  have hedge (e : Sym2 V) : Sym2.map φ e ∈ edgesMeeting G (graphBall G (φ x) n) ↔
      e ∈ edgesMeeting G (graphBall G x n) := by
    induction e with | _ a b
    simp only [Sym2.map_mk, mem_edgesMeeting, SimpleGraph.mem_edgeSet, φ.map_adj_iff,
      Sym2.mem_iff]
    have hiff (z : V) : φ z ∈ graphBall G (φ x) n ↔ z ∈ graphBall G x n := by
      refine ⟨hball', fun h ↦ ?_⟩
      rcases n with _ | n
      · simp at h
      · exact hball h
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl | rfl⟩
      exacts [⟨a, (hiff a).1 hz, .inl rfl⟩, ⟨b, (hiff b).1 hz, .inr rfl⟩]
    · rintro ⟨z, hz, rfl | rfl⟩
      exacts [⟨_, (hiff _).2 hz, .inl rfl⟩, ⟨_, (hiff _).2 hz, .inr rfl⟩]
  rintro ω ⟨hE, a, ha, hinf⟩
  refine ⟨fun e he ↦ ?_, fun i ↦ φ (a i), fun i ↦ hball (ha i), fun i j hij ↦ ?_⟩
  · have he' : Sym2.map φ (Sym2.map φ.symm e) = e := by
      induction e
      simp
    rw [← he']
    exact hE ((hedge _).1 (he'.symm ▸ he))
  · rw [mem_distinctInfinite_map]
    convert hinf i j hij using 1
    ext e
    simp only [Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe, hedge]

end Furcation

/-! ## Uniqueness for invariant laws -/

section Uniqueness

variable [G.LocallyFinite] {μ : Measure (Set (Sym2 V))} [IsProbabilityMeasure μ] {C : ℝ}

omit [G.LocallyFinite] in
/-- If always at most `K` of the events `A x` with `x ∈ N` occur, then the sum of their
probabilities is at most `K`. -/
private theorem sum_measureReal_le {A : V → Set (Set (Sym2 V))} (hA : ∀ x, MeasurableSet (A x))
    (N : Finset V) {K : ℕ} [∀ ω, DecidablePred fun x ↦ ω ∈ A x]
    (h : ∀ ω, (N.filter fun x ↦ ω ∈ A x).card ≤ K) : ∑ x ∈ N, μ.real (A x) ≤ K := by
  have hint (x : V) : Integrable ((A x).indicator (1 : Set (Sym2 V) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (hA x)
  calc ∑ x ∈ N, μ.real (A x) = ∫ ω, ∑ x ∈ N, (A x).indicator (1 : Set (Sym2 V) → ℝ) ω ∂μ := by
        rw [integral_finsetSum _ fun x _ ↦ hint x]
        exact Finset.sum_congr rfl fun x _ ↦ (integral_indicator_one (hA x)).symm
    _ ≤ ∫ _, (K : ℝ) ∂μ := by
        refine integral_mono (integrable_finsetSum _ fun x _ ↦ hint x) (integrable_const _)
          fun ω ↦ ?_
        have : ∑ x ∈ N, (A x).indicator (1 : Set (Sym2 V) → ℝ) ω =
            (N.filter fun x ↦ ω ∈ A x).card := by
          simp [Set.indicator_apply]
        simpa only [this] using (Nat.cast_le (α := ℝ)).2 (h ω)
    _ = K := by simp

/-- On an amenable vertex-transitive graph an invariant law has almost surely no furcations. -/
private theorem measureReal_furcationEvent [Countable V]
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hinv : ∀ (φ : G ≃g G) (A : Set (Set (Sym2 V))), MeasurableSet A →
      μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A) (o : V) (n : ℕ) :
    μ.real (furcationEvent G o n) = 0 := by
  classical
  set d := μ.real (furcationEvent G o n)
  have hd (x : V) : d ≤ μ.real (furcationEvent G x n) := by
    obtain ⟨φ, rfl⟩ := htrans o x
    exact (hinv φ _ (measurableSet_furcationEvent o n)).symm.trans_le
      (measureReal_mono (furcationEvent_map φ o n))
  let D := G.degree o
  have hD (x : V) : G.degree x ≤ D := by
    obtain ⟨φ, rfl⟩ := htrans o x
    exact (φ.degree_eq o).le
  let b := (graphBall G o (2 * n + 1)).card
  have hb (x : V) : (graphBall G x (2 * n + 1)).card ≤ b := by
    obtain ⟨φ, rfl⟩ := htrans x o
    refine Finset.card_le_card_of_injOn φ (fun y hy ↦ ?_) φ.injective.injOn
    obtain ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
    exact mem_graphBall_succ_iff.2 ⟨w.map φ.toHom, by simpa using hw⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨Λ, hΛ, hbd⟩ := hG (ε / (D ^ n * b + 1)) (by positivity)
  obtain ⟨N, hN, hsep, hcard⟩ := exists_separated (Nat.succ_ne_zero (2 * n)) hb Λ
  obtain ⟨Λ', hΛ', hbd'⟩ := exists_thickening hD n Λ
  have h₁ : ∑ x ∈ N, μ.real (furcationEvent G x n) ≤ (outerBoundary G Λ').card :=
    sum_measureReal_le (measurableSet_furcationEvent · n) N fun ω ↦
      card_filter_furcationEvent_le hsep fun x hx y hy ↦
        let ⟨w, hw⟩ := mem_graphBall_succ_iff.1 hy
        hΛ' x (hN hx) y w hw
  have h₂ : N.card * d ≤ ∑ x ∈ N, μ.real (furcationEvent G x n) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ hd x
  have h₃ : ((outerBoundary G Λ').card : ℝ) ≤ D ^ n * (outerBoundary G Λ).card := by
    exact_mod_cast hbd'
  have h₄ : (Λ.card : ℝ) ≤ N.card * b := by exact_mod_cast hcard
  have hN₀ : (0 : ℝ) < N.card := by
    have := hΛ.card_pos.trans_le hcard
    exact_mod_cast Nat.pos_of_mul_pos_right this
  refine le_of_mul_le_mul_left ?_ hN₀
  calc N.card * d ≤ D ^ n * (outerBoundary G Λ).card := h₂.trans (h₁.trans h₃)
    _ ≤ D ^ n * (ε / (D ^ n * b + 1) * (N.card * b)) := by
        gcongr
        exact hbd.trans (by gcongr)
    _ = N.card * ε * (D ^ n * b / (D ^ n * b + 1)) := by ring
    _ ≤ N.card * ε * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = N.card * ε := mul_one _

omit [G.LocallyFinite] [IsProbabilityMeasure μ] in
/-- Opening the edges in the finite set `D` increases the probability of an event at most by a
constant factor. -/
private theorem measureReal_union_mem_le (hC : 0 ≤ C) (hins : ∀ e ∈ G.edgeSet,
    ∀ A : Set (Set (Sym2 V)), MeasurableSet A → μ.real {ω | insert e ω ∈ A} ≤ C * μ.real A)
    {D : Finset (Sym2 V)} (hD : ↑D ⊆ G.edgeSet) {A : Set (Set (Sym2 V))} (hA : MeasurableSet A) :
    μ.real {ω | ω ∪ D ∈ A} ≤ C ^ D.card * μ.real A := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert e D he ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hD
    have h : {ω : Set (Sym2 V) | ω ∪ (insert e D : Finset (Sym2 V)) ∈ A} =
        {ω | insert e ω ∈ {ω : Set (Sym2 V) | ω ∪ D ∈ A}} := by
      ext ω
      simp only [Finset.coe_insert, Set.mem_ofPred_eq, Set.union_insert, Set.insert_union]
    rw [h, Finset.card_insert_of_notMem he, pow_succ', mul_assoc]
    exact (hins e hD.1 _ (measurable_union _ hA)).trans
      (mul_le_mul_of_nonneg_left (ih hD.2) hC)

omit [G.LocallyFinite] in
/-- After closing edges with endpoints in the finite set `K`, an infinite cluster which meets `K`
contains an infinite cluster which meets `K`. -/
private theorem exists_infinite_cluster_sdiff {K : Set V} (hK : K.Finite) {D : Set (Sym2 V)}
    (hD : ∀ e ∈ D, ∀ v ∈ e, v ∈ K) (hx : x ∈ K) (hinf : (cluster G ω x).Infinite) :
    ∃ a ∈ K, a ∈ cluster G ω x ∧ (cluster G (ω \ D) a).Infinite := by
  by_contra! h
  refine hinf (((hK.inter_of_left (cluster G ω x)).biUnion (t := fun a ↦ cluster G (ω \ D) a)
    fun a ha ↦ h a ha.1 ha.2).subset ?_)
  refine cluster_subset (Set.mem_biUnion ⟨hx, self_mem_cluster _ x⟩ (self_mem_cluster _ x))
    fun u hu hu' v huv ho ↦ ?_
  obtain ⟨a, ha, hau⟩ := Set.mem_iUnion₂.1 hu'
  by_cases he : s(u, v) ∈ D
  · exact Set.mem_biUnion (x := v) ⟨hD _ he v (by simp), mem_cluster_of_adj hu huv ho⟩
      (self_mem_cluster _ v)
  · exact Set.mem_biUnion ha (mem_cluster_of_adj hau huv ⟨ho, he⟩)

/-- An invariant and strongly insertion-tolerant law on an amenable vertex-transitive graph has
almost surely at most two infinite clusters. -/
private theorem measureReal_three (hconn : G.Connected) (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hinv : ∀ (φ : G ≃g G) (A : Set (Set (Sym2 V))), MeasurableSet A →
      μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A) (hC : 0 ≤ C)
    (hins : ∀ e ∈ G.edgeSet, ∀ A : Set (Set (Sym2 V)), MeasurableSet A →
      μ.real {ω | insert e ω ∈ A} ≤ C * μ.real A) (x : Fin 3 → V) :
    μ.real {ω | ∀ i j, i ≠ j → ω ∈ distinctInfinite G (x i) (x j)} = 0 := by
  have := countable_of_connected hconn
  let o := x 0
  let n := Finset.univ.sup fun i ↦ G.dist o (x i)
  have hx (i : Fin 3) : x i ∈ graphBall G o (n + 1) := by
    obtain ⟨w, hw⟩ := (hconn o (x i)).exists_walk_length_eq_dist
    exact mem_graphBall_succ_iff.2 ⟨w, hw.le.trans
      (Finset.le_sup (f := fun i ↦ G.dist o (x i)) (Finset.mem_univ i))⟩
  set E := edgesMeeting G (graphBall G o n)
  have hsub : {ω | ∀ i j, i ≠ j → ω ∈ distinctInfinite G (x i) (x j)} ⊆
      {ω | ω ∪ E ∈ furcationEvent G o n} := by
    intro ω hω
    refine ⟨Set.subset_union_right, ?_⟩
    have hinf (i : Fin 3) : (cluster G ω (x i)).Infinite :=
      let ⟨j, hj⟩ := exists_ne i
      (hω i j hj.symm).1
    choose a ha hax hinf using fun i ↦ exists_infinite_cluster_sdiff
      (graphBall G o (n + 1)).finite_toSet (D := ↑E)
      (fun e he v hv ↦ mem_graphBall_succ_of_mem_edgesMeeting he hv) (hx i) (hinf i)
    refine ⟨a, ha, fun i j hij ↦ ?_⟩
    rw [Set.union_sdiff_right]
    refine ⟨hinf i, hinf j, fun h ↦ (hω i j hij).2.2 ?_⟩
    exact mem_cluster_trans (mem_cluster_trans (hax i) (cluster_mono Set.sdiff_subset _ h))
      (mem_cluster_comm.1 (hax j))
  refine le_antisymm ((measureReal_mono hsub).trans ((measureReal_union_mem_le hC hins
    (edgesMeeting_subset _) (measurableSet_furcationEvent o n)).trans_eq ?_)) measureReal_nonneg
  rw [measureReal_furcationEvent htrans hG hinv, mul_zero]

/-- On an infinite vertex-transitive graph every finite set of edges can be moved away from every
other one. -/
private theorem exists_automorphism_notMem [Infinite V] (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (F D : Finset (Sym2 V)) :
    ∃ φ : G ≃g G, ∀ e ∈ F, Sym2.map φ e ∉ D := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  let P := F.biUnion Sym2.toFinset
  let Q := D.biUnion Sym2.toFinset
  let R := P.sup fun p ↦ G.dist o p
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (Q.biUnion fun q ↦ graphBall G q (R + 1))
  obtain ⟨φ, rfl⟩ := htrans o v
  refine ⟨φ, fun e he h ↦ hv ?_⟩
  induction e with | _ a b
  have ha : a ∈ P := Finset.mem_biUnion.2 ⟨_, he, by simp⟩
  obtain ⟨w, hw⟩ := (hconn o a).exists_walk_length_eq_dist
  refine Finset.mem_biUnion.2 ⟨φ a, Finset.mem_biUnion.2 ⟨_, h, by simp⟩,
    mem_graphBall_succ_iff.2 ⟨(w.map φ.toHom).reverse, ?_⟩⟩
  rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_map, hw]
  exact Finset.le_sup (f := fun p ↦ G.dist o p) ha

omit [G.LocallyFinite] in
private theorem distinctInfinite_symm (h : ω ∈ distinctInfinite G x y) :
    ω ∈ distinctInfinite G y x :=
  ⟨h.2.1, h.1, fun h' ↦ h.2.2 (mem_cluster_comm.1 h')⟩

omit [G.LocallyFinite] in
/-- If there are exactly two infinite clusters, opening a path between them leaves one. -/
private theorem union_notMem_distinctInfinite {D : Finset (Sym2 V)}
    (hD : y ∈ cluster G (D : Set (Sym2 V)) x) (hω : ω ∈ distinctInfinite G x y)
    (h₃ : ∀ a : Fin 3 → V, ¬ ∀ i j, i ≠ j → ω ∈ distinctInfinite G (a i) (a j)) (u v : V) :
    ω ∪ D ∉ distinctInfinite G u v := by
  classical
  -- Every infinite cluster contains `x` after opening `D`.
  have key (u : V) (hu : (cluster G (ω ∪ D) u).Infinite) : u ∈ cluster G (ω ∪ D) x := by
    obtain ⟨a, -, hau, ha⟩ := exists_infinite_cluster_sdiff
      (K := insert u (D.biUnion Sym2.toFinset : Finset V)) (Finset.finite_toSet _ |>.insert u)
      (D := ↑D) (fun e he v hv ↦ .inr (by simpa using ⟨e, he, hv⟩)) (.inl rfl) hu
    have ha : (cluster G ω a).Infinite := ha.mono (cluster_mono (by simp) a)
    have hyx : y ∈ cluster G (ω ∪ D) x := cluster_mono Set.subset_union_right x hD
    have hax : a ∈ cluster G ω x ∨ a ∈ cluster G ω y := by
      by_contra! h
      have hxa : ω ∈ distinctInfinite G x a := ⟨hω.1, ha, h.1⟩
      have hya : ω ∈ distinctInfinite G y a := ⟨hω.2.1, ha, h.2⟩
      refine h₃ ![x, y, a] fun i j hij ↦ ?_
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | assumption
        | exact distinctInfinite_symm ‹_›
    have hax' : a ∈ cluster G (ω ∪ D) x := hax.elim (cluster_mono Set.subset_union_left x ·)
      fun h ↦ mem_cluster_trans hyx (cluster_mono Set.subset_union_left y h)
    exact mem_cluster_trans hax' (mem_cluster_comm.1 hau)
  exact fun ⟨hu, hv, huv⟩ ↦ huv (mem_cluster_trans (mem_cluster_comm.1 (key u hu)) (key v hv))

/-- **The Burton–Keane theorem.** Let `G` be a connected, locally finite, vertex-transitive and
amenable graph, and `μ` the law of a random set of open edges which is invariant under the
automorphisms of `G` and strongly insertion-tolerant: there is a constant `C` such that opening a
given edge increases the probability of every event at most by the factor `C`. Then two infinite
open clusters are almost surely equal. -/
theorem ae_cluster_eq_of_invariant (hconn : G.Connected) (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hinv : ∀ (φ : G ≃g G) (A : Set (Set (Sym2 V))), MeasurableSet A →
      μ.real {ω | Sym2.map φ ⁻¹' ω ∈ A} = μ.real A)
    (hins : ∀ e ∈ G.edgeSet, ∀ A : Set (Set (Sym2 V)), MeasurableSet A →
      μ.real {ω | insert e ω ∈ A} ≤ C * μ.real A) :
    ∀ᵐ ω ∂μ, ∀ x y, (cluster G ω x).Infinite → (cluster G ω y).Infinite →
      cluster G ω x = cluster G ω y := by
  classical
  have := countable_of_connected hconn
  suffices h : ∀ x y, μ (distinctInfinite G x y) = 0 by
    refine ae_all_iff.2 fun x ↦ ae_all_iff.2 fun y ↦ ?_
    refine (measure_eq_zero_iff_ae_notMem.1 (h x y)).mono fun ω hω hx hy ↦ ?_
    by_contra h
    exact hω ⟨hx, hy, fun hxy ↦ h (cluster_eq_of_mem hxy).symm⟩
  intro x y
  rcases finite_or_infinite V with _ | _
  · exact measure_mono_null (fun ω hω ↦ hω.1 (Set.toFinite _)) measure_empty
  rcases eq_or_ne x y with rfl | hxy
  · exact measure_mono_null (fun ω hω ↦ hω.2.2 (self_mem_cluster _ _)) measure_empty
  -- The constant is nonnegative, since the graph has an edge.
  obtain ⟨w⟩ := hconn x y
  have hC : 0 ≤ C := by
    cases w with
    | nil => exact absurd rfl hxy
    | cons h _ =>
      have := hins _ (G.mem_edgeSet.2 h) Set.univ .univ
      simp only [Set.mem_univ, Set.ofPred_true, probReal_univ, mul_one] at this
      exact zero_le_one.trans this
  let D := w.edges.toFinset
  have hDG : ↑D ⊆ G.edgeSet := fun e he ↦ w.edges_subset_edgeSet (by simpa [D] using he)
  have hD : y ∈ cluster G (D : Set (Sym2 V)) x := by
    have hsub : ∀ e ∈ w.edges, e ∈ (openGraph G (D : Set (Sym2 V))).edgeSet := fun e he ↦ by
      induction e
      exact openGraph_adj.2 ⟨w.edges_subset_edgeSet he, by simpa [D] using he⟩
    exact ⟨w.transfer _ hsub⟩
  -- The event that there are at least two infinite clusters is invariant.
  let J : Set (Set (Sym2 V)) := {ω | ∃ u v, ω ∈ distinctInfinite G u v}
  have hJm : MeasurableSet J := by
    have : J = ⋃ u, ⋃ v, distinctInfinite G u v := by ext; simp [J]
    exact this ▸ .iUnion fun u ↦ .iUnion fun v ↦ measurableSet_distinctInfinite u v
  have hJ (φ : G ≃g G) (ω : Set (Sym2 V)) : Sym2.map φ ⁻¹' ω ∈ J ↔ ω ∈ J := by
    constructor
    · rintro ⟨u, v, h⟩
      exact ⟨φ u, φ v, (mem_distinctInfinite_map φ).2 h⟩
    · rintro ⟨u, v, h⟩
      obtain ⟨u, rfl⟩ := φ.surjective u
      obtain ⟨v, rfl⟩ := φ.surjective v
      exact ⟨u, v, (mem_distinctInfinite_map φ).1 h⟩
  let T : Set (Set (Sym2 V)) :=
    ⋃ a : Fin 3 → V, {ω | ∀ i j, i ≠ j → ω ∈ distinctInfinite G (a i) (a j)}
  have hT : μ.real T = 0 := (measureReal_eq_zero_iff).2 (measure_iUnion_null fun a ↦
    (measureReal_eq_zero_iff).1 (measureReal_three hconn htrans hG hinv hC hins a))
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  -- Approximate it by an event which depends only on edges far away from the path.
  set K := C ^ D.card
  have hK : 0 ≤ K := pow_nonneg hC _
  obtain ⟨F, H, hF, hH⟩ := exists_local_symmDiff_lt μ hJm
    (ε := ENNReal.ofReal (ε / (K + 1))) (by simp only [ENNReal.ofReal_pos]; positivity)
  have hHm := measurableSet_of_dependsOn hF
  have hH : μ.real (symmDiff H J) ≤ ε / (K + 1) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hH.le
  obtain ⟨φ, hφ⟩ := exists_automorphism_notMem hconn htrans F D
  have hφm : Measurable fun ω : Set (Sym2 V) ↦ Sym2.map φ ⁻¹' ω :=
    measurable_set_iff.2 fun e ↦ measurable_set_mem _
  let H' : Set (Set (Sym2 V)) := {ω | Sym2.map φ ⁻¹' ω ∈ H}
  have hH'm : MeasurableSet H' := hφm hHm
  have hH' : μ.real (symmDiff H' J) ≤ ε / (K + 1) := by
    refine le_of_eq_of_le ?_ hH
    rw [← hinv φ _ (hHm.symmDiff hJm)]
    congr 1
    ext ω
    simp only [Set.mem_symmDiff, H', Set.mem_ofPred_eq, hJ]
  have hloc (ω : Set (Sym2 V)) : ω ∪ D ∈ H' ↔ ω ∈ H' :=
    dependsOn_coordEvent_iff.1 hF fun e he ↦ by
      have := hφ e he
      simp [this]
  have hsub : distinctInfinite G x y ⊆
      T ∪ (symmDiff H' J ∪ {ω | ω ∪ D ∈ symmDiff H' J}) := by
    intro ω hω
    by_cases hωT : ω ∈ T
    · exact .inl hωT
    refine .inr ?_
    by_cases hωH : ω ∈ H'
    · refine .inr (.inl ⟨(hloc ω).2 hωH, ?_⟩)
      rintro ⟨u, v, huv⟩
      exact union_notMem_distinctInfinite hD hω
        (fun a ha ↦ hωT (Set.mem_iUnion.2 ⟨a, ha⟩)) u v huv
    · exact .inl (.inr ⟨⟨x, y, hω⟩, hωH⟩)
  calc μ.real (distinctInfinite G x y)
      ≤ μ.real T + (μ.real (symmDiff H' J) + μ.real {ω | ω ∪ D ∈ symmDiff H' J}) :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add_right (measureReal_union_le _ _) _))
    _ ≤ 0 + (ε / (K + 1) + K * (ε / (K + 1))) := by
        gcongr
        · exact hT.le
        · exact (measureReal_union_mem_le hC hins hDG (hH'm.symmDiff hJm)).trans (by gcongr)
    _ = ε := by field_simp; ring

end Uniqueness

end TruthMines.Core.Probability.StatMech
