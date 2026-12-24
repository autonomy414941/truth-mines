module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TruthMines.Core.Probability.StatMech.Percolation.Basic

/-!
# Self-avoiding walks and percolation

Let `G` be a locally finite graph and `v` a vertex. `sawCount G v n` is the number of self-avoiding
walks with `n` steps from `v`. If the `n`-th roots of these numbers converge to `μ`, we call `μ` the
connective constant of `G` at `v`. In general it can depend on `v`, for example on a graph which is
not connected. (The definition of `sawCount` makes sense for every graph, but it has the value `0`
if there are infinitely many such walks.)

If the open cluster of `v` is infinite, it contains self-avoiding walks of every length from `v`, so
the percolation probability `θ(p)` at `v` satisfies `θ(p) ≤ c n * p ^ n`, where
`c n = sawCount G v n` (`theta_le_sawCount_mul_pow`). If the connective constant `μ` at `v` exists
and `μ ≥ 1`, the critical probability is at least `1 / μ` (`inv_le_criticalProbability`).

Reference: S. R. Broadbent and J. M. Hammersley, *Percolation processes I. Crystals and mazes*,
Proc. Cambridge Philos. Soc. 53 (1957) 629–641; G. Grimmett, *Percolation*, 2nd ed., Springer, 1999,
Section 1.4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped Topology

variable {V : Type*} (G : SimpleGraph V)

/-- The number of self-avoiding walks with `n` steps from `v`, if it is finite, as on a locally
finite graph. If there are infinitely many such walks, the value is `0` by the convention of
`Set.ncard`. -/
noncomputable def sawCount (v : V) (n : ℕ) : ℕ :=
  {p : (w : V) × G.Walk v w | p.2.IsPath ∧ p.2.length = n}.ncard

variable {G}

theorem finite_walks_length [G.LocallyFinite] (n : ℕ) :
    ∀ v, {p : (w : V) × G.Walk v w | p.2.length = n}.Finite := by
  induction n with
  | zero =>
    intro v
    refine (Set.finite_singleton ⟨v, .nil⟩).subset ?_
    rintro ⟨w, p⟩ hp
    cases p with
    | nil => rfl
    | cons h p => simp at hp
  | succ n ih =>
    intro v
    have : Finite (G.neighborSet v) := inferInstance
    refine (Set.finite_iUnion fun w : G.neighborSet v ↦ (ih w).image
      fun q ↦ (⟨q.1, .cons w.2 q.2⟩ : (w : V) × G.Walk v w)).subset ?_
    rintro ⟨w, p⟩ hp
    cases p with
    | nil => simp at hp
    | @cons _ u _ h p =>
      exact Set.mem_iUnion.2 ⟨⟨u, h⟩, ⟨w, p⟩, by simpa using hp, rfl⟩

/-- On a locally finite graph, if the open cluster of `v` is infinite, there is an open
self-avoiding walk with `n` steps from `v`. -/
theorem exists_isPath_of_infinite_cluster [G.LocallyFinite] {ω : Set (Sym2 V)} {v : V}
    (h : (cluster G ω v).Infinite) (n : ℕ) :
    ∃ p : (w : V) × G.Walk v w, (p.2.IsPath ∧ p.2.length = n) ∧ ∀ e ∈ p.2.edges, e ∈ ω := by
  have hfin : (⋃ k ∈ Finset.range n,
      Sigma.fst '' {p : (w : V) × G.Walk v w | p.2.length = k}).Finite :=
    (Finset.range n).finite_toSet.biUnion fun k _ ↦ (finite_walks_length k v).image _
  obtain ⟨y, hy, hy'⟩ := h.exists_notMem_finite hfin
  obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_isPath hy
  have hle : openGraph G ω ≤ G := inf_le_left
  have hn : n ≤ p.length := by
    by_contra! hlt
    refine hy' (Set.mem_biUnion (Finset.mem_range.2 hlt) ⟨⟨y, p.mapLe hle⟩, ?_, rfl⟩)
    simp
  refine ⟨⟨_, (p.take n).mapLe hle⟩, ⟨?_, ?_⟩, fun e he ↦ ?_⟩
  · exact (SimpleGraph.Walk.isPath_mapLe hle).2 (hp.take n)
  · simpa [SimpleGraph.Walk.take_length] using hn
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have h₁ := (p.take n).edges_subset_edgeSet he
    induction e with
    | h a b => exact (openGraph_adj.1 h₁).2

/-- A given self-avoiding walk with `n` steps is open with probability `p ^ n`. -/
theorem measureReal_edges_subset {v w : V} {q : G.Walk v w} (hq : q.IsPath) (p : I) :
    setBer(G.edgeSet, p).real {ω | ∀ e ∈ q.edges, e ∈ ω} = (p : ℝ) ^ q.length := by
  classical
  have h₁ : {ω : Set (Sym2 V) | ∀ e ∈ q.edges, e ∈ ω} =
      {ω | ∀ e ∈ q.edges.toFinset, e ∈ ω ↔ e ∈ q.edges.toFinset} := by
    ext ω
    simp +contextual
  rw [h₁, measureReal_trace (fun e he ↦ q.edges_subset_edgeSet (by simpa using he)), traceWeight]
  refine (Finset.prod_congr rfl fun e he ↦ ite_eq_left he).trans ?_
  rw [Finset.prod_const,
    List.toFinset_card_of_nodup (SimpleGraph.Walk.edges_nodup_of_support_nodup hq.support_nodup),
    SimpleGraph.Walk.length_edges]

/-- On a locally finite graph, the percolation probability is at most the mean number of open
self-avoiding walks with `n` steps. -/
theorem theta_le_sawCount_mul_pow [G.LocallyFinite] (v : V) (p : I) (n : ℕ) :
    theta G v p ≤ sawCount G v n * (p : ℝ) ^ n := by
  have hfin : {q : (w : V) × G.Walk v w | q.2.IsPath ∧ q.2.length = n}.Finite :=
    (finite_walks_length n v).subset fun _ h ↦ h.2
  calc theta G v p
      ≤ setBer(G.edgeSet, p).real (⋃ q ∈ hfin.toFinset, {ω | ∀ e ∈ q.2.edges, e ∈ ω}) := by
        refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
        obtain ⟨q, hq, hqω⟩ := exists_isPath_of_infinite_cluster hω n
        exact Set.mem_biUnion (hfin.mem_toFinset.2 hq) hqω
    _ ≤ ∑ q ∈ hfin.toFinset, setBer(G.edgeSet, p).real {ω | ∀ e ∈ q.2.edges, e ∈ ω} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ q ∈ hfin.toFinset, (p : ℝ) ^ n := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have := hfin.mem_toFinset.1 hq
        rw [measureReal_edges_subset this.1, this.2]
    _ = sawCount G v n * (p : ℝ) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, sawCount, Set.ncard_eq_toFinset_card _ hfin]

/-- **The bound of Broadbent and Hammersley**: on a locally finite graph with a connective constant
`μ ≥ 1` at `v`, the critical probability for percolation from `v` is at least `1 / μ`. -/
theorem inv_le_criticalProbability [G.LocallyFinite] {v : V} {μ : ℝ} (hμ : 1 ≤ μ)
    (h : Tendsto (fun n ↦ (sawCount G v n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    μ⁻¹ ≤ criticalProbability G v := by
  have hμ₀ : 0 < μ := one_pos.trans_le hμ
  refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · refine ht₀.le.trans (Real.sSup_nonneg ?_)
    rintro _ ⟨p, -, rfl⟩
    exact p.2.1
  have ht₁ : t ≤ 1 := ht.le.trans (inv_le_one_of_one_le₀ hμ)
  refine le_csSup ⟨1, ?_⟩ ⟨⟨t, ht₀, ht₁⟩, ?_, rfl⟩
  · rintro _ ⟨p, -, rfl⟩
    exact p.2.2
  have hμt : μ * t < 1 := by
    have := mul_lt_mul_of_pos_left ht hμ₀
    rwa [mul_inv_cancel₀ hμ₀.ne'] at this
  -- choose `r > μ` with `r t < 1`
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r, μ < r ∧ r * t < 1 := by
    have h₁ : Tendsto (fun r : ℝ ↦ r * t) (𝓝[>] μ) (𝓝 (μ * t)) :=
      ((continuous_id.mul continuous_const).tendsto μ).mono_left nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin).and (h₁.eventually_lt_const hμt)).exists
  refine le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (hμ₀.trans hr₁).le ht₀) hr₂) ?_) measureReal_nonneg
  filter_upwards [h.eventually_lt_const hr₁, eventually_ne_atTop 0] with n hn hn₀
  refine (theta_le_sawCount_mul_pow v ⟨t, ht₀, ht₁⟩ n).trans ?_
  rw [mul_pow]
  gcongr
  rw [← Real.rpow_inv_natCast_pow (Nat.cast_nonneg (sawCount G v n)) hn₀]
  exact pow_le_pow_left₀ (by positivity) hn.le n

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
