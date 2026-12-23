module

public import TruthMines.Core.Probability.StatMech.Potts.PhaseTransition

/-!
# The Potts model on the integer lattice

Let `d ≥ 2`, `q ≥ 2` and `β ≥ 0`, and let `p = 1 - exp (-β)`. The spontaneous magnetization of the
Potts model with `q` spin values on `ℤ^d` is

`M(β) = (1 - 1 / q) θ¹(p, q)`

(`integerLattice_spontaneousMagnetization_eq`). Here `θ¹(p, q)` is the probability that the open
cluster of the origin is infinite for the wired random-cluster measure in infinite volume. So the
critical inverse temperature is `β_c = -log (1 - p_c(q))` (`pottsCriticalBeta`), where `p_c(q)` is
the critical probability of the random-cluster model: `M(β) = 0` for `β < β_c`, and `M(β) > 0` for
`β > β_c` (`spontaneousMagnetization_eq_zero_of_lt`, `spontaneousMagnetization_pos_of_lt`). We have
`0 < β_c < ∞`, and on `ℤ²` the bounds `log 2 ≤ β_c ≤ log (q + 1)`. The exact value on `ℤ²`, which is
`log (1 + √q)`, is not proved here.

Proof. For the Potts model all vertices off a finite set `Λ` have the same spin, so in the
random-cluster representation they are identified. For the wired random-cluster measure all edges of
the lattice off `Λ` are open. Both conditions agree if the complement of `Λ` is connected
(`escapeProbability_eq`). This holds for boxes if `d ≥ 2`. On other graphs, such as trees, the two
conditions can have different limits.

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Theorem 5.17, equation (5.19).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Finite volumes with connected complement -/

section Complement

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {x : V}
  {p : unitInterval} {q : ℝ}

variable (G) in
/-- The vertices off `Λ` are joined to each other by edges which do not meet `Λ`. -/
def IsComplementConnected (Λ : Finset V) : Prop :=
  ∀ a ∉ Λ, ∀ b ∉ Λ, b ∈ cluster G (edgesMeeting G Λ : Set (Sym2 V))ᶜ a

private theorem cluster_merge_eq (hΛ : IsComplementConnected G Λ) (s : Finset (Sym2 V)) :
    cluster (wiredGraph G Λ) (merge (edgesMeeting G Λ) s (wiredGraph G Λ).edgeSet) =
      cluster G (merge (edgesMeeting G Λ) s G.edgeSet) := by
  funext x
  refine (cluster_subset (self_mem_cluster _ x) fun a _ ha b hab ho ↦ ?_).antisymm
    fun y hy ↦ SimpleGraph.Reachable.mono (fun a b hab ↦ ?_) hy
  · by_cases h : G.Adj a b
    · exact mem_cluster_of_adj ha h (ho.imp id fun h' ↦ ⟨h'.1, h⟩)
    · obtain ⟨haΛ, hbΛ, -⟩ := hab.resolve_left h
      refine mem_cluster_trans ha (SimpleGraph.Reachable.mono (fun u v huv ↦ ?_)
        (hΛ a haΛ b hbΛ))
      obtain ⟨huv, ho'⟩ := openGraph_adj.1 huv
      exact openGraph_adj.2 ⟨huv, .inr ⟨ho', huv⟩⟩
  · obtain ⟨hab, ho⟩ := openGraph_adj.1 hab
    exact openGraph_adj.2 ⟨.inl hab, ho.imp id fun h ↦ ⟨h.1, .inl hab⟩⟩

/-- If the complement of `Λ` is connected, the outside of `Λ` is identified if all edges off `Λ` are
open. -/
theorem escapeProbability_eq (hq : 0 < q) (hΛ : IsComplementConnected G Λ) (x : V) :
    escapeProbability G Λ x p q = (randomCluster G (edgesMeeting G Λ) p q G.edgeSet).real
      {ω | Escapes G ω Set.univ Λ x} := by
  have hw (s : Finset (Sym2 V)) :
      clusterWeight (wiredGraph G Λ) (edgesMeeting G Λ) p q (wiredGraph G Λ).edgeSet s =
        clusterWeight G (edgesMeeting G Λ) p q G.edgeSet s := by
    simp only [clusterWeight, clusterCount, cluster_merge_eq hΛ]
  have hb : boundaryEvent (edgesMeeting G Λ) (wiredGraph G Λ).edgeSet
      {ω | Escapes G ω Set.univ Λ x} =
        boundaryEvent (edgesMeeting G Λ) G.edgeSet {ω | Escapes G ω Set.univ Λ x} := by
    ext s
    exact dependsOn_coordEvent_iff.1 (dependsOn_escapes Λ Set.univ x) fun e he ↦ by
      have he : e ∈ edgesMeeting G Λ := he.1
      simp only [merge, Set.mem_ofPred_eq, he, true_and, not_true, false_and, or_false]
  have hm := measurableSet_escapes (G := G) Λ Set.univ x
  rw [escapeProbability, wiredCluster, measureReal_randomCluster hq hm,
    measureReal_randomCluster hq hm, partitionFunction, partitionFunction, hb]
  simp only [Set.indicator, hw]

variable [Countable V]

/-- If every finite set of vertices is contained in one with connected complement, the probability
of a connection to the outside tends to the percolation probability for the wired random-cluster
measure in infinite volume. -/
theorem iInf_escapeProbability_eq (hq : 1 ≤ q)
    (hG : ∀ Λ : Finset V, ∃ Λ', Λ ⊆ Λ' ∧ IsComplementConnected G Λ') (x : V) :
    ⨅ Λ, escapeProbability G Λ x p q = randomClusterTheta G G.edgeSet x p q := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hlim := isInfiniteVolumeLimit (G := G) hq p (.inr rfl)
  have := hlim.isProbabilityMeasure
  have hbdd : BddBelow (Set.range fun Λ ↦ escapeProbability G Λ x p q) :=
    ⟨0, by rintro _ ⟨Λ, rfl⟩; exact escapeProbability_nonneg⟩
  have hθ := tendsto_measureReal_escapes (G := G) (infiniteRandomCluster G p q G.edgeSet) x
  have hdep (Λ : Finset V) : DependsOn (coordEvent {ω | Escapes G ω Set.univ Λ x})
      (edgesMeeting G Λ) := (dependsOn_escapes Λ Set.univ x).mono fun _ h ↦ h.1
  apply le_antisymm
  · refine ge_of_tendsto' hθ fun Λ₀ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
    -- Take a volume for which the probability is close to its limit.
    obtain ⟨E, hE⟩ := eventually_atTop.1 ((hlim.tendsto _ _ (hdep Λ₀)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε)))
    obtain ⟨Λ, hΛ, hc⟩ := hG (Λ₀ ∪ (edgePairs E).biUnion Sym2.toFinset)
    have hΛ₀ := Finset.union_subset_left hΛ
    refine (ciInf_le hbdd Λ).trans ?_
    rw [escapeProbability_eq hq₀ hc]
    have hprob : IsProbabilityMeasure (randomCluster G (edgesMeeting G Λ) p q G.edgeSet) :=
      isProbabilityMeasure_randomCluster hq₀
    have hsub : E ⊆ (edgesMeeting G Λ).subtype (· ∈ G.edgeSet) := fun e he ↦ by
      rw [Finset.mem_subtype, mem_edgesMeeting]
      refine ⟨e.2, _, hΛ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨e, (mem_edgePairs e.2).2 he, Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1)⟩)),
        Sym2.out_fst_mem e.1⟩
    have hpairs : edgePairs ((edgesMeeting G Λ).subtype (· ∈ G.edgeSet)) = edgesMeeting G Λ :=
      Finset.subtype_map_of_mem fun e he ↦ edgesMeeting_subset Λ he
    have := hE _ hsub
    rw [hpairs] at this
    exact (measureReal_mono (setOf_escapes_anti hΛ₀ x)).trans this.le
  · refine le_ciInf fun Λ₀ ↦ ?_
    obtain ⟨Λ, hΛ, hc⟩ := hG Λ₀
    refine le_trans ?_ (escapeProbability_antitone hq x p hΛ)
    simp only
    rw [escapeProbability_eq hq₀ hc]
    refine le_trans (measureReal_mono fun ω hω ↦ ?_) (infinite_le_randomCluster_wired hq p
      (edgesMeeting_subset Λ) (hdep Λ) isUpperSet_escapes)
    obtain ⟨y, hy, hyΛ⟩ := Set.Infinite.exists_notMem_finset hω Λ
    exact ⟨y, hyΛ, mem_cluster_iff.1 hy⟩

end Complement

/-! ## Boxes in the integer lattice -/

section Box

variable {ι : Type*} [Fintype ι]

private noncomputable def box (ι : Type*) [Fintype ι] (n : ℕ) : Finset (ι → ℤ) :=
  open Classical in Fintype.piFinset fun _ ↦ Finset.Icc (-n : ℤ) n

private theorem notMem_box {n : ℕ} {x : ι → ℤ} :
    x ∉ box ι n ↔ ∃ i, x i ∉ Finset.Icc (-n : ℤ) n := by
  simp only [box, Fintype.mem_piFinset, not_forall]

private theorem exists_subset_box (Λ : Finset (ι → ℤ)) : ∃ n, Λ ⊆ box ι n := by
  refine ⟨∑ x ∈ Λ, ∑ i, (x i).natAbs, fun x hx ↦ ?_⟩
  by_contra h
  obtain ⟨i, hi⟩ := notMem_box.1 h
  have h₁ : (x i).natAbs ≤ ∑ i, (x i).natAbs :=
    Finset.single_le_sum (f := fun i ↦ (x i).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h₂ : ∑ i, (x i).natAbs ≤ ∑ x ∈ Λ, ∑ i, (x i).natAbs :=
    Finset.single_le_sum (f := fun x : ι → ℤ ↦ ∑ i, (x i).natAbs) (fun _ _ ↦ Nat.zero_le _) hx
  rw [Finset.mem_Icc] at hi
  omega

open Classical in
private theorem adj_update (x : ι → ℤ) (k : ι) (t : ℤ) :
    (integerLattice ι).Adj (Function.update x k t) (Function.update x k (t + 1)) := by
  rw [integerLattice_adj, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp

open Classical in
/-- Off the box one can change every coordinate if another coordinate is outside. -/
private theorem update_mem_cluster {n : ℕ} {x : ι → ℤ} {i k : ι} (hik : i ≠ k)
    (hi : x i ∉ Finset.Icc (-n : ℤ) n) (t : ℤ) : Function.update x k t ∈
      cluster (integerLattice ι) (edgesMeeting (integerLattice ι) (box ι n) : Set _)ᶜ x := by
  have hout (t : ℤ) : Function.update x k t ∉ box ι n :=
    notMem_box.2 ⟨i, by rwa [Function.update_of_ne hik]⟩
  have hopen (t : ℤ) : s(Function.update x k t, Function.update x k (t + 1)) ∈
      (edgesMeeting (integerLattice ι) (box ι n) : Set (Sym2 (ι → ℤ)))ᶜ := fun h ↦ by
    obtain ⟨-, y, hy, hy'⟩ := mem_edgesMeeting.1 h
    rcases Sym2.mem_iff.1 hy' with rfl | rfl
    exacts [hout _ hy, hout _ hy]
  induction t using Int.inductionOn' (b := x k) with
  | zero => rw [Function.update_eq_self]; exact self_mem_cluster _ x
  | succ t _ ih => exact mem_cluster_of_adj ih (adj_update x k t) (hopen t)
  | pred t _ ih =>
    have h₁ := adj_update x k (t - 1)
    have h₂ := hopen (t - 1)
    rw [sub_add_cancel] at h₁ h₂
    exact mem_cluster_of_adj ih h₁.symm (by rwa [Sym2.eq_swap])

/-- The complement of a box in `ℤ^d` is connected if `d ≥ 2`. -/
private theorem isComplementConnected_box [Nontrivial ι] (n : ℕ) :
    IsComplementConnected (integerLattice ι) (box ι n) := by
  classical
  have hN : (n + 1 : ℤ) ∉ Finset.Icc (-n : ℤ) n := by simp
  -- Every vertex off the box is joined to the vertex with all coordinates `n + 1`.
  have key (a : ι → ℤ) (ha : a ∉ box ι n) : (fun _ ↦ (n + 1 : ℤ)) ∈ cluster (integerLattice ι)
      (edgesMeeting (integerLattice ι) (box ι n) : Set (Sym2 (ι → ℤ)))ᶜ a := by
    obtain ⟨i, hi⟩ := notMem_box.1 ha
    obtain ⟨k, hk⟩ := exists_ne i
    refine mem_cluster_trans (update_mem_cluster hk.symm hi (n + 1)) ?_
    set b := Function.update a k (n + 1 : ℤ)
    have hbk : b k = n + 1 := Function.update_self ..
    have h (s : Finset ι) : (fun j ↦ if j ∈ s then (n + 1 : ℤ) else b j) ∈
        cluster (integerLattice ι)
          (edgesMeeting (integerLattice ι) (box ι n) : Set (Sym2 (ι → ℤ)))ᶜ b := by
      induction s using Finset.induction_on with
      | empty => simpa using self_mem_cluster _ b
      | insert j s _ ih =>
        have hu : (fun l ↦ if l ∈ insert j s then (n + 1 : ℤ) else b l) =
            Function.update (fun l ↦ if l ∈ s then (n + 1 : ℤ) else b l) j (n + 1) := by
          ext l
          by_cases hl : l = j <;> simp [hl]
        have hk' : (if k ∈ s then (n + 1 : ℤ) else b k) = n + 1 := by rw [hbk, ite_self]
        rw [hu]
        by_cases hj : j = k
        · rw [hj, Function.update_eq_self_iff.2 hk'.symm]
          exact ih
        · refine mem_cluster_trans ih (update_mem_cluster (i := k) (Ne.symm hj) ?_ _)
          rwa [hk']
    simpa using h Finset.univ
  exact fun a ha b hb ↦ mem_cluster_trans (key a ha) (mem_cluster_comm.1 (key b hb))

end Box

/-! ## The phase transition on the integer lattice -/

section Lattice

variable {ι S : Type*} [Fintype ι] [Nontrivial ι] [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S] {β : ℝ}

/-- **The spontaneous magnetization of the Potts model on `ℤ^d`**, `d ≥ 2`, is
`(1 - 1 / q) θ¹(p, q)` with `p = 1 - exp (-β)`, where `θ¹(p, q)` is the percolation probability for
the wired random-cluster measure. -/
theorem integerLattice_spontaneousMagnetization_eq (hβ : 0 ≤ β) (i : S) (x : ι → ℤ) :
    spontaneousMagnetization (integerLattice ι) β i x = (1 - 1 / Fintype.card S) *
      randomClusterTheta (integerLattice ι) (integerLattice ι).edgeSet x (bondProbability β)
        (Fintype.card S) := by
  have hq : (1 : ℝ) ≤ Fintype.card S := by
    have : Nonempty S := ⟨i⟩
    exact_mod_cast Fintype.card_pos (α := S)
  rw [spontaneousMagnetization_eq hβ, iInf_escapeProbability_eq hq fun Λ ↦ ?_]
  obtain ⟨n, hn⟩ := exists_subset_box Λ
  exact ⟨_, hn, isComplementConnected_box n⟩

variable (ι S) in
/-- The critical inverse temperature `-log (1 - p_c(q))` of the Potts model on `ℤ^d`, where `p_c(q)`
is the critical probability of the wired random-cluster model. -/
noncomputable def pottsCriticalBeta : ℝ :=
  -Real.log (1 - randomClusterCriticalProbability (integerLattice ι) (integerLattice ι).edgeSet 0
    (Fintype.card S))

variable [Nontrivial S]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem one_lt_card : (1 : ℝ) < Fintype.card S := by
  exact_mod_cast Fintype.one_lt_card (α := S)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The critical inverse temperature of the Potts model on `ℤ^d`, `d ≥ 2`, is positive. -/
theorem pottsCriticalBeta_pos : 0 < pottsCriticalBeta ι S := by
  have h := integerLattice_randomClusterCriticalProbability_mem_Ioo (ι := ι)
    (one_lt_card (S := S)).le (.inr rfl)
  exact neg_pos.2 (Real.log_neg (by linarith [h.2]) (by linarith [h.1]))

/-- **Phase transition of the Potts model on `ℤ^d`**, `d ≥ 2`: the spontaneous magnetization
vanishes below the critical inverse temperature. -/
theorem spontaneousMagnetization_eq_zero_of_lt (hβ : 0 ≤ β) (h : β < pottsCriticalBeta ι S)
    (i : S) : spontaneousMagnetization (integerLattice ι) β i 0 = 0 := by
  have hc := integerLattice_randomClusterCriticalProbability_mem_Ioo (ι := ι)
    (one_lt_card (S := S)).le (.inr rfl)
  rw [integerLattice_spontaneousMagnetization_eq hβ, randomClusterTheta_eq_zero_of_lt
    (one_lt_card (S := S)).le (.inr rfl), mul_zero]
  rw [coe_bondProbability hβ]
  linarith [(Real.log_lt_iff_lt_exp (sub_pos.2 hc.2)).1 (lt_neg_of_lt_neg h)]

/-- **Phase transition of the Potts model on `ℤ^d`**, `d ≥ 2`: the spontaneous magnetization is
positive above the critical inverse temperature. -/
theorem spontaneousMagnetization_pos_of_lt (h : pottsCriticalBeta ι S < β) (i : S) :
    0 < spontaneousMagnetization (integerLattice ι) β i 0 := by
  have hc := integerLattice_randomClusterCriticalProbability_mem_Ioo (ι := ι)
    (one_lt_card (S := S)).le (.inr rfl)
  have hβ : 0 ≤ β := pottsCriticalBeta_pos.le.trans h.le
  have hq := one_lt_card (S := S)
  rw [integerLattice_spontaneousMagnetization_eq hβ]
  refine mul_pos (sub_pos.2 ((div_lt_one (by linarith)).2 hq)) (randomClusterTheta_pos_of_lt ?_)
  rw [coe_bondProbability hβ]
  linarith [(Real.lt_log_iff_exp_lt (sub_pos.2 hc.2)).1 (neg_lt_of_neg_lt h)]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- The critical inverse temperature of the Potts model on `ℤ²` with `q ≥ 2` spin values lies
between `log 2` and `log (q + 1)`. -/
theorem pottsCriticalBeta_two_mem_Icc :
    pottsCriticalBeta (Fin 2) S ∈ Set.Icc (Real.log 2) (Real.log (Fintype.card S + 1)) := by
  have hq := one_lt_card (S := S)
  have h := integerLattice_two_randomClusterCriticalProbability_mem_Icc hq.le (.inr rfl)
  set c := randomClusterCriticalProbability (integerLattice (Fin 2))
    (integerLattice (Fin 2)).edgeSet 0 (Fintype.card S)
  have hq₁ : 0 < (Fintype.card S : ℝ) + 1 := by linarith
  have h₁ : ((Fintype.card S : ℝ) + 1)⁻¹ ≤ 1 - c := by
    have : (Fintype.card S : ℝ) / (Fintype.card S + 1) = 1 - ((Fintype.card S : ℝ) + 1)⁻¹ := by
      field_simp
      ring
    linarith [h.2]
  have h₂ : 0 < 1 - c := (inv_pos.2 hq₁).trans_le h₁
  constructor
  · rw [pottsCriticalBeta, le_neg, ← Real.log_inv]
    exact Real.log_le_log h₂ (by linarith [h.1])
  · rw [pottsCriticalBeta, neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hq₁) h₁

end Lattice

end TruthMines.Core.Probability.StatMech
