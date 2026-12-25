module

public import TruthMines.Core.Probability.StatMech.Potts.FortuinKasteleyn
public import TruthMines.Core.Probability.StatMech.RandomCluster.PhaseTransition

/-!
# The phase transition of the Potts model

Let `G` be a locally finite graph with countably many vertices, `S` a set of `q ≥ 2` spin values and
`β ≥ 0`. As the finite set `Λ` increases to the set of all vertices, the probability of `σ x = i`
under the Potts measure on `Λ` with the constant boundary condition `i` decreases to a limit
`1 / q + M(β)` (`tendsto_pottsMeasure`). The number `M(β)` is the spontaneous magnetization
`spontaneousMagnetization G β i x`. It does not depend on `i`, and it is increasing in `β`.

Let `θ` be the percolation probability of Bernoulli percolation on `G`, and `p = 1 - exp (-β)`. Then

`(1 - 1 / q) θ(p / (p + q (1 - p))) ≤ M(β) ≤ (1 - 1 / q) θ(p)`

(`le_spontaneousMagnetization`, `spontaneousMagnetization_le`). So if the critical probability `p_c`
of percolation is less than `1`, there is a critical inverse temperature `β_c` with
`-log (1 - p_c) ≤ β_c ≤ log (1 + q p_c / (1 - p_c))` such that `M(β) = 0` for `β < β_c` and
`M(β) > 0` for `β > β_c` (`exists_pottsCriticalPoint`). For `q = 2` this is the phase transition of
the Ising model.

If `M(β) > 0`, the boundary conditions `i ≠ j` give different limits: the probability of `σ x = i`
tends to `1 / q + M(β)` for the first one and to `1 / q - M(β) / (q - 1)` for the second one
(`tendsto_pottsMeasure_of_ne`).

References: R. Peierls, *Proc. Cambridge Philos. Soc.* 32 (1936) 477–481; M. Aizenman, J. T. Chayes,
L. Chayes and C. M. Newman, *J. Stat. Phys.* 50 (1988) 1–40; G. Grimmett, *The Random-Cluster
Model*, Springer, 2006, Sections 5.1 and 5.2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory Filter Topology

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] {Λ Λ' : Finset V} {x : V}
  {p p₁ p₂ : unitInterval} {q : ℝ} {A : Set (Set (Sym2 V))}

/-! ## The connection to the outside in the random-cluster model -/

omit [G.LocallyFinite] in
/-- The random-cluster measure does not change if edges are added to the graph which are closed
under the boundary condition. -/
theorem randomCluster_of_le {H : SimpleGraph V} {E : Finset (Sym2 V)} {ξ : Set (Sym2 V)}
    (hGH : G ≤ H) (hE : ↑E ⊆ G.edgeSet) (hξ : ξ ⊆ G.edgeSet) :
    randomCluster H E p q ξ = randomCluster G E p q ξ := by
  have hg (s : Finset (Sym2 V)) : openGraph H (merge E s ξ) = openGraph G (merge E s ξ) := by
    ext a b
    rw [openGraph_adj, openGraph_adj]
    refine ⟨fun ⟨_, ho⟩ ↦ ⟨?_, ho⟩, fun ⟨h, ho⟩ ↦ ⟨hGH h, ho⟩⟩
    rcases ho with ⟨h, -⟩ | ⟨-, h⟩
    exacts [hE h, hξ h]
  have hc (s : Finset (Sym2 V)) : cluster H (merge E s ξ) = cluster G (merge E s ξ) :=
    funext fun x ↦ by simp only [cluster, hg]
  have hw (s : Finset (Sym2 V)) : clusterWeight H E p q ξ s = clusterWeight G E p q ξ s := by
    simp only [clusterWeight, clusterCount, hc]
  simp only [randomCluster, partitionFunction, hw]

variable (G) in
/-- The probability that `x` is joined to the outside of `Λ` in the random-cluster model on the
edges which meet `Λ`, with the outside identified. -/
noncomputable def escapeProbability (Λ : Finset V) (x : V) (p : unitInterval) (q : ℝ) : ℝ :=
  (wiredCluster G Λ p q).real {ω | Escapes G ω Set.univ Λ x}

theorem escapeProbability_nonneg : 0 ≤ escapeProbability G Λ x p q := measureReal_nonneg

omit [G.LocallyFinite] in
theorem setOf_escapes_anti (h : Λ ⊆ Λ') (x : V) :
    {ω | Escapes G ω Set.univ Λ' x} ⊆ {ω | Escapes G ω Set.univ Λ x} :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, fun hy' ↦ hy (h hy'), hxy⟩

private theorem edgesMeeting_subset_wiredGraph (Λ Λ' : Finset V) :
    ↑(edgesMeeting G Λ) ⊆ (wiredGraph G Λ').edgeSet :=
  (edgesMeeting_subset Λ).trans (SimpleGraph.edgeSet_mono (le_wiredGraph Λ'))

theorem escapeProbability_mono (hq : 1 ≤ q) (hp : p₁ ≤ p₂) :
    escapeProbability G Λ x p₁ q ≤ escapeProbability G Λ x p₂ q :=
  randomCluster_le_of_le hp (one_pos.trans_le hq) le_rfl hq subset_rfl
    (measurableSet_escapes Λ _ x) isUpperSet_escapes

/-- For `q = 1` the measure is Bernoulli percolation on the edges which meet `Λ`. -/
theorem measureReal_wiredCluster_one (hA : DependsOn (coordEvent A) (edgesMeeting G Λ)) :
    (wiredCluster G Λ p 1).real A = setBer(G.edgeSet, p).real A := by
  have hset : {ω | merge (edgesMeeting G Λ) ω (wiredGraph G Λ).edgeSet ∈ A} = A := by
    ext ω
    exact dependsOn_coordEvent_iff.1 hA fun e he ↦ by
      have he : e ∈ edgesMeeting G Λ := he
      simp only [merge, Set.mem_ofPred_eq, he, true_and, not_true, false_and, or_false]
  rw [wiredCluster, measureReal_randomCluster_one (edgesMeeting_subset_wiredGraph Λ Λ)
    (measurableSet_of_dependsOn hA), hset,
    measureReal_eq_localPoly hA (edgesMeeting_subset_wiredGraph Λ Λ),
    measureReal_eq_localPoly hA (edgesMeeting_subset Λ)]

private theorem dependsOn_escapes' (Λ : Finset V) (x : V) :
    DependsOn (coordEvent {ω | Escapes G ω Set.univ Λ x}) (edgesMeeting G Λ) :=
  (dependsOn_escapes Λ Set.univ x).mono fun _ h ↦ h.1

/-- There is less connection to the outside than for independent edges with the same `p`. -/
theorem escapeProbability_le (hq : 1 ≤ q) :
    escapeProbability G Λ x p q ≤ setBer(G.edgeSet, p).real {ω | Escapes G ω Set.univ Λ x} := by
  rw [← measureReal_wiredCluster_one (dependsOn_escapes' Λ x)]
  exact randomCluster_le_of_le le_rfl one_pos hq hq subset_rfl
    (measurableSet_escapes Λ _ x) isUpperSet_escapes

/-- There is more connection to the outside than for independent edges with a parameter `p₁` such
that `p₁ / (1 - p₁) ≤ p / (q (1 - p))`, here without division. -/
theorem le_escapeProbability (hq : 1 ≤ q) (hp : p₁ * (1 - p) * q ≤ (1 - p₁ : ℝ) * p) :
    setBer(G.edgeSet, p₁).real {ω | Escapes G ω Set.univ Λ x} ≤ escapeProbability G Λ x p q := by
  rw [← measureReal_wiredCluster_one (dependsOn_escapes' Λ x)]
  exact randomCluster_le_of_odds_le one_pos hq hq (by simpa using hp) subset_rfl
    (measurableSet_escapes Λ _ x) isUpperSet_escapes

section Countable

variable [Countable V]

/-- The connection to the outside becomes less likely as the volume increases. -/
theorem escapeProbability_antitone (hq : 1 ≤ q) (x : V) (p : unitInterval) :
    Antitone fun Λ ↦ escapeProbability G Λ x p q := fun Λ Λ' h ↦ by
  have hE : edgesMeeting G Λ ⊆ edgesMeeting G Λ' := fun e he ↦ by
    obtain ⟨h₁, y, hy, hye⟩ := mem_edgesMeeting.1 he
    exact mem_edgesMeeting.2 ⟨h₁, y, h hy, hye⟩
  have hprob : IsProbabilityMeasure (wiredCluster G Λ' p q) :=
    isProbabilityMeasure_randomCluster (one_pos.trans_le hq)
  refine (measureReal_mono (setOf_escapes_anti h x)).trans ?_
  rw [wiredCluster, ← randomCluster_of_le (wiredGraph_anti h) (edgesMeeting_subset_wiredGraph _ _)
    subset_rfl]
  exact randomCluster_le_wired hq hE (edgesMeeting_subset_wiredGraph _ _)
    (SimpleGraph.edgeSet_mono (wiredGraph_anti h)) (measurableSet_escapes Λ _ x) isUpperSet_escapes

theorem tendsto_escapeProbability (hq : 1 ≤ q) (x : V) (p : unitInterval) :
    Tendsto (fun Λ ↦ escapeProbability G Λ x p q) atTop
      (𝓝 (⨅ Λ, escapeProbability G Λ x p q)) :=
  tendsto_atTop_ciInf (escapeProbability_antitone hq x p)
    ⟨0, by rintro _ ⟨Λ, rfl⟩; exact escapeProbability_nonneg⟩

/-- The probability that the cluster of `x` is infinite is the limit of the probabilities that it
leaves a finite set of vertices. -/
theorem tendsto_measureReal_escapes (μ : Measure (Set (Sym2 V))) [IsFiniteMeasure μ] (x : V) :
    Tendsto (fun Λ : Finset V ↦ μ.real {ω | Escapes G ω Set.univ Λ x}) atTop
      (𝓝 (μ.real {ω | (cluster G ω x).Infinite})) := by
  have hset : {ω | (cluster G ω x).Infinite} =
      ⋂ Λ : Finset V, {ω | Escapes G ω Set.univ Λ x} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h Λ ↦ ?_, fun h hfin ↦ ?_⟩
    · obtain ⟨y, hy, hyΛ⟩ := h.exists_notMem_finset Λ
      exact ⟨y, hyΛ, mem_cluster_iff.1 hy⟩
    · obtain ⟨y, hy, hxy⟩ := h hfin.toFinset
      exact hy (hfin.mem_toFinset.2 (mem_cluster_iff.2 hxy))
  rw [hset]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun Λ ↦ (measurableSet_escapes Λ _ x).nullMeasurableSet)
    (fun Λ Λ' h ↦ setOf_escapes_anti h x) ⟨∅, measure_ne_top _ _⟩)

theorem iInf_escapeProbability_le (hq : 1 ≤ q) :
    ⨅ Λ, escapeProbability G Λ x p q ≤ theta G x p :=
  le_of_tendsto_of_tendsto' (tendsto_escapeProbability hq x p) (tendsto_measureReal_escapes _ x)
    fun _ ↦ escapeProbability_le hq

theorem le_iInf_escapeProbability (hq : 1 ≤ q) (hp : p₁ * (1 - p) * q ≤ (1 - p₁ : ℝ) * p) :
    theta G x p₁ ≤ ⨅ Λ, escapeProbability G Λ x p q :=
  le_of_tendsto_of_tendsto' (tendsto_measureReal_escapes _ x) (tendsto_escapeProbability hq x p)
    fun _ ↦ le_escapeProbability hq hp

theorem iInf_escapeProbability_mono (hq : 1 ≤ q) (hp : p₁ ≤ p₂) :
    ⨅ Λ, escapeProbability G Λ x p₁ q ≤ ⨅ Λ, escapeProbability G Λ x p₂ q :=
  le_of_tendsto_of_tendsto' (tendsto_escapeProbability hq x p₁) (tendsto_escapeProbability hq x p₂)
    fun _ ↦ escapeProbability_mono hq hp

end Countable

/-! ## The spontaneous magnetization -/

section Magnetization

variable [Fintype S] [MeasurableSpace S] {β β₁ β₂ : ℝ} {i j : S}

variable (G) in
/-- The spontaneous magnetization of the Potts model at `x`: the difference between the limit of the
probability of `σ x = i` for the constant boundary condition `i` and the value `1 / q` for a uniform
spin. For `β ≥ 0` the limit exists, by `tendsto_pottsMeasure`. -/
noncomputable def spontaneousMagnetization (β : ℝ) (i : S) (x : V) : ℝ :=
  limUnder atTop (fun Λ : Finset V ↦ (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = i}) -
    1 / Fintype.card S

omit [MeasurableSpace S] in
private theorem one_le_card (i : S) : (1 : ℝ) ≤ Fintype.card S := by
  have : Nonempty S := ⟨i⟩
  exact_mod_cast Fintype.card_pos (α := S)

omit [MeasurableSpace S] in
private theorem one_sub_inv_card_nonneg (i : S) : 0 ≤ 1 - 1 / (Fintype.card S : ℝ) :=
  sub_nonneg.2 ((div_le_one (one_pos.trans_le (one_le_card i))).2 (one_le_card i))

variable [Countable V] [MeasurableSingletonClass S]

private theorem tendsto_pottsMeasure_aux (hβ : 0 ≤ β) (i : S) (x : V) :
    Tendsto (fun Λ : Finset V ↦ (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = i}) atTop
      (𝓝 (1 / Fintype.card S + (1 - 1 / Fintype.card S) *
        ⨅ Λ, escapeProbability G Λ x (bondProbability β) (Fintype.card S))) := by
  refine (((tendsto_escapeProbability (one_le_card i) x (bondProbability β)).const_mul
    (1 - 1 / (Fintype.card S : ℝ))).const_add (1 / (Fintype.card S : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  rw [measureReal_pottsMeasure_eq hβ i i (Finset.singleton_subset_iff.1 hΛ), ite_eq_left rfl,
    escapeProbability]
  ring

/-- The spontaneous magnetization is the probability that `x` is joined to infinity in the
random-cluster model, up to a factor. -/
theorem spontaneousMagnetization_eq (hβ : 0 ≤ β) (i : S) (x : V) :
    spontaneousMagnetization G β i x = (1 - 1 / Fintype.card S) *
      ⨅ Λ, escapeProbability G Λ x (bondProbability β) (Fintype.card S) := by
  rw [spontaneousMagnetization, (tendsto_pottsMeasure_aux hβ i x).limUnder_eq, add_sub_cancel_left]

/-- **The spontaneous magnetization exists**: the probability of `σ x = i` for the constant boundary
condition `i` converges as the volume increases. -/
theorem tendsto_pottsMeasure (hβ : 0 ≤ β) (i : S) (x : V) :
    Tendsto (fun Λ : Finset V ↦ (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = i}) atTop
      (𝓝 (1 / Fintype.card S + spontaneousMagnetization G β i x)) := by
  rw [spontaneousMagnetization_eq hβ]
  exact tendsto_pottsMeasure_aux hβ i x

/-- **Phase coexistence.** For the boundary condition `i ≠ j` the probability of `σ x = j` tends to
`1 / q - M / (q - 1)`. If `M > 0`, this is less than the limit `1 / q + M` for the boundary
condition `j`. -/
theorem tendsto_pottsMeasure_of_ne (hβ : 0 ≤ β) (hij : i ≠ j) (x : V) :
    Tendsto (fun Λ : Finset V ↦ (pottsMeasure G Λ β fun _ ↦ i).real {σ | σ x = j}) atTop
      (𝓝 (1 / Fintype.card S - spontaneousMagnetization G β i x / (Fintype.card S - 1))) := by
  have hq : (1 : ℝ) < Fintype.card S := by
    have : Nontrivial S := ⟨i, j, hij⟩
    exact_mod_cast Fintype.one_lt_card (α := S)
  have h : 1 / (Fintype.card S : ℝ) - spontaneousMagnetization G β i x / (Fintype.card S - 1) =
      (1 - ⨅ Λ, escapeProbability G Λ x (bondProbability β) (Fintype.card S)) /
        Fintype.card S := by
    have h₁ : (Fintype.card S : ℝ) - 1 ≠ 0 := by linarith
    have h₂ : (Fintype.card S : ℝ) ≠ 0 := by linarith
    rw [spontaneousMagnetization_eq hβ]
    field_simp
  rw [h]
  refine (((tendsto_escapeProbability hq.le x (bondProbability β)).const_sub 1).div_const
    _).congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
  rw [measureReal_pottsMeasure_eq hβ i j (Finset.singleton_subset_iff.1 hΛ), ite_eq_right hij,
    zero_mul, zero_add, escapeProbability]

theorem bondProbability_mono (h : β₁ ≤ β₂) : bondProbability β₁ ≤ bondProbability β₂ :=
  Set.monotone_projIcc _ (by gcongr)

/-- The spontaneous magnetization is increasing in the inverse temperature. -/
theorem spontaneousMagnetization_mono (hβ : 0 ≤ β₁) (h : β₁ ≤ β₂) (i : S) (x : V) :
    spontaneousMagnetization G β₁ i x ≤ spontaneousMagnetization G β₂ i x := by
  rw [spontaneousMagnetization_eq hβ, spontaneousMagnetization_eq (hβ.trans h)]
  exact mul_le_mul_of_nonneg_left (iInf_escapeProbability_mono (one_le_card i)
    (bondProbability_mono h)) (one_sub_inv_card_nonneg i)

/-- The spontaneous magnetization is at most `(1 - 1 / q) θ(p)` with `p = 1 - exp (-β)`. -/
theorem spontaneousMagnetization_le (hβ : 0 ≤ β) (i : S) (x : V) :
    spontaneousMagnetization G β i x ≤
      (1 - 1 / Fintype.card S) * theta G x (bondProbability β) := by
  rw [spontaneousMagnetization_eq hβ]
  exact mul_le_mul_of_nonneg_left (iInf_escapeProbability_le (one_le_card i))
    (one_sub_inv_card_nonneg i)

/-- The spontaneous magnetization is at least `(1 - 1 / q) θ(p₁)` if `p₁ / (1 - p₁)` is at most
`p / (q (1 - p))`, where `p = 1 - exp (-β)`. Here this condition is `q p₁ ≤ (1 - p₁) (exp β - 1)`,
because `p / (1 - p) = exp β - 1`. -/
theorem le_spontaneousMagnetization (hβ : 0 ≤ β) (i : S) (x : V)
    (hp : (Fintype.card S : ℝ) * p₁ ≤ (1 - p₁) * (Real.exp β - 1)) :
    (1 - 1 / Fintype.card S) * theta G x p₁ ≤ spontaneousMagnetization G β i x := by
  rw [spontaneousMagnetization_eq hβ]
  refine mul_le_mul_of_nonneg_left (le_iInf_escapeProbability (one_le_card i) ?_)
    (one_sub_inv_card_nonneg i)
  have h₁ : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h₂ := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-β)).le
  have h₃ : (1 - p₁ : ℝ) * (Real.exp β - 1) * Real.exp (-β) = (1 - p₁) * (1 - Real.exp (-β)) := by
    linear_combination (1 - p₁ : ℝ) * h₁
  rw [coe_bondProbability hβ]
  linarith

end Magnetization

/-! ## The critical point -/

section Critical

variable [Countable V] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Phase transition of the Potts model.** If the critical probability `p_c` of percolation on `G`
is less than `1`, there is a critical inverse temperature. -/
theorem exists_pottsCriticalPoint [Nontrivial S] (x : V) (hc : criticalProbability G x < 1) :
    ∃ βc ∈ Set.Icc (-Real.log (1 - criticalProbability G x))
        (Real.log (1 + Fintype.card S * criticalProbability G x / (1 - criticalProbability G x))),
      ∀ i : S, (∀ β, 0 ≤ β → β < βc → spontaneousMagnetization G β i x = 0) ∧
        ∀ β, βc < β → 0 < spontaneousMagnetization G β i x := by
  set c := criticalProbability G x
  have hc₀ : 0 ≤ c := criticalProbability_nonneg x
  have hq : (1 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.one_lt_card (α := S)
  have hq' : 0 < 1 - 1 / (Fintype.card S : ℝ) := sub_pos.2 ((div_lt_one (by linarith)).2 hq)
  set b := Real.log (1 + Fintype.card S * c / (1 - c))
  have hc₁ : 0 < 1 - c := sub_pos.2 hc
  have hr : 0 ≤ Fintype.card S * c / (1 - c) := by positivity
  have hb₀ : 0 ≤ b := Real.log_nonneg (by linarith)
  let M (β : ℝ) := ⨅ Λ, escapeProbability G Λ x (bondProbability β) (Fintype.card S)
  have hM (β : ℝ) : 0 ≤ M β := Real.iInf_nonneg fun _ ↦ escapeProbability_nonneg
  have hmono {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) : M β₁ ≤ M β₂ :=
    iInf_escapeProbability_mono hq.le (bondProbability_mono h)
  -- Above `b` there is percolation for the independent model of comparison.
  have hpos (β : ℝ) (hβ : b < β) : 0 < M β := by
    have h₁ : Fintype.card S * c / (1 - c) < Real.exp β - 1 := by
      have := (Real.log_lt_iff_lt_exp (by linarith)).1 hβ
      linarith
    rw [div_lt_iff₀ hc₁] at h₁
    set t := Real.exp β - 1
    have ht : 0 < t := by
      by_contra! ht
      nlinarith
    -- Choose a parameter `p₁ > c` which satisfies the condition of comparison.
    have hd : 0 < Fintype.card S + t := by linarith
    let p₁ : unitInterval := ⟨t / (Fintype.card S + t), by positivity,
      (div_le_one hd).2 (by linarith)⟩
    have hp₁ : (p₁ : ℝ) = t / (Fintype.card S + t) := rfl
    have hcp : c < p₁ := by
      rw [hp₁, lt_div_iff₀ hd]
      linarith
    have hθ : 0 < theta G x p₁ := by
      refine lt_of_le_of_ne measureReal_nonneg fun h ↦ hcp.not_ge ?_
      exact le_csSup ⟨1, by rintro _ ⟨p, -, rfl⟩; exact p.2.2⟩ ⟨p₁, h.symm, rfl⟩
    refine hθ.trans_le (le_iInf_escapeProbability hq.le ?_)
    have h₂ : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [coe_bondProbability (hb₀.trans hβ.le), hp₁]
    refine le_of_eq ?_
    field_simp
    linear_combination (Fintype.card S : ℝ) * h₂
  -- Below `-log (1 - c)` there is no percolation.
  have hzero (β : ℝ) (hβ₀ : 0 ≤ β) (hβ : β < -Real.log (1 - c)) : M β = 0 := by
    refine le_antisymm ((iInf_escapeProbability_le hq.le).trans_eq ?_) (hM β)
    have hp : (bondProbability β : ℝ) < c := by
      have := (Real.log_lt_iff_lt_exp hc₁).1 (lt_neg_of_lt_neg hβ)
      rw [coe_bondProbability hβ₀]
      linarith
    rw [← randomClusterTheta_one (.inl rfl)]
    exact randomClusterTheta_eq_zero_of_lt le_rfl (.inl rfl)
      (hp.trans_le (criticalProbability_le_randomCluster le_rfl (.inl rfl) x))
  let B : Set ℝ := {β | 0 ≤ β ∧ 0 < M β}
  have hB (β : ℝ) (hβ : b < β) : β ∈ B := ⟨hb₀.trans hβ.le, hpos β hβ⟩
  have hbdd : BddBelow B := ⟨0, fun _ h ↦ h.1⟩
  refine ⟨sInf B, ⟨?_, ?_⟩, fun i ↦ ⟨fun β hβ₀ hβ ↦ ?_, fun β hβ ↦ ?_⟩⟩
  · refine le_csInf ⟨b + 1, hB _ (by linarith)⟩ fun β hβ ↦ ?_
    by_contra! h
    exact hβ.2.ne' (hzero β hβ.1 h)
  · exact le_of_forall_pos_le_add fun ε hε ↦ csInf_le hbdd (hB _ (by linarith))
  · have : M β = 0 := (hM β).antisymm' (not_lt.1 fun h ↦ notMem_of_lt_csInf hβ hbdd ⟨hβ₀, h⟩)
    rw [spontaneousMagnetization_eq hβ₀, show ⨅ Λ, _ = (0 : ℝ) from this, mul_zero]
  · obtain ⟨β', h, hβ'⟩ := exists_lt_of_csInf_lt ⟨b + 1, hB _ (by linarith)⟩ hβ
    rw [spontaneousMagnetization_eq (h.1.trans hβ'.le)]
    exact mul_pos hq' (h.2.trans_le (hmono hβ'.le))

end Critical

end TruthMines.Core.Probability.StatMech
