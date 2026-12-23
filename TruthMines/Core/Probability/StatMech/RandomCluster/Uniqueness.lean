module

public import TruthMines.Core.Probability.StatMech.Percolation.BurtonKeane
public import TruthMines.Core.Probability.StatMech.RandomCluster.PhaseTransition

/-!
# Uniqueness of the infinite cluster in the random-cluster model

Let `μ` be the free or the wired random-cluster measure in infinite volume, with `q ≥ 1`. This file
proves:

* `infiniteRandomCluster_insert_le`: insertion tolerance. Opening a given edge increases the
  probability of an event at most by the factor `(p + q (1 - p)) / p`;
* `infiniteRandomCluster_zero_one`: tail triviality. An event which is not affected by finite
  changes has probability `0` or `1`. By the spatial Markov property and monotonicity, the
  conditional probability of an increasing event, given the edges off a finite set `E`, lies between
  the probabilities for the free and the wired measure on `E`;
* `infiniteRandomCluster_ae_cluster_eq`: on amenable, vertex-transitive graphs there is almost
  surely at most one infinite cluster, by the Burton–Keane theorem;
* `infiniteRandomCluster_ae_exists_infinite`: if `θ(p, q) > 0`, there is almost surely an infinite
  cluster.

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Theorem 4.19 (d) for tail
triviality and Section 5.1 for the infinite cluster.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval Filter Topology

variable {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)} {p : I} {q : ℝ}
  {ξ : Set (Sym2 V)} {A B : Set (Set (Sym2 V))} {e : Sym2 V}

/-! ## Insertion tolerance -/

section Insertion

private theorem merge_insert [DecidableEq (Sym2 V)] (he : e ∈ E) (s : Finset (Sym2 V)) :
    merge E (insert e s : Finset (Sym2 V)) ξ = insert e (merge E s ξ) := by
  ext a
  by_cases ha : a = e
  · simp [merge, ha, he]
  · simp [merge, ha]

/-- Opening an edge changes the weight of a configuration at most by a constant factor. -/
private theorem mul_clusterWeight_le [DecidableEq (Sym2 V)] (hq : 1 ≤ q) (he : e ∈ E)
    {s : Finset (Sym2 V)} (hes : e ∉ s) : p * clusterWeight G E p q ξ s ≤
      q * (1 - p) * clusterWeight G E p q ξ (insert e s) := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hp := p.2.1
  have hp' : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have h₁ : p * traceWeight E s p = (1 - p) * traceWeight E (insert e s) p := by
    rw [traceWeight, traceWeight, ← Finset.mul_prod_erase E _ he, ← Finset.mul_prod_erase E _ he,
      ite_eq_right hes, ite_eq_left (Finset.mem_insert_self e s), mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [Finset.ne_of_mem_erase ha]
  have h₂ := clusterCount_eq_insert_add (G := G) (endpoints_finite E) (fun x hx ↦ ⟨e, he, hx⟩)
    (merge E s ξ)
  have h₃ : q ^ clusterCount G (endpoints E) (merge E s ξ) ≤
      q * q ^ clusterCount G (endpoints E) (insert e (merge E s ξ)) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hq (by split_ifs at h₂ <;> omega)
  rw [clusterWeight, clusterWeight, merge_insert he, ← mul_assoc, h₁]
  calc _ ≤ (1 - p) * traceWeight E (insert e s) p *
        (q * q ^ clusterCount G (endpoints E) (insert e (merge E s ξ))) :=
        mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp' (traceWeight_nonneg _ _ p.2))
    _ = _ := by ring

/-- **Insertion tolerance** of random-cluster measures on finite sets of edges. -/
theorem mul_measureReal_randomCluster_insert_le (hq : 1 ≤ q) (he : e ∈ E) (hA : MeasurableSet A) :
    p * (randomCluster G E p q ξ).real {ω | insert e ω ∈ A} ≤
      (p + q * (1 - p)) * (randomCluster G E p q ξ).real A := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hp := p.2.1
  have hp' : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have hm : MeasurableSet {ω : Set (Sym2 V) | insert e ω ∈ A} :=
    (measurable_set_iff.2 fun i ↦ measurable_const.or (measurable_set_mem i)) hA
  rw [measureReal_randomCluster hq₀ hA, measureReal_randomCluster hq₀ hm, ← mul_div_assoc,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (partitionFunction_pos hq₀).le
  have hsum (f : Finset (Sym2 V) → ℝ) : ∑ s ∈ E.powerset, f s =
      ∑ s ∈ (E.erase e).powerset, (f s + f (insert e s)) := by
    conv_lhs => rw [← Finset.insert_erase he]
    rw [Finset.sum_powerset_insert (Finset.notMem_erase e E), Finset.sum_add_distrib]
  rw [hsum, hsum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hes : e ∉ s := fun h ↦ Finset.notMem_erase e E (Finset.mem_powerset.1 hs h)
  have hw := mul_clusterWeight_le (G := G) (p := p) (ξ := ξ) hq he hes
  have h₀ (t : Finset (Sym2 V)) := clusterWeight_nonneg (G := G) (E := E) (p := p) (ξ := ξ) hq₀ t
  have h₁ : insert e s ∈ boundaryEvent E ξ {ω | insert e ω ∈ A} ↔
      insert e s ∈ boundaryEvent E ξ A := by
    change insert e (merge E (insert e s : Finset (Sym2 V)) ξ) ∈ A ↔
      merge E (insert e s : Finset (Sym2 V)) ξ ∈ A
    rw [merge_insert he, Set.insert_idem]
  have h₂ : s ∈ boundaryEvent E ξ {ω | insert e ω ∈ A} ↔ insert e s ∈ boundaryEvent E ξ A := by
    change insert e (merge E s ξ) ∈ A ↔ merge E (insert e s : Finset (Sym2 V)) ξ ∈ A
    rw [merge_insert he]
  have h₃ : 0 ≤ (boundaryEvent E ξ A).indicator (clusterWeight G E p q ξ) s :=
    Set.indicator_nonneg (fun t _ ↦ h₀ t) s
  have h₄ : 0 ≤ p + q * (1 - p) := by positivity
  by_cases h : insert e s ∈ boundaryEvent E ξ A
  · rw [Set.indicator_of_mem (h₂.2 h), Set.indicator_of_mem (h₁.2 h), Set.indicator_of_mem h]
    nlinarith [mul_nonneg h₄ h₃]
  · rw [Set.indicator_of_notMem (mt h₂.1 h), Set.indicator_of_notMem (mt h₁.1 h),
      Set.indicator_of_notMem h]
    simpa using mul_nonneg h₄ h₃

variable [Countable V]

/-- **Insertion tolerance** of the free and the wired random-cluster measure: opening an edge
increases the probability of an event at most by the factor `(p + q (1 - p)) / p`. -/
theorem infiniteRandomCluster_insert_le (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    (hp : 0 < (p : ℝ)) (he : e ∈ G.edgeSet) (hA : MeasurableSet A) :
    (infiniteRandomCluster G p q ξ).real {ω | insert e ω ∈ A} ≤
      (p + q * (1 - p)) / p * (infiniteRandomCluster G p q ξ).real A := by
  classical
  have hlim := isInfiniteVolumeLimit (G := G) hq p hξ
  have := hlim.isProbabilityMeasure
  have hm : Measurable fun ω : Set (Sym2 V) ↦ insert e ω :=
    measurable_set_iff.2 fun i ↦ measurable_const.or (measurable_set_mem i)
  have hp' : (0 : ℝ) ≤ 1 - p := sub_nonneg.2 p.2.2
  have hq₀ : 0 < q := one_pos.trans_le hq
  refine (map_measureReal_apply hm hA).symm.trans_le
    (measureReal_le_mul_of_local (by positivity) (fun F H hF ↦ ?_) hA)
  have hHm := measurableSet_of_dependsOn hF
  have hF' : DependsOn (coordEvent {ω | insert e ω ∈ H}) F :=
    dependsOn_coordEvent_iff.2 fun ω ω' h ↦ dependsOn_coordEvent_iff.1 hF fun i hi ↦
      or_congr_right (h i hi)
  rw [map_measureReal_apply hm hHm, div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  refine le_of_tendsto_of_tendsto ((hlim.tendsto F _ hF').const_mul (p : ℝ))
    ((hlim.tendsto F _ hF).const_mul _) ((eventually_ge_atTop {⟨e, he⟩}).mono fun E hE ↦ ?_)
  exact mul_measureReal_randomCluster_insert_le hq
    ((mem_edgePairs he).2 (hE (Finset.mem_singleton_self _))) hHm

end Insertion

/-! ## Tail triviality -/

section Tail

variable [Countable V]

/-- Bounds for the influence of edges off `E` on an increasing event, in finite volume. -/
private theorem measureReal_randomCluster_inter_mem_Icc (hq : 1 ≤ q) {D : Finset (Sym2 V)}
    (hED : E ⊆ D) (hD : ↑D ⊆ G.edgeSet) (hξ : ξ ⊆ G.edgeSet) (hAm : MeasurableSet A)
    (hA : IsUpperSet A) (hB : MeasurableSet B)
    (hBE : DependsOn (coordEvent B) (E : Set (Sym2 V))ᶜ) :
    (randomCluster G D p q ξ).real (A ∩ B) ∈
      Set.Icc ((randomCluster G E p q ∅).real A * (randomCluster G D p q ξ).real B)
        ((randomCluster G E p q G.edgeSet).real A * (randomCluster G D p q ξ).real B) := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hZ := partitionFunction_pos (G := G) (E := D) (p := p) (ξ := ξ) hq₀
  have h₁ : (randomCluster G D p q ξ).real B =
      (∑ s ∈ D.powerset, clusterWeight G D p q ξ s * B.indicator 1 (merge D s ξ)) /
        partitionFunction G D p q ξ := by
    rw [← integral_randomCluster hq₀, integral_indicator_one hB]
  rw [← setIntegral_randomCluster_volume hq₀ hED hAm hB hBE, ← integral_indicator hB,
    integral_randomCluster hq₀, h₁, ← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum,
    Finset.mul_sum]
  have h (s : Finset (Sym2 V)) (hs : s ∈ D.powerset) : merge D s ξ ⊆ G.edgeSet := by
    rintro e (⟨h, -⟩ | ⟨-, h⟩)
    exacts [hD h, hξ h]
  constructor <;> refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s hs ↦ ?_) hZ.le <;>
    rw [mul_left_comm] <;> refine mul_le_mul_of_nonneg_left ?_ (clusterWeight_nonneg hq₀ s) <;>
    by_cases hsB : merge D s ξ ∈ B
  · simpa [hsB] using randomCluster_le_of_le le_rfl hq₀ le_rfl hq (Set.empty_subset _) hAm hA
  · simp [hsB]
  · simpa [hsB] using randomCluster_le_of_le le_rfl hq₀ le_rfl hq (h s hs) hAm hA
  · simp [hsB]

/-- Bounds for the influence of edges off `E` on a local increasing event. -/
private theorem infiniteRandomCluster_inter_mem_Icc (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet)
    (hE : ↑E ⊆ G.edgeSet) {F : Finset (Sym2 V)} (hAF : DependsOn (coordEvent A) F)
    (hA : IsUpperSet A) (hB : MeasurableSet B)
    (hBE : DependsOn (coordEvent B) (E : Set (Sym2 V))ᶜ) :
    (infiniteRandomCluster G p q ξ).real (A ∩ B) ∈
      Set.Icc ((randomCluster G E p q ∅).real A * (infiniteRandomCluster G p q ξ).real B)
        ((randomCluster G E p q G.edgeSet).real A * (infiniteRandomCluster G p q ξ).real B) := by
  classical
  have hlim := isInfiniteVolumeLimit (G := G) hq p hξ
  have := hlim.isProbabilityMeasure
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hAm := measurableSet_of_dependsOn hAF
  set μ := infiniteRandomCluster G p q ξ
  have hξG : ξ ⊆ G.edgeSet := by rcases hξ with rfl | rfl <;> simp
  have hprob (ξ : Set (Sym2 V)) := isProbabilityMeasure_randomCluster (G := G) (E := E) (p := p)
    (ξ := ξ) hq₀
  -- First for local events.
  have hloc (F' : Finset (Sym2 V)) (H : Set (Set (Sym2 V))) (hH : DependsOn (coordEvent H) F')
      (hHE : DependsOn (coordEvent H) (E : Set (Sym2 V))ᶜ) : μ.real (A ∩ H) ∈
        Set.Icc ((randomCluster G E p q ∅).real A * μ.real H)
          ((randomCluster G E p q G.edgeSet).real A * μ.real H) := by
    have h₁ : DependsOn (coordEvent (A ∩ H)) (F ∪ F' : Finset (Sym2 V)) := by
      simpa using dependsOn_coordEvent_inter hAF hH
    have hev : ∀ᶠ D : Finset G.edgeSet in atTop, E ⊆ edgePairs D :=
      (eventually_ge_atTop (E.subtype (· ∈ G.edgeSet))).mono fun D hD e he ↦
        (mem_edgePairs (hE he)).2 (hD (by simpa using he))
    have key := hev.mono fun D hD ↦ measureReal_randomCluster_inter_mem_Icc (p := p) hq hD
      (edgePairs_subset D) hξG hAm hA (measurableSet_of_dependsOn hH) hHE
    exact ⟨le_of_tendsto_of_tendsto ((hlim.tendsto F' H hH).const_mul _) (hlim.tendsto _ _ h₁)
        (key.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto (hlim.tendsto _ _ h₁) ((hlim.tendsto F' H hH).const_mul _)
        (key.mono fun _ h ↦ h.2)⟩
  -- Approximate `B` by local events which do not depend on `E`.
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ (F' : Finset (Sym2 V)) (H : Set (Set (Sym2 V))),
      DependsOn (coordEvent H) F' ∧ DependsOn (coordEvent H) (E : Set (Sym2 V))ᶜ ∧
        μ.real (symmDiff H B) ≤ ε := by
    have hm : Measurable fun ω : Set (Sym2 V) ↦ ω \ E :=
      measurable_set_iff.2 fun i ↦ (measurable_set_mem i).and measurable_const
    obtain ⟨F', H, hF', hH⟩ := exists_local_symmDiff_lt (μ.map fun ω ↦ ω \ E) hB
      (ε := ENNReal.ofReal ε) (by simpa using hε)
    refine ⟨F', {ω | ω \ E ∈ H}, dependsOn_coordEvent_iff.2 fun ω ω' h ↦
      dependsOn_coordEvent_iff.1 hF' fun i hi ↦ and_congr_left fun _ ↦ h i hi,
      dependsOn_coordEvent_iff.2 fun ω ω' h ↦ ?_, ?_⟩
    · have : ω \ E = ω' \ E := by
        ext i
        exact and_congr_left fun hi ↦ h i hi
      simp only [Set.mem_ofPred_eq, this]
    · rw [map_apply hm ((measurableSet_of_dependsOn hF').symmDiff hB)] at hH
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_of_eq_of_le (congrArg μ ?_) hH.le)
      ext ω
      have : ω \ E ∈ B ↔ ω ∈ B := dependsOn_coordEvent_iff.1 hBE fun i hi ↦ by
        have hi : i ∉ E := hi
        simp [hi]
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_preimage, this]
  have hc (ξ : Set (Sym2 V)) : (randomCluster G E p q ξ).real A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hdiff (ε : ℝ) (hε : 0 < ε) : ∃ b a, |b - μ.real B| ≤ ε ∧ |a - μ.real (A ∩ B)| ≤ ε ∧
      a ∈ Set.Icc ((randomCluster G E p q ∅).real A * b)
        ((randomCluster G E p q G.edgeSet).real A * b) := by
    obtain ⟨F', H, h₁, h₂, h₃⟩ := happrox ε hε
    have hHm := measurableSet_of_dependsOn h₁
    refine ⟨μ.real H, μ.real (A ∩ H), (abs_measureReal_sub_le_measureReal_symmDiff
      hHm.nullMeasurableSet hB.nullMeasurableSet).trans h₃,
      (abs_measureReal_sub_le_measureReal_symmDiff (hAm.inter hHm).nullMeasurableSet
        (hAm.inter hB).nullMeasurableSet).trans ((measureReal_mono ?_).trans h₃), hloc F' H h₁ h₂⟩
    rw [← Set.inter_symmDiff_distrib_left]
    exact Set.inter_subset_right
  constructor <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_ <;>
    obtain ⟨b, a, hb, ha, h⟩ := hdiff (ε / 2) (half_pos hε) <;>
    rw [abs_le] at ha hb
  · have := hc ∅
    nlinarith [h.1, this.1, this.2]
  · have := hc G.edgeSet
    nlinarith [h.2, this.1, this.2]

/-- **Tail triviality** of the free and the wired random-cluster measure: an event which is not
affected by finite changes has probability `0` or `1`. -/
theorem infiniteRandomCluster_zero_one (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (p : I)
    (hB : MeasurableSet B)
    (h : ∀ ω ω' : Set (Sym2 V), (symmDiff ω ω').Finite → ω ∈ B → ω' ∈ B) :
    (infiniteRandomCluster G p q ξ).real B = 0 ∨ (infiniteRandomCluster G p q ξ).real B = 1 := by
  have hlim := isInfiniteVolumeLimit (G := G) hq p hξ
  have := hlim.isProbabilityMeasure
  set μ := infiniteRandomCluster G p q ξ
  have hdep (E : Finset (Sym2 V)) : DependsOn (coordEvent B) (E : Set (Sym2 V))ᶜ :=
    dependsOn_coordEvent_of_imp fun ω ω' hω ↦ h ω ω' <| E.finite_toSet.subset fun e he ↦ by
      by_contra heE
      have := hω e heE
      rw [Set.mem_symmDiff] at he
      tauto
  -- `B` is independent of all local increasing events.
  have hind (F : Finset (Sym2 V)) (A : Set (Set (Sym2 V))) (hAF : DependsOn (coordEvent A) F)
      (hA : IsUpperSet A) : μ.real (A ∩ B) = μ.real A * μ.real B := by
    have hBc (E : Finset (Sym2 V)) : DependsOn (coordEvent Bᶜ) (E : Set (Sym2 V))ᶜ :=
      dependsOn_coordEvent_iff.2 fun ω ω' hω ↦
        not_congr (dependsOn_coordEvent_iff.1 (hdep E) hω)
    have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
    rw [Set.sdiff_eq] at h₁
    have h₂ := probReal_compl_eq_one_sub (μ := μ) hB
    have hE (E : Finset G.edgeSet) := infiniteRandomCluster_inter_mem_Icc (p := p) hq hξ
      (edgePairs_subset E) hAF hA hB (hdep _)
    have hE' (E : Finset G.edgeSet) := infiniteRandomCluster_inter_mem_Icc (p := p) hq hξ
      (edgePairs_subset E) hAF hA hB.compl (hBc _)
    rcases hξ with rfl | rfl
    · have h₃ := le_of_tendsto' ((hlim.tendsto F A hAF).mul_const (μ.real B)) fun E ↦ (hE E).1
      have h₄ := le_of_tendsto' ((hlim.tendsto F A hAF).mul_const (μ.real Bᶜ)) fun E ↦ (hE' E).1
      rw [h₂] at h₄
      linarith
    · have h₃ := ge_of_tendsto' ((hlim.tendsto F A hAF).mul_const (μ.real B)) fun E ↦ (hE E).2
      have h₄ := ge_of_tendsto' ((hlim.tendsto F A hAF).mul_const (μ.real Bᶜ)) fun E ↦ (hE' E).2
      rw [h₂] at h₄
      linarith
  -- So conditioning on `B` does not change the measure.
  refine or_iff_not_imp_left.2 fun h₀ ↦ ?_
  have h₀' : μ B ≠ 0 := fun h ↦ h₀ ((measureReal_eq_zero_iff).2 h)
  have := cond_isProbabilityMeasure h₀'
  have hcond (A : Set (Set (Sym2 V))) : (μ[|B]).real A = (μ.real B)⁻¹ * μ.real (B ∩ A) := by
    rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have heq : μ[|B] = μ := measure_ext_of_subset fun K ↦ by
    rw [hcond, Set.inter_comm, hind K _ (dependsOn_subset K) fun _ _ h h' ↦ h'.trans h,
      mul_comm (μ.real _), ← mul_assoc, inv_mul_cancel₀ h₀, one_mul]
  rw [← heq, hcond, Set.inter_self, inv_mul_cancel₀ h₀]

end Tail

/-! ## The infinite cluster -/

section InfiniteCluster

variable [G.LocallyFinite] {x : V}

/-- **Uniqueness of the infinite cluster.** On a connected, locally finite, vertex-transitive and
amenable graph, two infinite open clusters of the free or the wired random-cluster measure are
almost surely equal, for every `p` and every `q ≥ 1`. -/
theorem infiniteRandomCluster_ae_cluster_eq (hconn : G.Connected)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (hG : ∀ ε : ℝ, 0 < ε → ∃ Λ : Finset V, Λ.Nonempty ∧ (outerBoundary G Λ).card ≤ ε * Λ.card)
    (hq : 1 ≤ q) (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (p : I) :
    ∀ᵐ ω ∂infiniteRandomCluster G p q ξ, ∀ x y, (cluster G ω x).Infinite →
      (cluster G ω y).Infinite → cluster G ω x = cluster G ω y := by
  have := countable_of_connected hconn
  have := (isInfiniteVolumeLimit (G := G) hq p hξ).isProbabilityMeasure
  rcases p.2.1.eq_or_lt with h0 | h0
  · obtain rfl : p = 0 := Subtype.ext h0.symm
    refine ae_all_iff.2 fun x ↦ ae_all_iff.2 fun y ↦ ?_
    have h : randomClusterTheta G ξ x 0 q = 0 :=
      le_antisymm ((randomClusterTheta_le_theta hq hξ x 0).trans_eq (theta_zero x))
        measureReal_nonneg
    exact (measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 h)).mono
      fun ω hω hx ↦ absurd hx hω
  · exact ae_cluster_eq_of_invariant hconn htrans hG
      (fun φ A hA ↦ infiniteRandomCluster_automorphism hq p hξ φ hA)
      fun e he A hA ↦ infiniteRandomCluster_insert_le hq hξ h0 he hA

/-- **Existence.** If `θ(p, q) > 0`, then almost surely there is an infinite open cluster. -/
theorem infiniteRandomCluster_ae_exists_infinite [Countable V] (hq : 1 ≤ q)
    (hξ : ξ = ∅ ∨ ξ = G.edgeSet) (h : 0 < randomClusterTheta G ξ x p q) :
    ∀ᵐ ω ∂infiniteRandomCluster G p q ξ, ∃ y, (cluster G ω y).Infinite := by
  have := (isInfiniteVolumeLimit (G := G) hq p hξ).isProbabilityMeasure
  let B : Set (Set (Sym2 V)) := {ω | ∃ y, (cluster G ω y).Infinite}
  have hB : MeasurableSet B := by
    have : B = ⋃ y, {ω | (cluster G ω y).Infinite} := by ext; simp [B]
    exact this ▸ .iUnion measurableSet_infinite_cluster
  have h01 := infiniteRandomCluster_zero_one hq hξ p hB fun ω ω' hfin hω ↦ by
    by_contra h'
    obtain ⟨y, hy⟩ := hω
    have h' : ∀ x, (cluster G ω' x).Finite := by simpa [B] using h'
    refine hy ((finite_cluster_union hfin h' y).subset (cluster_mono (fun e he ↦ ?_) y))
    by_cases he' : e ∈ ω'
    · exact .inr he'
    · exact .inl (.inl ⟨he, he'⟩)
  have h₁ := h01.resolve_left fun h0 ↦ (h.trans_le (measureReal_mono
    fun ω hω ↦ (⟨x, hω⟩ : ω ∈ B))).ne' h0
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h₁
  exact (prob_compl_eq_zero_iff hB).2 h₁

end InfiniteCluster

end TruthMines.Core.Probability.StatMech
