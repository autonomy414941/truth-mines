module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TruthMines.Core.Probability.StatMech.RandomCluster.FiniteVolume

/-!
# The spatial Markov property of random-cluster measures

Let `G` be a graph with countably many vertices, and `E ⊆ F` finite sets of edges. Under the
random-cluster measure on `F`, the conditional law of the configuration given its values off `E` is
the random-cluster measure on `E` with these values as boundary condition
(`setIntegral_randomCluster_volume`). For `q ≥ 1` it follows that the measure with the free boundary
condition `∅` increases with the volume, and that the measure with the wired boundary condition
`G.edgeSet` decreases (`randomCluster_free_le`, `randomCluster_le_wired`).

Reference: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Lemma 4.13 and Theorem 4.19.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V} {E F : Finset (Sym2 V)} {p : I} {q : ℝ}
  {ξ : Set (Sym2 V)} {A B : Set (Set (Sym2 V))}

section Split

private theorem sum_powerset_split {ι : Type*} [DecidableEq ι] {E F : Finset ι} (hEF : E ⊆ F)
    (g : Finset ι → ℝ) :
    ∑ s ∈ F.powerset, g s = ∑ b ∈ (F \ E).powerset, ∑ a ∈ E.powerset, g (a ∪ b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun s ↦ (s \ E, s ∩ E)) (fun x ↦ x.2 ∪ x.1) (fun s hs ↦ ?_)
    (fun x hx ↦ ?_) (fun s _ ↦ ?_) (fun x hx ↦ ?_) fun s _ ↦ ?_
  · simp only [Finset.mem_product, Finset.mem_powerset] at hs ⊢
    exact ⟨Finset.sdiff_subset_sdiff hs subset_rfl, Finset.inter_subset_right⟩
  · simp only [Finset.mem_product, Finset.mem_powerset] at hx ⊢
    exact Finset.union_subset (hx.2.trans hEF) (hx.1.trans Finset.sdiff_subset)
  · ext e
    by_cases h : e ∈ E <;> simp [h]
  · simp only [Finset.mem_product, Finset.mem_powerset] at hx
    have h₁ : ∀ e ∈ x.1, e ∉ E := fun e he ↦ (Finset.mem_sdiff.1 (hx.1 he)).2
    have h₂ : ∀ e ∈ x.2, e ∈ E := fun e he ↦ hx.2 he
    refine Prod.ext ?_ ?_ <;> ext e <;> simp only [Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_inter]
    · have := h₁ e; have := h₂ e; tauto
    · have := h₁ e; have := h₂ e; tauto
  · congr 1
    ext e
    by_cases h : e ∈ E <;> simp [h]

variable [DecidableEq (Sym2 V)]

/-- The configuration on `F` given by `a ⊆ E` and `b ⊆ F \ E`. -/
private theorem merge_union_eq {a b : Finset (Sym2 V)} (hEF : E ⊆ F) (ha : a ⊆ E)
    (hb : b ⊆ F \ E) :
    merge F (a ∪ b : Finset (Sym2 V)) ξ = merge E a (merge F b ξ) := by
  ext e
  have h₁ := @hEF e
  have h₂ := @ha e
  have h₃ : e ∈ b → e ∉ E := fun h ↦ (Finset.mem_sdiff.1 (hb h)).2
  simp only [merge, Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, SetLike.mem_coe]
  tauto

private theorem merge_eq_union {a b : Finset (Sym2 V)} (hEF : E ⊆ F) (ha : a ⊆ E)
    (hb : b ⊆ F \ E) : merge E a (merge F b ξ) = merge F b ξ ∪ a := by
  ext e
  have h₁ := @hEF e
  have h₂ := @ha e
  have h₃ : e ∈ b → e ∉ E := fun h ↦ (Finset.mem_sdiff.1 (hb h)).2
  simp only [merge, Set.mem_ofPred_eq, Set.mem_union, SetLike.mem_coe]
  tauto

/-- The weight on `F` is a multiple of the weight on `E` with the induced boundary condition. -/
private theorem exists_clusterWeight_union (hq : 0 < q) (hEF : E ⊆ F) {b : Finset (Sym2 V)}
    (hb : b ⊆ F \ E) : ∃ c : ℝ, ∀ a ⊆ E,
      clusterWeight G F p q ξ (a ∪ b) = c * clusterWeight G E p q (merge F b ξ) a := by
  set η := merge F b ξ
  refine ⟨traceWeight (F \ E) b p * (q ^ clusterCount G (endpoints F) η /
    q ^ clusterCount G (endpoints E) η), fun a ha ↦ ?_⟩
  have h₁ : traceWeight F (a ∪ b) p = traceWeight E a p * traceWeight (F \ E) b p := by
    have h : traceWeight F (a ∪ b) p = traceWeight E (a ∪ b) p * traceWeight (F \ E) (a ∪ b) p := by
      convert (traceWeight_mul_sdiff hEF (a ∪ b) (p : ℝ)).symm
    rw [h]
    congr 1 <;> refine traceWeight_congr (fun e he ↦ ?_) _
    · have : e ∉ b := fun h ↦ (Finset.mem_sdiff.1 (hb h)).2 he
      simp [this]
    · have : e ∉ a := fun h ↦ (Finset.mem_sdiff.1 he).2 (ha h)
      simp [this]
  have h₂ := clusterCount_add_union_eq (G := G) (D := a) (endpoints_finite F) (endpoints_finite E)
    (fun e he x hx ↦ ⟨e, hEF (ha he), hx⟩) (fun e he x hx ↦ ⟨e, ha he, hx⟩) η
  rw [← merge_eq_union hEF ha hb] at h₂
  have h₃ : q ^ clusterCount G (endpoints F) (merge E a η) =
      q ^ clusterCount G (endpoints F) η / q ^ clusterCount G (endpoints E) η *
        q ^ clusterCount G (endpoints E) (merge E a η) := by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, h₂, add_comm]
  rw [clusterWeight, clusterWeight, h₁, merge_union_eq hEF ha hb, h₃]
  ring

end Split

private theorem measurableSingletonClass_set {ι : Type*} [Countable ι] :
    MeasurableSingletonClass (Set ι) := ⟨fun a ↦ by
  have : ({a} : Set (Set ι)) = ⋂ i, {ω | i ∈ ω ↔ i ∈ a} := by
    ext ω
    simp [Set.ext_iff]
  rw [this]
  exact .iInter fun i ↦ measurableSet_of_dependsOn (F := {i})
    (dependsOn_coordEvent_iff.2 fun ω ω' H ↦ iff_congr (H i (by simp)) Iff.rfl)⟩

variable [Countable V]

/-- The mean of a function under the random-cluster measure. -/
theorem integral_randomCluster (hq : 0 < q) (f : Set (Sym2 V) → ℝ) :
    ∫ ω, f ω ∂randomCluster G E p q ξ =
      (∑ s ∈ E.powerset, clusterWeight G E p q ξ s * f (merge E s ξ)) /
        partitionFunction G E p q ξ := by
  have := measurableSingletonClass_set (ι := Sym2 V)
  have h₀ (s : Finset (Sym2 V)) : 0 ≤ clusterWeight G E p q ξ s / partitionFunction G E p q ξ :=
    div_nonneg (clusterWeight_nonneg hq s) (partitionFunction_pos hq).le
  rw [randomCluster, integral_finsetSum_measure fun s _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h₀ s), smul_eq_mul]
  ring

/-- **Consistency of random-cluster measures.** Resampling the edges in `E ⊆ F` with the
random-cluster measure on `E`, given the other edges, preserves the measure on `F`. -/
theorem integral_randomCluster_volume (hq : 0 < q) (hEF : E ⊆ F) (hA : MeasurableSet A) :
    ∫ ω, (randomCluster G E p q ω).real A ∂randomCluster G F p q ξ =
      (randomCluster G F p q ξ).real A := by
  classical
  rw [integral_randomCluster hq, measureReal_randomCluster hq hA]
  congr 1
  rw [sum_powerset_split hEF, sum_powerset_split hEF]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb := Finset.mem_powerset.1 hb
  obtain ⟨c, hc⟩ := exists_clusterWeight_union (G := G) (p := p) (ξ := ξ) hq hEF hb
  set η := merge F b ξ with hη
  have h₁ : ∀ a ∈ E.powerset, clusterWeight G F p q ξ (a ∪ b) *
      (randomCluster G E p q (merge F (a ∪ b : Finset (Sym2 V)) ξ)).real A =
      clusterWeight G E p q η a * (c * (randomCluster G E p q η).real A) := fun a ha ↦ by
    have ha := Finset.mem_powerset.1 ha
    rw [hc a ha, merge_union_eq hEF ha hb, randomCluster_congr (ξ₁ := merge E a η) (ξ₂ := η)
      fun e he ↦ by simp [merge, he]]
    ring
  have h₂ : ∀ a ∈ E.powerset, (boundaryEvent F ξ A).indicator (clusterWeight G F p q ξ) (a ∪ b) =
      c * (boundaryEvent E η A).indicator (clusterWeight G E p q η) a := fun a ha ↦ by
    have ha := Finset.mem_powerset.1 ha
    have hiff : a ∪ b ∈ boundaryEvent F ξ A ↔ a ∈ boundaryEvent E η A := by
      rw [boundaryEvent, boundaryEvent, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        merge_union_eq hEF ha hb]
    by_cases h : a ∈ boundaryEvent E η A
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.2 h), hc a ha]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.1 h), mul_zero]
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, ← Finset.sum_mul, ← Finset.mul_sum,
    measureReal_randomCluster hq hA, ← partitionFunction]
  have := (partitionFunction_pos (G := G) (E := E) (p := p) (ξ := η) hq).ne'
  field_simp

/-- **The spatial Markov property.** Under the random-cluster measure on `F`, the conditional
probability of `A` given the edges off `E ⊆ F` is the probability of `A` under the random-cluster
measure on `E` whose boundary condition is given by these edges. -/
theorem setIntegral_randomCluster_volume (hq : 0 < q) (hEF : E ⊆ F) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBE : DependsOn (coordEvent B) (E : Set (Sym2 V))ᶜ) :
    ∫ ω in B, (randomCluster G E p q ω).real A ∂randomCluster G F p q ξ =
      (randomCluster G F p q ξ).real (A ∩ B) := by
  rw [← integral_randomCluster_volume hq hEF (hA.inter hB), ← integral_indicator hB]
  congr 1
  funext ω
  have h (s : Finset (Sym2 V)) : merge E s ω ∈ B ↔ ω ∈ B :=
    dependsOn_coordEvent_iff.1 hBE fun e he ↦ by
      have he : e ∉ E := he
      simp [merge, he]
  rw [measureReal_randomCluster hq (hA.inter hB)]
  by_cases hω : ω ∈ B
  · rw [Set.indicator_of_mem hω, measureReal_randomCluster hq hA]
    have : boundaryEvent E ω (A ∩ B) = boundaryEvent E ω A := by
      ext s; simp [boundaryEvent, h, hω]
    rw [this]
  · rw [Set.indicator_of_notMem hω]
    have : boundaryEvent E ω (A ∩ B) = ∅ := by
      ext s; simp [boundaryEvent, h, hω]
    simp [this]

/-- For `q ≥ 1`, the free random-cluster measure on `E` gives the smallest probabilities to
increasing events among all random-cluster measures on larger sets of edges. -/
theorem randomCluster_free_le (hq : 1 ≤ q) (hEF : E ⊆ F) (hAm : MeasurableSet A)
    (hA : IsUpperSet A) :
    (randomCluster G E p q ∅).real A ≤ (randomCluster G F p q ξ).real A := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  rw [← integral_randomCluster_volume hq₀ hEF hAm, integral_randomCluster hq₀,
    le_div_iff₀ (partitionFunction_pos hq₀), partitionFunction, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (randomCluster_le_of_le le_rfl hq₀ le_rfl hq
    (Set.empty_subset _) hAm hA) (clusterWeight_nonneg hq₀ s)

/-- For `q ≥ 1`, the wired random-cluster measure on `E` gives the largest probabilities to
increasing events among all random-cluster measures on larger sets of edges. -/
theorem randomCluster_le_wired (hq : 1 ≤ q) (hEF : E ⊆ F) (hF : ↑F ⊆ G.edgeSet)
    (hξ : ξ ⊆ G.edgeSet) (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (randomCluster G F p q ξ).real A ≤ (randomCluster G E p q G.edgeSet).real A := by
  have hq₀ : 0 < q := one_pos.trans_le hq
  rw [← integral_randomCluster_volume hq₀ hEF hAm, integral_randomCluster hq₀,
    div_le_iff₀ (partitionFunction_pos hq₀), partitionFunction, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (randomCluster_le_of_le le_rfl hq₀ le_rfl hq
    ?_ hAm hA) (clusterWeight_nonneg hq₀ s)
  rintro e (⟨h, -⟩ | ⟨-, h⟩)
  exacts [hF h, hξ h]

end TruthMines.Core.Probability.StatMech
