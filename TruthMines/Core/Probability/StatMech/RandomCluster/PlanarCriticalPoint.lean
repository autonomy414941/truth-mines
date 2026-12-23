module

public import TruthMines.Core.Probability.StatMech.RandomCluster.PlanarDuality
public import TruthMines.Core.Probability.StatMech.RandomCluster.Sharpness
public import TruthMines.Core.Probability.StatMech.RandomCluster.SubcriticalUniqueness
public import TruthMines.Core.Probability.StatMech.RandomCluster.Uniqueness

/-!
# The critical point of the random-cluster model on `ℤ²`

For `q ≥ 1` the critical probability of the random-cluster model on `ℤ²` is the self-dual value

`p_c(q) = √q / (1 + √q)`

(`integerLattice_two_randomClusterCriticalProbability`), for the free and for the wired measure.
This is the theorem of Beffara and Duminil-Copin. For `q = 1` it is the Harris–Kesten theorem. Below
`p_c(q)` the connection probabilities decay exponentially
(`integerLattice_two_randomCluster_phaseTransition`), and at `p_c(q)` there is no infinite cluster
for the free measure (`randomClusterTheta_free_two_eq_zero`). For all `p ≠ p_c(q)` the free and the
wired measure are equal (`integerLattice_two_infiniteRandomCluster_free_eq_wired`).

Proof. Let `s = √q / (1 + √q)`. Planar duality exchanges the free and the wired measure with the
parameter `s`. So the probabilities that the rectangle `[0, n + 1] × [0, n]` is crossed add up to
`1`. The free measure is dominated by the wired measure, so these probabilities are at most `1 / 2`
for the free measure and at least `1 / 2` for the wired measure.

* `p_c(q) ≥ s`: if there is an infinite cluster for the free measure with some parameter `p ≤ s`,
  it is unique by the theorem of Burton and Keane. Then the crossing probabilities tend to `1` along
  a sequence of rectangles, and this contradicts the upper bound `1 / 2`.
* `p_c(q) ≤ s`: below `p_c(q)` the probability of a connection to distance `n` decays exponentially
  by the sharpness theorem of Duminil-Copin, Raoufi and Tassion. So the crossing probabilities for
  the wired measure tend to `0`, and this contradicts the lower bound `1 / 2`.

Below `p_c(q)` the free and the wired measure are equal because there is no infinite cluster. By
duality they are then equal above `p_c(q)`.

The original proof of the second part uses crossing estimates of Russo–Seymour–Welsh type at the
self-dual point and sharp-threshold theorems instead. For the first part, the usual argument of
Zhang considers infinite clusters of the configuration and of its dual at the same time.

References: V. Beffara and H. Duminil-Copin, *The self-dual point of the two-dimensional
random-cluster model is critical for `q ≥ 1`*, Probab. Theory Related Fields 153 (2012) 511–542
([arXiv:1006.5073](https://arxiv.org/abs/1006.5073)); H. Duminil-Copin, A. Raoufi and V. Tassion,
Ann. of Math. 189 (2019) 75–99; G. Grimmett, *The Random-Cluster Model*, Springer, 2006,
Theorem 6.17, for the lower bound and the uniqueness of the measure.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

local notation "𝔾" => integerLattice (Fin 2)

variable {p : I} {q : ℝ} {ξ : Set (Sym2 (Fin 2 → ℤ))}

private theorem exists_selfDual (hq : 1 ≤ q) : ∃ s : I, (s : ℝ) = √q / (1 + √q) ∧
    (s : ℝ) < 1 ∧ (s : ℝ) * s = q * (1 - s) * (1 - s) := by
  have h : 0 < 1 + √q := by positivity
  have h₁ : √q / (1 + √q) < 1 := (div_lt_one h).2 (by linarith)
  refine ⟨⟨√q / (1 + √q), by positivity, h₁.le⟩, rfl, h₁, ?_⟩
  have h₂ := Real.mul_self_sqrt (zero_le_one.trans hq)
  field_simp
  linear_combination h₂

/-- At the self-dual point, the probability that `[0, n + 1] × [0, n]` is crossed is at most `1 / 2`
for the free random-cluster measure and at least `1 / 2` for the wired random-cluster measure. -/
theorem infiniteRandomCluster_crossing_selfDual (hq : 1 ≤ q) (hp : (p : ℝ) = √q / (1 + √q))
    (n : ℕ) : (infiniteRandomCluster 𝔾 p q ∅).real (crossing (n + 1) n) ≤ 1 / 2 ∧
      1 / 2 ≤ (infiniteRandomCluster 𝔾 p q (𝔾).edgeSet).real (crossing (n + 1) n) := by
  obtain ⟨s, hs, hs₁, hss⟩ := exists_selfDual hq
  obtain rfl : p = s := Subtype.ext (hp.trans hs.symm)
  have h₁ := infiniteRandomCluster_crossing_add_dual hq hs₁ hss n n
  have h₂ := infiniteRandomCluster_le_of_le (G := 𝔾) (le_refl p) hq le_rfl (.inl rfl) (.inr rfl)
    (Set.empty_subset _) (measurableSet_crossing (n + 1) n) (isUpperSet_crossing (n + 1) n)
  constructor <;> linarith

/-- **There is no percolation for the free random-cluster measure** on `ℤ²` for
`p ≤ √q / (1 + √q)`, also at the self-dual point. -/
theorem randomClusterTheta_free_two_eq_zero (hq : 1 ≤ q) (hp : (p : ℝ) ≤ √q / (1 + √q)) :
    randomClusterTheta 𝔾 ∅ 0 p q = 0 := by
  by_contra h
  have := (isInfiniteVolumeLimit (G := 𝔾) hq p (.inl rfl)).isProbabilityMeasure
  have hlim := tendsto_measureReal_crossing_of_invariant
    (fun φ _ ↦ infiniteRandomCluster_automorphism hq p (.inl rfl) φ)
    (fun _ _ ↦ infiniteRandomCluster_fkg hq p (.inl rfl))
    (infiniteRandomCluster_ae_exists_infinite hq (.inl rfl)
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm h)))
    (infiniteRandomCluster_ae_cluster_eq integerLattice_connected integerLattice_transitive
      (fun _ ↦ integerLattice_exists_outerBoundary_le) hq (.inl rfl) p)
  obtain ⟨s, hs, -⟩ := exists_selfDual hq
  refine (le_of_tendsto' hlim fun n ↦ ?_ : (1 : ℝ) ≤ 1 / 2).not_gt (by norm_num)
  exact (infiniteRandomCluster_le_of_le (Subtype.coe_le_coe.1 (hp.trans_eq hs.symm)) hq le_rfl
    (.inl rfl) (.inl rfl) subset_rfl (measurableSet_crossing _ _) (isUpperSet_crossing _ _)).trans
      (infiniteRandomCluster_crossing_selfDual hq hs (2 * n)).1

/-- **The critical point of the random-cluster model on `ℤ²`** (Beffara–Duminil-Copin). For `q ≥ 1`
the critical probability of the free and of the wired random-cluster measure on `ℤ²` is
`√q / (1 + √q)`. -/
theorem integerLattice_two_randomClusterCriticalProbability (hq : 1 ≤ q)
    (hξ : ξ = ∅ ∨ ξ = (𝔾).edgeSet) :
    randomClusterCriticalProbability 𝔾 ξ 0 q = √q / (1 + √q) := by
  obtain ⟨s, hs, -⟩ := exists_selfDual hq
  have hc := integerLattice_randomClusterCriticalProbability_free_eq_wired (ι := Fin 2) hq
  suffices h : randomClusterCriticalProbability 𝔾 (𝔾).edgeSet 0 q = √q / (1 + √q) by
    rcases hξ with rfl | rfl
    exacts [hc.trans h, h]
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) ?_
  · have := (isInfiniteVolumeLimit (G := 𝔾) hq s (.inr rfl)).isProbabilityMeasure
    obtain ⟨c, hc, h⟩ := infiniteRandomCluster_exp_decay_of_lt integerLattice_connected
      integerLattice_transitive hq (.inr rfl) (0 : Fin 2 → ℤ) (hs.trans_lt hlt)
    have hlim := tendsto_measureReal_crossing_zero
      (fun φ _ ↦ infiniteRandomCluster_automorphism hq s (.inr rfl) φ) hc h
    exact (ge_of_tendsto' hlim fun n ↦
      (infiniteRandomCluster_crossing_selfDual hq hs n).2).not_gt (by norm_num)
  · rw [← hc, ← hs]
    exact le_randomClusterCriticalProbability (randomClusterTheta_free_two_eq_zero hq hs.le)

/-- **The phase transition of the random-cluster model on `ℤ²`** with `q ≥ 1`. For
`p < √q / (1 + √q)` the probability that the origin is connected to a vertex with some coordinate of
absolute value at least `n` is at most `exp (-c n)`, for the free and the wired measure. For
`p > √q / (1 + √q)` the origin belongs to an infinite cluster with probability at least
`1 - exp (-(p - √q / (1 + √q)) / 2)` for both measures. -/
theorem integerLattice_two_randomCluster_phaseTransition (hq : 1 ≤ q)
    (hξ : ξ = ∅ ∨ ξ = (𝔾).edgeSet) :
    (∀ p : I, (p : ℝ) < √q / (1 + √q) → ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      (infiniteRandomCluster 𝔾 p q ξ).real {ω | ∃ y ∈ cluster 𝔾 ω 0, ∃ i, (n : ℤ) ≤ |y i|} ≤
        Real.exp (-c * n)) ∧
    (∀ p : I, √q / (1 + √q) < p →
      1 - Real.exp (-((p - √q / (1 + √q)) / 2)) ≤ randomClusterTheta 𝔾 ξ 0 p q) := by
  simpa only [integerLattice_two_randomClusterCriticalProbability hq hξ] using
    integerLattice_randomCluster_sharpness hq hξ

/-- **Uniqueness of the random-cluster measure on `ℤ²`** (Grimmett, Theorem 6.17 (b)). For `q ≥ 1`
and `p ≠ √q / (1 + √q)` the free and the wired random-cluster measure are equal. -/
theorem integerLattice_two_infiniteRandomCluster_free_eq_wired (hq : 1 ≤ q)
    (hp : (p : ℝ) ≠ √q / (1 + √q)) :
    infiniteRandomCluster 𝔾 p q ∅ = infiniteRandomCluster 𝔾 p q (𝔾).edgeSet := by
  have hc := integerLattice_two_randomClusterCriticalProbability hq (.inr rfl)
  have hlow {r : I} (hr : (r : ℝ) < √q / (1 + √q)) :
      infiniteRandomCluster 𝔾 r q ∅ = infiniteRandomCluster 𝔾 r q (𝔾).edgeSet :=
    infiniteRandomCluster_free_eq_wired_of_lt integerLattice_transitive hq 0 (hr.trans_eq hc.symm)
  rcases hp.lt_or_gt with hp | hp
  · exact hlow hp
  have hprob := (isInfiniteVolumeLimit (G := 𝔾) hq p (.inr rfl)).isProbabilityMeasure
  refine infiniteRandomCluster_free_eq_wired_of_forall_mem hq fun e he ↦ ?_
  rcases p.2.2.eq_or_lt with h₁ | h₁
  · obtain rfl : p = 1 := Subtype.ext h₁
    rw [infiniteRandomCluster_mem_one hq he]
    exact measureReal_le_one
  -- The dual parameter is smaller than the self-dual point.
  have hq₀ : 0 < q := one_pos.trans_le hq
  have h₂ : 0 < 1 - (p : ℝ) := sub_pos.2 h₁
  have hd : 0 < p + q * (1 - p) := add_pos_of_nonneg_of_pos p.2.1 (mul_pos hq₀ h₂)
  let p' : I := ⟨q * (1 - p) / (p + q * (1 - p)), by positivity,
    (div_le_one hd).2 (by linarith [p.2.1])⟩
  have hp' : (p' : ℝ) = q * (1 - p) / (p + q * (1 - p)) := rfl
  have hpp : (p : ℝ) * p' = q * (1 - p) * (1 - p') := by
    rw [hp']; field_simp; ring
  have hs : 0 < 1 + √q := by positivity
  have hsq := Real.mul_self_sqrt hq₀.le
  have hlt : (p' : ℝ) < √q / (1 + √q) := by
    rw [div_lt_iff₀ hs] at hp
    rw [hp', div_lt_div_iff₀ hd hs]
    have h₃ := mul_pos (Real.sqrt_pos.2 hq₀) (sub_pos.2 hp)
    linear_combination h₃ + ((p : ℝ) - 1) * hsq
  have hp'₁ : (p' : ℝ) < 1 := hlt.trans ((div_lt_one hs).2 (by linarith))
  obtain ⟨k, rfl⟩ : e ∈ Set.range planarEdge := range_planarEdge ▸ he
  have hm (k) : MeasurableSet {ω : Set (Sym2 (Fin 2 → ℤ)) | planarEdge k ∈ ω} :=
    measurableSet_of_dependsOn (dependsOn_mem _)
  -- Take the dual twice.
  have k₁ := infiniteRandomCluster_dualConfig hq hp'₁ (by linear_combination hpp) (hm k)
  have k₂ := infiniteRandomCluster_dualConfig hq h₁ hpp (measurable_dualConfig (hm k))
  rw [← k₁, hlow hlt]
  refine le_of_eq (k₂.symm.trans (congrArg _ ?_))
  ext ω
  simp [planarEdge_mem_dualConfig, dualIndex_involutive k]

end TruthMines.Core.Probability.StatMech
