module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import TruthMines.Core.Probability.StatMech.Exploration
public import TruthMines.Core.Probability.StatMech.RandomCluster.ClusterCount
public import TruthMines.Core.Probability.StatMech.Resampling

/-!
# Random-cluster measures in finite volume

Let `G` be a graph, `E` a finite set of edges, `p ∈ [0, 1]` and `q > 0`. The random-cluster measure
`randomCluster G E p q ξ` with boundary condition `ξ` is the law of a random set `ω` of open edges
which agrees with `ξ` off `E`. The probability of `ω` is proportional to

`p ^ |ω ∩ E| (1 - p) ^ |E \ ω| q ^ k(ω)`,

where `k(ω)` is the number of open clusters of `ω` which meet an edge of `E`. Edges off `E` can join
these clusters. For `q = 1` the edges in `E` are open independently with probability `p`.

For `q ≥ 1`, and increasing events `A` and `B`, this file proves:

* `randomCluster_fkg`: positive association, `φ(A) φ(B) ≤ φ(A ∩ B)`;
* `randomCluster_le_of_le`: `φ(A)` is increasing in `p`, decreasing in `q`, and increasing in the
  boundary condition;
* `randomCluster_le_of_odds_le`: `φ(A)` also increases if `q` increases and `p / (q (1 - p))` does
  not decrease.

These results hold for every graph. The spatial Markov property is proved in
`RandomCluster/SpatialMarkov.lean`, for graphs with countably many vertices.

References: C. M. Fortuin and P. W. Kasteleyn, *Physica* 57 (1972) 536–564; C. M. Fortuin, *Physica*
59 (1972) 545–570; R. Holley, *Comm. Math. Phys.* 36 (1974) 227–231; G. Grimmett, *The
Random-Cluster Model*, Springer, 2006, Theorems 2.1, 3.8 and 3.21 and Section 4.2.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped FinsetFamily

/-! ## Weights on finite sets which satisfy Holley's condition -/

section Holley

variable {ι : Type*} [DecidableEq ι] {E : Finset ι} {w₁ w₂ : Finset ι → ℝ}

private theorem powerset_infs_self (E : Finset ι) :
    E.powerset ⊼ E.powerset = E.powerset := by simp

/-- **Holley's inequality**, in the form without normalization. If the weights satisfy `w₁(s) w₂(t)
≤ w₁(s ∩ t) w₂(s ∪ t)`, and if `B` contains all sets `s ∪ t` with `s ∈ A`, then the probability of
`B` under `w₂` is at least that of `A` under `w₁`. Mathlib's `holley` is for functions on a finite
lattice. Here the type can be infinite, the condition is only needed for subsets of `E`, and `A` and
`B` can be different. -/
theorem sum_mul_sum_le_of_holley (h₁ : ∀ s, 0 ≤ w₁ s) (h₂ : ∀ s, 0 ≤ w₂ s)
    (h : ∀ s ⊆ E, ∀ t ⊆ E, w₁ s * w₂ t ≤ w₁ (s ∩ t) * w₂ (s ∪ t)) {A B : Set (Finset ι)}
    (hAB : ∀ s ⊆ E, ∀ t ⊆ E, s ∈ A → s ∪ t ∈ B) :
    (∑ s ∈ E.powerset, A.indicator w₁ s) * ∑ s ∈ E.powerset, w₂ s ≤
      (∑ s ∈ E.powerset, w₁ s) * ∑ s ∈ E.powerset, B.indicator w₂ s := by
  have key := Finset.four_functions_theorem E (f₁ := A.indicator w₁) (f₂ := w₂) (f₃ := w₁)
    (f₄ := B.indicator w₂) (Set.indicator_nonneg fun s _ ↦ h₁ s) h₂ h₁
    (Set.indicator_nonneg fun s _ ↦ h₂ s) (fun s hs t ht ↦ ?_) subset_rfl subset_rfl
  · rwa [powerset_infs_self, Finset.powerset_sups_powerset_self] at key
  · by_cases hA : s ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hAB s hs t ht hA)]
      exact h s hs t ht
    · rw [Set.indicator_of_notMem hA, zero_mul]
      exact mul_nonneg (h₁ _) (Set.indicator_nonneg (fun s _ ↦ h₂ s) _)

/-- **The FKG inequality**, in the form without normalization. Unlike in Mathlib's `fkg`, the type
can be infinite and the condition is only needed for subsets of `E`. -/
theorem sum_mul_sum_le_of_fkg {w : Finset ι → ℝ} (h₀ : ∀ s, 0 ≤ w s)
    (h : ∀ s ⊆ E, ∀ t ⊆ E, w s * w t ≤ w (s ∩ t) * w (s ∪ t)) {A B : Set (Finset ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (∑ s ∈ E.powerset, A.indicator w s) * ∑ s ∈ E.powerset, B.indicator w s ≤
      (∑ s ∈ E.powerset, w s) * ∑ s ∈ E.powerset, (A ∩ B).indicator w s := by
  have hn (C : Set (Finset ι)) : 0 ≤ C.indicator w := Set.indicator_nonneg fun s _ ↦ h₀ s
  have key := Finset.four_functions_theorem E (hn A) (hn B) h₀ (hn (A ∩ B)) (fun s hs t ht ↦ ?_)
    subset_rfl subset_rfl
  · rwa [powerset_infs_self, Finset.powerset_sups_powerset_self] at key
  · by_cases hs' : s ∈ A
    · by_cases ht' : t ∈ B
      · have hst : s ∪ t ∈ A ∩ B :=
          ⟨hA Finset.subset_union_left hs', hB Finset.subset_union_right ht'⟩
        rw [Set.indicator_of_mem hs', Set.indicator_of_mem ht', Set.indicator_of_mem hst]
        exact h s hs t ht
      · rw [Set.indicator_of_notMem ht', mul_zero]
        exact mul_nonneg (h₀ _) (hn _ _)
    · rw [Set.indicator_of_notMem hs', zero_mul]
      exact mul_nonneg (h₀ _) (hn _ _)

end Holley

variable {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)} {p p₁ p₂ : I} {q q₁ q₂ : ℝ}
  {ξ ξ₁ ξ₂ : Set (Sym2 V)} {A B : Set (Set (Sym2 V))}

/-! ## Definition -/

/-- The endpoints of the edges in `E`. -/
def endpoints (E : Finset (Sym2 V)) : Set V := {x | ∃ e ∈ E, x ∈ e}

theorem endpoints_finite (E : Finset (Sym2 V)) : (endpoints E).Finite := by
  classical
  refine (E.biUnion Sym2.toFinset).finite_toSet.subset fun x ⟨e, he, hx⟩ ↦ ?_
  simpa using ⟨e, he, hx⟩

variable (G) in
/-- The weight `p ^ |s| (1 - p) ^ |E \ s| q ^ k` of the configuration which is `s ⊆ E` on `E` and
agrees with `ξ` off `E`. -/
noncomputable def clusterWeight (E : Finset (Sym2 V)) (p : I) (q : ℝ) (ξ : Set (Sym2 V))
    (s : Finset (Sym2 V)) : ℝ :=
  traceWeight E s p * q ^ clusterCount G (endpoints E) (merge E s ξ)

variable (G) in
/-- The partition function of the random-cluster model. -/
noncomputable def partitionFunction (E : Finset (Sym2 V)) (p : I) (q : ℝ) (ξ : Set (Sym2 V)) : ℝ :=
  ∑ s ∈ E.powerset, clusterWeight G E p q ξ s

variable (G) in
/-- The random-cluster measure on the finite set `E` of edges with parameters `p` and `q` and
boundary condition `ξ`. -/
noncomputable def randomCluster (E : Finset (Sym2 V)) (p : I) (q : ℝ) (ξ : Set (Sym2 V)) :
    Measure (Set (Sym2 V)) :=
  ∑ s ∈ E.powerset, ENNReal.ofReal (clusterWeight G E p q ξ s / partitionFunction G E p q ξ) •
    dirac (merge E s ξ)

theorem clusterWeight_nonneg (hq : 0 < q) (s : Finset (Sym2 V)) : 0 ≤ clusterWeight G E p q ξ s :=
  mul_nonneg (traceWeight_nonneg E s p.2) (pow_nonneg hq.le _)

theorem partitionFunction_pos (hq : 0 < q) : 0 < partitionFunction G E p q ξ := by
  refine (Finset.sum_nonneg fun s _ ↦ clusterWeight_nonneg hq s).lt_of_ne' fun h ↦ ?_
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ clusterWeight_nonneg hq s).1 h
  have h₂ := sum_traceWeight E (p : ℝ)
  rw [Finset.sum_eq_zero fun s hs ↦ (mul_eq_zero.1 (h₁ s hs)).resolve_right
    (pow_pos hq _).ne'] at h₂
  exact zero_ne_one h₂

/-- Opening an edge in `E`. -/
theorem merge_insert [DecidableEq (Sym2 V)] {e : Sym2 V} (he : e ∈ E) (s : Finset (Sym2 V)) :
    merge E (insert e s : Finset (Sym2 V)) ξ = insert e (merge E s ξ) := by
  ext a
  by_cases ha : a = e
  · simp [merge, ha, he]
  · simp [merge, ha]

open Classical in
/-- The change of the weight of a configuration if a closed edge `e ∈ E` is opened. -/
theorem mul_clusterWeight_eq_insert [DecidableEq (Sym2 V)] {e : Sym2 V} (he : e ∈ E)
    {s : Finset (Sym2 V)} (hes : e ∉ s) :
    p * clusterWeight G E p q ξ s =
      (1 - p) * q ^ (if JoinsClusters G (merge E s ξ) e then 1 else 0) *
        clusterWeight G E p q ξ (insert e s) := by
  have h : p * traceWeight E s p = (1 - p) * traceWeight E (insert e s) p := by
    rw [traceWeight, traceWeight, ← Finset.mul_prod_erase E _ he, ← Finset.mul_prod_erase E _ he,
      ite_eq_right hes, ite_eq_left (Finset.mem_insert_self e s), mul_left_comm]
    congr 2
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    simp [Finset.ne_of_mem_erase ha]
  rw [clusterWeight, clusterWeight, merge_insert he, ← mul_assoc, h, clusterCount_eq_insert_add
    (endpoints_finite E) (fun x hx ↦ ⟨e, he, hx⟩) (merge E s ξ), pow_add]
  ring

/-- The configurations on `E` which, with `ξ` off `E`, lie in `A`. -/
def boundaryEvent (E : Finset (Sym2 V)) (ξ : Set (Sym2 V)) (A : Set (Set (Sym2 V))) :
    Set (Finset (Sym2 V)) := {s | merge E s ξ ∈ A}

/-- The probability of an event under the random-cluster measure. -/
theorem measureReal_randomCluster (hq : 0 < q) (hA : MeasurableSet A) :
    (randomCluster G E p q ξ).real A =
      (∑ s ∈ E.powerset, (boundaryEvent E ξ A).indicator (clusterWeight G E p q ξ) s) /
        partitionFunction G E p q ξ := by
  classical
  have h₀ (s : Finset (Sym2 V)) :
      0 ≤ clusterWeight G E p q ξ s / partitionFunction G E p q ξ :=
    div_nonneg (clusterWeight_nonneg hq s) (partitionFunction_pos hq).le
  rw [measureReal_def, randomCluster, finsetSum_apply, ENNReal.toReal_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (h₀ s)]
    by_cases hs : merge E s ξ ∈ A <;> simp [Set.indicator, boundaryEvent, hs]
  · intro s _
    rw [Measure.smul_apply, dirac_apply' _ hA, smul_eq_mul]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hs : merge E s ξ ∈ A <;> simp [Set.indicator, hs]

theorem isProbabilityMeasure_randomCluster (hq : 0 < q) :
    IsProbabilityMeasure (randomCluster G E p q ξ) := by
  have h := measureReal_randomCluster (G := G) (E := E) (p := p) (ξ := ξ) hq MeasurableSet.univ
  have hu : boundaryEvent E ξ Set.univ = Set.univ := rfl
  rw [hu, Finset.sum_congr rfl fun s _ ↦ Set.indicator_of_mem (Set.mem_univ s) _,
    ← partitionFunction, div_self (partitionFunction_pos hq).ne'] at h
  exact ⟨by rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h⟩

/-- The random-cluster measure only depends on the boundary condition off `E`. -/
theorem randomCluster_congr (h : ∀ e ∉ E, e ∈ ξ₁ ↔ e ∈ ξ₂) :
    randomCluster G E p q ξ₁ = randomCluster G E p q ξ₂ := by
  have (s : Finset (Sym2 V)) : merge E s ξ₁ = merge E s ξ₂ := by
    ext e
    by_cases he : e ∈ E <;> simp [merge, he, h]
  simp only [randomCluster, partitionFunction, clusterWeight, this]

/-- For `q = 1` the edges in `E` are open independently with probability `p`. -/
theorem measureReal_randomCluster_one (hE : ↑E ⊆ G.edgeSet) (hA : MeasurableSet A) (p : I)
    (ξ : Set (Sym2 V)) :
    (randomCluster G E p 1 ξ).real A = setBer(G.edgeSet, p).real {ω | merge E ω ξ ∈ A} := by
  classical
  have hd : DependsOn (coordEvent {ω | merge E ω ξ ∈ A}) E :=
    dependsOn_coordEvent_iff.2 fun ω ω' h ↦ by
      have : merge E ω ξ = merge E ω' ξ := by
        ext e
        by_cases he : e ∈ E
        · simpa [merge, he] using h e he
        · simp [merge, he]
      simp only [Set.mem_ofPred_eq, this]
  rw [measureReal_randomCluster one_pos hA, measureReal_eq_localPoly hd hE, localPoly,
    Finset.sum_filter]
  have h₁ (s : Finset (Sym2 V)) : clusterWeight G E p 1 ξ s = traceWeight E s p := by
    simp [clusterWeight]
  have h₂ : partitionFunction G E p 1 ξ = 1 := by
    simp only [partitionFunction, h₁, sum_traceWeight]
  rw [h₂, div_one]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : merge E s ξ ∈ A <;> simp [Set.indicator, boundaryEvent, hs, h₁]

/-! ## Comparison and positive association -/

section Compare

variable [DecidableEq (Sym2 V)] {s t : Finset (Sym2 V)}

private theorem traceWeight_mul_le (hs : s ⊆ E) {a b : ℝ} (ha : 0 ≤ a) (_ : 0 ≤ b)
    (h : p₁ * (1 - p₂) * a ≤ (1 - p₁) * p₂ * b) :
    traceWeight E s p₁ * traceWeight E t p₂ * a ^ (s \ t).card ≤
      traceWeight E (s ∩ t) p₁ * traceWeight E (s ∪ t) p₂ * b ^ (s \ t).card := by
  have hprod (c : ℝ) : c ^ (s \ t).card = ∏ e ∈ E, if e ∈ s \ t then c else 1 := by
    rw [Finset.prod_ite_mem, Finset.prod_const,
      Finset.inter_eq_right.2 (Finset.sdiff_subset.trans hs)]
  have h₁ := p₁.2
  have h₂ := p₂.2
  have h₁' : (0 : ℝ) ≤ 1 - p₁ := sub_nonneg.2 h₁.2
  have h₂' : (0 : ℝ) ≤ 1 - p₂ := sub_nonneg.2 h₂.2
  simp only [traceWeight, hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ ↦ ?_) fun e _ ↦ ?_
  · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;>
      first | assumption | exact zero_le_one | exact h₁.1 | exact h₂.1
  · by_cases hs : e ∈ s <;> by_cases ht : e ∈ t <;> simp [hs, ht]
    linarith

/-- The numbers of clusters for four configurations as in Holley's condition. -/
private theorem exists_clusterCount_eq (hs : s ⊆ E) (hξ : ξ₁ ⊆ ξ₂) :
    ∃ m n : ℕ, m ≤ n ∧ n ≤ (s \ t).card ∧
      clusterCount G (endpoints E) (merge E t ξ₂) =
        clusterCount G (endpoints E) (merge E (s ∪ t : Finset (Sym2 V)) ξ₂) + m ∧
      clusterCount G (endpoints E) (merge E (s ∩ t : Finset (Sym2 V)) ξ₁) =
        clusterCount G (endpoints E) (merge E s ξ₁) + n := by
  have hD : ∀ e ∈ s \ t, ∀ x ∈ e, x ∈ endpoints E :=
    fun e he x hx ↦ ⟨e, hs (Finset.mem_sdiff.1 he).1, hx⟩
  have h₁ : merge E s ξ₁ = merge E (s ∩ t : Finset (Sym2 V)) ξ₁ ∪ (s \ t : Finset (Sym2 V)) := by
    ext e
    by_cases he : e ∈ E <;> by_cases h : e ∈ s <;> by_cases h' : e ∈ t <;> simp [merge, he, h, h']
    exact absurd (hs h) he
  have h₂ : merge E (s ∪ t : Finset (Sym2 V)) ξ₂ = merge E t ξ₂ ∪ (s \ t : Finset (Sym2 V)) := by
    ext e
    by_cases he : e ∈ E <;> by_cases h : e ∈ s <;> by_cases h' : e ∈ t <;> simp [merge, he, h, h']
    exact absurd (hs h) he
  have h₃ : merge E (s ∩ t : Finset (Sym2 V)) ξ₁ ⊆ merge E t ξ₂ := by
    intro e
    by_cases he : e ∈ E <;> simp only [merge, he, Set.mem_ofPred_eq, true_and, not_true_eq_false,
      false_and, or_false, not_false_eq_true, false_or]
    · exact fun h ↦ (Finset.mem_inter.1 h).2
    · exact fun h ↦ hξ h
  have hΛ := endpoints_finite E
  have k₁ := clusterCount_union_le (G := G) hΛ hD (merge E t ξ₂)
  have k₂ := clusterCount_le_union_add (G := G) hΛ hD (merge E (s ∩ t : Finset (Sym2 V)) ξ₁)
  have k₃ := clusterCount_union_le (G := G) hΛ hD (merge E (s ∩ t : Finset (Sym2 V)) ξ₁)
  have k₄ := clusterCount_add_union_le (G := G) hΛ hD h₃
  rw [← h₁] at k₂ k₃ k₄
  rw [← h₂] at k₁ k₄
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le k₁
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le k₃
  exact ⟨m, n, by omega, by omega, hm, hn⟩

/-- Holley's condition if `p` increases, `q` decreases, and the boundary condition increases. -/
private theorem clusterWeight_mul_le (hs : s ⊆ E) (hp : p₁ ≤ p₂) (hq₂ : 0 < q₂) (hq : q₂ ≤ q₁)
    (hq₁ : 1 ≤ q₁) (hξ : ξ₁ ⊆ ξ₂) :
    clusterWeight G E p₁ q₁ ξ₁ s * clusterWeight G E p₂ q₂ ξ₂ t ≤
      clusterWeight G E p₁ q₁ ξ₁ (s ∩ t) * clusterWeight G E p₂ q₂ ξ₂ (s ∪ t) := by
  obtain ⟨m, n, hmn, -, hm, hn⟩ := exists_clusterCount_eq (G := G) (t := t) hs hξ
  have hp' : (p₁ : ℝ) ≤ p₂ := hp
  have h₁ := traceWeight_mul_le (t := t) (p₁ := p₁) (p₂ := p₂) hs zero_le_one zero_le_one
    (by linarith)
  simp only [one_pow, mul_one] at h₁
  have h₂ : q₂ ^ m ≤ q₁ ^ n := (pow_le_pow_left₀ hq₂.le hq m).trans (pow_le_pow_right₀ hq₁ hmn)
  have hq₁' : 0 < q₁ := one_pos.trans_le hq₁
  simp only [clusterWeight, hm, hn, pow_add]
  calc _ = traceWeight E s p₁ * traceWeight E t p₂ *
        (q₁ ^ clusterCount G (endpoints E) (merge E s ξ₁) *
          q₂ ^ clusterCount G (endpoints E) (merge E (s ∪ t : Finset (Sym2 V)) ξ₂) * q₂ ^ m) := by
        ring
    _ ≤ traceWeight E (s ∩ t) p₁ * traceWeight E (s ∪ t) p₂ *
        (q₁ ^ clusterCount G (endpoints E) (merge E s ξ₁) *
          q₂ ^ clusterCount G (endpoints E) (merge E (s ∪ t : Finset (Sym2 V)) ξ₂) * q₁ ^ n) := by
        gcongr
        exact mul_nonneg (traceWeight_nonneg _ _ p₁.2) (traceWeight_nonneg _ _ p₂.2)
    _ = _ := by ring

/-- Holley's condition if `q` and `p / (q (1 - p))` increase. -/
private theorem clusterWeight_mul_le' (hs : s ⊆ E) (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : 1 ≤ q₂)
    (hp : p₁ * (1 - p₂) * q₂ ≤ (1 - p₁) * p₂ * q₁) (hξ : ξ₁ ⊆ ξ₂) :
    clusterWeight G E p₁ q₁ ξ₁ s * clusterWeight G E p₂ q₂ ξ₂ t ≤
      clusterWeight G E p₁ q₁ ξ₁ (s ∩ t) * clusterWeight G E p₂ q₂ ξ₂ (s ∪ t) := by
  obtain ⟨m, n, hmn, hnd, hm, hn⟩ := exists_clusterCount_eq (G := G) (t := t) hs hξ
  have hq₂' : 0 < q₂ := one_pos.trans_le hq₂
  have h₁ := traceWeight_mul_le (t := t) (p₁ := p₁) (p₂ := p₂) hs hq₂'.le hq₁.le hp
  set d := (s \ t).card
  have h₂ : q₂ ^ m * q₁ ^ d ≤ q₁ ^ n * q₂ ^ d := by
    calc q₂ ^ m * q₁ ^ d = q₁ ^ n * (q₂ ^ m * q₁ ^ (d - n)) := by
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hnd]
      _ ≤ q₁ ^ n * (q₂ ^ m * q₂ ^ (d - m)) := by
          gcongr
          exact (pow_le_pow_left₀ hq₁.le hq _).trans (pow_le_pow_right₀ hq₂ (by omega))
      _ = q₁ ^ n * q₂ ^ d := by rw [← pow_add, Nat.add_sub_cancel' (hmn.trans hnd)]
  have hc : 0 < q₂ ^ d * q₁ ^ d := by positivity
  refine le_of_mul_le_mul_right ?_ hc
  simp only [clusterWeight, hm, hn, pow_add]
  calc _ = (traceWeight E s p₁ * traceWeight E t p₂ * q₂ ^ d) *
        (q₁ ^ clusterCount G (endpoints E) (merge E s ξ₁) *
          q₂ ^ clusterCount G (endpoints E) (merge E (s ∪ t : Finset (Sym2 V)) ξ₂) *
            (q₂ ^ m * q₁ ^ d)) := by ring
    _ ≤ (traceWeight E (s ∩ t) p₁ * traceWeight E (s ∪ t) p₂ * q₁ ^ d) *
        (q₁ ^ clusterCount G (endpoints E) (merge E s ξ₁) *
          q₂ ^ clusterCount G (endpoints E) (merge E (s ∪ t : Finset (Sym2 V)) ξ₂) *
            (q₁ ^ n * q₂ ^ d)) := by
        refine mul_le_mul h₁ ?_ (by positivity) (mul_nonneg (mul_nonneg
          (traceWeight_nonneg _ _ p₁.2) (traceWeight_nonneg _ _ p₂.2)) (by positivity))
        gcongr
    _ = _ := by ring

/-- **The FKG lattice condition** for the weights of the random-cluster model with `q ≥ 1`. -/
theorem clusterWeight_mul_le_inter_union {p : I} {ξ : Set (Sym2 V)} (hq : 1 ≤ q) (hs : s ⊆ E)
    (t : Finset (Sym2 V)) : clusterWeight G E p q ξ s * clusterWeight G E p q ξ t ≤
      clusterWeight G E p q ξ (s ∩ t) * clusterWeight G E p q ξ (s ∪ t) :=
  clusterWeight_mul_le hs le_rfl (one_pos.trans_le hq) le_rfl hq subset_rfl

end Compare

private theorem merge_mono (hξ : ξ₁ ⊆ ξ₂) {ω₁ ω₂ : Set (Sym2 V)} (hω : ω₁ ⊆ ω₂) :
    merge E ω₁ ξ₁ ⊆ merge E ω₂ ξ₂ :=
  fun _ ↦ Or.imp (And.imp_right (@hω _)) (And.imp_right (@hξ _))

private theorem le_of_holley [DecidableEq (Sym2 V)] (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hξ : ξ₁ ⊆ ξ₂)
    (h : ∀ s ⊆ E, ∀ t ⊆ E, clusterWeight G E p₁ q₁ ξ₁ s * clusterWeight G E p₂ q₂ ξ₂ t ≤
      clusterWeight G E p₁ q₁ ξ₁ (s ∩ t) * clusterWeight G E p₂ q₂ ξ₂ (s ∪ t))
    (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (randomCluster G E p₁ q₁ ξ₁).real A ≤ (randomCluster G E p₂ q₂ ξ₂).real A := by
  rw [measureReal_randomCluster hq₁ hAm, measureReal_randomCluster hq₂ hAm,
    div_le_div_iff₀ (partitionFunction_pos hq₁) (partitionFunction_pos hq₂),
    mul_comm (Finset.sum _ _) (partitionFunction G E p₁ q₁ ξ₁)]
  refine sum_mul_sum_le_of_holley (clusterWeight_nonneg hq₁) (clusterWeight_nonneg hq₂) h
    fun s _ t _ hs ↦ hA (merge_mono hξ ?_) hs
  exact_mod_cast Finset.subset_union_left

/-- **Comparison of random-cluster measures.** The probability of an increasing event increases if
`p` increases, `q` decreases and the boundary condition increases. Only the larger value of `q` is
assumed to be at least `1`. -/
theorem randomCluster_le_of_le (hp : p₁ ≤ p₂) (hq₂ : 0 < q₂) (hq : q₂ ≤ q₁) (hq₁ : 1 ≤ q₁)
    (hξ : ξ₁ ⊆ ξ₂) (hAm : MeasurableSet A) (hA : IsUpperSet A) :
    (randomCluster G E p₁ q₁ ξ₁).real A ≤ (randomCluster G E p₂ q₂ ξ₂).real A := by
  classical
  exact le_of_holley (one_pos.trans_le hq₁) hq₂ hξ
    (fun s hs t _ ↦ clusterWeight_mul_le hs hp hq₂ hq hq₁ hξ) hAm hA

/-- **Comparison of random-cluster measures.** The probability of an increasing event increases if
`q` and `p / (q (1 - p))` increase, here without division. -/
theorem randomCluster_le_of_odds_le (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (hq₂ : 1 ≤ q₂)
    (hp : p₁ * (1 - p₂) * q₂ ≤ (1 - p₁) * p₂ * q₁) (hξ : ξ₁ ⊆ ξ₂) (hAm : MeasurableSet A)
    (hA : IsUpperSet A) :
    (randomCluster G E p₁ q₁ ξ₁).real A ≤ (randomCluster G E p₂ q₂ ξ₂).real A := by
  classical
  exact le_of_holley hq₁ (one_pos.trans_le hq₂) hξ
    (fun s hs t _ ↦ clusterWeight_mul_le' hs hq₁ hq hq₂ hp hξ) hAm hA

/-- **Positive association of random-cluster measures** for `q ≥ 1` (Fortuin–Kasteleyn–Ginibre). -/
theorem randomCluster_fkg (hq : 1 ≤ q) (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (randomCluster G E p q ξ).real A * (randomCluster G E p q ξ).real B ≤
      (randomCluster G E p q ξ).real (A ∩ B) := by
  classical
  have hq₀ : 0 < q := one_pos.trans_le hq
  have hZ := partitionFunction_pos (G := G) (E := E) (p := p) (ξ := ξ) hq₀
  have hup {C : Set (Set (Sym2 V))} (hC : IsUpperSet C) : IsUpperSet (boundaryEvent E ξ C) :=
    fun s t hst ↦ hC (merge_mono subset_rfl (Finset.coe_subset.2 hst))
  have h := sum_mul_sum_le_of_fkg (E := E) (clusterWeight_nonneg (G := G) (E := E) (p := p)
    (ξ := ξ) hq₀) (fun s hs t _ ↦ clusterWeight_mul_le_inter_union hq hs t)
    (hup hA) (hup hB)
  rw [measureReal_randomCluster hq₀ hAm, measureReal_randomCluster hq₀ hBm,
    measureReal_randomCluster hq₀ (hAm.inter hBm), div_mul_div_comm, div_le_div_iff₀
    (mul_pos hZ hZ) hZ]
  calc _ ≤ (partitionFunction G E p q ξ * ∑ s ∈ E.powerset, (boundaryEvent E ξ A ∩
        boundaryEvent E ξ B).indicator (clusterWeight G E p q ξ) s) * partitionFunction G E p q ξ :=
        mul_le_mul_of_nonneg_right h hZ.le
    _ = _ := by rw [mul_right_comm, mul_comm]; rfl

end TruthMines.Core.Probability.StatMech
