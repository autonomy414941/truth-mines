module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import TruthMines.Core.Probability.StatMech.DecisionTree
public import TruthMines.Core.Probability.StatMech.RandomCluster.FiniteVolume

/-!
# The derivative in `p` of random-cluster probabilities, and decision trees

Let `φ_p` be the random-cluster measure on a finite set `E` of edges with parameters `p ∈ (0, 1)`
and `q > 0` and any boundary condition. For every event `A`

`d/dp φ_p(A) = (1 / (p (1 - p))) ∑ e ∈ E, Cov(1_A, 1[e is open])`

(`hasDerivAt_measureReal_randomCluster`). The probabilities are written as weighted means over the
subsets of `E` (`measureReal_randomCluster_eq_weightedMean`). For `q ≥ 1` the weights satisfy the
FKG lattice condition. So the covariances are nonnegative for increasing `A` (`edgeCov_nonneg`), and
the OSSS inequality holds: if a decision tree determines whether `A` occurs, then
`φ_p(A) (1 - φ_p(A))` is at most the sum over `e` of the probability that the tree reads `e` times
the covariance of `A` and `e` (`measureReal_mul_one_sub_le`).

References: G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Theorem 3.12; H. Duminil-Copin,
A. Raoufi and V. Tassion, *Ann. of Math.* 189 (2019) 75–99, Theorem 1.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory unitInterval

/-! ## The derivative of a weighted mean -/

section WeightedMean

variable {ι : Type*} [DecidableEq ι] {E : Finset ι} {c g : Finset ι → ℝ} {t : ℝ}

private theorem traceScore_eq (E s : Finset ι) (h0 : 0 < t) (h1 : t < 1) :
    traceScore E s t = (∑ e ∈ E, coordIndicator e s - t * E.card) / (t * (1 - t)) := by
  have h1' : 1 - t ≠ 0 := by linarith
  have hE : t * (E.card : ℝ) = ∑ _e ∈ E, t := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hE, ← Finset.sum_sub_distrib, Finset.sum_div, traceScore]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ s
  · simp only [he, ite_true, coordIndicator]
    field_simp
  · simp only [he, ite_false, coordIndicator]
    field_simp
    ring

/-- The derivative in `t` of the mean of `g`, for weights which are products of the Bernoulli weight
with parameter `t` and a factor which does not depend on `t`. -/
theorem hasDerivAt_weightedMean (hc : ∀ s, 0 < c s) (g : Finset ι → ℝ) (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun t ↦ weightedMean E (fun s ↦ traceWeight E s t * c s) g)
      ((∑ e ∈ E, weightedCov E (fun s ↦ traceWeight E s t * c s) g (coordIndicator e)) /
        (t * (1 - t))) t := by
  set w : Finset ι → ℝ := fun s ↦ traceWeight E s t * c s with hw
  set S : Finset ι → ℝ := fun s ↦ ∑ e ∈ E, coordIndicator e s with hS
  have h1' : 0 < 1 - t := by linarith
  have hZ : 0 < ∑ s ∈ E.powerset, w s := by
    refine Finset.sum_pos (fun s _ ↦ mul_pos (Finset.prod_pos fun e _ ↦ ?_) (hc s))
      ⟨∅, Finset.empty_mem_powerset E⟩
    split_ifs
    exacts [h0, h1']
  have hsum (f : Finset ι → ℝ) : HasDerivAt
      (fun t ↦ ∑ s ∈ E.powerset, traceWeight E s t * c s * f s)
      ((∑ s ∈ E.powerset, w s * (f s * S s) - t * E.card * ∑ s ∈ E.powerset, w s * f s) /
        (t * (1 - t))) t := by
    refine (HasDerivAt.fun_sum fun s _ ↦
      ((hasDerivAt_traceWeight E s h0 h1).mul_const (c s)).mul_const (f s)).congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [traceScore_eq E s h0 h1]
    simp only [hw, hS]
    ring
  have hone := hsum fun _ ↦ 1
  simp only [mul_one, one_mul] at hone
  refine ((hsum g).div hone hZ.ne').congr_deriv ?_
  have h₁ : ∑ e ∈ E, weightedCov E w g (coordIndicator e) =
      (∑ s ∈ E.powerset, w s * (g s * S s)) / (∑ s ∈ E.powerset, w s) -
        (∑ s ∈ E.powerset, w s * g s) / (∑ s ∈ E.powerset, w s) *
          ((∑ s ∈ E.powerset, w s * S s) / ∑ s ∈ E.powerset, w s) := by
    simp only [weightedCov, weightedMean, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
    rw [Finset.sum_comm, Finset.sum_comm (s := E)]
    simp only [hS, Finset.mul_sum]
  have h₂ (s : Finset ι) : traceWeight E s t * c s = w s := rfl
  simp only [h₁, h₂]
  have := h0.ne'
  have := h1'.ne'
  have := hZ.ne'
  field_simp
  ring

end WeightedMean

/-! ## Random-cluster measures -/

variable {V : Type*} {G : SimpleGraph V} {E : Finset (Sym2 V)} {p : I} {q : ℝ} {ξ : Set (Sym2 V)}
  {A : Set (Set (Sym2 V))}

/-- The indicator function of the event `A`, as a function of the configuration on `E`. -/
noncomputable def eventIndicator (E : Finset (Sym2 V)) (ξ : Set (Sym2 V)) (A : Set (Set (Sym2 V))) :
    Finset (Sym2 V) → ℝ := (boundaryEvent E ξ A).indicator 1

theorem eventIndicator_mem_Icc (s : Finset (Sym2 V)) :
    eventIndicator E ξ A s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : s ∈ boundaryEvent E ξ A <;> simp [eventIndicator, h]

theorem monotone_eventIndicator (hA : IsUpperSet A) : Monotone (eventIndicator E ξ A) :=
  fun s t hst ↦ by
    by_cases h : s ∈ boundaryEvent E ξ A
    · have : t ∈ boundaryEvent E ξ A := hA
        (fun e he ↦ he.imp (And.imp_right fun h ↦ hst h) id) h
      simp [eventIndicator, h, this]
    · simpa [eventIndicator, h] using (eventIndicator_mem_Icc (E := E) (ξ := ξ) (A := A) t).1

theorem clusterWeight_pos (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < q) (s : Finset (Sym2 V)) :
    0 < clusterWeight G E p q ξ s := by
  refine mul_pos (Finset.prod_pos fun e _ ↦ ?_) (pow_pos hq _)
  split_ifs
  exacts [hp.1, sub_pos.2 hp.2]

/-- Random-cluster probabilities are weighted means. -/
theorem measureReal_randomCluster_eq_weightedMean (hq : 0 < q) (hA : MeasurableSet A) :
    (randomCluster G E p q ξ).real A =
      weightedMean E (clusterWeight G E p q ξ) (eventIndicator E ξ A) := by
  rw [measureReal_randomCluster hq hA, weightedMean, partitionFunction]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s ∈ boundaryEvent E ξ A <;> simp [eventIndicator, h]

variable [DecidableEq (Sym2 V)]

variable (G) in
/-- The covariance of the event `A` and the event that the edge `e ∈ E` is open. -/
noncomputable def edgeCov (E : Finset (Sym2 V)) (p : I) (q : ℝ) (ξ : Set (Sym2 V))
    (A : Set (Set (Sym2 V))) (e : Sym2 V) : ℝ :=
  weightedCov E (clusterWeight G E p q ξ) (eventIndicator E ξ A) (coordIndicator e)

/-- **The derivative of a random-cluster probability** in the parameter `p` is the sum of the
covariances with the edges, divided by `p (1 - p)`. -/
theorem hasDerivAt_measureReal_randomCluster (hq : 0 < q) (hA : MeasurableSet A) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ (randomCluster G E (Set.projIcc 0 1 zero_le_one t) q ξ).real A)
      ((∑ e ∈ E, edgeCov G E (Set.projIcc 0 1 zero_le_one t) q ξ A e) / (t * (1 - t))) t := by
  have hproj {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
      ((Set.projIcc 0 1 zero_le_one x : I) : ℝ) = x := by
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hx)]
  have h := hasDerivAt_weightedMean (E := E)
    (c := fun s ↦ q ^ clusterCount G (endpoints E) (merge E s ξ)) (fun s ↦ pow_pos hq _)
    (eventIndicator E ξ A) ht.1 ht.2
  have hw {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : clusterWeight G E (Set.projIcc 0 1 zero_le_one x)
      q ξ = fun s ↦ traceWeight E s x * q ^ clusterCount G (endpoints E) (merge E s ξ) := by
    funext s
    rw [clusterWeight, hproj hx]
  simp only [edgeCov, hw ht]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  rw [measureReal_randomCluster_eq_weightedMean hq hA, hw hx]

/-- Increasing events and edges are positively correlated. -/
theorem edgeCov_nonneg (hq : 1 ≤ q) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hA : IsUpperSet A)
    (e : Sym2 V) : 0 ≤ edgeCov G E p q ξ A e := by
  have hw := clusterWeight_pos (G := G) (E := E) (ξ := ξ) hp (one_pos.trans_le hq)
  have hZ : 0 < ∑ s ∈ E.powerset, clusterWeight G E p q ξ s :=
    Finset.sum_pos (fun s _ ↦ hw s) ⟨∅, Finset.empty_mem_powerset E⟩
  have h := sum_mul_sum_le_of_holley_of_monotone (E := E) (w₁ := clusterWeight G E p q ξ)
    (w₂ := fun s ↦ clusterWeight G E p q ξ s * coordIndicator e s) (f := eventIndicator E ξ A)
    (fun s ↦ (hw s).le) (fun s ↦ mul_nonneg (hw s).le (coordIndicator_nonneg e s))
    (fun s hs t _ ↦ ?_) (fun s ↦ (eventIndicator_mem_Icc s).1) (monotone_eventIndicator hA)
  · rw [edgeCov, weightedCov, weightedMean, weightedMean, weightedMean, div_mul_div_comm,
      sub_nonneg,
      div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    have h' := mul_le_mul_of_nonneg_right h hZ.le
    refine h'.trans_eq ?_
    rw [mul_comm (∑ s ∈ E.powerset, clusterWeight G E p q ξ s), mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  · calc _ = clusterWeight G E p q ξ s * clusterWeight G E p q ξ t * coordIndicator e t := by ring
      _ ≤ clusterWeight G E p q ξ (s ∩ t) * clusterWeight G E p q ξ (s ∪ t) *
          coordIndicator e (s ∪ t) :=
        mul_le_mul (clusterWeight_mul_le_inter_union hq hs t)
          (monotone_coordIndicator e Finset.subset_union_right) (coordIndicator_nonneg e t)
          (mul_nonneg (hw _).le (hw _).le)
      _ = _ := by ring

/-- **The OSSS inequality for random-cluster measures** with `q ≥ 1`: if the decision tree `T`
determines whether the increasing event `A` occurs, then the variance of the indicator function of
`A` is at most the sum over the edges `e` of the probability that `T` reads `e` times the covariance
of `A` and `e`. -/
theorem measureReal_mul_one_sub_le (hq : 1 ≤ q) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hAm : MeasurableSet A) (hA : IsUpperSet A) {T : DecisionTree (Sym2 V)} (hT : T.IsReduced E ∅)
    (hTA : T.Determines E (eventIndicator E ξ A)) :
    (randomCluster G E p q ξ).real A * (1 - (randomCluster G E p q ξ).real A) ≤
      ∑ e ∈ E, weightedMean E (clusterWeight G E p q ξ) (fun s ↦ coordIndicator e (T.queries s)) *
        edgeCov G E p q ξ A e := by
  have h := variance_le_sum_queries (clusterWeight_pos (G := G) (ξ := ξ) hp (one_pos.trans_le hq))
    (fun s hs t _ ↦ clusterWeight_mul_le_inter_union hq hs t) hT hTA eventIndicator_mem_Icc
    (monotone_eventIndicator hA)
  refine le_trans (le_of_eq ?_) h
  have hsq : (fun s ↦ eventIndicator E ξ A s * eventIndicator E ξ A s) = eventIndicator E ξ A := by
    funext s
    by_cases h : s ∈ boundaryEvent E ξ A <;> simp [eventIndicator, h]
  rw [weightedCov, hsq, measureReal_randomCluster_eq_weightedMean (one_pos.trans_le hq) hAm]
  ring

end TruthMines.Core.Probability.StatMech
