module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Convergence

/-!
# Decay of truncated correlations for polymer systems

Consider a polymer system with incompatibility graph `G` which satisfies Dobrushin's condition, and
let `Z Λ` be its partition function in `Λ`. For nonnegative weights, `Z (Λ \ A) / Z Λ` is the
probability that no polymer in `A` is present.

* `connected_of_polymerClusterWeight_ne_zero`: the incompatibility graph of a cluster with nonzero
  weight is connected. So the distance in `G` between two of its polymers is less than its length
  (`dist_add_one_le_of_polymerClusterWeight_ne_zero`).
* `DobrushinCondition.exists_exp_mul_eq`: the quotient of `Z Λ Z (Λ \ (A ∪ B))` and
  `Z (Λ \ A) Z (Λ \ B)` is `exp S`, where `S` is the sum over the clusters in `Λ` which meet `A` and
  `B`. If the weights are at most `θ` times weights with Dobrushin's condition, then `|S|` decays
  like `θ ^ dist(A, B)`, uniformly in `Λ`.

Reference: S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
Press, 2017, Chapter 5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset
open scoped Nat

variable {P ι : Type*} {G : SimpleGraph P} {w w' : P → ℂ} {μ : P → ℝ}

theorem connected_of_polymerClusterWeight_ne_zero {c : Σ n, Fin n → P}
    (h : polymerClusterWeight G w c ≠ 0) :
    (incompatibilityGraph G c.2).Connected := by
  refine connected_of_ursell_ne_zero fun h₀ ↦ h ?_
  simp [polymerClusterWeight, h₀]

/-- A path in the incompatibility graph of a family of polymers gives a path in `G` which is not
longer. -/
theorem exists_walk_length_le {s : ι → P} {i j : ι} (p : (incompatibilityGraph G s).Walk i j) :
    ∃ q : G.Walk (s i) (s j), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons i j k h p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases h.2 with h | h
    · exact ⟨q.copy h.symm rfl, by simpa using hq.trans (Nat.le_succ _)⟩
    · exact ⟨.cons h q, by simpa using hq⟩

/-- The distance between two polymers of a cluster with nonzero weight is less than the length of
the cluster. -/
theorem dist_add_one_le_of_polymerClusterWeight_ne_zero {c : Σ n, Fin n → P}
    (h : polymerClusterWeight G w c ≠ 0) (i j : Fin c.1) :
    G.Reachable (c.2 i) (c.2 j) ∧ G.dist (c.2 i) (c.2 j) + 1 ≤ c.1 := by
  obtain ⟨p, hp⟩ := (connected_of_polymerClusterWeight_ne_zero h).exists_isPath i j
  obtain ⟨q, hq⟩ := exists_walk_length_le p
  have h₁ := hp.length_lt
  rw [Fintype.card_fin] at h₁
  exact ⟨⟨q⟩, by have := SimpleGraph.dist_le q; omega⟩

/-- A cluster with nonzero weight which meets `Λ` and its complement contains a polymer outside `Λ`
which has a neighbour in `Λ`. -/
theorem exists_adj_of_polymerClusterWeight_ne_zero {c : Σ n, Fin n → P}
    (h : polymerClusterWeight G w c ≠ 0)
    {Λ : Set P} {i j : Fin c.1} (hi : c.2 i ∈ Λ) (hj : c.2 j ∉ Λ) :
    ∃ k, c.2 k ∉ Λ ∧ ∃ x ∈ Λ, G.Adj x (c.2 k) := by
  obtain ⟨p⟩ := (connected_of_polymerClusterWeight_ne_zero h).preconnected i j
  obtain ⟨d, -, h₁, h₂⟩ := p.exists_boundary_dart (c.2 ⁻¹' Λ) hi hj
  refine ⟨d.snd, h₂, c.2 d.fst, h₁, d.adj.2.resolve_left fun h ↦ h₂ ?_⟩
  exact Set.mem_preimage.2 (h ▸ h₁)

/-- If the weights are at most `θ` times other weights, a cluster of length `n` gains the factor
`θ ^ n`. -/
theorem norm_polymerClusterWeight_le {θ : ℝ} (hw : ∀ x, ‖w x‖ ≤ θ * ‖w' x‖) (c : Σ n, Fin n → P) :
    ‖polymerClusterWeight G w c‖ ≤ θ ^ c.1 * ‖polymerClusterWeight G w' c‖ := by
  have h : ∏ i, ‖w (c.2 i)‖ ≤ θ ^ c.1 * ∏ i, ‖w' (c.2 i)‖ := by
    refine (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hw (c.2 i)).trans_eq ?_
    simp [prod_mul_distrib]
  simp only [polymerClusterWeight, norm_mul, norm_prod]
  calc _ ≤ ‖(ursell (incompatibilityGraph G c.2) : ℂ) / (c.1 ! : ℂ)‖ *
        (θ ^ c.1 * ∏ i, ‖w' (c.2 i)‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

namespace DobrushinCondition

theorem summable_indicator_mem (h : DobrushinCondition G w μ) (x : P) :
    Summable ({c : Σ n, Fin n → P | ∃ i, c.2 i = x}.indicator
      fun c ↦ ‖polymerClusterWeight G w c‖) :=
  summable_subtype_iff_indicator.1 (h.summable_norm_polymerClusterWeight_of_mem x)

theorem tsum_indicator_mem_le (h : DobrushinCondition G w μ) (x : P) :
    ∑' c, {c : Σ n, Fin n → P | ∃ i, c.2 i = x}.indicator (fun c ↦ ‖polymerClusterWeight G w c‖) c ≤
      μ x := by
  rw [← _root_.tsum_subtype]
  exact h.tsum_norm_polymerClusterWeight_le x

open Classical in
/-- **Decay of truncated correlations.** Suppose that the weights `w` are at most `θ ≤ 1` times
weights with Dobrushin's condition, and that points of `A` and `B` in the same component of `G` have
distance at least `m`. Then `Z Λ Z (Λ \ (A ∪ B)) = exp S Z (Λ \ A) Z (Λ \ B)` with
`|S| ≤ θ ^ (m + 1) ∑ x ∈ A, μ x`. The bound does not depend on `Λ`. -/
theorem exists_exp_mul_eq (h : DobrushinCondition G w' μ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hw : ∀ x, ‖w x‖ ≤ θ * ‖w' x‖) (Λ A B : Finset P) {m : ℕ}
    (hm : ∀ x ∈ A, ∀ y ∈ B, G.Reachable x y → m ≤ G.dist x y) :
    ∃ S : ℂ, ‖S‖ ≤ θ ^ (m + 1) * ∑ x ∈ A, μ x ∧
      polymerPartition G Λ w * polymerPartition G (Λ \ (A ∪ B)) w =
        Complex.exp S * (polymerPartition G (Λ \ A) w * polymerPartition G (Λ \ B) w) := by
  have h' : DobrushinCondition G w μ := h.mono fun x ↦
    (hw x).trans (mul_le_of_le_one_left (norm_nonneg _) hθ₁)
  let F (Λ : Finset P) := (clustersIn (Λ : Set P)).indicator (polymerClusterWeight G w)
  have hF (Λ : Finset P) : Summable (F Λ) := h'.summable_indicator Λ
  have hexp (Λ : Finset P) : Complex.exp (∑' c, F Λ c) = polymerPartition G Λ w := by
    rw [← h'.exp_tsum_polymerClusterWeight Λ, _root_.tsum_subtype]
  have hs := ((hF Λ).add (hF (Λ \ (A ∪ B)))).sub ((hF (Λ \ A)).add (hF (Λ \ B)))
  refine ⟨∑' c, (F Λ c + F (Λ \ (A ∪ B)) c - (F (Λ \ A) c + F (Λ \ B) c)), ?_, ?_⟩
  · have hg : Summable fun c ↦ θ ^ (m + 1) * ∑ x ∈ A,
        {c : Σ n, Fin n → P | ∃ i, c.2 i = x}.indicator (fun c ↦ ‖polymerClusterWeight G w' c‖) c :=
      (summable_sum fun x _ ↦ h.summable_indicator_mem x).mul_left _
    refine (tsum_of_norm_bounded hg.hasSum fun c ↦ ?_).trans ?_
    · have hnn (x : P) : 0 ≤ {c : Σ n, Fin n → P | ∃ i, c.2 i = x}.indicator
          (fun c ↦ ‖polymerClusterWeight G w' c‖) c :=
        Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) c
      have hrhs := mul_nonneg (pow_nonneg hθ₀ (m + 1)) (sum_nonneg fun x (_ : x ∈ A) ↦ hnn x)
      by_cases h₀ : polymerClusterWeight G w c = 0
      · simpa [F, Set.indicator_apply, h₀] using hrhs
      have hsub (A : Finset P) : c ∈ clustersIn ((Λ \ A : Finset P) : Set P) ↔
          c ∈ clustersIn (Λ : Set P) ∧ ∀ i, c.2 i ∉ A := by
        simp [clustersIn, forall_and]
      by_cases hA : ∃ i, c.2 i ∈ A
      · by_cases hB : ∃ j, c.2 j ∈ B
        · obtain ⟨i, hi⟩ := hA
          obtain ⟨j, hj⟩ := hB
          have h₁ : F Λ c + F (Λ \ (A ∪ B)) c - (F (Λ \ A) c + F (Λ \ B) c) = F Λ c := by
            have h₂ : c ∉ clustersIn ((Λ \ (A ∪ B) : Finset P) : Set P) := fun h ↦
              ((hsub _).1 h).2 i (mem_union_left _ hi)
            have h₃ : c ∉ clustersIn ((Λ \ A : Finset P) : Set P) := fun h ↦ ((hsub _).1 h).2 i hi
            have h₄ : c ∉ clustersIn ((Λ \ B : Finset P) : Set P) := fun h ↦ ((hsub _).1 h).2 j hj
            simp only [F, Set.indicator_of_notMem h₂, Set.indicator_of_notMem h₃,
              Set.indicator_of_notMem h₄, add_zero, sub_zero]
          obtain ⟨hr, hd⟩ := dist_add_one_le_of_polymerClusterWeight_ne_zero h₀ i j
          have h₅ : m + 1 ≤ c.1 := (Nat.succ_le_succ (hm _ hi _ hj hr)).trans hd
          rw [h₁]
          calc ‖F Λ c‖ ≤ ‖polymerClusterWeight G w c‖ := norm_indicator_le_norm_self _ _
            _ ≤ θ ^ c.1 * ‖polymerClusterWeight G w' c‖ := norm_polymerClusterWeight_le hw c
            _ ≤ θ ^ (m + 1) * ‖polymerClusterWeight G w' c‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ₀ hθ₁ h₅) (norm_nonneg _)
            _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ₀ _)
              refine le_trans (le_of_eq ?_) (single_le_sum (fun x _ ↦ hnn x) hi)
              exact (Set.indicator_of_mem (s := {c' : Σ n, Fin n → P | ∃ k, c'.2 k = c.2 i})
                ⟨i, rfl⟩ fun c ↦ ‖polymerClusterWeight G w' c‖).symm
        · push Not at hB
          have h₁ : F (Λ \ B) c = F Λ c := by
            simp only [F, Set.indicator_apply, hsub, hB, not_false_eq_true, implies_true, and_true]
          have h₂ : F (Λ \ (A ∪ B)) c = F (Λ \ A) c := by
            simp only [F, Set.indicator_apply, hsub, mem_union, hB, or_false]
          simpa [h₁, h₂, add_comm] using hrhs
      · push Not at hA
        have h₁ : F (Λ \ A) c = F Λ c := by
          simp only [F, Set.indicator_apply, hsub, hA, not_false_eq_true, implies_true, and_true]
        have h₂ : F (Λ \ (A ∪ B)) c = F (Λ \ B) c := by
          simp only [F, Set.indicator_apply, hsub, mem_union, hA, false_or]
        simpa [h₁, h₂] using hrhs
    · rw [tsum_mul_left, Summable.tsum_finsetSum fun x _ ↦ h.summable_indicator_mem x]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ h.tsum_indicator_mem_le x)
        (pow_nonneg hθ₀ _)
  · rw [((hF Λ).add (hF (Λ \ (A ∪ B)))).tsum_sub ((hF (Λ \ A)).add (hF (Λ \ B))),
      (hF Λ).tsum_add (hF (Λ \ (A ∪ B))), (hF (Λ \ A)).tsum_add (hF (Λ \ B)), Complex.exp_sub,
      Complex.exp_add, Complex.exp_add, hexp, hexp, hexp, hexp, div_mul_cancel₀]
    exact mul_ne_zero (h'.partition_ne_zero _) (h'.partition_ne_zero _)

end DobrushinCondition

end TruthMines.Core.Probability.StatMech
