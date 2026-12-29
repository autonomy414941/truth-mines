module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Logarithm
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Recursion

/-!
# The cluster expansion of Kotecký and Preiss

Consider a polymer system with incompatibility graph `G` and complex weights `w`. A cluster is a
finite sequence `x₁, …, xₙ` of polymers. Its weight is `φ(x₁, …, xₙ) w x₁ ⋯ w xₙ / n!`, where `φ` is
the Ursell function of the incompatibility graph of the sequence (`polymerClusterWeight`). It
vanishes unless this graph is connected.

* `DobrushinCondition.summable_norm_polymerClusterWeight` and
  `DobrushinCondition.exp_tsum_polymerClusterWeight`: under Dobrushin's condition, the sum of the
  weights of all clusters in a finite set `Λ` converges absolutely, and its exponential is the
  partition function in `Λ`.
* `DobrushinCondition.tsum_norm_polymerClusterWeight_le`: the sum of `|polymerClusterWeight|` over
  all clusters which contain the polymer `x`, in infinite volume, is at most `μ x`.
* `kotecky_preiss`: the **theorem of Kotecký and Preiss**, with convergence in finite volume and
  bounds for the clusters which are incompatible with a given polymer.

The proof uses the sign of the Ursell function. The sums of the absolute values are the values of
`-log Z` for the weights `-|w|`, and `Z` has no zeros for these weights either.

References: R. Kotecký, D. Preiss, *Cluster expansion for abstract polymer models*, Comm. Math.
Phys. 103 (1986) 491–498; R. L. Dobrushin, *Estimates of semi-invariants for the Ising model at low
temperatures*, Amer. Math. Soc. Transl. (2) 177 (1996) 59–81; S. Friedli, Y. Velenik, *Statistical
Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset
open scoped Nat

variable {P : Type*} (G : SimpleGraph P)

/-- The weight of a cluster, given as a sequence of polymers. -/
noncomputable def polymerClusterWeight (w : P → ℂ) (c : Σ n, Fin n → P) : ℂ :=
  (ursell (incompatibilityGraph G c.2) : ℂ) / c.1 ! * ∏ i, w (c.2 i)

/-- The clusters all of whose polymers lie in `Λ`. -/
def clustersIn (Λ : Set P) : Set (Σ n, Fin n → P) := {c | ∀ i, c.2 i ∈ Λ}

variable {G} {w : P → ℂ} {μ a : P → ℝ}

/-- For the weights `-|w|` all clusters have nonpositive weights. -/
theorem polymerClusterWeight_neg_norm (w : P → ℂ) (c : Σ n, Fin n → P) :
    polymerClusterWeight G (fun x ↦ -(‖w x‖ : ℂ)) c = -(‖polymerClusterWeight G w c‖ : ℂ) := by
  obtain ⟨n, s⟩ := c
  have h : ((‖(ursell (incompatibilityGraph G s) : ℂ)‖ : ℝ) : ℂ) =
      (-1) ^ n * -1 * ursell (incompatibilityGraph G s) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, abs_ursell, Fintype.card_fin, pow_succ]
    push_cast
    rfl
  simp only [polymerClusterWeight, norm_mul, norm_div, norm_prod, Complex.norm_natCast, prod_neg,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_natCast, h,
    card_univ, Fintype.card_fin]
  ring

/-- Multiplying the weights of the polymers by `r` multiplies the weight of a cluster by the product
of `r` over its polymers. -/
theorem polymerClusterWeight_mul (w r : P → ℂ) (c : Σ n, Fin n → P) :
    polymerClusterWeight G (fun x ↦ w x * r x) c = polymerClusterWeight G w c * ∏ i, r (c.2 i) := by
  rw [polymerClusterWeight, polymerClusterWeight, prod_mul_distrib, mul_assoc]

/-- The sum of the weights of the clusters of `n` polymers in `Λ`. -/
theorem clusterSum_div (Λ : Finset P) (w : P → ℂ) (n : ℕ) :
    clusterSum (ι := Fin n) G Λ w / n ! =
      ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ, polymerClusterWeight G w ⟨n, s⟩ := by
  rw [clusterSum, sum_div]
  exact sum_congr rfl fun s _ ↦ (div_mul_eq_mul_div _ _ _).symm

private theorem hasSum_indicator (Λ : Finset P) (n : ℕ) {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] (F : (Σ n, Fin n → P) → E) :
    HasSum (fun s : Fin n → P ↦ (clustersIn (Λ : Set P)).indicator F ⟨n, s⟩)
      (∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ, F ⟨n, s⟩) := by
  have h : ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ, F ⟨n, s⟩ =
      ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ, (clustersIn (Λ : Set P)).indicator F ⟨n, s⟩ :=
    sum_congr rfl fun s hs ↦ (Set.indicator_of_mem (show _ ∈ clustersIn (Λ : Set P) from
      fun i ↦ Fintype.mem_piFinset.1 hs i) F).symm
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun s hs ↦ Set.indicator_of_notMem (fun h ↦ hs ?_) F
  exact Fintype.mem_piFinset.2 h

namespace DobrushinCondition

/-- The sum of the cluster weights, grouped by the lengths of the clusters. -/
private theorem exists_hasSum (h : DobrushinCondition G w μ) (Λ : Finset P) :
    ∃ S, HasSum
        (fun n ↦ ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ, polymerClusterWeight G w ⟨n, s⟩) S ∧
      Complex.exp S = polymerPartition G Λ w := by
  classical
  simp only [← clusterSum_div]
  have h₁ (t : ℂ) : polymerPartition G Λ (fun x ↦ t * w x) =
      ∑ I ∈ Λ.powerset with G.IsIndepSet ((I : Finset P) : Set P), t ^ #I * ∏ x ∈ I, w x :=
    sum_congr rfl fun I _ ↦ by rw [prod_mul_distrib, prod_const]
  obtain ⟨S, hS, hexp⟩ := exists_hasSum_log (f := fun t ↦ polymerPartition G Λ fun x ↦ t * w x)
    (u := fun n ↦ clusterSum (ι := Fin n) G Λ w) (by simp only [h₁]; fun_prop)
    (by simp)
    (fun t ht ↦ (h.mono fun x ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ht).partition_ne_zero Λ)
    (by simp [clusterSum]) (iteratedDeriv_succ_polymerPartition G Λ w)
  exact ⟨S, hS, by simpa using hexp⟩

/-- The weights `-|w|` satisfy Dobrushin's condition too. -/
private theorem neg_norm (h : DobrushinCondition G w μ) :
    DobrushinCondition G (fun x ↦ -(‖w x‖ : ℂ)) μ := h.mono fun x ↦ by simp

/-- The clusters in a finite set `Λ` are absolutely summable, and the sum of the absolute values
gives the partition function for the weights `-|w|`. -/
private theorem norm_aux (h : DobrushinCondition G w μ) (Λ : Finset P) :
    Summable ((clustersIn (Λ : Set P)).indicator fun c ↦ ‖polymerClusterWeight G w c‖) ∧
      Real.exp (-∑' c, (clustersIn (Λ : Set P)).indicator
          (fun c ↦ ‖polymerClusterWeight G w c‖) c) =
        ‖polymerPartition G Λ fun x ↦ -(‖w x‖ : ℂ)‖ := by
  obtain ⟨S, hS, hexp⟩ := h.neg_norm.exists_hasSum Λ
  simp only [polymerClusterWeight_neg_norm, sum_neg_distrib, ← Complex.ofReal_sum] at hS
  have hre := (Complex.hasSum_re hS).neg
  simp only [Complex.neg_re, Complex.ofReal_re, neg_neg] at hre
  have h₁ := hasSum_indicator (E := ℝ) Λ (F := fun c ↦ ‖polymerClusterWeight G w c‖)
  have hs : Summable ((clustersIn (Λ : Set P)).indicator fun c ↦ ‖polymerClusterWeight G w c‖) := by
    refine (summable_sigma_of_nonneg fun c ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) c).2
      ⟨fun n ↦ (h₁ n).summable, ?_⟩
    simpa only [(h₁ _).tsum_eq] using hre.summable
  refine ⟨hs, ?_⟩
  rw [(hs.hasSum.sigma h₁).unique hre, neg_neg, ← hexp, Complex.norm_exp]

theorem summable_indicator (h : DobrushinCondition G w μ) (Λ : Finset P) :
    Summable ((clustersIn (Λ : Set P)).indicator (polymerClusterWeight G w)) :=
  .of_norm (by simpa only [norm_indicator_eq_indicator_norm] using (h.norm_aux Λ).1)

/-- **Absolute convergence of the cluster expansion in finite volume.** -/
theorem summable_norm_polymerClusterWeight (h : DobrushinCondition G w μ) (Λ : Finset P) :
    Summable fun c : clustersIn (Λ : Set P) ↦ ‖polymerClusterWeight G w c‖ :=
  summable_subtype_iff_indicator.2 (h.norm_aux Λ).1

/-- **The cluster expansion.** Under Dobrushin's condition, the sum of the weights of the clusters
in `Λ` is a logarithm of the partition function in `Λ`. -/
theorem exp_tsum_polymerClusterWeight (h : DobrushinCondition G w μ) (Λ : Finset P) :
    Complex.exp (∑' c : clustersIn (Λ : Set P), polymerClusterWeight G w c) =
      polymerPartition G Λ w := by
  obtain ⟨S, hS, hexp⟩ := h.exists_hasSum Λ
  rw [← hexp, _root_.tsum_subtype]
  exact congrArg _ (((h.summable_indicator Λ).hasSum.sigma (hasSum_indicator Λ · _)).unique hS)

open Classical in
/-- A finite sum over clusters which contain the polymer `x`. -/
private theorem sum_norm_le (h : DobrushinCondition G w μ) (x : P) (T : Finset (Σ n, Fin n → P))
    (hT : ∀ c ∈ T, ∃ i, c.2 i = x) : ∑ c ∈ T, ‖polymerClusterWeight G w c‖ ≤ μ x := by
  let Λ : Finset P := T.biUnion fun c ↦ univ.image c.2
  have hΛ {c : Σ n, Fin n → P} (hc : c ∈ T) : c ∈ clustersIn (Λ : Set P) := fun i ↦
    mem_coe.2 (mem_biUnion.2 ⟨c, hc, mem_image_of_mem _ (mem_univ i)⟩)
  obtain ⟨h₁, h₂⟩ := h.norm_aux Λ
  obtain ⟨h₃, h₄⟩ := h.norm_aux (Λ \ {x})
  have h₅ := h.neg_norm.norm_partition_sdiff_le Λ {x}
  rw [sum_singleton, ← h₂, ← h₄, ← Real.exp_add, Real.exp_le_exp] at h₅
  have h₆ : ∑ c ∈ T, ‖polymerClusterWeight G w c‖ ≤
      ∑' c, ((clustersIn (Λ : Set P)).indicator (fun c ↦ ‖polymerClusterWeight G w c‖) c -
        (clustersIn ((Λ \ {x} : Finset P) : Set P)).indicator
          (fun c ↦ ‖polymerClusterWeight G w c‖) c) := by
    refine le_trans (sum_le_sum fun c hc ↦ ?_) ((h₁.sub h₃).sum_le_tsum T fun c _ ↦ ?_)
    · rw [Set.indicator_of_mem (hΛ hc), Set.indicator_of_notMem, sub_zero]
      obtain ⟨i, hi⟩ := hT c hc
      exact fun h ↦ by simpa [hi] using h i
    · have hsub : clustersIn ((Λ \ {x} : Finset P) : Set P) ⊆ clustersIn (Λ : Set P) := by
        intro c hc i
        exact sdiff_subset (mem_coe.1 (hc i))
      exact sub_nonneg.2 (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ norm_nonneg _) c)
  rw [h₁.tsum_sub h₃] at h₆
  linarith

/-- Under Dobrushin's condition the clusters which contain a given polymer are absolutely summable,
without a restriction to a finite volume. -/
theorem summable_norm_polymerClusterWeight_of_mem (h : DobrushinCondition G w μ) (x : P) :
    Summable fun c : {c : Σ n, Fin n → P // ∃ i, c.2 i = x} ↦ ‖polymerClusterWeight G w c‖ := by
  refine summable_of_sum_le (c := μ x) (fun _ ↦ norm_nonneg _) fun T ↦ ?_
  have := h.sum_norm_le x (T.map (.subtype _)) fun c hc ↦ by
    obtain ⟨c, -, rfl⟩ := mem_map.1 hc
    exact c.2
  rwa [sum_map] at this

/-- **A bound which is uniform in the volume.** The clusters which contain the polymer `x` have
total absolute weight at most `μ x`. -/
theorem tsum_norm_polymerClusterWeight_le (h : DobrushinCondition G w μ) (x : P) :
    ∑' c : {c : Σ n, Fin n → P // ∃ i, c.2 i = x}, ‖polymerClusterWeight G w c‖ ≤ μ x := by
  refine (h.summable_norm_polymerClusterWeight_of_mem x).tsum_le_of_sum_le fun T ↦ ?_
  have := h.sum_norm_le x (T.map (.subtype _)) fun c hc ↦ by
    obtain ⟨c, -, rfl⟩ := mem_map.1 hc
    exact c.2
  rwa [sum_map] at this

end DobrushinCondition

namespace KoteckyPreissCondition

open Classical in
private theorem sum_norm_le (h : KoteckyPreissCondition G w a) (x : P)
    (T : Finset (Σ n, Fin n → P)) (hT : ∀ c ∈ T, ∃ i, c.2 i = x ∨ G.Adj x (c.2 i)) :
    ∑ c ∈ T, ‖polymerClusterWeight G w c‖ ≤ a x := by
  let y (c : Σ n, Fin n → P) : P := if h : ∃ i, c.2 i = x ∨ G.Adj x (c.2 i) then c.2 h.choose else x
  have hy {c : Σ n, Fin n → P} (hc : c ∈ T) : (∃ i, c.2 i = y c) ∧ (y c = x ∨ G.Adj x (y c)) := by
    simp only [y, dite_eq_left (hT c hc)]
    exact ⟨⟨_, rfl⟩, (hT c hc).choose_spec⟩
  rw [← sum_fiberwise_of_maps_to fun c hc ↦ mem_image_of_mem y hc]
  refine le_trans (sum_le_sum fun z _ ↦ ?_) (h x (T.image y) fun z hz ↦ ?_)
  · refine h.dobrushinCondition.sum_norm_le z _ fun c hc ↦ ?_
    obtain ⟨hc, hz⟩ := mem_filter.1 hc
    exact hz ▸ (hy hc).1
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
    exact (hy hc).2

variable {d : P → ℝ}

/-- A nonnegative exponential penalty may be discarded in the criterion. -/
theorem of_weighted (h : KoteckyPreissCondition G (fun x ↦ ‖w x‖ * Real.exp (d x)) a)
    (hd : ∀ x, 0 ≤ d x) : KoteckyPreissCondition G w a :=
  fun x F hF ↦ (sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (by
    rw [norm_mul, norm_norm, Real.norm_eq_abs, Real.abs_exp]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hd y)))
      (Real.exp_pos _).le).trans (h x F hF)

/-- The finite-volume conclusions use only the unweighted criterion. -/
theorem finite_volume (h : KoteckyPreissCondition G w a) (Λ : Finset P) :
    polymerPartition G Λ w ≠ 0 ∧
      Summable (fun c : clustersIn (Λ : Set P) ↦ ‖polymerClusterWeight G w c‖) ∧
      Complex.exp (∑' c : clustersIn (Λ : Set P), polymerClusterWeight G w c) =
        polymerPartition G Λ w :=
  let h' := h.dobrushinCondition
  ⟨h'.partition_ne_zero Λ, h'.summable_norm_polymerClusterWeight Λ,
    h'.exp_tsum_polymerClusterWeight Λ⟩

/-- Bound any family of clusters touching the incompatibility neighborhood of `x`.
Restrict the finite sums before passing to the infinite sum. -/
theorem weighted_cluster_bound
    (h : KoteckyPreissCondition G (fun x ↦ ‖w x‖ * Real.exp (d x)) a) (x : P)
    (s : (Σ n, Fin n → P) → Prop) (hs : ∀ c, s c → ∃ i, c.2 i = x ∨ G.Adj x (c.2 i)) :
    Summable (fun c : {c // s c} ↦ ‖polymerClusterWeight G w c‖ * Real.exp (∑ i, d (c.1.2 i))) ∧
    ∑' c : {c // s c}, ‖polymerClusterWeight G w c‖ * Real.exp (∑ i, d (c.1.2 i)) ≤ a x := by
  have hb (T : Finset {c // s c}) :
      ∑ c ∈ T, ‖polymerClusterWeight G w c‖ * Real.exp (∑ i, d (c.1.2 i)) ≤ a x := by
    have h₁ : KoteckyPreissCondition G (fun x ↦ w x * (Real.exp (d x) : ℂ)) a := by
      simpa [KoteckyPreissCondition, abs_of_pos, Real.exp_pos] using h
    have h₂ := h₁.sum_norm_le x (T.map (.subtype _)) fun c hc ↦ by
      obtain ⟨c, -, rfl⟩ := mem_map.1 hc
      exact hs c c.2
    rw [sum_map] at h₂
    refine (sum_congr rfl fun c _ ↦ ?_).trans_le h₂
    rw [Function.Embedding.subtype_apply, polymerClusterWeight_mul, norm_mul, norm_prod, Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hsum := summable_of_sum_le (fun _ ↦ by positivity) hb
  exact ⟨hsum, hsum.tsum_le_of_sum_le hb⟩

end KoteckyPreissCondition

/-- **The theorem of Kotecký and Preiss.** Let `d ≥ 0`, and suppose that for every polymer `x` the
sum of `|w y| exp (a y + d y)` over all polymers `y` which are incompatible with `x` is at most
`a x`. Then no partition function in a finite set `Λ` vanishes, the sum of the weights of the
clusters in `Λ` converges absolutely to a logarithm of the partition function, and the sum of
`|polymerClusterWeight| exp (∑ i, d (c i))` over all clusters `c` which are incompatible with `x`,
without a restriction to a finite volume, is at most `a x`. -/
theorem kotecky_preiss {d : P → ℝ} (hd : ∀ x, 0 ≤ d x)
    (h : ∀ x, Summable (fun y : {y // y = x ∨ G.Adj x y} ↦ ‖w y‖ * Real.exp (a y + d y)) ∧
      ∑' y : {y // y = x ∨ G.Adj x y}, ‖w y‖ * Real.exp (a y + d y) ≤ a x) :
    (∀ Λ : Finset P, polymerPartition G Λ w ≠ 0 ∧
      Summable (fun c : clustersIn (Λ : Set P) ↦ ‖polymerClusterWeight G w c‖) ∧
      Complex.exp (∑' c : clustersIn (Λ : Set P), polymerClusterWeight G w c) =
        polymerPartition G Λ w) ∧
    ∀ x, Summable (fun c : {c : Σ n, Fin n → P // ∃ i, c.2 i = x ∨ G.Adj x (c.2 i)} ↦
        ‖polymerClusterWeight G w c‖ * Real.exp (∑ i, d (c.1.2 i))) ∧
      ∑' c : {c : Σ n, Fin n → P // ∃ i, c.2 i = x ∨ G.Adj x (c.2 i)},
        ‖polymerClusterWeight G w c‖ * Real.exp (∑ i, d (c.1.2 i)) ≤ a x := by
  have h₁ : KoteckyPreissCondition G (fun x ↦ ‖w x‖ * Real.exp (d x)) a := by
    refine koteckyPreissCondition_iff_tsum.2 ?_
    have h₂ (y : P) : ‖‖w y‖ * Real.exp (d y)‖ * Real.exp (a y) = ‖w y‖ * Real.exp (a y + d y) := by
      rw [norm_mul, norm_norm, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add, add_comm]
    simpa only [h₂] using h
  exact ⟨(h₁.of_weighted hd).finite_volume,
    fun x ↦ h₁.weighted_cluster_bound x _ (fun _ hc ↦ hc)⟩

end TruthMines.Core.Probability.StatMech
