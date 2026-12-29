module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.BoundedSums

/-!
# Infinite products of finite-rank isometries

Let `s 0, s 1, …` be finite-rank isometries of a real Banach space such that `s n` almost fixes the
ranges of `s i - 1` for `i < n`, and suppose that the series `∑ (s n x - x)` converges
unconditionally for every `x`. Then for each set `A` of indices the products of the `s i` with
`i ∈ A` converge pointwise to a surjective isometry `h A`, and `h A x` depends continuously on `A`.

If the rank of `s n - 1` is larger than `n` for every `n`, then some `h A` is not the sum of a
scalar and a finite-rank operator. Otherwise, by the Baire category theorem in the Cantor space,
there would be a common bound for the ranks of such finite-rank operators, for all `A` with a
prescribed beginning. This is impossible, because one can still add a single factor `s n` with `n`
large.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.Core.Analysis.FiniteDimensionalIsometry
open TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

namespace TruthMines.Results.NearlyTrivialGroupActions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℕ → E ≃ₗᵢ[ℝ] E}

/-- The product of the isometries `s i` with `i < n` and `A i = true`, later factors on the
left. -/
def partialProduct (s : ℕ → E ≃ₗᵢ[ℝ] E) (A : ℕ → Bool) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => 1
  | n + 1 => if A n then s n * partialProduct s A n else partialProduct s A n

theorem partialProduct_mem {𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)} (hs : ∀ n, s n ∈ 𝒢) (A : ℕ → Bool) (n : ℕ) :
    partialProduct s A n ∈ 𝒢 := by
  induction n with
  | zero => exact 𝒢.one_mem
  | succ n ih =>
    rw [partialProduct]
    split_ifs
    · exact 𝒢.mul_mem (hs n) ih
    · exact ih

theorem partialProduct_congr {A B : ℕ → Bool} {n : ℕ} (h : ∀ i < n, A i = B i) :
    partialProduct s A n = partialProduct s B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialProduct, partialProduct, ih fun i hi => h i (by omega), h n (by omega)]

theorem partialProduct_eq_of_forall_eq_false {A : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ i ≥ m, A i = false) : partialProduct s A n = partialProduct s A m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => rw [partialProduct, h n hmn, ← ih]; rfl

theorem rangeSum_mono (s : ℕ → E ≃ₗᵢ[ℝ] E) : Monotone (rangeSum s) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem partialProduct_sub_mem (s : ℕ → E ≃ₗᵢ[ℝ] E) (A : ℕ → Bool) (n : ℕ) (x : E) :
    partialProduct s A n x - x ∈ rangeSum s n := by
  induction n with
  | zero => simp [partialProduct]
  | succ n ih =>
    rw [partialProduct]
    split_ifs
    · have h : (s n * partialProduct s A n) x - x =
          displacement (s n) (partialProduct s A n x) + (partialProduct s A n x - x) := by
        change s n (partialProduct s A n x) - x =
          (s n (partialProduct s A n x) - partialProduct s A n x) + (partialProduct s A n x - x)
        abel
      rw [h]
      exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨_, rfl⟩) (Submodule.mem_sup_left ih)
    · exact Submodule.mem_sup_left ih

/-- Up to a small error, the factors with `m ≤ i < n` add the vectors `s i x - x`. -/
theorem norm_partialProduct_sub_sum_le (hs : AlmostFixesRanges s) (A : ℕ → Bool) (x : E) {m n : ℕ}
    (hmn : m ≤ n) :
    ‖partialProduct s A n x - partialProduct s A m x -
      ∑ i ∈ Finset.Ico m n with A i, (s i x - x)‖ ≤ (2 * (1 / 2) ^ m - 2 * (1 / 2) ^ n) * ‖x‖ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_filter] at ih ⊢
    rw [Finset.sum_Ico_succ_top hmn, partialProduct]
    have h1 : (0 : ℝ) ≤ (1 / 2) ^ n * ‖x‖ := by positivity
    have h2 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    split_ifs
    · have h3 : (s n * partialProduct s A n) x - partialProduct s A m x -
          (∑ i ∈ Finset.Ico m n, (if A i then s i x - x else 0) + (s n x - x)) =
          (partialProduct s A n x - partialProduct s A m x -
            ∑ i ∈ Finset.Ico m n, (if A i then s i x - x else 0)) +
          (s n (partialProduct s A n x - x) - (partialProduct s A n x - x)) := by
        rw [map_sub]
        change s n (partialProduct s A n x) - _ - _ = _
        abel
      have h4 : ‖partialProduct s A n x - x‖ ≤ 2 * ‖x‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, two_mul]
      have h5 := (hs n _ (partialProduct_sub_mem s A n x)).trans
        (mul_le_mul_of_nonneg_left h4 (by positivity))
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add ih h5).trans (le_of_eq ?_))
      rw [h2]
      ring
    · rw [add_zero]
      refine ih.trans ?_
      rw [h2]
      nlinarith

/-- On the ranges of `s i - 1` for `i < m` the later factors change little. -/
theorem norm_partialProduct_sub_le_of_mem (hs : AlmostFixesRanges s) (A : ℕ → Bool) {m n : ℕ}
    (hmn : m ≤ n) {u : E} (hu : u ∈ rangeSum s m) :
    ‖partialProduct s A n u - partialProduct s A m u‖ ≤ ((1 / 2) ^ m - (1 / 2) ^ n) * ‖u‖ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [partialProduct]
    have h1 : (0 : ℝ) ≤ (1 / 2) ^ n * ‖u‖ := by positivity
    have h2 : ((1 : ℝ) / 2) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    split_ifs
    · have h3 : partialProduct s A n u ∈ rangeSum s n := by
        have h := Submodule.add_mem _ (partialProduct_sub_mem s A n u) (rangeSum_mono s hmn hu)
        rwa [sub_add_cancel] at h
      have h4 := hs n _ h3
      rw [LinearIsometryEquiv.norm_map] at h4
      have h5 : (s n * partialProduct s A n) u - partialProduct s A m u =
          (s n (partialProduct s A n u) - partialProduct s A n u) +
            (partialProduct s A n u - partialProduct s A m u) := by
        change s n (partialProduct s A n u) - _ = _
        abel
      rw [h5]
      refine (norm_add_le _ _).trans ((add_le_add h4 ih).trans (le_of_eq ?_))
      rw [h2]
      ring
    · refine ih.trans ?_
      rw [h2]
      nlinarith

/-- The partial products applied to `x` form a Cauchy sequence, uniformly in `A`. -/
theorem exists_norm_partialProduct_sub_le [CompleteSpace E] (hs : AlmostFixesRanges s) {x : E}
    (hx : Summable fun n => s n x - x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ A : ℕ → Bool, ∀ n ≥ N, ‖partialProduct s A n x - partialProduct s A N x‖ < ε := by
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hx (ε / 2) (half_pos hε)
  have h1 : Tendsto (fun m : ℕ => 2 * ((1 : ℝ) / 2) ^ m * ‖x‖) atTop (𝓝 (2 * 0 * ‖x‖)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2).mul_const _
  rw [mul_zero, zero_mul] at h1
  obtain ⟨N, hN, hNS⟩ :=
    ((h1.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop (S.sup id))).exists
  refine ⟨N, fun A n hn => ?_⟩
  have h2 := norm_partialProduct_sub_sum_le hs A x hn
  have h3 : ‖∑ i ∈ Finset.Ico N n with A i, (s i x - x)‖ < ε / 2 := by
    refine hS _ (Finset.disjoint_left.mpr fun i hi hiS => ?_)
    have h4 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have h5 : i ≤ S.sup id := Finset.le_sup (f := id) hiS
    omega
  have h6 := norm_add_le (partialProduct s A n x - partialProduct s A N x -
    ∑ i ∈ Finset.Ico N n with A i, (s i x - x)) (∑ i ∈ Finset.Ico N n with A i, (s i x - x))
  rw [sub_add_cancel] at h6
  have h7 : (0 : ℝ) ≤ 2 * (1 / 2) ^ n * ‖x‖ := by positivity
  rw [sub_mul] at h2
  linarith

/-- **Infinite products.** The partial products converge pointwise to a surjective isometry. -/
theorem exists_tendsto_partialProduct [CompleteSpace E] (hs : AlmostFixesRanges s)
    (hsum : ∀ x, Summable fun n => s n x - x) (A : ℕ → Bool) :
    ∃ h : E ≃ₗᵢ[ℝ] E, ∀ x, Tendsto (fun n => partialProduct s A n x) atTop (𝓝 (h x)) := by
  have hc : ∀ x, ∃ y, Tendsto (fun n => partialProduct s A n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := exists_norm_partialProduct_sub_le hs (hsum x) hε
      exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact hN A n hn⟩)
  choose y hy using hc
  let f : E →ₗᵢ[ℝ] E :=
    { toLinearMap := linearMapOfTendsto y
        (fun n => ((partialProduct s A n).toLinearEquiv : E →ₗ[ℝ] E)) (tendsto_pi_nhds.mpr hy)
      norm_map' := fun x => by
        refine tendsto_nhds_unique (hy x).norm (tendsto_const_nhds.congr fun n => ?_)
        exact ((partialProduct s A n).norm_map x).symm }
  have hf : ∀ x, Tendsto (fun n => partialProduct s A n x) atTop (𝓝 (f x)) := hy
  have hcl : IsClosed (range f) := f.isometry.isClosedEmbedding.isClosed_range
  have h1 : ∀ m, ∀ y ∈ rangeSum s m, y ∈ range f := by
    intro m y hy
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n * ‖y‖) atTop (𝓝 (0 * ‖y‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at h2
    obtain ⟨n, hn, hmn⟩ := ((h2.eventually_lt_const hε).and (eventually_ge_atTop m)).exists
    let u := (partialProduct s A n).symm y
    have hu : partialProduct s A n u = y := (partialProduct s A n).apply_symm_apply y
    have huy : ‖u‖ = ‖y‖ := (partialProduct s A n).symm.norm_map y
    have hum : u ∈ rangeSum s n := by
      have h3 := Submodule.sub_mem _ (rangeSum_mono s hmn hy) (partialProduct_sub_mem s A n u)
      rwa [hu, sub_sub_cancel] at h3
    refine ⟨f u, ⟨u, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (le_of_tendsto ((hf u).sub_const y).norm ?_) hn
    filter_upwards [eventually_ge_atTop n] with k hk
    have h4 := norm_partialProduct_sub_le_of_mem hs A hk hum
    rw [hu, huy] at h4
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
    exact sub_le_self _ (by positivity)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ : f x - x ∈ range f :=
      hcl.mem_of_tendsto ((hf x).sub_const x)
        (Eventually.of_forall fun n => h1 n _ (partialProduct_sub_mem s A n x))
    exact ⟨x - z, by rw [map_sub, hz, sub_sub_cancel]⟩
  exact ⟨LinearIsometryEquiv.ofSurjective f hsurj, hf⟩

theorem continuous_partialProduct_apply (s : ℕ → E ≃ₗᵢ[ℝ] E) (n : ℕ) (x : E) :
    Continuous fun A => partialProduct s A n x := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h1 : Continuous fun p : Bool × E => if p.1 then s n p.2 else p.2 :=
      continuous_prod_of_discrete_left.mpr fun b => by
        cases b
        · exact continuous_id
        · exact (s n).continuous
    refine (h1.comp ((continuous_apply n).prodMk ih)).congr fun A => ?_
    change (if A n then s n (partialProduct s A n x) else partialProduct s A n x) = _
    rw [partialProduct]
    split_ifs <;> rfl

/-- The infinite product depends continuously on the set of its factors. -/
theorem continuous_infiniteProduct_apply [CompleteSpace E] (hs : AlmostFixesRanges s)
    (hsum : ∀ x, Summable fun n => s n x - x) {h : (ℕ → Bool) → E ≃ₗᵢ[ℝ] E}
    (hh : ∀ A x, Tendsto (fun n => partialProduct s A n x) atTop (𝓝 (h A x))) (x : E) :
    Continuous fun A => h A x := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨N, hN⟩ := exists_norm_partialProduct_sub_le hs (hsum x) (half_pos hε)
  refine ⟨_, continuous_partialProduct_apply s N x, fun A => hU ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (le_of_tendsto ((hh A x).sub_const _).norm ?_) (half_lt_self hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hN A n hn).le

theorem isFiniteRankIsometry_inv {g : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g) :
    IsFiniteRankIsometry g⁻¹ := by
  obtain ⟨M, hMfin, hM⟩ := hg
  exact ⟨M, hMfin, (movingSubgroup M).inv_mem hM⟩

theorem isFiniteRankIsometry_mul {g h : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g)
    (hh : IsFiniteRankIsometry h) : IsFiniteRankIsometry (g * h) := by
  obtain ⟨M, hMfin, hM⟩ := hg
  obtain ⟨N, hNfin, hN⟩ := hh
  exact ⟨M ⊔ N, inferInstance, (movingSubgroup (M ⊔ N)).mul_mem
    (fun x => Submodule.mem_sup_left (hM x)) fun x => Submodule.mem_sup_right (hN x)⟩

theorem isFiniteRankIsometry_partialProduct (hs : ∀ n, IsFiniteRankIsometry (s n))
    (A : ℕ → Bool) (n : ℕ) : IsFiniteRankIsometry (partialProduct s A n) := by
  induction n with
  | zero => exact ⟨⊥, inferInstance, Subgroup.one_mem (movingSubgroup ⊥)⟩
  | succ n ih =>
    rw [partialProduct]
    split_ifs
    · exact isFiniteRankIsometry_mul (hs n) ih
    · exact ih

theorem moveRank_inv_le {g : E ≃ₗᵢ[ℝ] E} (hg : IsFiniteRankIsometry g) :
    moveRank g⁻¹ ≤ moveRank g := by
  have : FiniteDimensional ℝ (displacement g).range := hg.finiteDimensional_range
  exact Submodule.finrank_mono (range_displacement_le hg (isFiniteRankIsometry_inv hg) fun x hx =>
    (LinearIsometryEquiv.symm_apply_eq g).mpr hx.symm)

/-- An operator has rank at most `R` if and only if no `R + 1` of its values are linearly
independent. -/
theorem rank_range_le_iff (D : E →ₗ[ℝ] E) (R : ℕ) : Module.rank ℝ D.range ≤ R ↔
    ∀ v : Fin (R + 1) → E, ¬ LinearIndependent ℝ fun i => D (v i) := by
  constructor
  · intro hR v hv
    have : FiniteDimensional ℝ D.range :=
      Module.rank_lt_aleph0_iff.mp (hR.trans_lt Cardinal.natCast_lt_aleph0)
    have h1 : LinearIndependent ℝ fun i => (⟨D (v i), v i, rfl⟩ : D.range) :=
      LinearIndependent.of_comp D.range.subtype hv
    have h2 := h1.fintype_card_le_finrank
    rw [← finrank_eq_rank, Nat.cast_le] at hR
    rw [Fintype.card_fin] at h2
    omega
  · intro h
    by_contra! hR
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank (n := R + 1)
      (by exact_mod_cast Cardinal.natCast_add_one_le_iff.mpr hR)
    choose v hv using fun i => (w i).2
    refine h v ?_
    simp only [hv]
    exact hw.map' D.range.subtype (Submodule.ker_subtype _)

/-- If `h - 1` and `h - c` have finite rank and the space is infinite-dimensional, then `c = 1`. -/
theorem eq_one_of_finiteDimensional_range {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (hE : ¬ FiniteDimensional ℝ E) {h : E ≃ₗᵢ[ℝ] E}
    (hh : IsFiniteRankIsometry h) {c : 𝕜}
    (hc : FiniteDimensional ℝ ((h.toLinearEquiv : E →ₗ[ℝ] E) - c • LinearMap.id).range) :
    c = 1 := by
  by_contra hc1
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h1 : FiniteDimensional ℝ (displacement h).range := hh.finiteDimensional_range
  refine hE (Module.finite_def.mpr ((Submodule.fg_iff_finiteDimensional _).mpr
    (Submodule.finiteDimensional_of_le (S₂ := (displacement h).range ⊔
      ((h.toLinearEquiv : E →ₗ[ℝ] E) - c • LinearMap.id).range) fun x _ => ?_)))
  let y := (c - 1)⁻¹ • x
  have h2 : x = (h y - y) - (h y - c • y) := by
    have h3 : (c - 1) • y = x := smul_inv_smul₀ hc1' x
    rw [sub_sub_sub_cancel_left, ← h3, sub_smul, one_smul]
  rw [h2]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩) (Submodule.mem_sup_right ⟨y, rfl⟩)

/-- **Infinite rank.** If the rank of `s n - 1` is larger than `n` for every `n`, then some infinite
product `h` of the isometries `s n` is not the sum of a scalar and an operator of finite rank. The
scalars may be real or complex. -/
theorem exists_tendsto_not_finiteDimensional_range (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] (hs : AlmostFixesRanges s)
    (hsum : ∀ x, Summable fun n => s n x - x) (hrank : ∀ n, n < moveRank (s n)) :
    ∃ (A : ℕ → Bool) (h : E ≃ₗᵢ[ℝ] E),
      (∀ x, Tendsto (fun n => partialProduct s A n x) atTop (𝓝 (h x))) ∧ ∀ c : 𝕜,
        ¬ FiniteDimensional ℝ ((h.toLinearEquiv : E →ₗ[ℝ] E) - c • LinearMap.id).range := by
  choose h hh using exists_tendsto_partialProduct hs hsum
  by_contra! hcon
  choose c hc using fun A => hcon A (h A) (hh A)
  have hE : ¬ FiniteDimensional ℝ E := fun hE =>
    (hrank (finrank ℝ E)).not_ge (Submodule.finrank_le _)
  have hsfin : ∀ n, IsFiniteRankIsometry (s n) := fun n =>
    ⟨_, Module.finite_of_finrank_pos ((Nat.zero_le n).trans_lt (hrank n)), fun x => ⟨x, rfl⟩⟩
  -- the pairs `(A, a)` for which `h A - a` has rank at most `R`
  let D : (ℕ → Bool) × 𝕜 → E →ₗ[ℝ] E := fun p =>
    ((h p.1).toLinearEquiv : E →ₗ[ℝ] E) - p.2 • LinearMap.id
  let Z : ℕ → Set ((ℕ → Bool) × 𝕜) := fun R => {p | Module.rank ℝ (D p).range ≤ R}
  have hZ : ∀ R, IsClosed (Z R) := by
    intro R
    have h1 : Z R = ⋂ v : Fin (R + 1) → E, {p | ¬ LinearIndependent ℝ fun i => D p (v i)} := by
      ext p
      rw [mem_iInter]
      exact rank_range_le_iff (D p) R
    rw [h1]
    refine isClosed_iInter fun v => (isOpen_setOfPred_linearIndependent.preimage
      (continuous_pi fun i => ?_)).isClosed_compl
    exact ((continuous_infiniteProduct_apply hs hsum hh (v i)).comp continuous_fst).sub
      (continuous_snd.smul continuous_const)
  -- the sets of all `A` for which such a scalar `a` with `‖a‖ ≤ R` exists
  let C : ℕ → Set (ℕ → Bool) := fun R =>
    Prod.fst '' (univ ×ˢ Metric.closedBall (0 : 𝕜) R ∩ Z R)
  have hC : ∀ R, IsClosed (C R) := fun R =>
    (((isCompact_univ.prod (isCompact_closedBall 0 (R : ℝ))).inter_right (hZ R)).image
      continuous_fst).isClosed
  have hCU : ⋃ R, C R = univ := by
    refine eq_univ_of_forall fun A => mem_iUnion.mpr ?_
    obtain ⟨R, hR⟩ := exists_nat_ge ‖c A‖
    have := hc A
    refine ⟨max R (finrank ℝ (D (A, c A)).range), (A, c A), ⟨⟨mem_univ _, ?_⟩, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]
      exact hR.trans (Nat.cast_le.mpr (le_max_left _ _))
    · change Module.rank ℝ (D (A, c A)).range ≤ _
      rw [← finrank_eq_rank]
      exact Nat.cast_le.mpr (le_max_right _ _)
  have hCrank : ∀ R A, A ∈ C R → IsFiniteRankIsometry (h A) → moveRank (h A) ≤ R := by
    rintro R _ ⟨⟨A, a⟩, ⟨-, hR⟩, rfl⟩ hA
    have h1 : Module.rank ℝ (D (A, a)).range ≤ R := hR
    have h2 : FiniteDimensional ℝ (D (A, a)).range :=
      Module.rank_lt_aleph0_iff.mp (h1.trans_lt Cardinal.natCast_lt_aleph0)
    have h3 : a = 1 := eq_one_of_finiteDimensional_range hE hA h2
    have h4 : D (A, a) = displacement (h A) := by
      rw [h3]
      change _ - (1 : 𝕜) • LinearMap.id = _
      rw [one_smul]
      rfl
    have : FiniteDimensional ℝ (displacement (h A)).range := hA.finiteDimensional_range
    rw [h4, ← finrank_eq_rank] at h1
    exact Nat.cast_le.mp h1
  obtain ⟨R, A, hA⟩ := nonempty_interior_of_iUnion_of_closed hC hCU
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp isOpen_interior A hA
  -- a finite product `B` in this set, and the product `B'` with one more factor
  let n : ℕ := I.sup id + 1 + 2 * R
  let B : ℕ → Bool := fun i => if i < n then A i else false
  let B' : ℕ → Bool := Function.update B n true
  have hnI : ∀ i ∈ I, i < n := fun i hi => by
    have h1 : i ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  have hBC : B ∈ C R := interior_subset (hI fun i hi => by
    have h1 : B i = A i := ite_eq_left (hnI i hi)
    rw [h1]
    exact (hu i hi).2)
  have hBC' : B' ∈ C R := interior_subset (hI fun i hi => by
    have h1 : B' i = A i :=
      (Function.update_of_ne (hnI i hi).ne _ _).trans (ite_eq_left (hnI i hi))
    rw [h1]
    exact (hu i hi).2)
  have hlim : ∀ (D : ℕ → Bool) (m : ℕ), (∀ i ≥ m, D i = false) → h D = partialProduct s D m := by
    intro D m hD
    ext x
    refine tendsto_nhds_unique (hh D x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with k hk
    rw [partialProduct_eq_of_forall_eq_false hk hD]
  have h1 : h B = partialProduct s B n := hlim B n fun i hi => ite_eq_right (by omega)
  have h2 : h B' = s n * h B := by
    have hB'n : B' n = true := Function.update_self _ _ _
    rw [hlim B' (n + 1) fun i hi => (Function.update_of_ne (by omega) _ _).trans
      (ite_eq_right (by omega)), h1, partialProduct, ite_eq_left hB'n,
      partialProduct_congr fun i hi => Function.update_of_ne hi.ne _ _]
  have hBfin : IsFiniteRankIsometry (h B) := by
    rw [h1]
    exact isFiniteRankIsometry_partialProduct hsfin B n
  have hB'fin : IsFiniteRankIsometry (h B') := by
    rw [h2]
    exact isFiniteRankIsometry_mul (hsfin n) hBfin
  have h3 : s n = h B' * (h B)⁻¹ := by rw [h2, mul_inv_cancel_right]
  have h4 := moveRank_mul_le hB'fin (isFiniteRankIsometry_inv hBfin)
  rw [← h3] at h4
  have h5 := moveRank_inv_le hBfin
  have h6 := hrank n
  have h7 := hCrank R B hBC hBfin
  have h8 := hCrank R B' hBC' hB'fin
  omega

end TruthMines.Results.NearlyTrivialGroupActions
