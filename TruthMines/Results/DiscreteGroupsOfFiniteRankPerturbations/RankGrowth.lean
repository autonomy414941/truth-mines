module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.Rank

/-!
# Products of almost orthogonal conjugates

Let `𝒢` be a group of finite-rank isometries of a real normed space, and let `1 ≠ S ∈ 𝒢` be such
that no nonzero vector in the range of `S - 1` has an orbit that spans a finite-dimensional
subspace. Then there are conjugates `S n` of `S` such that the projections `Q n` onto the ranges of
`S n - 1` are almost orthogonal. Products of `n` of these conjugates, with large and suitably chosen
indices, give elements `g n` of `𝒢` for which `g n - 1` has rank at least `n`. The sequence `g n`
converges to the identity on a subspace that contains the ranges of all operators `g m - 1`.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.Core.Analysis.FiniteDimensionalIsometry TruthMines.Results.HereditarilyIndecomposableIsometries

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a finite-dimensional subspace, operators are controlled by their values on a basis. -/
theorem exists_norm_apply_le (W : Submodule ℝ E) [FiniteDimensional ℝ W] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : E →ₗ[ℝ] E) (M : ℝ), 0 ≤ M → (∀ i, ‖A (finBasis ℝ W i)‖ ≤ M) →
      ∀ w ∈ W, ‖A w‖ ≤ K * M * ‖w‖ := by
  let b := finBasis ℝ W
  let c : Fin (finrank ℝ W) → W →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖c i‖, Finset.sum_nonneg fun i _ => (c i).opNorm_nonneg, fun A M hM hA w hw => ?_⟩
  have h1 : w = ∑ i, c i ⟨w, hw⟩ • (b i : E) := by
    have h2 : (⟨w, hw⟩ : W) = ∑ i, c i ⟨w, hw⟩ • b i := (b.sum_repr ⟨w, hw⟩).symm
    have h3 := congrArg (fun v : W => (v : E)) h2
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h3
  calc ‖A w‖ = ‖∑ i, c i ⟨w, hw⟩ • A (b i)‖ := by
        conv_lhs => rw [h1]
        simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖c i‖ * ‖w‖ * M := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul ((c i).le_opNorm ⟨w, hw⟩) (hA i) (norm_nonneg _) (by positivity)
    _ = (∑ i, ‖c i‖) * M * ‖w‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

/-- The vectors `z` for which `‖Q i z‖` decays at least as fast as `2 ^ (-i)`. -/
def decaySpace (Q : ℕ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {z | ∃ C : ℝ, ∀ i, ‖Q i z‖ ≤ C * (1 / 2) ^ i}
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨C + C', fun i => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC i) (hC' i))
  smul_mem' := by
    rintro c a ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun i => ?_⟩
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c)

/-- On a finite-dimensional subspace of the decay space the decay is uniform. -/
theorem exists_uniform_decay {Q : ℕ → E →L[ℝ] E} (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hW : W ≤ decaySpace Q) : ∃ C : ℝ, ∀ i, ∀ w ∈ W, ‖Q i w‖ ≤ C * (1 / 2) ^ i * ‖w‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_apply_le W
  choose C hC using fun j => hW (finBasis ℝ W j).2
  have hC0 : ∀ j, 0 ≤ C j := fun j => by simpa using (norm_nonneg _).trans (hC j 0)
  refine ⟨K * ∑ j, C j, fun i w hw => ?_⟩
  rw [mul_assoc K]
  refine h (Q i) _ (by have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC0 j; positivity)
    (fun j => (hC j i).trans ?_) w hw
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ j)) (by positivity)

/-- **Growth of the rank.** Let `S ≠ 1` belong to a group `𝒢` of finite-rank isometries. If no
nonzero vector in the range of `S - 1` has an orbit that spans a finite-dimensional subspace, then
`𝒢` contains elements `g n` for which `g n - 1` has rank at least `n`, and which converge to the
identity on a subspace `D` containing the ranges of all operators `g n - 1`. -/
theorem exists_seq_le_moveRank (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {S : E ≃ₗᵢ[ℝ] E} (hS : S ∈ 𝒢) (hS1 : S ≠ 1)
    (horb : ∀ x, FiniteDimensional ℝ
      (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g (S x - x)) '' 𝒢)) → S x = x) :
    ∃ (g : ℕ → E ≃ₗᵢ[ℝ] E) (D : Submodule ℝ E),
      (∀ n, g n ∈ 𝒢 ∧ g n ∈ movingSubgroup D ∧ n ≤ moveRank (g n)) ∧
      ∀ z ∈ D, Tendsto (fun n => g n z) atTop (𝓝 z) := by
  classical
  obtain ⟨M, hMfin, hM⟩ := hfin S hS
  obtain ⟨P, hP⟩ := exists_isMovingProjection S M hM
  have horb' : ∀ x, x ≠ 0 → P x = x → ¬ FiniteDimensional ℝ
      (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g x) '' 𝒢)) := by
    intro x hx hPx hO
    obtain ⟨y, hy⟩ := hP.mem_range x
    rw [hPx] at hy
    rw [hy] at hO
    exact hx (by rw [hy, horb y hO, sub_self])
  -- almost orthogonal conjugates of `P`
  let R : ℕ × (E ≃ₗᵢ[ℝ] E) → ℕ × (E ≃ₗᵢ[ℝ] E) → Prop := fun a b =>
    a.1 < b.1 ∧ ‖(conjIsometry b.2 P).comp (conjIsometry a.2 P)‖ ≤ (1 / 2) ^ (b.1 + 1)
  obtain ⟨f, hf, hfR⟩ := exists_seq_of_forall_finset_exists (fun a => a.2 ∈ 𝒢) R (by
    intro s hs
    let n : ℕ := s.sup Prod.fst + 1
    obtain ⟨h, hh, h1⟩ := exists_almost_orthogonal_conjugate 𝒢 hfin hS hP horb'
      (s.image Prod.snd) (by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
        exact hs a ha) (η := (1 / 2) ^ (n + 1)) (by positivity)
    refine ⟨(n, h), hh, fun a ha => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha), ?_⟩⟩
    exact (h1 a.2 (Finset.mem_image_of_mem _ ha)).2)
  have hfn : ∀ n, n ≤ (f n).1 :=
    (strictMono_nat_of_lt_succ fun n => (hfR n (n + 1) n.lt_succ_self).1).id_le
  let Q : ℕ → E →L[ℝ] E := fun n => conjIsometry (f n).2 P
  let S' : ℕ → E ≃ₗᵢ[ℝ] E := fun n => (f n).2 * S * (f n).2⁻¹
  have hS'𝒢 : ∀ n, S' n ∈ 𝒢 := fun n => 𝒢.mul_mem (𝒢.mul_mem (hf n) hS) (𝒢.inv_mem (hf n))
  have hS'1 : ∀ n, S' n ≠ 1 := fun n h => hS1 (by simpa using mul_inv_eq_one.mp h)
  have hQ : ∀ n, IsMovingProjection (S' n) (Q n) := fun n => hP.conj (f n).2
  have hQQ : ∀ m n, m < n → ∀ q, ‖Q n (Q m q)‖ ≤ (1 / 2) ^ n * ‖q‖ := by
    intro m n hmn q
    refine ContinuousLinearMap.le_of_opNorm_le _ ((hfR m n hmn).2.trans ?_) q
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((hfn n).trans (Nat.le_succ _))
  have hD : ∀ n, S' n ∈ movingSubgroup (decaySpace Q) := by
    intro n x
    refine ⟨2 ^ (n + 1) * ‖S' n x - x‖, fun i => ?_⟩
    rcases lt_or_ge n i with hi | hi
    · have h1 := hQQ n i hi (S' n x - x)
      rw [(hQ n).apply_sub] at h1
      refine h1.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
    · refine ((hQ i).norm_apply_le _).trans ?_
      have h1 : (1 : ℝ) ≤ 2 ^ n * (1 / 2) ^ i := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hi
      calc 2 * ‖S' n x - x‖ = 1 * (2 * ‖S' n x - x‖) := by ring
        _ ≤ 2 ^ n * (1 / 2) ^ i * (2 * ‖S' n x - x‖) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 ^ (n + 1) * ‖S' n x - x‖ * (1 / 2) ^ i := by ring
  have hsmall : ∀ (z : E) (C : ℝ), (∀ i, ‖Q i z‖ ≤ C * (1 / 2) ^ i) → ∀ i,
      ‖S' i z - z‖ ≤ 2 * C * (1 / 2) ^ i := by
    intro z C hz i
    rw [← (hQ i).sub_apply z]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith [hz i]
  -- products of the conjugates with growing rank
  have step : ∀ k n : ℕ, ∃ g ∈ 𝒢, g ∈ movingSubgroup (decaySpace Q) ∧ k ≤ moveRank g ∧
      ∀ (z : E) (C : ℝ), (∀ i, ‖Q i z‖ ≤ C * (1 / 2) ^ i) → ‖g z - z‖ ≤ 4 * C * (1 / 2) ^ n := by
    intro k
    induction k with
    | zero =>
      refine fun n => ⟨1, 𝒢.one_mem, Subgroup.one_mem _, Nat.zero_le _, fun z C hz => ?_⟩
      have h1 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hz 0)
      change ‖z - z‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    | succ k ih =>
      intro n
      obtain ⟨g, hg𝒢, hgD, hgk, hgz⟩ := ih (n + 1)
      have hgfin := finiteDimensional_range_displacement (hfin g hg𝒢)
      obtain ⟨C, hC⟩ := exists_uniform_decay (Q := Q) (displacement g).range (by
        rintro _ ⟨x, rfl⟩
        exact hgD x)
      obtain ⟨j, hjn, hj⟩ : ∃ j ≥ n, C * (1 / 2) ^ j < 1 := by
        have h1 : Tendsto (fun j : ℕ => C * (1 / 2 : ℝ) ^ j) atTop (𝓝 (C * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
        rw [mul_zero] at h1
        obtain ⟨j, h2, h3⟩ := ((h1.eventually (gt_mem_nhds one_pos)).and
          (eventually_ge_atTop n)).exists
        exact ⟨j, h3, h2⟩
      have hdisj : Disjoint (displacement (S' j)).range (displacement g).range := by
        refine Submodule.disjoint_def.mpr ?_
        rintro _ ⟨x, rfl⟩ hx
        have h1 := hC j _ hx
        rw [displacement_apply, (hQ j).apply_sub] at h1
        have h2 := norm_nonneg (S' j x - x)
        exact norm_le_zero_iff.mp (by rw [displacement_apply]; nlinarith)
      refine ⟨S' j * g, 𝒢.mul_mem (hS'𝒢 j) hg𝒢, Subgroup.mul_mem _ (hD j) hgD,
        hgk.trans_lt (moveRank_lt_moveRank_mul (hfin g hg𝒢) (hfin _ (hS'𝒢 j)) (hS'1 j) hdisj),
        fun z C hz => ?_⟩
      have h1 : (S' j * g) z - z = S' j (g z - z) + (S' j z - z) := by
        change S' j (g z) - z = _
        rw [map_sub]
        abel
      have h2 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hz 0)
      have h3 : ((1 : ℝ) / 2) ^ j ≤ (1 / 2) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hjn
      have h4 := hgz z C hz
      have h5 := hsmall z C hz j
      have h6 : 2 * C * ((1 : ℝ) / 2) ^ j ≤ 2 * C * (1 / 2) ^ n :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      rw [pow_succ] at h4
      linarith
  choose g hg𝒢 hgD hgk hgz using fun n => step n n
  refine ⟨g, decaySpace Q, fun n => ⟨hg𝒢 n, hgD n, hgk n⟩, ?_⟩
  rintro z ⟨C, hC⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => hgz n z C hC) ?_
  have h1 : Tendsto (fun n : ℕ => 4 * C * (1 / 2 : ℝ) ^ n) atTop (𝓝 (4 * C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rwa [mul_zero] at h1

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
