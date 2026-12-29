module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.ConvergentSequences

/-!
# Sequences with bounded sums

Let `𝒢` be a group of isometries of a real normed space, each a finite-rank perturbation of the
identity. If `𝒢` is infinite, then it contains elements `s 0, s 1, …`, all different from `1`, such
that `s n` is close to the identity on the sum of the ranges of `s i - 1` for `i < n`. If the
vectors `g x - x` with `g ∈ 𝒢` span an infinite-dimensional space, then moreover the rank of
`s n - 1` can be made larger than `n`.

The elements are quotients of a convergent sequence, chosen one after the other. For a finite set of
indices the sum of the operators `s i - 1` is close to `h - 1`, where `h` is the product of the
corresponding elements. Hence the finite sums of the operators `s n - 1` have norm at most `4`.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.Core.Analysis.FiniteDimensionalIsometry TruthMines.Results.HereditarilyIndecomposableIsometries

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vectors on which the sequence `Γ` converges along a fixed nonprincipal ultrafilter. -/
def convergenceSpace (Γ : ℕ → E ≃ₗᵢ[ℝ] E) : Submodule ℝ E where
  carrier := {z | ∃ y, Tendsto (fun n => Γ n z) (hyperfilter ℕ) (𝓝 y)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    exact ⟨y + z, by simpa using hy.add hz⟩
  smul_mem' := by
    rintro c a ⟨y, hy⟩
    exact ⟨c • y, by simpa using hy.const_smul c⟩

/-- On a finite-dimensional subspace of the convergence space, infinitely many members of the
sequence are close to each other. -/
theorem exists_infinite_norm_sub_le (Γ : ℕ → E ≃ₗᵢ[ℝ] E) (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] (hW : W ≤ convergenceSpace Γ) {η : ℝ} (hη : 0 < η) :
    ∃ N : Set ℕ, N.Infinite ∧ ∀ m ∈ N, ∀ n ∈ N, ∀ w ∈ W, ‖Γ n w - Γ m w‖ ≤ η * ‖w‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_apply_le W
  choose y hy using fun i => hW (finBasis ℝ W i).2
  let δ : ℝ := η / (2 * (K + 1))
  have hδ : 0 < δ := by positivity
  have hN : {n | ∀ i, dist (Γ n (finBasis ℝ W i)) (y i) < δ} ∈ hyperfilter ℕ :=
    eventually_all.mpr fun i => (hy i).eventually (Metric.ball_mem_nhds (y i) hδ)
  refine ⟨_, fun h => notMem_hyperfilter_of_finite h hN, fun m hm n hn w hw => ?_⟩
  refine (h ((Γ n).toLinearEquiv - (Γ m).toLinearEquiv : E →ₗ[ℝ] E) (2 * δ) (by positivity)
    (fun i => ?_) w hw).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  · change ‖Γ n (finBasis ℝ W i) - Γ m (finBasis ℝ W i)‖ ≤ 2 * δ
    rw [← dist_eq_norm]
    have h2 := dist_triangle_right (Γ n (finBasis ℝ W i)) (Γ m (finBasis ℝ W i)) (y i)
    have h3 := hn i
    have h4 := hm i
    linarith
  · have h4 : (K + 1) * (2 * δ) = η := by
      simp only [δ]
      field_simp
    nlinarith

/-- The sum of the ranges of the operators `s i - 1` for `i < n`. -/
def rangeSum (s : ℕ → E ≃ₗᵢ[ℝ] E) : ℕ → Submodule ℝ E
  | 0 => ⊥
  | n + 1 => rangeSum s n ⊔ (displacement (s n)).range

/-- Each isometry `s n` is close to the identity on the ranges of `s i - 1` for `i < n`. -/
def AlmostFixesRanges (s : ℕ → E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ n, ∀ w ∈ rangeSum s n, ‖s n w - w‖ ≤ (1 / 2) ^ (n + 1) * ‖w‖

/-- **Selection.** Let `Γ` be a sequence in a group of finite-rank isometries that converges on all
vectors `Γ m x - x`. Suppose that for every `n` each infinite set of indices contains `i` and `j`
for which `(Γ i)⁻¹ * Γ j` has the property `p n`. Then there are elements `s n` of the group that
have the properties `p n` and almost fix the ranges of `s i - 1` for `i < n`. -/
theorem exists_almostFixesRanges {𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {Γ : ℕ → E ≃ₗᵢ[ℝ] E} (hΓ𝒢 : ∀ n, Γ n ∈ 𝒢)
    (hΓ : ∀ m x, ∃ y, Tendsto (fun n => Γ n (Γ m x - x)) (hyperfilter ℕ) (𝓝 y))
    (p : ℕ → (E ≃ₗᵢ[ℝ] E) → Prop)
    (hp : ∀ n, ∀ N : Set ℕ, N.Infinite → ∃ i ∈ N, ∃ j ∈ N, p n ((Γ i)⁻¹ * Γ j)) :
    ∃ s : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, s n ∈ 𝒢 ∧ p n (s n)) ∧ AlmostFixesRanges s := by
  let L : Submodule ℝ E := convergenceSpace Γ
  let State := {W : Submodule ℝ E // FiniteDimensional ℝ W ∧ W ≤ L}
  have step : ∀ (n : ℕ) (W : State), ∃ s ∈ 𝒢, p n s ∧ s ∈ movingSubgroup L ∧
      ∀ w ∈ W.1, ‖s w - w‖ ≤ (1 / 2) ^ (n + 1) * ‖w‖ := by
    rintro n ⟨W, hWfin, hWL⟩
    obtain ⟨N, hN, h1⟩ :=
      exists_infinite_norm_sub_le Γ W hWL (η := (1 / 2) ^ (n + 1)) (by positivity)
    obtain ⟨i, hi, j, hj, hij⟩ := hp n N hN
    refine ⟨(Γ i)⁻¹ * Γ j, 𝒢.mul_mem (𝒢.inv_mem (hΓ𝒢 i)) (hΓ𝒢 j), hij,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (hΓ i)) (hΓ j), fun w hw => ?_⟩
    rw [← (Γ i).norm_map]
    have h2 : Γ i (((Γ i)⁻¹ * Γ j) w - w) = Γ j w - Γ i w := by
      rw [map_sub]
      congr 1
      exact (Γ i).apply_symm_apply (Γ j w)
    rw [h2]
    exact h1 i hi j hj w hw
  choose σ hσ𝒢 hσp hσL hσ using step
  let next : ℕ → State → State := fun n W => ⟨W.1 ⊔ (displacement (σ n W)).range, by
    have := W.2.1
    have := finiteDimensional_range_displacement (hfin _ (hσ𝒢 n W))
    infer_instance, sup_le W.2.2 (by
      rintro _ ⟨x, rfl⟩
      exact hσL n W x)⟩
  let W : ℕ → State := Nat.rec ⟨⊥, inferInstance, bot_le⟩ next
  let s : ℕ → E ≃ₗᵢ[ℝ] E := fun n => σ n (W n)
  have hW : ∀ n, rangeSum s n = (W n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change rangeSum s n ⊔ (displacement (s n)).range = (W n).1 ⊔ (displacement (s n)).range
      rw [ih]
  refine ⟨s, fun n => ⟨hσ𝒢 n (W n), hσp n (W n)⟩, fun n w hw => ?_⟩
  rw [hW] at hw
  exact hσ n (W n) w hw

/-- If each `s n` almost fixes the ranges of `s i - 1` for `i < n`, then the finite sums of the
operators `s n - 1` have norm at most `4`. -/
theorem AlmostFixesRanges.norm_sum_sub_le {s : ℕ → E ≃ₗᵢ[ℝ] E} (hs : AlmostFixesRanges s)
    (A : Finset ℕ) (x : E) : ‖∑ n ∈ A, (s n x - x)‖ ≤ 4 * ‖x‖ := by
  classical
  have key : ∀ n, ∀ A ⊆ Finset.range n, ∃ h : E ≃ₗᵢ[ℝ] E, (∀ x, h x - x ∈ rangeSum s n) ∧
      ∀ x, ‖∑ i ∈ A, (s i x - x) - (h x - x)‖ ≤ (∑ i ∈ A, (1 / 2) ^ i) * ‖x‖ := by
    intro n
    induction n with
    | zero =>
      intro A hA
      have h1 : A = ∅ := Finset.subset_empty.mp hA
      subst h1
      exact ⟨1, fun x => by simp, fun x => by simp⟩
    | succ n ih =>
      intro A hA
      by_cases hn : n ∈ A
      · obtain ⟨h, h1, h2⟩ := ih (A.erase n) fun i hi => by
          have h3 := Finset.mem_range.mp (hA (Finset.mem_of_mem_erase hi))
          have h4 := Finset.ne_of_mem_erase hi
          exact Finset.mem_range.mpr (by omega)
        have h3 : ∀ x, (s n * h) x - x =
            (s n (h x - x) - (h x - x)) + (s n x - x) + (h x - x) := by
          intro x
          change s n (h x) - x = _
          rw [map_sub]
          abel
        refine ⟨s n * h, fun x => ?_, fun x => ?_⟩
        · rw [h3]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.mem_sup_left (h1 x))
          · exact Submodule.mem_sup_right ⟨h x - x, rfl⟩
          · exact Submodule.mem_sup_right ⟨x, rfl⟩
        · have h4 : ∑ i ∈ A, (s i x - x) - ((s n * h) x - x) =
              (∑ i ∈ A.erase n, (s i x - x) - (h x - x)) - (s n (h x - x) - (h x - x)) := by
            rw [h3, ← Finset.add_sum_erase A _ hn]
            abel
          have h5 : ‖h x - x‖ ≤ 2 * ‖x‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [h.norm_map, two_mul]
          have h6 : ‖s n (h x - x) - (h x - x)‖ ≤ (1 / 2) ^ n * ‖x‖ := by
            refine (hs n _ (h1 x)).trans ?_
            calc (1 / 2) ^ (n + 1) * ‖h x - x‖ ≤ (1 / 2) ^ (n + 1) * (2 * ‖x‖) :=
                  mul_le_mul_of_nonneg_left h5 (by positivity)
              _ = (1 / 2) ^ n * ‖x‖ := by rw [pow_succ]; ring
          rw [h4, ← Finset.add_sum_erase A _ hn, add_mul]
          refine (norm_sub_le _ _).trans ?_
          have := h2 x
          linarith
      · obtain ⟨h, h1, h2⟩ := ih A fun i hi => by
          have h3 := Finset.mem_range.mp (hA hi)
          have h4 : i ≠ n := fun h => hn (h ▸ hi)
          exact Finset.mem_range.mpr (by omega)
        exact ⟨h, fun x => Submodule.mem_sup_left (h1 x), h2⟩
  obtain ⟨n, hn⟩ := A.exists_nat_subset_range
  obtain ⟨h, -, h1⟩ := key n A hn
  have h2 : ∑ i ∈ A, ((1 : ℝ) / 2) ^ i ≤ 2 := by
    refine (Summable.sum_le_tsum A (fun i _ => by positivity) summable_geometric_two).trans ?_
    rw [tsum_geometric_two]
  have h3 : ‖h x - x‖ ≤ 2 * ‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [h.norm_map, two_mul]
  have h4 := (h1 x).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
  have h5 := norm_add_le (∑ i ∈ A, (s i x - x) - (h x - x)) (h x - x)
  rw [sub_add_cancel] at h5
  linarith

/-- **Unbounded rank.** Let `𝒢` be a group of finite-rank isometries of a real normed space, and let
the vectors `g x - x` with `g ∈ 𝒢` span an infinite-dimensional space. Then there are `s n ∈ 𝒢` such
that `s n - 1` has rank larger than `n` and `s n` almost fixes the ranges of `s i - 1` for
`i < n`. -/
theorem exists_almostFixesRanges_lt_moveRank (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) (hinf : ¬ FiniteDimensional ℝ (movedSpace 𝒢)) :
    ∃ s : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, s n ∈ 𝒢 ∧ n < moveRank (s n)) ∧ AlmostFixesRanges s := by
  obtain ⟨Γ, hΓ𝒢, hΓ⟩ := exists_convergent_sequence 𝒢 hfin hinf
  refine exists_almostFixesRanges hfin (fun n => (hΓ𝒢 n).1) hΓ (fun n g => n < moveRank g)
    fun n N hN => ?_
  obtain ⟨i, hi⟩ := hN.nonempty
  obtain ⟨j, hj, hij⟩ := hN.exists_gt (n + moveRank (Γ i))
  refine ⟨i, hi, j, hj, ?_⟩
  have h1 := moveRank_mul_le (hfin _ (hΓ𝒢 i).1)
    (hfin _ (𝒢.mul_mem (𝒢.inv_mem (hΓ𝒢 i).1) (hΓ𝒢 j).1))
  rw [mul_inv_cancel_left] at h1
  have h2 := (hΓ𝒢 j).2
  change n < moveRank ((Γ i)⁻¹ * Γ j)
  omega

/-- **Bounded sums.** An infinite group of finite-rank isometries of a real normed space contains
elements `s n ≠ 1` such that the finite sums of the operators `s n - 1` have norm at most `4`. -/
theorem exists_norm_sum_sub_le (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) (hinf : (𝒢 : Set (E ≃ₗᵢ[ℝ] E)).Infinite) :
    ∃ s : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, s n ∈ 𝒢 ∧ s n ≠ 1) ∧
      ∀ (A : Finset ℕ) (x : E), ‖∑ n ∈ A, (s n x - x)‖ ≤ 4 * ‖x‖ := by
  suffices h : ∃ s : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, s n ∈ 𝒢 ∧ s n ≠ 1) ∧ AlmostFixesRanges s by
    obtain ⟨s, hs, h1⟩ := h
    exact ⟨s, hs, h1.norm_sum_sub_le⟩
  by_cases hF : FiniteDimensional ℝ (movedSpace 𝒢)
  · let Γ : ℕ ↪ (𝒢 : Set (E ≃ₗᵢ[ℝ] E)) := hinf.natEmbedding
    refine exists_almostFixesRanges hfin (Γ := fun n => Γ n) (fun n => (Γ n).2)
      (fun m x => exists_tendsto_of_norm_le (movedSpace 𝒢) _
        (fun n => apply_mem_movedSpace (Γ n).2 (sub_mem_movedSpace (Γ m).2 x))
        fun n => (LinearIsometryEquiv.norm_map _ _).le) (fun _ g => g ≠ 1) fun n N hN => ?_
    obtain ⟨i, hi, j, hj, hij⟩ := hN.nontrivial
    exact ⟨i, hi, j, hj, fun h => hij (Γ.injective (Subtype.ext (inv_mul_eq_one.mp h)))⟩
  · obtain ⟨s, hs, h1⟩ := exists_almostFixesRanges_lt_moveRank 𝒢 hfin hF
    refine ⟨s, fun n => ⟨(hs n).1, fun h => ?_⟩, h1⟩
    have h2 := (hs n).2
    rw [h, moveRank_one] at h2
    exact Nat.not_lt_zero n h2

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
