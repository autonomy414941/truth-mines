module

public import TruthMines.DiscreteGroupsOfFiniteRankPerturbations.ConvergentSequences

/-!
# Nontrivial elements with bounded sums

An infinite group of isometries of a real normed space, each a finite-rank perturbation of the
identity, contains elements `s 0, s 1, …`, all different from `1`, such that the finite sums of the
operators `s n - 1` have norm at most `4`.

The elements are quotients of a convergent sequence, chosen one after the other such that `s n` is
close to the identity on the sum of the ranges of `s i - 1` for `i < n`. For a finite set of indices
the sum of the operators `s i - 1` is then close to `h - 1`, where `h` is the product of the
corresponding elements.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.MazurRotationFiniteRankIsometry TruthMines.HereditarilyIndecomposableIsometries

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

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

/-- On a finite-dimensional subspace of the convergence space, two members of the sequence are close
to each other. -/
theorem exists_ne_norm_sub_le (Γ : ℕ → E ≃ₗᵢ[ℝ] E) (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (hW : W ≤ convergenceSpace Γ) {η : ℝ} (hη : 0 < η) :
    ∃ m n, m ≠ n ∧ ∀ w ∈ W, ‖Γ n w - Γ m w‖ ≤ η * ‖w‖ := by
  let b := Module.finBasis ℝ W
  choose y hy using fun i => hW (b i).2
  let c : Fin (finrank ℝ W) → W →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let K : ℝ := ∑ i, ‖c i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => (c i).opNorm_nonneg
  let δ : ℝ := η / (2 * (K + 1))
  have hδ : 0 < δ := by positivity
  have hN : {n | ∀ i, dist (Γ n (b i)) (y i) < δ} ∈ hyperfilter ℕ :=
    eventually_all.mpr fun i => (hy i).eventually (Metric.ball_mem_nhds (y i) hδ)
  have hNinf : {n | ∀ i, dist (Γ n (b i)) (y i) < δ}.Infinite := fun h =>
    notMem_hyperfilter_of_finite h hN
  obtain ⟨m, hm, n, hn, hmn⟩ := hNinf.nontrivial
  refine ⟨m, n, hmn, fun w hw => ?_⟩
  have h1 : ∀ i, ‖Γ n (b i) - Γ m (b i)‖ ≤ 2 * δ := by
    intro i
    rw [← dist_eq_norm]
    have h2 := dist_triangle_right (Γ n (b i)) (Γ m (b i)) (y i)
    have h3 := hn i
    have h4 := hm i
    linarith
  have h2 : w = ∑ i, c i ⟨w, hw⟩ • (b i : E) := by
    have h3 : (⟨w, hw⟩ : W) = ∑ i, c i ⟨w, hw⟩ • b i := (b.sum_repr ⟨w, hw⟩).symm
    have h4 := congrArg (fun v : W => (v : E)) h3
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using h4
  have h3 : Γ n w - Γ m w = ∑ i, c i ⟨w, hw⟩ • (Γ n (b i) - Γ m (b i)) := by
    conv_lhs => rw [h2]
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  calc ‖Γ n w - Γ m w‖ ≤ ∑ i, ‖c i‖ * ‖w‖ * (2 * δ) := by
        rw [h3]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul ((c i).le_opNorm ⟨w, hw⟩) (h1 i) (norm_nonneg _) (by positivity)
    _ = K * (2 * δ) * ‖w‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
    _ ≤ η * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
        have h4 : (K + 1) * (2 * δ) = η := by
          simp only [δ]
          field_simp
        nlinarith

/-- **Bounded sums.** An infinite group of finite-rank isometries of a real normed space contains
elements `s n ≠ 1` such that the finite sums of the operators `s n - 1` have norm at most `4`. -/
theorem exists_norm_sum_sub_le (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) (hinf : (𝒢 : Set (E ≃ₗᵢ[ℝ] E)).Infinite) :
    ∃ s : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, s n ∈ 𝒢 ∧ s n ≠ 1) ∧
      ∀ (A : Finset ℕ) (x : E), ‖∑ n ∈ A, (s n x - x)‖ ≤ 4 * ‖x‖ := by
  classical
  obtain ⟨Γ, hΓinj, hΓ𝒢, hΓ⟩ := exists_convergent_sequence 𝒢 hfin hinf
  let L : Submodule ℝ E := convergenceSpace Γ
  let State := {W : Submodule ℝ E // FiniteDimensional ℝ W ∧ W ≤ L}
  have step : ∀ (n : ℕ) (W : State), ∃ s ∈ 𝒢, s ≠ 1 ∧ s ∈ movingSubgroup L ∧
      ∀ w ∈ W.1, ‖s w - w‖ ≤ (1 / 2) ^ (n + 1) * ‖w‖ := by
    rintro n ⟨W, hWfin, hWL⟩
    obtain ⟨i, j, hij, h1⟩ := exists_ne_norm_sub_le Γ W hWL (η := (1 / 2) ^ (n + 1)) (by positivity)
    refine ⟨(Γ i)⁻¹ * Γ j, 𝒢.mul_mem (𝒢.inv_mem (hΓ𝒢 i)) (hΓ𝒢 j), fun h => ?_,
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (hΓ i)) (hΓ j), fun w hw => ?_⟩
    · exact hij (hΓinj (inv_mul_eq_one.mp h))
    · rw [← (Γ i).norm_map]
      have h2 : Γ i (((Γ i)⁻¹ * Γ j) w - w) = Γ j w - Γ i w := by
        rw [map_sub]
        congr 1
        exact (Γ i).apply_symm_apply (Γ j w)
      rw [h2]
      exact h1 w hw
  choose σ hσ𝒢 hσ1 hσL hσ using step
  let D : (E ≃ₗᵢ[ℝ] E) → E →ₗ[ℝ] E := fun g => (g.toLinearEquiv : E →ₗ[ℝ] E) - LinearMap.id
  have hD : ∀ g x, D g x = g x - x := fun g x => rfl
  have hDfin : ∀ n W, FiniteDimensional ℝ (D (σ n W)).range := by
    intro n W
    obtain ⟨M, hMfin, hM⟩ := hfin _ (hσ𝒢 n W)
    refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
    rintro _ ⟨x, rfl⟩
    exact hM x
  let next : ℕ → State → State := fun n W => ⟨W.1 ⊔ (D (σ n W)).range, by
    have := W.2.1
    have := hDfin n W
    infer_instance, sup_le W.2.2 (by
      rintro _ ⟨x, rfl⟩
      exact hσL n W x)⟩
  let W : ℕ → State := Nat.rec ⟨⊥, inferInstance, bot_le⟩ next
  let s : ℕ → E ≃ₗᵢ[ℝ] E := fun n => σ n (W n)
  have hWsucc : ∀ n, (W (n + 1)).1 = (W n).1 ⊔ (D (s n)).range := fun n => rfl
  have key : ∀ n, ∀ A ⊆ Finset.range n, ∃ h : E ≃ₗᵢ[ℝ] E, (∀ x, h x - x ∈ (W n).1) ∧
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
        · rw [h3, hWsucc]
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
            refine (hσ n (W n) _ (h1 x)).trans ?_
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
        exact ⟨h, fun x => (hWsucc n).symm ▸ Submodule.mem_sup_left (h1 x), h2⟩
  refine ⟨s, fun n => ⟨hσ𝒢 n (W n), hσ1 n (W n)⟩, fun A x => ?_⟩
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

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations
