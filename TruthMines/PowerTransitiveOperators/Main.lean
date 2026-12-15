import TruthMines.PowerTransitiveOperators.AlternatingTower
import TruthMines.PowerTransitiveOperators.RankOneSpectrum

/-!
# Halmos's All-Powers Invariant Subspace Problem and Negative Resolution of Tcaciuc's Question 1

This module states and proves the headline theorems of `TruthMines.PowerTransitiveOperators` on
`ℓ²(ℕ, ℂ)` (`lp (fun _ : ℕ => ℂ) 2`), stated directly in terms of Mathlib primitives so every
hypothesis, quantifier, and conclusion can be audited without unfolding auxiliary wrappers.

## Main Results

1. **`halmos_all_powers_isp_with_arbitrary_decay_l2`**:
   For **every** positive sequence `φ : ℕ → ℝ` (`∀ k, 0 < φ k`), there exists a bounded linear
   contraction `T : ℓ2 →L[ℂ] ℓ2` (`‖T‖ ≤ 1`) satisfying:
   - **Arbitrary all-`k` power decay**: `∀ k ≥ 1, ‖T ^ k‖ ≤ (φ k) ^ k`;
   - **All-powers transitivity (Halmos's all-powers ISP on `ℓ²`)**: for **every** `m ≥ 1`, the only
     closed `T ^ m`-invariant subspaces of `ℓ²` are `⊥` (`{0}`) and `⊤` (`ℓ²`).

2. **`all_powers_tcaciuc_counterexample_l2`**:
   There exists a single bounded linear contraction `T : ℓ2 →L[ℂ] ℓ2` (`‖T‖ ≤ 1`, with
   `‖T ^ k‖ ≤ (((k + 1 : ℝ) ^ 2)⁻¹) ^ k` for all `k ≥ 1`) such that for **every** integer `m ≥ 1`:
   - `T ^ m` has no non-trivial closed invariant subspaces (`M = ⊥ ∨ M = ⊤`);
   - `T ^ m` is super-quasinilpotent (`∀ C > 0, ∃ M > 0, ∀ n, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / n!)`),
     satisfies `lim_{k → ∞} k ‖(T ^ m) ^ k‖^{1/k} = 0`, and has `spectrum ℂ (T ^ m) = {0}` and
     `spectralRadius ℂ (T ^ m) = 0`;
   - **Negative answer to Tcaciuc's Question 1 (*J. Math. Anal. Appl.* 477 (2019), 187–195)**:
     for **every** bounded rank-one operator `F : ℓ2 →L[ℂ] ℓ2`
     (`Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`) and **every** non-zero scalar
     `α : ℂ` (`α ≠ 0`), `T ^ m + α • F` possesses **infinitely many distinct non-zero complex
     eigenvalues** (`{μ : ℂ | μ ≠ 0 ∧ ∃ v : ℓ2, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}.Infinite`),
     has infinite non-zero spectrum `(spectrum ℂ (T ^ m + α • F) \ {0}).Infinite`, satisfies
     `0 < spectralRadius ℂ (T ^ m + α • F)`, and has trivial spectral-radius stability set
     `{α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}`.

3. **`exists_rank_one_operator_l2`** and **`exists_separable_hilbert_all_powers_tcaciuc`**:
   Non-vacuity witness certifying the existence of rank-one operators on `ℓ²` together with the
   existential separable infinite-dimensional complex Hilbert-space formulation.
-/

open Filter Topology
open scoped ENNReal
open TruthMines.Core.OperatorTheory.CoupledBlocks

noncomputable section

namespace TruthMines.PowerTransitiveOperators

/-- **Theorem 1 (Halmos's All-Powers Invariant Subspace Problem with Arbitrary All-`k` Power Decay
on `ℓ²(ℕ, ℂ)`)**:
For every positive rate sequence `φ : ℕ → ℝ` (`∀ k, 0 < φ k`), there exists a bounded linear
contraction `T : ℓ2 →L[ℂ] ℓ2` (`‖T‖ ≤ 1`) such that `‖T ^ k‖ ≤ (φ k) ^ k` for **every** `k ≥ 1`
and, for **every** integer `m ≥ 1`, the only closed `T ^ m`-invariant subspaces of `ℓ²` are `⊥`
and `⊤`. -/
theorem halmos_all_powers_isp_with_arbitrary_decay_l2 (φ : ℕ → ℝ) (hφ : ∀ k : ℕ, 0 < φ k) :
    ∃ T : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ (φ k) ^ k) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ M : Submodule ℂ ℓ2,
        IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) := by
  obtain ⟨T, _, _, _, hT1, _, _, hdec, _, _, hlat⟩ := exists_all_powers_transitive_with_decay φ hφ
  exact ⟨T, hT1, hdec, hlat⟩

/-- Explicit non-vacuity witness: `ℓ²(ℕ, ℂ)` admits bounded rank-one operators
(`Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`). -/
theorem exists_rank_one_operator_l2 :
    ∃ F : ℓ2 →L[ℂ] ℓ2, Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 := by
  let e₀ : ℓ2 := lp.single 2 0 (1 : ℂ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : (e₀ : ℕ → ℂ) 0 = 0 := by rw [h]; rfl
    simp [e₀] at h0
  refine ⟨rankOneOp e₀ e₀, ?_⟩
  exact (isRankOne_iff_exists_rankOneOp (rankOneOp e₀ e₀)).mpr ⟨e₀, e₀, he₀, he₀, rfl⟩

/-- **Theorem 2 (Unified All-Powers Super-Quasinilpotent Operator & Negative Resolution of
Tcaciuc's Question 1 on `ℓ²(ℕ, ℂ)`)**:
There exists a bounded linear contraction `T : ℓ2 →L[ℂ] ℓ2` (`‖T‖ ≤ 1`) with uniform power decay
`‖T ^ k‖ ≤ (((k + 1 : ℝ) ^ 2)⁻¹) ^ k` for all `k ≥ 1` such that for **every** integer `m ≥ 1`:
1. Every closed `T ^ m`-invariant subspace of `ℓ²` is `⊥` or `⊤`;
2. `∀ C > 0, ∃ M > 0, ∀ n : ℕ, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))`, and
   `lim_{k → ∞} k * ‖(T ^ m) ^ k‖ ^ (1 / k) = 0`;
3. `spectrum ℂ (T ^ m) = {0}` and `spectralRadius ℂ (T ^ m) = 0`;
4. For **every** bounded rank-one operator `F : ℓ2 →L[ℂ] ℓ2`
   (`Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1`) and **every** `α : ℂ` with `α ≠ 0`:
   - `{μ : ℂ | μ ≠ 0 ∧ ∃ v : ℓ2, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}` is infinite;
   - `spectrum ℂ (T ^ m + α • F) \ {0}` is infinite;
   - `0 < spectralRadius ℂ (T ^ m + α • F)`;
   - `{α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0}`. -/
theorem all_powers_tcaciuc_counterexample_l2 :
    ∃ T : ℓ2 →L[ℂ] ℓ2,
      ‖T‖ ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ k → ‖T ^ k‖ ≤ ((((k : ℝ) + 1) ^ 2)⁻¹) ^ k) ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ M : Submodule ℂ ℓ2,
          IsClosed (M : Set ℓ2) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
        (∀ C : ℝ, 0 < C → ∃ M : ℝ, 0 < M ∧
          ∀ n : ℕ, ‖(T ^ m) ^ n‖ ≤ M * (C ^ n / (n.factorial : ℝ))) ∧
        Tendsto (fun k : ℕ => (k : ℝ) * ‖(T ^ m) ^ k‖ ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) ∧
        spectrum ℂ (T ^ m) = {0} ∧
        spectralRadius ℂ (T ^ m) = 0 ∧
        ∀ F : ℓ2 →L[ℂ] ℓ2,
          Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
            (∀ α : ℂ, α ≠ 0 →
              ({μ : ℂ | μ ≠ 0 ∧ ∃ v : ℓ2, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
              (spectrum ℂ (T ^ m + α • F) \ {0}).Infinite ∧
              0 < spectralRadius ℂ (T ^ m + α • F)) ∧
            {α : ℂ | spectralRadius ℂ (T ^ m + α • F) ≤ spectralRadius ℂ (T ^ m)} = {0} := by
  let φ : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ 2)⁻¹
  have hφ : ∀ k : ℕ, 0 < φ k := fun k => by dsimp only [φ]; positivity
  obtain ⟨T, hT1, hdec, hlat⟩ := halmos_all_powers_isp_with_arbitrary_decay_l2 φ hφ
  refine ⟨T, hT1, hdec, fun m hm => ?_⟩
  obtain ⟨hsq, hlim⟩ := isSuperQuasinilpotent_pow_of_inv_sq_decay T hdec hm
  obtain ⟨hspec0, hrad0⟩ :=
    spectrum_and_spectralRadius_of_superQuasinilpotent ℓ2_not_finiteDimensional hsq
  refine ⟨hlat m hm, hsq, hlim, hspec0, hrad0, fun F hF => ?_⟩
  obtain ⟨heig_inf, hrad_pos, hK⟩ :=
    infinite_nonZeroPointSpectrum_of_superQuasinilpotent_transitive
      ℓ2_not_finiteDimensional hsq (hlat m hm) hF
  refine ⟨fun α hα => ?_, hK⟩
  have heig := heig_inf α hα
  exact ⟨heig, heig.mono (nonZeroPointSpectrum_subset_spectrum_diff_zero (T ^ m + α • F)),
    hrad_pos α hα⟩

/-- **Theorem 3 (Separable Infinite-Dimensional Hilbert-Space Formulation)**:
There exists a separable infinite-dimensional complex Hilbert space `H` carrying a bounded
contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`) such that for every `m ≥ 1`, `T ^ m` is quasinilpotent
(`spectrum ℂ (T ^ m) = {0}`), has no non-trivial closed invariant subspaces, and every non-zero
scalar multiple `α • F` (`α ≠ 0`) of every bounded rank-one operator `F : H →L[ℂ] H` perturbs
`T ^ m` to an operator `T ^ m + α • F` with infinitely many distinct non-zero complex eigenvalues
and strictly positive spectral radius. -/
theorem exists_separable_hilbert_all_powers_tcaciuc :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      TopologicalSpace.SeparableSpace H ∧
      ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H,
        ‖T‖ ≤ 1 ∧
        ∀ m : ℕ, 1 ≤ m →
          (∀ M : Submodule ℂ H,
            IsClosed (M : Set H) → (∀ x ∈ M, (T ^ m) x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
          spectrum ℂ (T ^ m) = {0} ∧
          spectralRadius ℂ (T ^ m) = 0 ∧
          ∀ F : H →L[ℂ] H,
            Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 →
              ∀ α : ℂ, α ≠ 0 →
                ({μ : ℂ | μ ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ (T ^ m + α • F) v = μ • v}).Infinite ∧
                0 < spectralRadius ℂ (T ^ m + α • F) := by
  obtain ⟨T, hT1, _, hmain⟩ := all_powers_tcaciuc_counterexample_l2
  refine ⟨ℓ2, inferInstance, inferInstance, inferInstance, ℓ2_separable, ℓ2_not_finiteDimensional,
    T, hT1, fun m hm => ?_⟩
  obtain ⟨hlat, _, _, hspec0, hrad0, hpert⟩ := hmain m hm
  refine ⟨hlat, hspec0, hrad0, fun F hF α hα => ?_⟩
  obtain ⟨heig, _, hrad⟩ := (hpert F hF).1 α hα
  exact ⟨heig, hrad⟩

/-- **Corollary (Direct Negation of Tcaciuc's 2019 Question 1 on `ℓ²(ℕ, ℂ)`)**:
Tcaciuc (*J. Math. Anal. Appl.* **477** (2019), 187–195, Question 1) asked whether every
quasinilpotent bounded operator `Q` on an infinite-dimensional Banach space admits at least one
bounded rank-one operator `F` such that `Q + F` remains quasinilpotent
(`spectrum ℂ (Q + F) = {0}` or `spectralRadius ℂ (Q + F) = 0`, equivalently `K(Q, F) ≠ {0}`).
This is false on `ℓ²(ℕ, ℂ)`. -/
theorem not_tcaciuc_question_one_l2 :
    ¬ (∀ Q : ℓ2 →L[ℂ] ℓ2,
        spectrum ℂ Q = {0} →
        ∃ F : ℓ2 →L[ℂ] ℓ2,
          Module.finrank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
          (spectrum ℂ (Q + F) = {0} ∨ spectralRadius ℂ (Q + F) = 0)) := by
  intro hConj
  obtain ⟨T, _, _, hmain⟩ := all_powers_tcaciuc_counterexample_l2
  obtain ⟨_, _, _, hspec0, _, hpert⟩ := hmain 1 le_rfl
  rw [pow_one] at hspec0 hpert
  obtain ⟨F, hF, hQF⟩ := hConj T hspec0
  obtain ⟨_, hspec_inf, hpos⟩ := (hpert F hF).1 1 one_ne_zero
  rw [one_smul] at hspec_inf hpos
  rcases hQF with hsp | hrad
  · rw [hsp, sdiff_self] at hspec_inf
    exact hspec_inf Set.finite_empty
  · exact hpos.ne' hrad

end TruthMines.PowerTransitiveOperators
