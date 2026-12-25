module

public import TruthMines.Core.Probability.StatMech.ContinuousGas.Activity

/-!
# The Kirkwood–Salsburg equations

* `hasSum_reducedCorrelation_cons`: at small activity, the correlation functions satisfy the
  Kirkwood–Salsburg equations. The volume may be infinite.

The coefficients are defined by a recursion which is the expansion of these equations in powers of
the activity. The proof sums over the orders, with the bounds for the coefficients.

References: O. Penrose, *Convergence of fugacity expansions for fluids and lattice gases*, J. Math.
Phys. 4 (1963) 1312–1320; D. Ruelle, *Correlation functions of classical gases*, Ann. Phys. 25
(1963) 109–120; D. Ruelle, *Statistical Mechanics: Rigorous Results*, Benjamin, 1969, Chapter 4.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset MeasureTheory
open scoped Nat

variable {X : Type*} [MeasurableSpace X] {g : X → X → ℝ} {b C : ℝ} {μ : Measure X}

/-- **The Kirkwood–Salsburg equations** for the correlation functions at small activity, in any
volume. -/
theorem hasSum_reducedCorrelation_cons [SigmaFinite μ] (hg : IsStableFactor g b)
    (hμ : IsRegularFactor g μ C) {z : ℂ} (hz : Real.exp 1 * (C * b ^ 2 * ‖z‖) ≤ 1) (x : X)
    (L : List X) :
    HasSum (fun m : ℕ ↦ ((L.map (g x)).prod : ℂ) * (z ^ m / m ! *
        ∫ u : Fin m → X, ((∏ i, (g x (u i) - 1) : ℝ) : ℂ) *
          reducedCorrelation g μ z (L ++ List.ofFn u) ∂Measure.pi fun _ ↦ μ))
      (reducedCorrelation g μ z (x :: L)) := by
  have : Nonempty X := ⟨x⟩
  have hC := hμ.nonneg
  set B : ℕ → ℕ → ℝ := fun m j ↦
    C ^ j * treeNumber (L.length + m) j * (b ^ 2) ^ (L.length + m + j) with hB
  have hB₀ (m j : ℕ) : 0 ≤ B m j := by
    have := treeNumber_nonneg (L.length + m) j
    positivity
  have hBle (m j : ℕ) (u : Fin m → X) : |clusterCoeff g μ j (L ++ List.ofFn u)| ≤ B m j := by
    have h₁ := abs_clusterCoeff_le hg hμ j (L ++ List.ofFn u)
    rw [List.length_append, List.length_ofFn] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ hg.one_le) (Nat.sub_le _ _)) ?_)
    exact mul_nonneg (by positivity) (treeNumber_nonneg _ _)
  set I : ℕ → ℕ → ℝ := fun m j ↦ ∫ u : Fin m → X, (∏ i, (g x (u i) - 1)) *
    clusterCoeff g μ j (L ++ List.ofFn u) ∂Measure.pi fun _ ↦ μ with hI
  set A : ℕ × ℕ → ℂ := fun p ↦ z ^ p.1 / p.1 ! * (I p.1 p.2 * z ^ p.2) with hA
  set U : ℕ × ℕ → ℝ := fun p ↦ ‖z‖ ^ p.1 / p.1 ! * (C ^ p.1 * B p.1 p.2 * ‖z‖ ^ p.2) with hU
  have hU₀ (p : ℕ × ℕ) : 0 ≤ U p := by
    have := hB₀ p.1 p.2
    positivity
  have hAU (p : ℕ × ℕ) : ‖A p‖ ≤ U p := by
    have h₁ := hμ.abs_integral_le x (hB₀ p.1 p.2) (hBle p.1 p.2)
    simp only [hA, hU, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr
  have hUk (k : ℕ) : ∑ p ∈ antidiagonal k, U p =
      (b ^ 2) ^ L.length * (treeNumber (L.length + 1) k * (C * b ^ 2 * ‖z‖) ^ k) := by
    rw [treeNumber_succ, sum_mul, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [hU, hB, ← hp, pow_add, mul_pow]
    ring
  have hUs : Summable U := by
    refine HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.1
      ((summable_sigma_of_nonneg fun _ ↦ hU₀ _).2 ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩)
    refine ((summable_treeNumber (by positivity) hz (L.length + 1)).mul_left
      ((b ^ 2) ^ L.length)).congr fun k ↦ ?_
    rw [tsum_fintype, ← hUk k]
    exact (sum_coe_sort (antidiagonal k) U).symm
  have hAs : Summable A := Summable.of_norm_bounded hUs hAU
  have hAsum : ((L.map (g x)).prod : ℂ) * ∑' p, A p = reducedCorrelation g μ z (x :: L) := by
    have h₁ : ∑' p, A p = ∑' k : ℕ, ∑' p : antidiagonal k, A p :=
      (HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq A).symm.trans
        ((HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 hAs).tsum_sigma'
          fun k ↦ (hasSum_fintype _).summable)
    rw [h₁, reducedCorrelation, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, sum_coe_sort (antidiagonal k) A, clusterCoeff_cons,
      sum_fin_eq_sum_antidiagonal k fun m j ↦ (m ! : ℝ)⁻¹ * I m j]
    push_cast
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun p hp ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [hA, ← hp, pow_add]
    ring
  rw [← hAsum]
  refine HasSum.mul_left _ (hAs.hasSum.prod_fiberwise fun m ↦ HasSum.mul_left _ ?_)
  have h₁ := hasSum_integral_of_summable_integral_norm (μ := Measure.pi fun _ : Fin m ↦ μ)
    (F := fun j u ↦ (((∏ i, (g x (u i) - 1)) * clusterCoeff g μ j (L ++ List.ofFn u) : ℝ) : ℂ) *
      z ^ j) (fun j ↦ ?_) ?_
  · convert h₁ using 1
    · ext j
      rw [integral_mul_const, integral_complex_ofReal]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [reducedCorrelation, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      push_cast
      ring
  · refine (Integrable.ofReal ?_).mul_const _
    exact hμ.integrable_mul x (hBle m j)
      ((measurableOnTuples_clusterCoeff hg.measurable μ j).append_left L m)
  · refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_treeNumber (by positivity) hz (L.length + m)).mul_left
        (C ^ m * (b ^ 2) ^ (L.length + m)))
    simp only [norm_mul (Complex.ofReal _), norm_pow, Complex.norm_real, Real.norm_eq_abs,
      integral_mul_const]
    refine (mul_le_mul_of_nonneg_right (hμ.integral_abs_mul_le x (hB₀ m j) (hBle m j))
      (pow_nonneg (norm_nonneg z) j)).trans_eq ?_
    simp only [hB, pow_add, mul_pow]
    ring

end TruthMines.Core.Probability.StatMech.ContinuousGas
