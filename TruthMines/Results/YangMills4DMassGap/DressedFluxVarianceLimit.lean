/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DressedFluxDiagonalVariance
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Vanishing variance with actual finite flux probabilities

The direction comparison is in the physical finite flux law. Positive
limiting class weights suffice to pass to the uniform comparison; the
law convergence and the physical diagonal-direction estimates remain
explicit, not consequences of the spectral cluster alone.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open scoped Topology BigOperators Classical
open Filter
open TruthMines.Core.InformationTheory.UniformAverage

/-- On a fixed finite label set with positive limiting probabilities,
vanishing weighted squared error gives vanishing uniform squared error. -/
theorem finite_weighted_error_to_uniform {ι : Type} [Fintype ι] [Nonempty ι]
    (p : ℕ → ι → ℝ) (e : ℕ → ι → ℝ) (q : ℝ) (hq : 0 < q)
    (hp0 : ∀ n i, 0 ≤ p n i) (he0 : ∀ n i, 0 ≤ e n i)
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 q))
    (he : Tendsto (fun n => ∑ i, p n i*e n i) atTop (𝓝 0)) :
    Tendsto (fun n => avg (e n)) atTop (𝓝 0) := by
  have hi (i : ι) : Tendsto (fun n => e n i) atTop (𝓝 0) := by
    have hp' : ∀ᶠ n in atTop, q/2 ≤ p n i :=
      (hp i).eventually (eventually_ge_nhds (show q/2 < q by linarith))
    have hh : ∀ᶠ n in atTop, e n i ≤ (∑ j, p n j*e n j)/(q/2) := by
      filter_upwards [hp'] with n hn
      apply (le_div_iff₀ (by positivity : 0 < q/2)).2
      calc
        _ ≤ p n i*e n i := by
          rw [mul_comm (e n i)]
          exact mul_le_mul_of_nonneg_right hn (he0 _ _)
        _ ≤ _ := Finset.single_le_sum (f:=fun j => p n j*e n j) (fun j _ => mul_nonneg (hp0 _ _) (he0 _ _))
          (Finset.mem_univ i)
    apply squeeze_zero' (Eventually.of_forall fun n => he0 n i) hh
    simpa using he.div_const (q/2)
  simp_rw [Fintype.expect_eq_sum_div_card]
  have hs : Tendsto (fun n => ∑ i, e n i) atTop (𝓝 (∑ _ : ι, (0:ℝ))) :=
    tendsto_finsetSum _ (fun i _ => hi i)
  simpa using hs.div_const (Fintype.card ι : ℝ)

variable {A : Type} [Fintype A] [Nonempty A]

/-- The diagonal-direction conclusion of section 4.4, under actual
convergence of the flux law and actual comparison errors. -/
theorem diagonalFlux_variance_tendsto_zero
    (f0 f1 f2 : ℕ → Triple A → ℝ) (p : ℕ → SixFlux A → ℝ)
    (hp0 : ∀ n x, 0 ≤ p n x)
    (hp : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 ((Fintype.card (SixFlux A) : ℝ)⁻¹)))
    (h01 : Tendsto (fun n => ∑ x, p n x*(f0 n (direction0 x)-f1 n (direction1 x))^2)
      atTop (𝓝 0))
    (h02 : Tendsto (fun n => ∑ x, p n x*(f0 n (direction0 x)-f2 n (direction2 x))^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => avg (fun x => (f0 n x-avg (f0 n))^2)) atTop (𝓝 0) := by
  let e1 := fun n x => (f0 n (direction0 x)-f1 n (direction1 x))^2
  let e2 := fun n x => (f0 n (direction0 x)-f2 n (direction2 x))^2
  have hq : 0 < (Fintype.card (SixFlux A) : ℝ)⁻¹ := by positivity
  have h1 := finite_weighted_error_to_uniform p e1 _ hq hp0 (fun _ _=>sq_nonneg _) hp h01
  have h2 := finite_weighted_error_to_uniform p e2 _ hq hp0 (fun _ _=>sq_nonneg _) hp h02
  apply squeeze_zero (fun n => avg_nonneg (fun _=>sq_nonneg _))
    (fun n => diagonal_flux_variance (f0 n) (f1 n) (f2 n) le_rfl le_rfl)
  simpa using (h1.const_mul 6).add (h2.const_mul 4)

/-- In a fixed finite flux class, the centered mean error goes to zero
provided its true conditional squared-error sum goes to zero and the
limiting class probability is positive. -/
theorem weighted_sector_error_tendsto_zero {ι : Type} [Fintype ι] [Nonempty ι]
    (p x : ℕ → ι → ℝ) (m : ℕ → ℝ) (q : ℝ) (hq : 0 < q)
    (hp0 : ∀ n i, 0 ≤ p n i)
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 q))
    (he : Tendsto (fun n => ∑ i, p n i*(x n i-m n)^2) atTop (𝓝 0))
    (i : ι) : Tendsto (fun n => x n i-m n) atTop (𝓝 0) := by
  have hmean := finite_weighted_error_to_uniform p (fun n i => (x n i-m n)^2)
    q hq hp0 (fun _ _=>sq_nonneg _) hp he
  have hcard : 0 < (Fintype.card ι : ℝ) := by positivity
  have ht : Tendsto (fun n => ∑ j, (x n j-m n)^2) atTop (𝓝 0) := by
    have hh := hmean.const_mul (Fintype.card ι : ℝ)
    simp_rw [Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ hcard.ne',mul_zero] at hh
    exact hh
  have hs : Tendsto (fun n => (x n i-m n)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _=>sq_nonneg _) (fun n =>
      Finset.single_le_sum (fun j _=>sq_nonneg (x n j-m n)) (Finset.mem_univ i)) ht
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hs
  change Tendsto (fun n => Real.sqrt ((x n i-m n)^2)) atTop (𝓝 (Real.sqrt 0)) at hnorm
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)

end TruthMines.Results.YangMills4DMassGap.DressedFlux
