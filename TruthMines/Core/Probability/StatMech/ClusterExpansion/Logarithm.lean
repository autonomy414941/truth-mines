module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The Taylor series of a logarithm at the boundary of a disc without zeros

Let `f` be an entire function with `f 0 = 1` and without zeros in the closed unit disc. Then `f` has
a holomorphic logarithm on a larger disc, so the Taylor series of this logarithm converges at `1`.
`exists_hasSum_log` states this for any sequence `u` which satisfies the recursion
`f⁽ⁿ⁺¹⁾(0) = ∑ k ≤ n, (n choose k) u (k + 1) f⁽ⁿ⁻ᵏ⁾(0)` for the derivatives of the logarithm at `0`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset Metric Nat Filter Topology

/-- Let `u` satisfy the recursion for the derivatives at `0` of the logarithm of the entire function
`f`. If `f` has no zeros in the closed unit disc, then `∑ n, u n / n!` converges to a logarithm of
`f 1`. -/
theorem exists_hasSum_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h₀ : f 0 = 1)
    (hne : ∀ z, ‖z‖ ≤ 1 → f z ≠ 0) {u : ℕ → ℂ} (hu₀ : u 0 = 0)
    (hu : ∀ n, iteratedDeriv (n + 1) f 0 =
      ∑ k ∈ range (n + 1), n.choose k * u (k + 1) * iteratedDeriv (n - k) f 0) :
    ∃ S, HasSum (fun n ↦ u n / n !) S ∧ Complex.exp S = f 1 := by
  obtain ⟨R, hR, hRf⟩ : ∃ R > (1 : ℝ), ∀ z ∈ ball (0 : ℂ) R, f z ≠ 0 := by
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
      (isOpen_ne_fun hf.continuous continuous_const) (fun z hz ↦ hne z (by simpa using hz))
    refine ⟨δ + 1, by linarith, fun z hz ↦ h ?_⟩
    rwa [thickening_closedBall hδ zero_le_one]
  have hR₀ : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  have hR₁ : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have hg : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) (ball 0 R) :=
    (hf.contDiff.differentiable_deriv_two).differentiableOn.div hf.differentiableOn hRf
  obtain ⟨h, hh₀, hh⟩ := hg.isExactOn_ball.with_val_at 0 0
  -- `f` is the exponential of `h`
  have hexp : ∀ z ∈ ball (0 : ℂ) R, f z = Complex.exp (h z) := by
    have h₁ : ∀ z ∈ ball (0 : ℂ) R,
        HasDerivAt (fun z ↦ f z * Complex.exp (-h z)) 0 z := by
      intro z hz
      convert (hf z).hasDerivAt.mul ((hh z hz).neg.cexp) using 1
      field_simp [hRf z hz]
      ring
    intro z hz
    have h₂ := (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun z ↦ f z * Complex.exp (-h z))
      (fun z hz ↦ (h₁ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hz]
        ext
        simpa using (h₁ z hz).deriv) hz hR₀
    simp only [h₀, hh₀, neg_zero, Complex.exp_zero, mul_one] at h₂
    rw [Complex.exp_neg, mul_inv_eq_one₀ (Complex.exp_ne_zero _)] at h₂
    exact h₂
  -- the derivatives of `h` at `0`
  have hball : ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds hR₀
  have hd (n : ℕ) : iteratedDeriv (n + 1) h 0 =
      iteratedDeriv n (fun z ↦ deriv f z / f z) 0 := by
    rw [iteratedDeriv_succ']
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (eventually_of_mem hball fun z hz ↦ (hh z hz).deriv)
  have hrec (n : ℕ) : iteratedDeriv (n + 1) f 0 = ∑ k ∈ range (n + 1),
      n.choose k * iteratedDeriv (k + 1) h 0 * iteratedDeriv (n - k) f 0 := by
    have h₁ : deriv f =ᶠ[𝓝 0] (fun z ↦ deriv f z / f z) * f :=
      eventually_of_mem hball fun z hz ↦ (div_mul_cancel₀ _ (hRf z hz)).symm
    rw [iteratedDeriv_succ', h₁.iteratedDeriv_eq n, iteratedDeriv_mul
      ((hg.contDiffOn isOpen_ball).contDiffAt hball) hf.contDiff.contDiffAt]
    simp only [hd]
  have hcoeff (n : ℕ) : iteratedDeriv (n + 1) h 0 = u (n + 1) := by
    induction n using Nat.strong_induction_on with | _ n ih
    have h₁ := (hrec n).symm.trans (hu n)
    rw [sum_range_succ, sum_range_succ,
      sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.1 hk)]] at h₁
    simpa [h₀] using h₁
  have hsum := Complex.hasSum_taylorSeries_on_ball
    (fun z hz ↦ (hh z hz).differentiableAt.differentiableWithinAt) hR₁
  refine ⟨h 1, ?_, (hexp 1 hR₁).symm⟩
  convert hsum using 2 with n
  cases n with
  | zero => simp [hu₀, hh₀]
  | succ n => simp [hcoeff, div_eq_inv_mul]

end TruthMines.Core.Probability.StatMech
