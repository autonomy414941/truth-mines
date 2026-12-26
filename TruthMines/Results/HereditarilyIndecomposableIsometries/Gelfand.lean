module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Isometries with one-point spectrum

Gelfand's theorem for isometries: a surjective linear isometry `T` of a complex Banach space for
which `T - μ` is bijective for every `μ ≠ 1` is the identity.

Write `N = T - 1`. The function `E w = (1 - w N)⁻¹` is entire. Since
`(1 - w N) x = (1 + w) x - w T x`
and `T` is isometric, `‖E w‖ * |‖1 + w‖ - ‖w‖| ≤ 1`. With `w = ζ - 1 / 2` this bounds
`(ζ ^ 2 + ρ ^ 2) E w` on the circle `‖ζ‖ = ρ`, because `‖ζ ^ 2 + ρ ^ 2‖ = 2 ρ |re ζ|` there. The
maximum principle gives `‖E w‖ ≤ 4` everywhere, so `E` is constant by Liouville's theorem.
-/

@[expose] public section

open Metric Set

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- On the circle of radius `ρ` one has `‖ζ ^ 2 + ρ ^ 2‖ = 2 * ρ * |re ζ|`. -/
theorem norm_sq_add_sq_of_norm_eq {ζ : ℂ} {ρ : ℝ} (h : ‖ζ‖ = ρ) :
    ‖ζ ^ 2 + (ρ : ℂ) ^ 2‖ = 2 * ρ * |ζ.re| := by
  have h1 : (ρ : ℂ) ^ 2 = ζ * (starRingEnd ℂ) ζ := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; push_cast; rfl
  have h2 : ζ ^ 2 + (ρ : ℂ) ^ 2 = ζ * ((2 * ζ.re : ℝ) : ℂ) := by
    rw [h1, sq, ← mul_add, Complex.add_conj]
  rw [h2, norm_mul, h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
  ring

/-- The elementary identity `|1 + 2 re w| = |‖1 + w‖ - ‖w‖| * (‖1 + w‖ + ‖w‖)`. -/
theorem abs_one_add_two_re (w : ℂ) :
    |1 + 2 * w.re| = |‖1 + w‖ - ‖w‖| * (‖1 + w‖ + ‖w‖) := by
  have h1 : ‖1 + w‖ ^ 2 - ‖w‖ ^ 2 = 1 + 2 * w.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  have h2 : 0 ≤ ‖1 + w‖ + ‖w‖ := by positivity
  calc |1 + 2 * w.re| = |(‖1 + w‖ - ‖w‖) * (‖1 + w‖ + ‖w‖)| := by rw [← h1]; congr 1; ring
    _ = _ := by rw [abs_mul, abs_of_nonneg h2]

/-- **Gelfand's theorem** for isometries: an isometry with spectrum `{1}` is the identity. -/
theorem eq_one_of_forall_bijective [CompleteSpace X] (T : X ≃ₗᵢ[ℂ] X)
    (hT : ∀ μ : ℂ, μ ≠ 1 → Function.Bijective fun x => T x - μ • x) : T = 1 := by
  let A := X →L[ℂ] X
  let N : A := (T : X →L[ℂ] X) - 1
  have hNx : ∀ x, N x = T x - x := fun x => rfl
  let F : ℂ → A := fun w => 1 - w • N
  have hFx : ∀ w x, F w x = (1 + w) • x - w • T x := fun w x => by
    change x - w • (T x - x) = _
    rw [smul_sub, add_smul, one_smul]; abel
  have hunit : ∀ w, IsUnit (F w) := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [F]
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have h1 : (1 + w) / w ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hw] at h
      simp at h
    have h2 : ∀ x, F w x = (-w) • (T x - ((1 + w) / w) • x) := fun x => by
      rw [hFx, smul_sub, smul_smul, neg_mul, mul_div_cancel₀ _ hw, neg_smul, neg_smul]; abel
    have h3 : (F w : X → X) = (fun x => (-w) • x) ∘ fun x => T x - ((1 + w) / w) • x := by
      ext x; exact h2 x
    rw [h3]
    exact (MulAction.bijective₀ (neg_ne_zero.mpr hw)).comp (hT _ h1)
  let E : ℂ → A := fun w => Ring.inverse (F w)
  have hEF : ∀ w, F w * E w = 1 := fun w => Ring.mul_inverse_cancel _ (hunit w)
  have hdiff : Differentiable ℂ E := by
    intro w
    have h1 : DifferentiableAt ℂ (Ring.inverse : A → A) (F w) := differentiableAt_inverse (hunit w)
    have h2 : DifferentiableAt ℂ F w := by fun_prop
    exact h1.comp w h2
  -- the bound coming from `T` being isometric
  have hbound : ∀ w, |‖1 + w‖ - ‖w‖| * ‖E w‖ ≤ 1 := by
    intro w
    rcases eq_or_ne (|‖1 + w‖ - ‖w‖|) 0 with h0 | h0
    · rw [h0]; simp
    have hpos : 0 < |‖1 + w‖ - ‖w‖| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    rw [mul_comm, ← le_div_iff₀ hpos]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h1 : F w (E w x) = x := by
      change (F w * E w) x = x
      rw [hEF]; rfl
    have h2 : |‖1 + w‖ - ‖w‖| * ‖E w x‖ ≤ ‖x‖ := by
      calc |‖1 + w‖ - ‖w‖| * ‖E w x‖ = |‖(1 + w) • E w x‖ - ‖w • T (E w x)‖| := by
            rw [norm_smul, norm_smul, T.norm_map, ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _)]
        _ ≤ ‖(1 + w) • E w x - w • T (E w x)‖ := abs_norm_sub_norm_le _ _
        _ = ‖x‖ := by rw [← hFx, h1]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos, mul_comm]
    exact h2
  -- the bound on a circle, and by the maximum principle inside it
  have hcirc : ∀ ρ : ℝ, 0 < ρ → ∀ ζ ∈ closedBall (0 : ℂ) ρ,
      ‖(ζ ^ 2 + (ρ : ℂ) ^ 2) • E (ζ - 1 / 2)‖ ≤ ρ * (2 * ρ + 1) := by
    intro ρ hρ ζ hζ
    have hd : Differentiable ℂ fun ζ : ℂ => (ζ ^ 2 + (ρ : ℂ) ^ 2) • E (ζ - 1 / 2) := by
      have : Differentiable ℂ fun ζ : ℂ => E (ζ - 1 / 2) := hdiff.comp (by fun_prop)
      fun_prop
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
      hd.diffContOnCl (fun z hz => ?_) (by rwa [closure_ball _ hρ.ne'])
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
    let w := z - 1 / 2
    have h1 : 1 + 2 * w.re = 2 * z.re := by simp [w]; ring
    have h2 : ‖1 + w‖ + ‖w‖ ≤ 2 * ρ + 1 := by
      have e1 : (1 : ℂ) + w = z + 1 / 2 := by simp only [w]; ring
      have e2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have h3 : ‖1 + w‖ ≤ ρ + 1 / 2 := by
        rw [e1, ← hz, ← e2]; exact norm_add_le _ _
      have h4 : ‖w‖ ≤ ρ + 1 / 2 := by
        rw [← hz, ← e2]; exact norm_sub_le _ _
      linarith
    have h3 : 2 * |z.re| * ‖E w‖ ≤ 2 * ρ + 1 := by
      calc 2 * |z.re| * ‖E w‖ = |1 + 2 * w.re| * ‖E w‖ := by rw [h1, abs_mul, abs_two]
        _ = (|‖1 + w‖ - ‖w‖| * ‖E w‖) * (‖1 + w‖ + ‖w‖) := by rw [abs_one_add_two_re]; ring
        _ ≤ 1 * (2 * ρ + 1) := mul_le_mul (hbound w) h2 (by positivity) zero_le_one
        _ = 2 * ρ + 1 := one_mul _
    calc ‖(z ^ 2 + (ρ : ℂ) ^ 2) • E w‖ = ρ * (2 * |z.re| * ‖E w‖) := by
          rw [norm_smul, norm_sq_add_sq_of_norm_eq hz]; ring
      _ ≤ ρ * (2 * ρ + 1) := mul_le_mul_of_nonneg_left h3 hρ.le
  have hbdd : ∀ w, ‖E w‖ ≤ 4 := by
    intro w
    let ζ := w + 1 / 2
    let ρ := 2 * ‖ζ‖ + 1
    have hρ : 1 ≤ ρ := by simp only [ρ]; linarith [norm_nonneg ζ]
    have h1 := hcirc ρ (by linarith) ζ (by
      rw [mem_closedBall_zero_iff]; simp only [ρ]; linarith [norm_nonneg ζ])
    have e1 : ζ - 1 / 2 = w := by simp only [ζ]; ring
    rw [e1, norm_smul] at h1
    have h2 : 3 / 4 * ρ ^ 2 ≤ ‖ζ ^ 2 + (ρ : ℂ) ^ 2‖ := by
      have h3 : ‖(ρ : ℂ) ^ 2‖ - ‖ζ ^ 2‖ ≤ ‖ζ ^ 2 + (ρ : ℂ) ^ 2‖ := by
        have := norm_sub_norm_le ((ρ : ℂ) ^ 2) (-ζ ^ 2)
        rw [sub_neg_eq_add, add_comm, norm_neg] at this
        exact this
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at h3
      have h4 : ‖ζ‖ ≤ ρ / 2 := by simp only [ρ]; linarith
      nlinarith [norm_nonneg ζ]
    have h3 : 3 / 4 * ρ ^ 2 * ‖E w‖ ≤ ρ * (2 * ρ + 1) :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
    have h4 : 3 / 4 * ρ * ‖E w‖ ≤ 2 * ρ + 1 := by
      have : ρ * (3 / 4 * ρ * ‖E w‖) ≤ ρ * (2 * ρ + 1) := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    by_contra hcon
    push Not at hcon
    nlinarith
  have hconst : E 1 = E 0 := hdiff.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨4, by rintro _ ⟨w, rfl⟩; exact hbdd w⟩) 1 0
  have h0 : E 0 = 1 := by simp [E, F]
  have h1 : F 1 = 1 := by
    have := hEF 1
    rwa [hconst, h0, mul_one] at this
  ext x
  have h2 : F 1 x = x := by rw [h1]; rfl
  rw [hFx, one_smul, add_smul, one_smul] at h2
  have h3 : x - T x = 0 := by
    have : x + x - T x = x + (x - T x) := by abel
    rw [this] at h2
    simpa using h2
  exact (sub_eq_zero.mp h3).symm

end TruthMines.Results.HereditarilyIndecomposableIsometries
