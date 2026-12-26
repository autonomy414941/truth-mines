module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Positive testing of polynomials and the Laplace integral
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

open MeasureTheory Filter Topology

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {u v : ι → ℝ}

/-- The only property of a moment sequence that we need. -/
def Moment (n : ι → ℕ) (u : ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ t : ℝ, 0 < t → 0 ≤ ∑ i, c i * t ^ n i) → 0 ≤ ∑ i, c i * u i

namespace Moment

theorem point (n : ι → ℕ) {x : ℝ} (hx : 0 < x) : Moment n (fun i ↦ x ^ n i) :=
  fun _ h ↦ h x hx

theorem mul (hu : Moment n u) (hv : Moment n v) : Moment n (fun i ↦ u i * v i) := by
  intro c hc
  simp only [← mul_assoc]
  apply hv
  intro t ht
  simp only [mul_right_comm (c _) (u _)]
  apply hu
  intro s hs
  simpa only [mul_pow, mul_assoc] using hc (t * s) (mul_pos ht hs)

theorem const_mul (hu : Moment n u) {r : ℝ} (hr : 0 ≤ r) :
    Moment n (fun i ↦ r * u i) := by
  intro c hc
  simp only [mul_left_comm (c _) r, ← Finset.mul_sum]
  exact mul_nonneg hr (hu c hc)

theorem lim {f : ℕ → ι → ℝ} (hf : ∀ᶠ j in atTop, Moment n (f j))
    (hl : ∀ i, Tendsto (fun j ↦ f j i) atTop (𝓝 (u i))) : Moment n u := by
  intro c hc
  exact ge_of_tendsto (tendsto_finsetSum _ (fun i _ ↦ (hl i).const_mul (c i)))
    (hf.mono (fun j hj ↦ hj c hc))

/-- Multiplication of coefficients by a negative real power of a shifted
exponent preserves nonnegativity on the positive half-line. -/
theorem laplace (n : ι → ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Moment n (fun i ↦ (1 / (r + n i)) ^ b) := by
  intro c hc
  let f (i : ι) (t : ℝ) := t ^ (b - 1) * exp (-((r + n i) * t))
  have hg := Gamma_pos_of_pos hb
  have he (i) : ∫ t : ℝ in Set.Ioi 0, f i t = (1 / (r + n i)) ^ b * Gamma b :=
    integral_rpow_mul_exp_neg_mul_Ioi hb (by positivity)
  have hi (i) : IntegrableOn (f i) (Set.Ioi 0) := by
    by_contra hn
    have := (he i).symm.trans (integral_undef hn)
    exact (show 0 < (1 / (r + n i)) ^ b * Gamma b by positivity).ne' this
  have h : 0 ≤ ∫ t : ℝ in Set.Ioi 0, ∑ i, c i * f i t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    have hpos := mul_nonneg (show 0 ≤ t ^ (b - 1) * exp (-(r * t)) by positivity)
      (hc (exp (-t)) (exp_pos _))
    rw [Finset.mul_sum] at hpos
    refine hpos.trans_eq (sum_congr rfl fun i _ ↦ ?_)
    dsimp [f]
    rw [show -((r + n i) * t) = -(r * t) + n i * (-t) by ring, exp_add, exp_nat_mul]
    ring
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).const_mul (c i))] at h
  simp only [integral_const_mul, he, ← mul_assoc, ← sum_mul] at h
  exact nonneg_of_mul_nonneg_left h hg

end Moment

end TruthMines.Results.ManyAdder
