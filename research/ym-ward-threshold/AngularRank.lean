import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Angular growth and positivity

Finite and sequence results for allwords.tex. These include the
discrete convexity implication at all orders. The analytic inputs,
the spectrum argument and the Hilbert spaces are treated on paper.
-/

set_option autoImplicit false
noncomputable section
namespace AngularRank

/-- A nonzero positive leading form remains positive after changing
the reflection frame. Here the multiple of four is 4*m. -/
theorem competing_frames {m : ℕ} {x : ℝ} (hx : 0 < x)
    (hd : 0 ≤ (-1 : ℝ)^m*x) : 8 ∣ 4*m := by
  rcases Nat.even_or_odd m with h|h
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, by omega⟩
  rw [h.neg_one_pow] at hd
  linarith

/-- CS convexity implies persistence of the first nonzero increment. -/
theorem persist (f : ℕ → ℕ)
    (hc : ∀ j, 2*f (j+1) ≤ f j + f (j+2))
    {j : ℕ} (h : f j + 8 ≤ f (j+1)) (k : ℕ) :
    f (j+k) + 8 ≤ f (j+k+1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hh := hc (j+k)
    change f (j+k+1) + 8 ≤ f (j+k+2)
    omega

/-- A positive increment gives an eventual slope at least eight. -/
theorem slope (f : ℕ → ℕ)
    (hc : ∀ j, 2*f (j+1) ≤ f j + f (j+2))
    {j : ℕ} (h : f j + 8 ≤ f (j+1)) (k : ℕ) :
    8*k ≤ f (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := persist f hc h k
    rw [← Nat.add_assoc]
    omega

/-- No positive increment fits under a strictly smaller fixed slope. -/
theorem no_jump (f : ℕ → ℕ)
    (hc : ∀ j, 2*f (j+1) ≤ f j + f (j+2))
    {b : ℝ} (hb : b < 8) (hu : ∀ j : ℕ, (f j : ℝ) ≤ b*j)
    (j : ℕ) : ¬ f j + 8 ≤ f (j+1) := by
  intro h
  have hp : 0 < 8-b := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (b*j/(8-b))
  have h₁ := (div_lt_iff₀ hp).mp hk
  have h₂ : 8*(k:ℝ) ≤ (f (j+k) : ℝ) := by
    exact_mod_cast slope f hc h k
  have h₃ := hu (j+k)
  rw [Nat.cast_add] at h₃
  linarith

/-- Complete rank collapse once the two reflection-frame signs,
the CS inequality and the uniform angular growth bound are known. -/
theorem rotation (f : ℕ → ℕ) (h₀ : f 0 = 0)
    (hd : ∀ j, 8 ∣ f j)
    (hc : ∀ j, 2*f (j+1) ≤ f j + f (j+2))
    {D : ℝ} (hD : D < 5)
    (hu : ∀ j : ℕ, (f j : ℝ) ≤ 2*(D-1)*j)
    (j : ℕ) : f j = 0 := by
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have hj := no_jump f hc (by linarith : 2*(D-1) < 8) hu j
    obtain ⟨k, hk⟩ := hd (j+1)
    omega

/-- Sharpness of a fixed slope requirement in the recurrence. -/
theorem pointwise_slack :
    let f : ℕ → ℕ := fun j => 8*(j-1)
    f 2 > 0 ∧ (∀ j, 2*f (j+1) ≤ f j + f (j+2)) ∧
      (∀ j, 8 ∣ f j) ∧ (∀ j, 0 < j → f j < 8*j) := by
  dsimp
  refine ⟨by decide, fun j => by omega, fun j => ⟨j-1, rfl⟩,
    fun j _ => by omega⟩

/-- A tilted propagation step is damped by the original heat at
the smaller time c - s, where c = cosh of the rapidity and s its
nonnegative hyperbolic sine. -/
theorem tilted_heat {E p c s a t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hcone : |p| ≤ E)
    (ha : a ≤ t*(c-s)) :
    a*E ≤ t*(c*E+s*p) := by
  have he := (abs_nonneg p).trans hcone
  have hm := (neg_le_abs p).trans hcone
  have h := mul_le_mul_of_nonneg_left hm hs
  have h₁ := mul_le_mul_of_nonneg_right ha he
  have h₂ := mul_le_mul_of_nonneg_left h ht
  linarith

end AngularRank
