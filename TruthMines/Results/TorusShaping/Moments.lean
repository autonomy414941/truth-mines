module

public import TruthMines.Results.TorusShaping.Circle
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Positive frequencies on finite grids

We need only the vanishing moments of ordinary polynomials with zero constant
term. The definition below is their linear test on arbitrary finite Fourier grids.
This avoids manipulating a second set of polynomial coefficients.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

/-- Every linear test on a finite grid killing frequencies 1 through d
also kills A on that grid. -/
def PositiveFreq (d : ℕ) (A : ℂ → ℂ) : Prop :=
  ∀ (N : ℕ) (w : ℕ → ℂ),
    (∀ a : ℕ, 0 < a → a ≤ d → ∑ j ∈ range N, w j * pt N j ^ a = 0) →
    ∑ j ∈ range N, w j * A (pt N j) = 0

variable {d : ℕ} {A : ℂ → ℂ}

theorem PositiveFreq.term (u : ℂ) {a : ℕ} (h : 0 < a) (ha : a ≤ d) :
    PositiveFreq d (fun z => (u * z) ^ a) := by
  intro N w van
  calc
    _ = u ^ a * ∑ j ∈ range N, w j * pt N j ^ a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [mul_pow]
      ring
    _ = 0 := by rw [van a h ha, mul_zero]

theorem PositiveFreq.const_mul (c : ℂ) (hA : PositiveFreq d A) :
    PositiveFreq d (fun z => c * A z) := by
  intro N w van
  simp_rw [mul_left_comm (w _) c, ← mul_sum]
  rw [hA N w van, mul_zero]

theorem PositiveFreq.sum {ι : Type} {s : Finset ι} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, PositiveFreq d (f i)) :
    PositiveFreq d (fun z => ∑ i ∈ s, f i z) := by
  intro N w van
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i hi => h i hi N w van

/-- Raising 1 + A to a power retains the constant term and shifts positive
frequencies by at most k*d. The strict grid-size bound prevents wraparound. -/
theorem PositiveFreq.moment (hA : PositiveFreq d A) {N : ℕ} (k a : ℕ)
    (hN : a + k * d < N) :
    ∑ j ∈ range N, pt N j ^ a * (1 + A (pt N j)) ^ k = if a = 0 then (N : ℂ) else 0 := by
  induction k generalizing a with
  | zero =>
    by_cases ha : a = 0
    · simp [ha]
    · simp only [ha, ↓reduceIte, pow_zero, mul_one]
      exact grid_cancel (Nat.pos_of_ne_zero ha) (by simpa using hN)
  | succ k ih =>
    rw [Nat.succ_mul] at hN
    let w := fun j => pt N j ^ a * (1 + A (pt N j)) ^ k
    have hz : ∑ j ∈ range N, w j * A (pt N j) = 0 := by
      apply hA
      intro r hr hr'
      calc
        _ = ∑ j ∈ range N, pt N j ^ (a + r) * (1 + A (pt N j)) ^ k := by
          apply sum_congr rfl
          intro j _
          unfold w
          rw [pow_add]
          ring
        _ = 0 := by rw [ih (a + r) (by omega)]; simp [hr.ne']
    simp_rw [pow_succ _ k, ← mul_assoc, mul_add, mul_one, sum_add_distrib]
    rw [show ∑ j ∈ range N, pt N j ^ a * (1 + A (pt N j)) ^ k * A (pt N j) = 0 from hz,
      add_zero]
    exact ih a (by omega)

/-- The kernel of the triangular transform has diagonal one and vanishes
strictly above it after real-part projection as well. -/
theorem PositiveFreq.triangular (hA : PositiveFreq d A) {N k n : ℕ}
    (hN : n + k * d < N) {t i : ℕ} (hti : t ≤ i) (hi : i ≤ n) :
    ∑ j ∈ range N, (1 + A (pt N j)) ^ k * pt N j ^ i * conj (pt N j) ^ t =
      if i = t then (N : ℂ) else 0 := by
  calc
    _ = ∑ j ∈ range N, pt N j ^ (i-t) * (1 + A (pt N j)) ^ k := by
      apply sum_congr rfl
      intro j _
      have hv : pt N j ^ i * conj (pt N j) ^ t = pt N j ^ (i-t) := by
        calc
          _ = pt N j ^ (i-t+t) * conj (pt N j) ^ t := by rw [Nat.sub_add_cancel hti]
          _ = _ := by rw [pow_add, mul_assoc, conj_cancel_pow (norm_pt _ _), mul_one]
      rw [mul_assoc, hv, mul_comm]
    _ = _ := by
      rw [hA.moment k (i-t) (by omega)]
      simp only [show i-t = 0 ↔ i = t by omega]

end TruthMines.Results.TorusShaping

end
