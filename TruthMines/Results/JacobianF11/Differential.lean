module

public import TruthMines.Results.JacobianF11.Subduction
public import TruthMines.Core.Algebra.Polynomial.Wronskian


/-!
# Differential equation of an exposed auxiliary face

The Euler–Wronskian divisibility theorem removes the large common power.
All subsequent equations have the degree of one basic face.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

open UniqueFactorizationMonoid
open scoped Classical
variable [CharZero K] {B G R : K[X]} {D : ℕ} {d e : ℤ} {c : K}

/-- Euler equation after removal of the power coming from differentiation
of the first component. -/
def Equation (d e : ℤ) (D : ℕ) (B G : K[X]) (c : K) : Prop :=
  C (d : K) * B * derivative G -
    C (((D : ℤ) * d + e : ℤ) : K) * derivative B * G = C c * B ^ (D + 1)

omit [CharZero K] in
theorem Equation.nonzero (h : Equation d e D B G c) (hb : B ≠ 0) (hc : c ≠ 0) : G ≠ 0 := by
  intro he
  unfold Equation at h
  rw [he, map_zero, mul_zero, mul_zero, sub_zero] at h
  exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hb) h.symm

theorem Equation.divide (h : Equation d e D B G c) (hb : B ≠ 0) (hc : c ≠ 0)
    (hd : 0 < d) (he : 0 < e) : B ^ D ∣ G := by
  have hw : ∀ p ∈ normalizedFactors (B ^ (D + 1)), ¬ (p ∣ (1 : K[X])) := by
    intro p hp hu
    exact (irreducible_of_normalized_factor p hp).not_isUnit (isUnit_of_dvd_one hu)
  have hdiv : B ^ (D + 1) ∣ G * B := by
    apply TruthMines.Core.Algebra.Polynomial.Wronskian.dvd_mul_of_euler_wronskian
      (dA := (D : ℤ) * d + e) (μ := 0) (w₂ := -C c)
      (h.nonzero hb hc) hb (pow_ne_zero _ hb) hd he hw
    · rw [show (D : ℤ) * d + e + d - e = d * ((D + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.cast_mul, Int.cast_natCast, map_mul]
      linear_combination -C (d : K) * (derivative_times_power B (D + 1))
    · unfold Equation at h
      rw [Int.cast_zero, map_zero]
      linear_combination -h
  rw [pow_succ] at hdiv
  exact (mul_dvd_mul_iff_right hb).mp hdiv

omit [CharZero K] in
theorem equation_product (d e : ℤ) (D : ℕ) (B R : K[X]) :
    C (d : K) * B * derivative (B ^ D * R) -
        C (((D : ℤ) * d + e : ℤ) : K) * derivative B * (B ^ D * R) =
      B ^ D * (C (d : K) * B * derivative R - C (e : K) * derivative B * R) := by
  rw [derivative_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, map_add, map_mul]
  linear_combination C (d : K) * R * (derivative_times_power B D)

theorem Equation.reduce (h : Equation d e D B G c) (hb : B ≠ 0) (hc : c ≠ 0)
    (hd : 0 < d) (he : 0 < e) :
    ∃ R : K[X], R ≠ 0 ∧ G = B ^ D * R ∧
      C (d : K) * B * derivative R - C (e : K) * derivative B * R = C c * B := by
  obtain ⟨R, hR⟩ := h.divide hb hc hd he
  refine ⟨R, fun hr => h.nonzero hb hc (by rw [hR, hr, mul_zero]), hR, ?_⟩
  unfold Equation at h
  rw [hR, equation_product, pow_succ] at h
  apply mul_left_cancel₀ (pow_ne_zero D hb)
  linear_combination h

/-- Strip the derivative of the leading power. -/
theorem equation_of_powers {m n : ℕ} (idx : Indices m n)
    {a b j ρ : K} (ha : a ≠ 0) (hb : b ≠ 0) (hj : j ≠ 0) (hρ : ρ ≠ 0)
    (hB : B ≠ 0)
    (h : C ρ * (C (m : K) * (C b * B ^ n) ^ (m - 1) * C j) =
      C (((m : ℤ) * d : ℤ) : K) * (C a * B ^ m) * derivative G -
      C (((gap m n : ℤ) * d + e : ℤ) : K) * derivative (C a * B ^ m) * G) :
    ∃ c : K, c ≠ 0 ∧ Equation d e (gap m n) B G c := by
  let c := ρ * b ^ (m - 1) * j / a
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hρ (pow_ne_zero _ hb)) hj) ha
  have hprod : c * a = ρ * b ^ (m - 1) * j := div_mul_cancel₀ _ ha
  refine ⟨c, hc, ?_⟩
  have he := congrArg (C : K →+* K[X]) hprod
  rw [map_mul, map_mul, map_mul, map_pow] at he
  rw [mul_pow, ← pow_mul, ← idx.gap_add, pow_add, Int.cast_mul, Int.cast_natCast, map_mul,
    derivative_C_mul] at h
  have hm : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := idx.lower; omega)
  unfold Equation
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hm) (C_ne_zero.mpr ha)) (pow_ne_zero m hB))
  rw [pow_succ B (gap m n)]
  linear_combination -B * h +
    C (((gap m n : ℤ) * d + e : ℤ) : K) * C a * G * (derivative_times_power B m) -
    C (m : K) * B ^ m * B ^ gap m n * B * he

end
end TruthMines.JacobianF11
