module

public import TruthMines.Results.JacobianF11.Commutation
public import TruthMines.Results.JacobianF11.Principal
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity


/-!
# Extracting the basic polynomial from the face powers

The identity n + 1 = 3m makes the common factor a polynomial quotient.
A second quotient extracts a linear factor on a pole edge, since three times
the auxiliary exponent is one more than a multiple of seven.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable {f g : K[X]} {m n : ℕ}

theorem Indices.extract (h : Indices m n) {c : K} (hc : c ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (he : g ^ m = C c * f ^ n) :
    ∃ B : K[X], B ≠ 0 ∧ f = C c * B ^ m ∧ g = C (c ^ 3) * B ^ n := by
  have e : (f ^ 3) ^ m * C c = g ^ m * f := by
    rw [he, ← pow_mul, ← h.rel, pow_succ]
    ring
  have hdvd : g ∣ f ^ 3 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := m)
      (by have := h.lower; omega)).mp
    refine ⟨f * C c⁻¹, ?_⟩
    rw [← mul_assoc, ← e, mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  obtain ⟨B, hB⟩ := hdvd
  have hb : B ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hB
    exact pow_ne_zero 3 hf hB
  have h₁ : f = C c * B ^ m := by
    rw [hB, mul_pow] at e
    apply mul_left_cancel₀ (pow_ne_zero m hg)
    linear_combination -e
  have h₂ : g = C (c ^ 3) * B ^ n := by
    rw [h₁, mul_pow, ← pow_mul, mul_comm m 3, ← h.rel, pow_succ B n, ← mul_assoc, ← map_pow] at hB
    exact (mul_right_cancel₀ hb hB).symm
  exact ⟨B, hb, h₁, h₂⟩

theorem seventh_of_auxiliary {D : ℕ} {c : K} (hc : c ≠ 0)
    (hf : f ≠ 0) (he : g ^ 7 = C c * f ^ (7 * D + 5)) :
    ∃ (B : K[X]) (b : K), b ≠ 0 ∧ f = C b * B ^ 7 := by
  let u := 3 * D + 2
  have h₁ : (g ^ 3) ^ 7 = (f ^ u) ^ 7 * (C (c ^ 3) * f) := by
    have eq : (7 * D + 5) * 3 = u * 7 + 1 := by unfold u; omega
    rw [← pow_mul, mul_comm 3 7, pow_mul, he, mul_pow, ← pow_mul, eq, pow_succ,
      ← pow_mul, map_pow]
    ring
  have hd : f ^ u ∣ g ^ 3 :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 7) (by decide)).mp ⟨_, h₁⟩
  obtain ⟨B, hB⟩ := hd
  rw [hB, mul_pow] at h₁
  have e := mul_left_cancel₀ (pow_ne_zero 7 (pow_ne_zero u hf)) h₁
  refine ⟨B, (c ^ 3)⁻¹, inv_ne_zero (pow_ne_zero _ hc), ?_⟩
  rw [e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hc), map_one, one_mul]

variable [CharZero K]

theorem Indices.common (h : Indices m n) {d : ℤ} (hd : d ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hl : Linked (m * d) (n * d) f g) :
    ∃ (B : K[X]) (c : K), c ≠ 0 ∧ B ≠ 0 ∧
      f = C c * B ^ m ∧ g = C (c ^ 3) * B ^ n := by
  rw [mul_comm (m : ℤ), mul_comm (n : ℤ)] at hl
  obtain ⟨c, hc, he⟩ := (hl.cancel hd).powers hf hg
  obtain ⟨B, hb, h₁, h₂⟩ := h.extract hc hf hg he
  exact ⟨B, c, hc, hb, h₁, h₂⟩

end
end TruthMines.JacobianF11
