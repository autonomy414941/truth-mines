module

public import TruthMines.Results.JacobianF11.CommonPower
public import Mathlib.Data.Nat.ModEq


/-!
# Face powers with arbitrary coprime multiplicities
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open Polynomial JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {f g : K[X]} {m n : ℕ}

/-- Multiplicities of the two components after dividing out their degree gcd. -/
structure Reduced (m n : ℕ) : Prop where
  lower : 2 ≤ m
  second : 2 ≤ n
  cop : m.Coprime n

/-- Write a*m = u*n+1. Then f^a/g^u is a polynomial and supplies both powers. -/
theorem Reduced.common [CharZero K] (h : Reduced m n) {d : ℤ} (hd : d ≠ 0)
    (hf : f ≠ 0) (hg : g ≠ 0) (hl : Linked (m * d) (n * d) f g) :
    ∃ B : K[X], B ≠ 0 ∧ (∃ c : K, c ≠ 0 ∧ f = C c * B ^ m) ∧
      ∃ e : K, e ≠ 0 ∧ g = C e * B ^ n := by
  rw [mul_comm (m : ℤ), mul_comm (n : ℤ)] at hl
  obtain ⟨c, hc, he⟩ := (hl.cancel hd).powers hf hg
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.cop h.second
  let u := (m*a)/n
  have hu : m*a = n*u+1 := by
    simpa only [u, ha] using (Nat.div_add_mod (m*a) n).symm
  have hv : (f ^ a) ^ m * C (c ^ u) = (g ^ u) ^ m * f := by
    rw [← pow_mul, ← pow_mul g, mul_comm a m, hu, pow_succ, mul_comm u m, pow_mul g,
      he, mul_pow, ← pow_mul, map_pow]
    ring
  have hdvd : g ^ u ∣ f ^ a := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := m)
      (by have := h.lower; omega)).mp
    refine ⟨f * C (c ^ u)⁻¹, ?_⟩
    rw [← mul_assoc, ← hv, mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hc),
      map_one, mul_one]
  obtain ⟨B,hB⟩ := hdvd
  have hb : B ≠ 0 := by
    intro heq
    rw [heq, mul_zero] at hB
    exact pow_ne_zero a hf hB
  refine ⟨B,hb,⟨c^u,pow_ne_zero _ hc,?_⟩,c^a,pow_ne_zero _ hc,?_⟩
  · rw [hB,mul_pow] at hv
    apply mul_left_cancel₀ (pow_ne_zero m (pow_ne_zero u hg))
    linear_combination -hv
  have eq := congrArg (fun t : K[X] => t ^ a) he
  rw [← pow_mul, hu, pow_succ, mul_pow, ← pow_mul, mul_comm n a, pow_mul f, hB,
    mul_pow, ← pow_mul, mul_comm u n, ← map_pow] at eq
  apply mul_left_cancel₀ (pow_ne_zero (n*u) hg)
  linear_combination eq

end
end TruthMines.JacobianDegreeColumn
