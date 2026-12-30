module

public import TruthMines.Core.Algebra.Polynomial.Wronskian
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree


/-!
# Commuting univariate faces

We keep integral weights, including those coming from rational slopes after
clearing denominators. Both extremal degrees will be useful.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

variable {f g : K[X]} {d e k : ℤ}

/-- The dehomogenized zero bracket identity. -/
def Linked (d e : ℤ) (f g : K[X]) : Prop :=
  C (d : K) * f * derivative g = C (e : K) * derivative f * g

theorem derivative_times_power (f : K[X]) (n : ℕ) :
    f * derivative (f ^ n) = C (n : K) * f ^ n * derivative f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, Nat.cast_succ, pow_succ]
    ring

theorem trailing_power (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).natTrailingDegree = n * f.natTrailingDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, natTrailingDegree_mul (pow_ne_zero n hf) hf, ih, Nat.succ_mul]

variable [CharZero K]

theorem Linked.cancel (h : Linked (k * d) (k * e) f g) (hk : k ≠ 0) :
    Linked d e f g := by
  unfold Linked at *
  simp only [Int.cast_mul, map_mul] at h
  apply mul_left_cancel₀ (C_ne_zero.mpr (show (k : K) ≠ 0 by exact_mod_cast hk))
  linear_combination h

theorem Linked.powers {a b : ℕ} (h : Linked (a : ℤ) (b : ℤ) f g)
    (hf : f ≠ 0) (hg : g ≠ 0) : ∃ c : K, c ≠ 0 ∧ g ^ a = C c * f ^ b := by
  unfold Linked at h
  simp only [Int.cast_natCast] at h
  have hw : derivative (g ^ a) * (f ^ b) = g ^ a * derivative (f ^ b) := by
    apply mul_left_cancel₀ (mul_ne_zero hf hg)
    calc
      _ = f * (g * derivative (g ^ a)) * f ^ b := by ring
      _ = g * (f * derivative (f ^ b)) * g ^ a := by
        rw [derivative_times_power, derivative_times_power]
        linear_combination (f ^ b * g ^ a) * h
      _ = _ := by ring
  obtain ⟨c, hc⟩ := TruthMines.Core.Algebra.Polynomial.Wronskian.eq_C_mul_of_derivative_wronskian
    (pow_ne_zero b hf) hw
  refine ⟨c, ?_, hc⟩
  intro h0
  rw [h0, map_zero, zero_mul] at hc
  exact pow_ne_zero _ hg hc

theorem Linked.degrees {a b : ℕ} (h : Linked (a : ℤ) (b : ℤ) f g)
    (hf : f ≠ 0) (hg : g ≠ 0) : a * g.natDegree = b * f.natDegree ∧
    a * g.natTrailingDegree = b * f.natTrailingDegree := by
  obtain ⟨c, hc, hpow⟩ := h.powers hf hg
  constructor
  · rw [← natDegree_pow, hpow, natDegree_C_mul hc, natDegree_pow]
  rw [← trailing_power hg, hpow, natTrailingDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero b hf),
    natTrailingDegree_C, zero_add, trailing_power hf]

theorem Linked.integral {a : ℕ} (h : Linked 1 (a : ℤ) f g) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ g = C c * f ^ a := by
  simpa only [pow_one] using Linked.powers (a := 1) h hf hg

theorem Linked.unpower {a : K} {m : ℕ}
    (h : Linked ((m : ℤ) * d) e (C a * f ^ m) g)
    (ha : a ≠ 0) (hf : f ≠ 0) (hm : 0 < m) : Linked d e f g := by
  unfold Linked at *
  rw [Int.cast_mul, Int.cast_natCast, map_mul, derivative_C_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero
    (mul_ne_zero (C_ne_zero.mpr ha) (C_ne_zero.mpr (show (m : K) ≠ 0 by exact_mod_cast hm.ne')))
      (pow_ne_zero m hf))
  linear_combination f * h + C (e : K) * C a * g * (derivative_times_power f m)

end
end TruthMines.JacobianF11
