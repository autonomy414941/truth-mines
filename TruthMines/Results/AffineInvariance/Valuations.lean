module

public import TruthMines.Results.AffineInvariance.Transport
public import TruthMines.Results.AffineInvariance.Weights

/-! # Summing the divisibility requirements against nonconstant Fourier mass -/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset ZMod Real Chebyshev
open scoped Classical

variable {p K q t : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {D : ℝ}

def freqs (p : ℕ) [NeZero p] := (univ : Finset (ZMod p)).erase 0

noncomputable def energy (A : Finset (ZMod p)) := ∑ r ∈ freqs p, mass A r

lemma energy_lower (hl : p ≤ 4 * A.card) (hu : 4 * A.card ≤ 3 * p) :
    (p : ℝ) ^ 2 ≤ 16 * energy A := by
  have he := add_sum_erase (univ : Finset (ZMod p)) (mass A) (mem_univ 0)
  rw [mass_sum, mass_zero] at he
  have hl' : (p : ℝ) ≤ 4 * A.card := by exact_mod_cast hl
  have hu' : 4 * (A.card : ℝ) ≤ 3 * p := by exact_mod_cast hu
  change _ + energy A = _ at he
  nlinarith [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu')]

lemma bounded.multiples (h : bounded A K D) (hk : K < p) (ht : 0 < t)
    (hD : 20 * (t : ℝ) * p * D ≤ energy A) (hq : q ∈ Nat.primesLE K) :
    energy A / 2 ≤ ∑ r ∈ freqs p,
      if (q ^ Nat.log q K) ^ t ∣ size r then mass A r else 0 := by
  obtain ⟨hl, hu⟩ := prime_power_range hq
  have hn : ((q ^ Nat.log q K : ℕ) : ZMod p) ≠ 0 := by
    intro he
    have := congrArg ZMod.val he
    rw [val_natCast_of_lt (hu.trans_lt hk), val_zero] at this
    omega
  have he := h.nonmultiples hu hl hn ht
  let B := (q ^ Nat.log q K) ^ t
  have hs : ∑ r ∈ freqs p, (if B ∣ size r then 0 else mass A r) ≤ 10 * t * p * D :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => by split_ifs <;> first | exact le_rfl | exact mass_nonneg A _)).trans he
  have hsum : (∑ r ∈ freqs p, if B ∣ size r then mass A r else 0) +
      (∑ r ∈ freqs p, if B ∣ size r then 0 else mass A r) = energy A := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp
  change _ ≤ ∑ r ∈ freqs p, if B ∣ size r then mass A r else 0
  linarith

lemma bounded.one_prime (h : bounded A K D) (hk : K < p) (ht : 0 < t)
    (hD : 20 * (t : ℝ) * p * D ≤ energy A) (hq : q ∈ Nat.primesLE K) :
    energy A / 2 * t * (Nat.log q K * log q) ≤
      ∑ r ∈ freqs p, mass A r * charge (size r) q := by
  have hlog := prime_log_nonneg hq
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h.multiples hk ht hD hq) (by positivity)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hmr := mass_nonneg A r
  split_ifs with hrq
  · have hne := size_ne (mem_erase.mp hr).1
    rw [← pow_mul] at hrq
    have hd := ((Nat.prime_of_mem_primesLE hq).pow_dvd_iff_le_factorization hne).mp hrq
    refine mul_le_mul_of_nonneg_left ?_ hmr
    rw [← mul_assoc, mul_comm (t : ℝ), ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hlog
  · rw [zero_mul]
    exact mul_nonneg hmr (charge_nonneg _ _)

/-- The weighted sum of the lower bounds for the individual primes cannot
exceed log p per unit of mass. No common good frequency is required. -/
lemma bounded.budget (h : bounded A K D) (hk : K < p) (ht : 0 < t)
    (hD : 20 * (t : ℝ) * p * D ≤ energy A) (he : 0 < energy A) (hK : 2 ≤ K) :
    (t : ℝ) * K ≤ 12 * log p := by
  have hsum : energy A / 2 * t * ψ K ≤ energy A * log p := by
    rw [psi_eq_sum_mul_log_prime, mul_sum]
    refine (sum_le_sum (fun q hq => h.one_prime hk ht hD hq)).trans ?_
    rw [sum_comm]
    unfold energy
    rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    rw [← mul_sum]
    have hn := size_ne (mem_erase.mp hr).1
    refine mul_le_mul_of_nonneg_left ((charge_le hn _).trans ?_) (mass_nonneg A r)
    exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn)
      (by exact_mod_cast (show size r ≤ p by have := size_le r; omega))
  have hs : (t : ℝ) * ψ K ≤ 2 * log p := by
    apply le_of_mul_le_mul_left _ he
    linarith
  linarith [mul_le_mul_of_nonneg_left (psi_bounds hK).1 (Nat.cast_nonneg (α := ℝ) t)]

/-- When all translations are allowed, they already force a constant error. -/
lemma bounded.large (h : bounded A K D) (hk : p ≤ K) : energy A ≤ (p : ℝ) * D := by
  have hp := (Fact.out : p.Prime).pos
  have hs := interval_bound hp (A := A) (D := D) (fun j _ =>
    h 1 j ⟨one_ne_zero, ⟨1, by omega, .inl (by simp)⟩,
      ⟨(j : ZMod p).val, (val_lt _).le.trans hk, .inl (by simp)⟩⟩)
  refine le_trans ?_ hs
  unfold energy
  refine (sum_le_sum (s := freqs p) (g := fun r => if p ≤ 2 * p * size r then mass A r else 0)
    ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun r _ _ => by split_ifs <;> first | exact le_rfl | exact mass_nonneg A _))
  intro r hr
  have hn := Nat.pos_of_ne_zero (size_ne (mem_erase.mp hr).1)
  rw [ite_eq_left (show p ≤ 2 * p * size r by nlinarith)]

end TruthMines.Results.AffineInvariance
