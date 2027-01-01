module

public import TruthMines.Core.Algebra.IdealPte
public import TruthMines.Results.ProuhetTarryEscottDivisibility.ResidueThresholds
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Mixed differences for p-adic tuples

Reduce at any precision exceeding the requested output by the valuation
of the common denominator. Integer representatives have the prescribed
moments modulo that power of p and retain all counts at lower levels.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.Padic

open Finset Polynomial ThickRoots Core.Algebra.IdealPte Core.Algebra.MixedDifferences

variable {p n k s j N T m : ℕ} [Fact p.Prime]

noncomputable def reprAt (N : ℕ) (u : ℤ_[p]) : ℤ := u.appr N

lemma repr_spec (N : ℕ) (u : ℤ_[p]) : (p : ℤ_[p])^N ∣ u - (reprAt N u : ℤ_[p]) := by
  simpa [reprAt] using Ideal.mem_span_singleton.mp (PadicInt.appr_spec N u)

lemma reduction (u : ℤ_[p]) :
    red p (PadicInt.toZModPow 2 u) = 0 ↔ (p : ℤ_[p]) ∣ u := by
  have ha := repr_spec 2 u
  have hb : (p : ℤ_[p]) ∣ u - (reprAt 2 u : ℤ_[p]) :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ha
  have he : PadicInt.toZModPow 2 u = (reprAt 2 u : ZMod (p^2)) := by
    rw [← map_intCast (PadicInt.toZModPow 2), ← sub_eq_zero, ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact ha
  have h := PadicInt.pow_p_dvd_int_iff (p := p) 1 (reprAt 2 u)
  rw [pow_one, pow_one] at h
  rw [he, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]
  exact ⟨fun hd => (dvd_sub_left hd).mp hb, fun hd => (dvd_sub_right hd).mp hb⟩

lemma count_repr (x : Fin n → ℤ_[p]) (r : ℤ_[p]) (u : ℤ)
    (hu : (p : ℤ_[p])^s ∣ r - (u : ℤ_[p])) (hs : s ≤ N) :
    residueCount x p s r = count (reprAt N ∘ x) (p^s) u := by
  rw [residueCount, count, Nat.cast_pow]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply,
    ← PadicInt.pow_p_dvd_int_iff (p := p), Int.cast_sub]
  have hd : (p : ℤ_[p])^s ∣ x i - r - ((reprAt N (x i) : ℤ_[p]) - u) := by
    rw [sub_sub_sub_comm]
    exact dvd_sub ((pow_dvd_pow _ hs).trans (repr_spec N (x i))) hu
  exact ⟨fun h => (dvd_sub_right h).mp hd, fun h => (dvd_sub_left h).mp hd⟩

variable {x y : Fin (k+1) → ℤ_[p]} {c : ℤ_[p]}

lemma balanced_repr (hb : ∀ r, residueCount x p s r = residueCount y p s r)
    (hs : s ≤ N) : Balanced (reprAt N ∘ x) (reprAt N ∘ y) (p^s) := by
  apply balanced_of_gap_hit (pow_pos (Fact.out : p.Prime).pos _)
  intro r
  have hr : (p : ℤ_[p])^s ∣ (r : ℤ_[p]) - r := by simp
  rw [gap_hit, ← count_repr x r r hr hs, ← count_repr y r r hr hs, hb, sub_self]

private lemma moment_congr (x y : Fin n → ℤ_[p]) (N j : ℕ) :
    (p : ℤ_[p])^N ∣ (tuplePowerSum j x - tuplePowerSum j y) -
      (gap (reprAt N ∘ x) (reprAt N ∘ y) (fun u => u^j) : ℤ_[p]) := by
  have h (z : Fin n → ℤ_[p]) : (p : ℤ_[p])^N ∣
      tuplePowerSum j z - ∑ i, (reprAt N (z i) : ℤ_[p])^j := by
    rw [tuplePowerSum, ← sum_sub_distrib]
    exact dvd_sum fun i _ => (repr_spec N _).trans (sub_dvd_pow_sub_pow _ _ _)
  simp only [gap, Function.comp_apply, Int.cast_sub, Int.cast_sum, Int.cast_pow]
  rw [sub_sub_sub_comm]
  exact dvd_sub (h x) (h y)

/-- Pointwise divisibility for a mixed difference transfers to sufficiently
precise integer representatives of a p-adic pair. -/
theorem dvd_repr_gap (he : monicTuplePoly x - monicTuplePoly y = C c)
    (hb : ∀ r, residueCount x p s r = residueCount y p s r)
    (hs : s ≤ N) (hj : j ≤ k) (ht : T + (denominator (p^s) j).factorization p ≤ N)
    (f : ℤ → ℤ) (hf : ∀ z, (p : ℤ)^T ∣ mixed (p^s) j f z) :
    (p : ℤ)^T ∣ gap (reprAt N ∘ x) (reprAt N ∘ y) f := by
  have hp := (Fact.out : p.Prime)
  refine dvd_of_mixed_mod (gapLinear _ _) hp (balanced_repr hb hs) ?_
    (pow_pos hp.pos _) f hf
  intro i hi hij
  have hv := moment_congr x y N i
  rw [moments_of_const_diff he i hi (by omega), sub_self, zero_sub, dvd_neg,
    PadicInt.pow_p_dvd_int_iff] at hv
  exact (pow_dvd_pow _ ht).trans hv

/-- Modulo a p-power, only the p-part of an integer matters. -/
private lemma natCast_dvd {a : ℕ} (ha : a ≠ 0) :
    (a : ℤ_[p]) ∣ (p : ℤ_[p])^(a.factorization p) := by
  let d := a / p^(a.factorization p)
  have hu : IsUnit (d : ℤ_[p]) := by
    by_contra hn
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    have hd' : (p : ℤ) ∣ d := by
      simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 d).mp (by simpa using hd)
    exact Nat.not_dvd_ordCompl (Fact.out : p.Prime) ha (Int.natCast_dvd_natCast.mp hd')
  have he : (p : ℤ_[p])^(a.factorization p) * d = a := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self a p
  exact (dvd_of_eq he.symm).trans ((mul_dvd_mul_left _ (hu.dvd (a := 1))).trans
    (by rw [mul_one]))

/-- Matching modulo p^s contributes p^s over and above the factorial
also for p-adic integer lists. -/
theorem factorial_mul_dvd (he : monicTuplePoly x - monicTuplePoly y = C c)
    (hb : ∀ r, residueCount x p s r = residueCount y p s r) :
    (p : ℤ_[p])^s * k.factorial ∣ c := by
  let a := p^s * (k+1).factorial
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (Nat.factorial_ne_zero _)
  let T := a.factorization p
  let N := T + (denominator (p^s) k).factorization p + s
  have hd : (p : ℤ)^T ∣ a := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact (Fact.out : p.Prime).pow_dvd_iff_le_factorization ha |>.mpr le_rfl
  have hg := dvd_repr_gap (N := N) (T := T) he hb (by unfold N; omega) le_rfl
    (by unfold N; omega) (fun u => u^(k+1)) (fun z => by
      rw [mixed_monomial]
      simpa only [a, Nat.cast_mul] using hd)
  have ht := (PadicInt.pow_p_dvd_int_iff (p := p) T _).mpr hg
  have hv := (pow_dvd_pow (p : ℤ_[p]) (show T ≤ N by unfold N; omega)).trans
    (moment_congr x y N (k+1))
  have hm := (dvd_sub_left ht).mp hv
  rw [next_moment_of_const_diff he (Nat.succ_pos _), neg_mul, dvd_neg] at hm
  have hd' := (natCast_dvd ha).trans hm
  unfold a at hd'
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, mul_left_comm] at hd'
  exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).mp hd'

/-- The residue threshold for arbitrary p-adic integers. -/
theorem balanced_totient (he : monicTuplePoly x - monicTuplePoly y = C c)
    (hh : 5 ≤ p^m) (ht : m * (p^s * (p-1)) ≤ k) :
    ∀ r, residueCount x p (s+1) r = residueCount y p (s+1) r := by
  refine equal_residueCounts (PadicInt.toZModPow 2) reduction he hh ht ?_
  intro j hj hb r
  let N := m + (denominator (p^j) (m * (p^j * (p-1)))).factorization p + j + 1
  have hN : j+1 ≤ N := by unfold N; omega
  have hr := (pow_dvd_pow (p : ℤ_[p]) hN).trans (repr_spec N r)
  rw [count_repr x r _ hr hN, count_repr y r _ hr hN, ← gap_hit]
  exact dvd_repr_gap he hb (by omega) hj (by unfold N; omega) _
    (prime_power_difference (Fact.out : p.Prime) j m _ (hit_periodic _ _))

end TruthMines.Results.ProuhetTarryEscottDivisibility.Padic
