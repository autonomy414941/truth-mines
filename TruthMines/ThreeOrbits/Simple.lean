import TruthMines.ThreeOrbits.Family

/-!
# Separability from the critical points of a pencil

If A and D have no common zero, a multiple zero of A^m+D^m
would be a zero of A'D - AD'. In both applications all such critical
points are rational and the sum of powers is positive there.
-/

open Polynomial Finset
open scoped Classical

noncomputable section

namespace ThreeOrbits

abbrev K := AlgebraicClosure ℚ

def overQ (P : ℤ[X]) := P.map (algebraMap ℤ ℚ)

def valAt (P : ℤ[X]) (x : K) := aeval x (overQ P)

lemma rational_eval (P : ℤ[X]) (t : ℚ) :
    valAt P (t:K) = (((overQ P).eval t : ℚ) : K) := by
  rw [valAt,← eval_map_algebraMap]
  exact eval_map_apply (algebraMap ℚ K) t

lemma power_sum_ne (m : ℕ) {P Q : ℤ[X]} {t : ℚ}
    (hu : 0 ≤ (overQ P).eval t) (hv : 0 < (overQ Q).eval t) :
    valAt P (t:K) ^ m + valAt Q (t:K) ^ m ≠ 0 := by
  rw [rational_eval,rational_eval]
  have hp := add_pos_of_nonneg_of_pos (pow_nonneg hu m) (pow_pos hv m)
  have hh := (map_ne_zero (algebraMap ℚ K)).mpr hp.ne'
  rw [map_add,map_pow,map_pow] at hh
  exact hh

lemma critical {a b u v : K} {n : ℕ} (hn : 0 < n) (ha : a = 0 → b ≠ 0)
    (hz : a^n+b^n = 0)
    (hd : (n:K)*a^(n-1)*u + (n:K)*b^(n-1)*v = 0) : u*b-a*v = 0 := by
  have h : a ≠ 0 := by
    intro he
    exact pow_ne_zero n (ha he) (by simpa [he,zero_pow hn.ne'] using hz)
  apply (mul_eq_zero.mp (show (n:K)*a^n*(u*b-a*v) = 0 from ?_)).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ h))
  have hs : a^(n-1)*a = a^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have ht : b^(n-1)*b = b^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
  linear_combination a*b*hd - n*a*v*hz - n*u*b*hs - n*v*a*ht

theorem pencil {m : ℕ} (hm : 0 < m) (P Q : ℤ[X])
    (hab : ∀ x : K, valAt P x = 0 → valAt Q x ≠ 0)
    (hw : ∀ x : K, valAt Q x ≠ 0 → valAt (derivative P * Q - P * derivative Q) x = 0 →
      ∃ t : ℚ, x = t ∧ 0 ≤ (overQ P).eval t ∧ 0 < (overQ Q).eval t) :
    (overQ (P^(m)+Q^(m))).Separable := by
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℚ) K]
  intro x
  apply or_iff_not_imp_left.mpr
  rw [not_ne_iff]
  intro hz hd
  simp only [overQ,Polynomial.map_add,Polynomial.map_pow,derivative_pow,
    derivative_map,map_add,map_mul,map_pow,aeval_C] at hz hd
  have he := critical (a := valAt P x) (b := valAt Q x)
    (u := valAt (derivative P) x) (v := valAt (derivative Q) x)
    hm (hab x) hz (by simpa only [valAt,overQ,map_natCast] using hd)
  have hb : valAt Q x ≠ 0 := by
    intro hQ
    have hz' : valAt P x ^ (m) + valAt Q x ^ (m) = 0 := hz
    rw [hQ,zero_pow hm.ne',add_zero] at hz'
    exact hab x (eq_zero_of_pow_eq_zero hz') hQ
  obtain ⟨t,rfl,hu,hv⟩ := hw x hb (by
    simp only [valAt,overQ,Polynomial.map_sub,Polynomial.map_mul,map_sub,map_mul]
    exact he)
  exact power_sum_ne m hu hv hz

end ThreeOrbits
