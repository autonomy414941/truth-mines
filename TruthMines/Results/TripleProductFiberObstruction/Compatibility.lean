/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Corrections

/-!
# A common response forces a common divisor on the unit circle

Use the product of the two sampling steps and eliminate the response before
specialization. At a forward root the only reflected factor for which we need
nonvanishing is the one from the *same* input.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory Filter

private def cross (d : ℕ) (A B : Artin ℂ Tame)
    (k : ℤ) (b a' : ℕ → ℂ) (m m' n : ℕ) : ℂ :=
  ((19 : ℂ) ^ k) ^ (m * n) * b (m * n) * (euler A).eval (((19 : ℂ) ^ (d * n))⁻¹) *
    a' (m' * n) * (euler B.dual).eval ((19 : ℂ) ^ (d * n) / 19)

private lemma specialize_cross (d : ℕ) (A B : Artin ℂ Tame) (k : ℤ)
    {b a' : ℕ → ℂ} (hb : Away b) (ha' : Away a')
    (m m' n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    Subst (specialize n t ht) (cross d A B k b a' m m')
      ((t ^ k) ^ m * b (m*n) * (euler A).eval ((t ^ d)⁻¹) *
        a' (m'*n) * (euler B.dual).eval (t ^ d / 19)) := by
  have hc := Subst.conductor (φ := specialize n t ht) (k * (m : ℤ))
  simp only [specialize_prime n ht, zpow_mul, zpow_natCast, ← pow_mul] at hc
  have h := ((((hc.mul (Subst.away hb m n ht)).mul
    (Subst.forward d (euler A))).mul (Subst.away ha' m' n ht)).mul
      (Subst.reflected d (euler B.dual)))
  rw [specialize_prime n ht] at h
  exact h

private lemma along {P : ℕ → Prop} {m : ℕ} (hm : 0 < m)
    (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in atTop, P (m*n) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop k).mono fun n hn => hk _ (hn.trans (Nat.le_mul_of_pos_left n hm))

public theorem compatible {A B : Artin ℂ Tame} {response : ℕ → ℂ}
    (hA : Realizes A response) (hB : Realizes B response)
    {X : ℂ} (hX : X ≠ 0) (hF : (euler A).eval X = 0)
    (hR : (euler A.dual).eval (X⁻¹ / 19) ≠ 0) :
    (euler B).eval X = 0 := by
  obtain ⟨d, a, b, k, hd, ha, hb, h⟩ := hA
  obtain ⟨e, a', b', k', he, ha', hb', h'⟩ := hB
  have hh := along he h
  have hh' := along hd h'
  have hu : ∀ᶠ n in atTop,
      cross (d*e) A B k b a' e d n = cross (d*e) B A k' b' a d e n := by
    filter_upwards [hh, hh'] with n hn hn'
    have u := hn.2.2
    have v := hn'.2.2
    rw [← mul_assoc d e n] at u
    rw [← mul_assoc e d n, Nat.mul_comm e d] at v
    unfold cross
    rw [← u, ← v]
    ring
  obtain ⟨t,htd⟩ := IsAlgClosed.exists_pow_nat_eq X⁻¹ (Nat.mul_pos hd he)
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.mul_pos hd he).ne'] at htd
    exact inv_ne_zero hX htd.symm
  obtain ⟨n, hn, hn'⟩ := (hh.and hh').exists
  have hc := (specialize_cross (d*e) A B k hb ha' e d n ht).respects
    (specialize_cross (d*e) B A k' hb' ha d e n ht) hu
  rw [htd, inv_inv, hF, mul_zero, zero_mul, zero_mul] at hc
  by_contra hB0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (zpow_ne_zero _ ht)) hn'.2.1) hB0) hn.1) hR hc.symm

end TruthMines.Results.TripleProductFiberObstruction
