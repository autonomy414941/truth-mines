/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tame Ramification via Jacobi Reciprocity and Quaternion Norm-One Trace-Sum Integrality

This module develops the local-global ramification and trace-integrality engine underlying our
five-unknown Diophantine definition of `ℚ \ ℤ` over `ℚ`:

1. **Squarefree Dyadic Normalization (`exists_squarefree_five_mod_eight_of_dyadic_five`,
   `exists_squarefree_odd_signed_of_even_dyadic_val`)**:
   Every positive rational `A ∈ 5 + 8 ℤ_{(2)}` decomposes as `r_A^2 * U_A` for a nonzero rational
   `r_A` and a positive squarefree natural number `U_A ≡ 5 (mod 8)`, and every nonzero rational `b`
   of even `2`-adic valuation satisfies `2 * b = r_B^2 * (2 * ε * U_B)` for a nonzero rational
   `r_B`, a sign `ε ∈ {1, -1}`, and a positive squarefree odd natural number `U_B`.
2. **Tame Odd-Prime Ramification Witness via Jacobi Reciprocity
   (`jacobi_product_five_mod_eight_eq_neg_one`,
   `exists_odd_ramified_prime_of_dyadic_five_and_even_val`)**:
   Using `jacobiSym.quadratic_reciprocity` on the coprime squarefree decomposition
   `U_A = d * A'`, `U_B = d * B'`, the product of tame Hilbert symbols across all odd prime
   divisors of `U_A * U_B` equals `-1`, forcing the existence of at least one odd prime `w` at
   which the quaternion algebra `(A, 2 * b)_ℚ` is locally non-split (`IsLocallyRamifiedOdd w A B`).
3. **Local Anisotropy and Quaternion Norm-One Trace-Sum Integrality
   (`localInt_first_of_quat_norm_eq_one`, `integral_at_ramified_odd_of_tau_zero`,
   `integral_at_ramified_odd_of_tau_param`, `integral_at_ramified_odd_of_tau_four`)**:
   At any odd prime `w` with `IsLocallyRamifiedOdd w A B`, every rational solution of
   `u^2 - A * v^2 - B * (r^2 - A * s^2) = 1` satisfies `u ∈ ℤ_{(w)}`. Consequently,
   any rational solution `(y, r, s) ∈ ℚ^3` to any of the three fixed-parameter quaternion
   trace-sum specializations (`τ = 0`, `τ = 2 a / (1 + 4 a^2)`, or `τ = 4`) forces `c ∈ ℤ_{(w)}`.
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

open scoped NumberTheorySymbols

/-! ## Section 1: Local Valuation Rings, Dyadic Predicates, and Squarefree Decomposition -/

/-- `IsLocalInt p x` means `x ∈ ℤ_{(p)}`, i.e., `x = u / v` for integers `u, v` with `p ∤ v`. -/
def IsLocalInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ ((p : ℤ) ∣ v) ∧ v ≠ 0 ∧ x = (u : ℚ) / (v : ℚ)

/-- `IsDyadicFiveModEight A` means `A > 0` and `A ∈ 5 + 8 ℤ_{(2)}`, i.e., `A = (5 * v + 8 * u) / v`
for integers `u, v` with `v` odd and `A > 0`. -/
def IsDyadicFiveModEight (A : ℚ) : Prop :=
  0 < A ∧ ∃ u v : ℤ, ¬ ((2 : ℤ) ∣ v) ∧ v ≠ 0 ∧ A = ((5 * v + 8 * u : ℤ) : ℚ) / (v : ℚ)

/-- `HasEvenDyadicVal b` means `b ≠ 0` has even `2`-adic valuation: `b = r^2 * (u / v)` for some
nonzero rational `r` and odd integers `u, v`. -/
def HasEvenDyadicVal (b : ℚ) : Prop :=
  ∃ r : ℚ, r ≠ 0 ∧ ∃ u v : ℤ, ¬ ((2 : ℤ) ∣ u) ∧ ¬ ((2 : ℤ) ∣ v) ∧
    b = r ^ 2 * ((u : ℚ) / (v : ℚ))

lemma int_prime_dvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

lemma isLocalInt_zero {p : ℕ} (hp : 1 < p) : IsLocalInt p 0 := by
  refine ⟨0, 1, ?_, one_ne_zero, by simp⟩
  intro hdvd
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

lemma isLocalInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) : IsLocalInt p (x + y) := by
  rcases hx with ⟨ux, vx, hvx, hvxz, rfl⟩
  rcases hy with ⟨uy, vy, hvy, hvyz, rfl⟩
  refine ⟨ux * vy + uy * vx, vx * vy, ?_, mul_ne_zero hvxz hvyz, ?_⟩
  · intro hdvd
    rcases int_prime_dvd_mul hp hdvd with h | h
    · exact hvx h
    · exact hvy h
  · have hvxq : (vx : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvxz
    have hvyq : (vy : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvyz
    push_cast
    field_simp

lemma isLocalInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsLocalInt p x) (hy : IsLocalInt p y) : IsLocalInt p (x * y) := by
  rcases hx with ⟨ux, vx, hvx, hvxz, rfl⟩
  rcases hy with ⟨uy, vy, hvy, hvyz, rfl⟩
  refine ⟨ux * uy, vx * vy, ?_, mul_ne_zero hvxz hvyz, ?_⟩
  · intro hdvd
    rcases int_prime_dvd_mul hp hdvd with h | h
    · exact hvx h
    · exact hvy h
  · push_cast
    exact div_mul_div_comm _ _ _ _

lemma isLocalInt_neg {p : ℕ} {x : ℚ} (hx : IsLocalInt p x) : IsLocalInt p (-x) := by
  rcases hx with ⟨u, v, hv, hvz, rfl⟩
  refine ⟨-u, v, hv, hvz, ?_⟩
  push_cast
  ring

lemma odd_sq_mod_eight_int {m : ℤ} (hodd : ¬ ((2 : ℤ) ∣ m)) : m ^ 2 % 8 = 1 := by
  have hm : m % 2 = 1 := by omega
  have hrem : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  have hsq : (m ^ 2) % 8 = ((m % 8) * (m % 8)) % 8 := by
    rw [sq, Int.mul_emod]
  rcases hrem with h | h | h | h <;> rw [hsq, h] <;> norm_num

lemma odd_sq_mod_eight_nat {m : ℕ} (hodd : Odd m) : m ^ 2 % 8 = 1 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  rcases heven with ⟨t, ht⟩
  rw [hk, ht]
  omega

/-- Every rational `A` satisfying `IsDyadicFiveModEight A` decomposes as `r^2 * U` where `r ≠ 0`
and `U : ℕ` is positive, squarefree, and satisfies `U % 8 = 5`. -/
theorem exists_squarefree_five_mod_eight_of_dyadic_five {A : ℚ}
    (hA : IsDyadicFiveModEight A) :
    ∃ (r : ℚ) (U : ℕ), r ≠ 0 ∧ 0 < U ∧ Squarefree U ∧ U % 8 = 5 ∧ A = r ^ 2 * (U : ℚ) := by
  rcases hA with ⟨hApos, u, v, hvodd, hvz, hAeq⟩
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  have hprod_pos_rat : (0 : ℚ) < (((5 * v + 8 * u) * v : ℤ) : ℚ) := by
    have hmul : (((5 * v + 8 * u) * v : ℤ) : ℚ) = A * (v : ℚ) ^ 2 := by
      rw [hAeq]
      push_cast
      field_simp
    rw [hmul]
    have hvsq : (0 : ℚ) < (v : ℚ) ^ 2 := sq_pos_of_ne_zero hvq
    positivity
  have hprod_pos_int : (0 : ℤ) < (5 * v + 8 * u) * v := by exact_mod_cast hprod_pos_rat
  let N : ℕ := ((5 * v + 8 * u) * v).toNat
  have hNcast : (N : ℤ) = (5 * v + 8 * u) * v := Int.toNat_of_nonneg (le_of_lt hprod_pos_int)
  have hNpos : 0 < N := by
    have : (0 : ℤ) < (N : ℤ) := by rwa [hNcast]
    omega
  have hNmod_int : ((N : ℤ) % 8) = 5 := by
    rw [hNcast]
    have hcalc : (5 * v + 8 * u) * v = 5 * v ^ 2 + 8 * (u * v) := by ring
    rw [hcalc]
    have hvsq : v ^ 2 % 8 = 1 := odd_sq_mod_eight_int hvodd
    omega
  have hNmod : N % 8 = 5 := by omega
  obtain ⟨U, m, hUpos, hmpos, hmU, hUsqfree⟩ := Nat.sq_mul_squarefree_of_pos hNpos
  have hmodd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hmeven
    have hm2 : m % 2 = 0 := by omega
    have hdvd4 : 4 ∣ m ^ 2 := by
      have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm2
      rcases h2 with ⟨k, rfl⟩
      exact ⟨k ^ 2, by ring⟩
    rcases hdvd4 with ⟨t, ht⟩
    have : N % 4 = 0 := by
      have hmul4 : m ^ 2 * U = 4 * (t * U) := by rw [ht]; ring
      rw [← hmU, hmul4, Nat.mul_mod_right]
    omega
  have hmsq8 : m ^ 2 % 8 = 1 := odd_sq_mod_eight_nat hmodd
  have hUmod : U % 8 = 5 := by
    have hmul8 : (m ^ 2 * U) % 8 = 5 := by rwa [hmU]
    rw [Nat.mul_mod, hmsq8, one_mul, Nat.mod_mod] at hmul8
    exact hmul8
  refine ⟨(m : ℚ) / (v : ℚ), U, ?_, hUpos, hUsqfree, hUmod, ?_⟩
  · exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos)) hvq
  · have hNq : (N : ℚ) = ((5 * v + 8 * u : ℤ) : ℚ) * (v : ℚ) := by
      exact_mod_cast hNcast
    have hmUq : ((m : ℚ) ^ 2) * (U : ℚ) = (N : ℚ) := by
      exact_mod_cast hmU
    rw [div_pow, mul_comm ((m : ℚ) ^ 2 / (v : ℚ) ^ 2), ← mul_div_assoc, mul_comm (U : ℚ), hmUq,
      hNq, hAeq]
    field_simp

/-- Every rational `b` satisfying `HasEvenDyadicVal b` decomposes as `2 * b = r^2 * (2 * ε * U)`
where `r ≠ 0`, `ε ∈ {1, -1}`, and `U : ℕ` is positive, odd, and squarefree. -/
theorem exists_squarefree_odd_signed_of_even_dyadic_val {b : ℚ}
    (hb : HasEvenDyadicVal b) :
    ∃ (r : ℚ) (ε : ℤ) (U : ℕ),
      r ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ 0 < U ∧ Odd U ∧ Squarefree U ∧
        2 * b = r ^ 2 * ((2 * ε * (U : ℤ) : ℤ) : ℚ) := by
  rcases hb with ⟨r, hr, u, v, huodd, hvodd, hbeq⟩
  have huz : u ≠ 0 := by
    intro h0; subst h0; exact huodd (dvd_zero 2)
  have hvz : v ≠ 0 := by
    intro h0; subst h0; exact hvodd (dvd_zero 2)
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  let N : ℕ := (u * v).natAbs
  have hNpos : 0 < N := Int.natAbs_pos.mpr (mul_ne_zero huz hvz)
  have hNodd : Odd N := by
    rw [Nat.odd_iff]
    have humod : u % 2 = 1 := by omega
    have hvmod : v % 2 = 1 := by omega
    have hprod_odd : ¬ ((2 : ℤ) ∣ u * v) := by
      intro hdvd
      have : ((u * v) % 2) = 0 := Int.emod_eq_zero_of_dvd hdvd
      rw [Int.mul_emod, humod, hvmod] at this
      omega
    by_contra hNeven
    have hN2 : 2 ∣ N := by omega
    have hZ2 : (2 : ℤ) ∣ ((u * v).natAbs : ℤ) := by exact_mod_cast hN2
    exact hprod_odd (Int.dvd_natAbs.mp hZ2)
  obtain ⟨U, m, hUpos, hmpos, hmU, hUsqfree⟩ := Nat.sq_mul_squarefree_of_pos hNpos
  have hUodd : Odd U := by
    rcases hNodd with ⟨k, hk⟩
    rw [Nat.odd_iff]
    by_contra hUeven
    have h2 : 2 ∣ U := by omega
    have h2N : 2 ∣ N := by
      rw [← hmU]
      exact dvd_mul_of_dvd_right h2 (m ^ 2)
    omega
  by_cases hsign : 0 < u * v
  · have hNcast : (N : ℤ) = u * v := Int.natAbs_of_nonneg (le_of_lt hsign)
    refine ⟨r * ((m : ℚ) / (v : ℚ)), 1, U, ?_, Or.inl rfl, hUpos, hUodd, hUsqfree, ?_⟩
    · exact mul_ne_zero hr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos)) hvq)
    · have hmUq : ((m : ℚ) ^ 2) * (U : ℚ) = (u : ℚ) * (v : ℚ) := by
        have h1 : ((m ^ 2 * U : ℕ) : ℤ) = u * v := by rw [hmU, hNcast]
        exact_mod_cast h1
      rw [hbeq]
      push_cast
      have hcalc :
          (r * ((m : ℚ) / (v : ℚ))) ^ 2 * (2 * (U : ℚ)) =
            2 * (r ^ 2 * (((m : ℚ) ^ 2 * (U : ℚ)) / (v : ℚ) ^ 2)) := by ring
      rw [hcalc, hmUq]
      field_simp
  · have hneg : u * v < 0 := lt_of_le_of_ne (le_of_not_gt hsign) (mul_ne_zero huz hvz)
    have hNcast : (N : ℤ) = -(u * v) := by
      have : (u * v).natAbs = (-(u * v)).toNat := by omega
      omega
    refine ⟨r * ((m : ℚ) / (v : ℚ)), -1, U, ?_, Or.inr rfl, hUpos, hUodd, hUsqfree, ?_⟩
    · exact mul_ne_zero hr (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmpos)) hvq)
    · have hmUq : ((m : ℚ) ^ 2) * (U : ℚ) = -((u : ℚ) * (v : ℚ)) := by
        have h1 : ((m ^ 2 * U : ℕ) : ℤ) = -(u * v) := by rw [hmU, hNcast]
        exact_mod_cast h1
      rw [hbeq]
      push_cast
      have hcalc :
          (r * ((m : ℚ) / (v : ℚ))) ^ 2 * (-2 * (U : ℚ)) =
            -2 * (r ^ 2 * (((m : ℚ) ^ 2 * (U : ℚ)) / (v : ℚ) ^ 2)) := by ring
      rw [hcalc, hmUq]
      field_simp

/-! ## Section 2: Jacobi Reciprocity and Existence of a Tame Odd Ramified Prime -/

/-- No rational square can satisfy `IsDyadicFiveModEight`: in `ℚ`, `z^2 ≠ A` for every
`A ∈ 5 + 8 ℤ_{(2)}`. -/
theorem not_isSquare_rat_of_dyadic_five {A : ℚ} (hA : IsDyadicFiveModEight A) (z : ℚ) :
    z ^ 2 ≠ A := by
  intro hsq
  obtain ⟨r, U, hr, _, _, hUmod, hAeq⟩ := exists_squarefree_five_mod_eight_of_dyadic_five hA
  have hUq : (U : ℚ) = (z / r) ^ 2 := by
    rw [div_pow, hsq, hAeq]
    field_simp
  let w : ℚ := z / r
  have hw : (w.num : ℚ) ^ 2 / (w.den : ℚ) ^ 2 = (U : ℚ) := by
    rw [← div_pow, Rat.num_div_den]
    exact hUq.symm
  have hden_ne : (w.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.den_nz
  have hint : (w.num : ℤ) ^ 2 = (U : ℤ) * (w.den : ℤ) ^ 2 := by
    have hq : ((w.num : ℤ) : ℚ) ^ 2 = (U : ℚ) * (w.den : ℚ) ^ 2 := by
      exact (div_eq_iff (pow_ne_zero 2 hden_ne)).mp hw
    exact_mod_cast hq
  have hdvd_nat : w.den ^ 2 ∣ w.num.natAbs ^ 2 := by
    have hZ : ((w.den ^ 2 : ℕ) : ℤ) ∣ ((w.num.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq]
      exact ⟨(U : ℤ), by linarith⟩
    exact Int.ofNat_dvd.mp hZ
  have hcop_nat : Nat.Coprime (w.den ^ 2) (w.num.natAbs ^ 2) := (w.reduced.pow 2 2).symm
  have hden_sq_one : w.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop_nat (dvd_refl _) hdvd_nat
  have hden_one : w.den = 1 := by nlinarith
  rw [hden_one] at hint
  have hmod : ((w.num ^ 2) % 8) = ((U : ℤ) % 8) := by
    have : w.num ^ 2 = (U : ℤ) := by simpa using hint
    rw [this]
  have hU8 : ((U : ℤ) % 8) = 5 := by omega
  have hrem : w.num % 8 = 0 ∨ w.num % 8 = 1 ∨ w.num % 8 = 2 ∨ w.num % 8 = 3 ∨
      w.num % 8 = 4 ∨ w.num % 8 = 5 ∨ w.num % 8 = 6 ∨ w.num % 8 = 7 := by omega
  have hsq8 : (w.num ^ 2) % 8 = ((w.num % 8) * (w.num % 8)) % 8 := by rw [sq, Int.mul_emod]
  rcases hrem with h | h | h | h | h | h | h | h <;> rw [hsq8, h, hU8] at hmod <;> norm_num at hmod

/-- Local tame ramification of the quaternion algebra `(A, B)_ℚ` at an odd prime `w`:
up to nonzero rational square factors `A = r_A^2 * A_int` and `B = r_B^2 * B_int`, `(A_int, B_int)`
exhibits one of the three tame local division-algebra valuation patterns at `w`. -/
def IsLocallyRamifiedOdd (w : ℕ) (A B : ℚ) : Prop :=
  ∃ hw : w.Prime, w ≠ 2 ∧
  ∃ (rA rB : ℚ) (aInt bInt : ℤ),
    rA ≠ 0 ∧ rB ≠ 0 ∧
    A = rA ^ 2 * (aInt : ℚ) ∧ B = rB ^ 2 * (bInt : ℚ) ∧
    ((∃ aUnit : ℤ, aInt = (w : ℤ) * aUnit ∧ ¬ ((w : ℤ) ∣ aUnit) ∧
        ¬ ((w : ℤ) ∣ bInt) ∧ @legendreSym w ⟨hw⟩ bInt = -1) ∨
     (∃ bUnit : ℤ, ¬ ((w : ℤ) ∣ aInt) ∧ bInt = (w : ℤ) * bUnit ∧
        ¬ ((w : ℤ) ∣ bUnit) ∧ @legendreSym w ⟨hw⟩ aInt = -1) ∨
     (∃ aUnit bUnit : ℤ, aInt = (w : ℤ) * aUnit ∧ bInt = (w : ℤ) * bUnit ∧
        ¬ ((w : ℤ) ∣ aUnit) ∧ ¬ ((w : ℤ) ∣ bUnit) ∧
        @legendreSym w ⟨hw⟩ (-(aUnit * bUnit)) = -1))

lemma exists_prime_factor_legendre_neg_one_of_jacobi_neg_one {a : ℤ} {M : ℕ}
    (hodd : Odd M) (hJ : J(a | M) = -1) :
    ∃ w : ℕ, ∃ hw : w.Prime, w ≠ 2 ∧ w ∣ M ∧ @legendreSym w ⟨hw⟩ a = -1 := by
  unfold jacobiSym at hJ
  by_contra hall
  have hones : ∀ x ∈ (M.primeFactorsList.pmap (fun p pp => @legendreSym p ⟨pp⟩ a)
      fun _ pf => Nat.prime_of_mem_primeFactorsList pf), x = 1 ∨ x = 0 := by
    intro x hx
    rw [List.mem_pmap] at hx
    rcases hx with ⟨w, hwmem, rfl⟩
    have hwp : w.Prime := Nat.prime_of_mem_primeFactorsList hwmem
    have hwdvd : w ∣ M := Nat.dvd_of_mem_primeFactorsList hwmem
    have hwne : w ≠ 2 := by
      intro h2; subst h2
      rcases hodd with ⟨k, hk⟩
      omega
    have : Fact w.Prime := ⟨hwp⟩
    have htoJ : @legendreSym w ⟨hwp⟩ a = J(a | w) := jacobiSym.legendreSym.to_jacobiSym w a
    rcases jacobiSym.trichotomy a w with h0 | h1 | hm1
    · rw [← htoJ] at h0; exact Or.inr h0
    · rw [← htoJ] at h1; exact Or.inl h1
    · rw [← htoJ] at hm1; exfalso; exact hall ⟨w, hwp, hwne, hwdvd, hm1⟩
  have hnonneg :
      ∀ L : List ℤ, (∀ x ∈ L, x = 1 ∨ x = 0) → L.prod = 1 ∨ L.prod = 0 := by
    intro L hL
    induction L with
    | nil => exact Or.inl rfl
    | cons hd tl ih =>
      have hhd := hL hd (List.mem_cons_self ..)
      have htl := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.prod_cons]
      rcases hhd with rfl | rfl
      · rcases htl with h1 | h0
        · exact Or.inl (by simp [h1])
        · exact Or.inr (by simp [h0])
      · exact Or.inr (by simp)
  rcases hnonneg _ hones with hp1 | hp0 <;> omega

lemma neg_one_pow_reciprocity_cancel {a d b : ℕ}
    (ha : Odd a) (hd : Odd d) (hb : Odd b) (had_mod : (d * a) % 4 = 1) :
    (-1 : ℤ) ^ (a / 2 * (b / 2)) * (-1 : ℤ) ^ (a / 2 * (d / 2)) *
      (-1 : ℤ) ^ (b / 2 * (d / 2)) * ZMod.χ₄ (d : ℤ) = 1 := by
  have hd_odd_mod : d % 2 = 1 := Nat.odd_iff.mp hd
  have hchi : ZMod.χ₄ (d : ℤ) = (-1 : ℤ) ^ (d / 2) := by
    simpa using ZMod.χ₄_eq_neg_one_pow hd_odd_mod
  rw [hchi]
  rcases ha with ⟨ka, rfl⟩
  rcases hd with ⟨kd, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  have hdiv_a : (2 * ka + 1) / 2 = ka := by omega
  have hdiv_d : (2 * kd + 1) / 2 = kd := by omega
  have hdiv_b : (2 * kb + 1) / 2 = kb := by omega
  rw [hdiv_a, hdiv_d, hdiv_b]
  have hprod4 : (2 * kd + 1) * (2 * ka + 1) = 4 * (kd * ka) + 2 * (kd + ka) + 1 := by ring
  rw [hprod4] at had_mod
  have hkda_even : (kd + ka) % 2 = 0 := by omega
  have heven : Even (ka * kb + ka * kd + kb * kd + kd) := by
    rw [Nat.even_iff]
    rcases Nat.even_or_odd kd with ⟨td, rfl⟩ | ⟨td, rfl⟩
    · have hka_ev : Even ka := by rw [Nat.even_iff]; omega
      rcases hka_ev with ⟨ta, rfl⟩
      have h2 : ta * kb * 2 + ta * td * 4 + kb * td * 2 + td * 2 =
          2 * (ta * kb + 2 * ta * td + kb * td + td) := by ring
      have h1 : (ta + ta) * kb + (ta + ta) * (td + td) + kb * (td + td) + (td + td) =
          2 * (ta * kb + 2 * ta * td + kb * td + td) := by ring
      rw [h1, Nat.mul_mod_right]
    · have hka_odd : Odd ka := by rw [Nat.odd_iff]; omega
      rcases hka_odd with ⟨ta, rfl⟩
      have h1 : (2 * ta + 1) * kb + (2 * ta + 1) * (2 * td + 1) + kb * (2 * td + 1) + (2 * td + 1) =
          2 * ((ta + td + 1) * kb + 2 * ta * td + ta + 2 * td + 1) := by ring
      rw [h1, Nat.mul_mod_right]
  have hpow :
      (-1 : ℤ) ^ (ka * kb) * (-1 : ℤ) ^ (ka * kd) *
        (-1 : ℤ) ^ (kb * kd) * (-1 : ℤ) ^ kd =
      (-1 : ℤ) ^ (ka * kb + ka * kd + kb * kd + kd) := by
    simp only [pow_add, mul_assoc]
  rw [hpow, heven.neg_one_pow]

/-- Exact Jacobi-reciprocity identity: whenever `a, b, d` are pairwise coprime odd naturals with
`d * a ≡ 5 (mod 8)` and `ε ∈ {1, -1}`, the triple product of tame Jacobi factors equals `-1`. -/
theorem jacobi_product_five_mod_eight_eq_neg_one {d a b : ℕ} {ε : ℤ}
    (hd : Odd d) (ha : Odd a) (hb : Odd b)
    (hcop_ab : Nat.Coprime a b) (hcop_ad : Nat.Coprime a d) (hcop_bd : Nat.Coprime b d)
    (hmod : (d * a) % 8 = 5) (hε : ε = 1 ∨ ε = -1) :
    J(2 * ε * (d : ℤ) * (b : ℤ) | a) * J((d : ℤ) * (a : ℤ) | b) *
      J(-(2 * ε * (a : ℤ) * (b : ℤ)) | d) = -1 := by
  have hdpos : 0 < d := Odd.pos hd
  have hapos : 0 < a := Odd.pos ha
  have hda_odd : Odd (d * a) := Odd.mul hd ha
  have hda_mod4 : (d * a) % 4 = 1 := by omega
  have hf1 :
      J(2 * ε * (d : ℤ) * (b : ℤ) | a) =
        J(2 | a) * J(ε | a) * J((d : ℤ) | a) * J((b : ℤ) | a) := by
    have hrew : (2 * ε * (d : ℤ) * (b : ℤ)) = 2 * (ε * ((d : ℤ) * (b : ℤ))) := by ring
    rw [hrew, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
    ring
  have hf2 :
      J((d : ℤ) * (a : ℤ) | b) = J((d : ℤ) | b) * J((a : ℤ) | b) := by
    rw [jacobiSym.mul_left]
  have hf3 :
      J(-(2 * ε * (a : ℤ) * (b : ℤ)) | d) =
        J(-1 | d) * J(2 | d) * J(ε | d) * J((a : ℤ) | d) * J((b : ℤ) | d) := by
    have hneg : -(2 * ε * (a : ℤ) * (b : ℤ)) = (-1) * (2 * (ε * ((a : ℤ) * (b : ℤ)))) := by ring
    rw [hneg, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
    ring
  rw [hf1, hf2, hf3]
  have htwo : J(2 | d) * J(2 | a) = -1 := by
    have hmul := (jacobiSym.mul_right' 2 (Nat.pos_iff_ne_zero.mp hdpos)
      (Nat.pos_iff_ne_zero.mp hapos)).symm
    rw [hmul, jacobiSym.at_two hda_odd, ZMod.χ₈_nat_mod_eight, hmod]
    decide
  have heps : J(ε | d) * J(ε | a) = 1 := by
    have hmul := (jacobiSym.mul_right' ε (Nat.pos_iff_ne_zero.mp hdpos)
      (Nat.pos_iff_ne_zero.mp hapos)).symm
    rw [hmul]
    rcases hε with rfl | rfl
    · exact jacobiSym.one_left (d * a)
    · rw [jacobiSym.at_neg_one hda_odd, ZMod.χ₄_nat_mod_four, hda_mod4]
      decide
  have hqr_ab : J((b : ℤ) | a) * J((a : ℤ) | b) = (-1 : ℤ) ^ (a / 2 * (b / 2)) := by
    rw [jacobiSym.quadratic_reciprocity ha hb]
    have hsq : J((b : ℤ) | a) ^ 2 = 1 := by
      rw [sq, ← jacobiSym.mul_left, ← sq]
      exact jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop_ab.symm)
    calc
      J((b : ℤ) | a) * ((-1 : ℤ) ^ (a / 2 * (b / 2)) * J((b : ℤ) | a))
          = (-1 : ℤ) ^ (a / 2 * (b / 2)) * J((b : ℤ) | a) ^ 2 := by ring
      _ = (-1 : ℤ) ^ (a / 2 * (b / 2)) := by rw [hsq, mul_one]
  have hqr_ad : J((d : ℤ) | a) * J((a : ℤ) | d) = (-1 : ℤ) ^ (a / 2 * (d / 2)) := by
    rw [jacobiSym.quadratic_reciprocity ha hd]
    have hsq : J((d : ℤ) | a) ^ 2 = 1 := by
      rw [sq, ← jacobiSym.mul_left, ← sq]
      exact jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop_ad.symm)
    calc
      J((d : ℤ) | a) * ((-1 : ℤ) ^ (a / 2 * (d / 2)) * J((d : ℤ) | a))
          = (-1 : ℤ) ^ (a / 2 * (d / 2)) * J((d : ℤ) | a) ^ 2 := by ring
      _ = (-1 : ℤ) ^ (a / 2 * (d / 2)) := by rw [hsq, mul_one]
  have hqr_bd : J((d : ℤ) | b) * J((b : ℤ) | d) = (-1 : ℤ) ^ (b / 2 * (d / 2)) := by
    rw [jacobiSym.quadratic_reciprocity hb hd]
    have hsq : J((d : ℤ) | b) ^ 2 = 1 := by
      rw [sq, ← jacobiSym.mul_left, ← sq]
      exact jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hcop_bd.symm)
    calc
      J((d : ℤ) | b) * ((-1 : ℤ) ^ (b / 2 * (d / 2)) * J((d : ℤ) | b))
          = (-1 : ℤ) ^ (b / 2 * (d / 2)) * J((d : ℤ) | b) ^ 2 := by ring
      _ = (-1 : ℤ) ^ (b / 2 * (d / 2)) := by rw [hsq, mul_one]
  have hneg1_d : J(-1 | d) = ZMod.χ₄ (d : ℤ) := jacobiSym.at_neg_one hd
  have hcancel := neg_one_pow_reciprocity_cancel ha hd hb hda_mod4
  calc
    (J(2 | a) * J(ε | a) * J((d : ℤ) | a) * J((b : ℤ) | a)) *
        (J((d : ℤ) | b) * J((a : ℤ) | b)) *
        (J(-1 | d) * J(2 | d) * J(ε | d) * J((a : ℤ) | d) * J((b : ℤ) | d))
        = (J(2 | d) * J(2 | a)) * (J(ε | d) * J(ε | a)) *
            ((J((b : ℤ) | a) * J((a : ℤ) | b)) * (J((d : ℤ) | a) * J((a : ℤ) | d)) *
              (J((d : ℤ) | b) * J((b : ℤ) | d)) * J(-1 | d)) := by ring
    _ = (-1) * 1 * ((-1 : ℤ) ^ (a / 2 * (b / 2)) * (-1 : ℤ) ^ (a / 2 * (d / 2)) *
          (-1 : ℤ) ^ (b / 2 * (d / 2)) * ZMod.χ₄ (d : ℤ)) := by
        rw [htwo, heps, hqr_ab, hqr_ad, hqr_bd, hneg1_d]
    _ = -1 := by rw [hcancel]; ring

lemma odd_of_dvd_odd {m n : ℕ} (hn : Odd n) (hdvd : m ∣ n) : Odd m := by
  rcases hdvd with ⟨k, rfl⟩
  rcases hn with ⟨t, ht⟩
  rw [Nat.odd_iff]
  by_contra hev
  have : (m * k) % 2 = 0 := by
    have hm : m % 2 = 0 := by omega
    rw [Nat.mul_mod, hm, zero_mul, Nat.zero_mod]
  omega

lemma coprime_div_gcd_of_squarefree {U : ℕ} (hsq : Squarefree U) {d : ℕ} (hd : d ∣ U) :
    Nat.Coprime (U / d) d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  let g := Nat.gcd (U / d) d
  have hg1 : g ∣ U / d := Nat.gcd_dvd_left ..
  have hg2 : g ∣ d := Nat.gcd_dvd_right ..
  have hmul : (U / d) * d = U := Nat.div_mul_cancel hd
  have hgsq : g * g ∣ U := by
    rw [← hmul]
    exact mul_dvd_mul hg1 hg2
  exact Nat.isUnit_iff.mp (hsq g hgsq)

/-- **Existence of an Odd Ramified Prime**:
Whenever `A ∈ 5 + 8 ℤ_{(2)}` (`A > 0`) and `b ≠ 0` has even `2`-adic valuation, there exists at
least one odd prime `w` at which `(A, 2 * b)_ℚ` is locally non-split (`IsLocallyRamifiedOdd w A (2 * b)`). -/
theorem exists_odd_ramified_prime_of_dyadic_five_and_even_val {A b : ℚ}
    (hA : IsDyadicFiveModEight A) (hb : HasEvenDyadicVal b) :
    ∃ w : ℕ, IsLocallyRamifiedOdd w A (2 * b) := by
  obtain ⟨rA, UA, hrA, hUApos, hUAsq, hUAmod, hAeq⟩ :=
    exists_squarefree_five_mod_eight_of_dyadic_five hA
  obtain ⟨rB, ε, UB, hrB, hε, hUBpos, hUBodd, hUBsq, hBeq⟩ :=
    exists_squarefree_odd_signed_of_even_dyadic_val hb
  have hUAodd : Odd UA := by
    rw [Nat.odd_iff]; omega
  let d : ℕ := Nat.gcd UA UB
  have hd_dvd_A : d ∣ UA := Nat.gcd_dvd_left UA UB
  have hd_dvd_B : d ∣ UB := Nat.gcd_dvd_right UA UB
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_A hUApos
  let aPart : ℕ := UA / d
  let bPart : ℕ := UB / d
  have hUA_fact : d * aPart = UA := Nat.mul_div_cancel' hd_dvd_A
  have hUB_fact : d * bPart = UB := Nat.mul_div_cancel' hd_dvd_B
  have hd_odd : Odd d := odd_of_dvd_odd hUAodd hd_dvd_A
  have ha_odd : Odd aPart := odd_of_dvd_odd hUAodd ⟨d, by linarith⟩
  have hb_odd : Odd bPart := odd_of_dvd_odd hUBodd ⟨d, by linarith⟩
  have hcop_ab : Nat.Coprime aPart bPart :=
    Nat.coprime_div_gcd_div_gcd hdpos
  have hcop_ad : Nat.Coprime aPart d := coprime_div_gcd_of_squarefree hUAsq hd_dvd_A
  have hcop_bd : Nat.Coprime bPart d := coprime_div_gcd_of_squarefree hUBsq hd_dvd_B
  have hmod8 : (d * aPart) % 8 = 5 := by rwa [hUA_fact]
  have hprod := jacobi_product_five_mod_eight_eq_neg_one
    hd_odd ha_odd hb_odd hcop_ab hcop_ad hcop_bd hmod8 hε
  let Jfirst := J(2 * ε * (d : ℤ) * (bPart : ℤ) | aPart)
  let Jsecond := J((d : ℤ) * (aPart : ℤ) | bPart)
  let Jthird := J(-(2 * ε * (aPart : ℤ) * (bPart : ℤ)) | d)
  have hprod_let : Jfirst * Jsecond * Jthird = -1 := hprod
  have hnot_all_nonneg : Jfirst = -1 ∨ Jsecond = -1 ∨ Jthird = -1 := by
    have htr1 : Jfirst = 0 ∨ Jfirst = 1 ∨ Jfirst = -1 := jacobiSym.trichotomy ..
    have htr2 : Jsecond = 0 ∨ Jsecond = 1 ∨ Jsecond = -1 := jacobiSym.trichotomy ..
    have htr3 : Jthird = 0 ∨ Jthird = 1 ∨ Jthird = -1 := jacobiSym.trichotomy ..
    rcases htr1 with h10 | h11 | h1m
    · exfalso; rw [h10] at hprod_let; norm_num at hprod_let
    · rcases htr2 with h20 | h21 | h2m
      · exfalso; rw [h11, h20] at hprod_let; norm_num at hprod_let
      · rcases htr3 with h30 | h31 | h3m
        · exfalso; rw [h11, h21, h30] at hprod_let; norm_num at hprod_let
        · exfalso; rw [h11, h21, h31] at hprod_let; norm_num at hprod_let
        · exact Or.inr (Or.inr h3m)
      · exact Or.inr (Or.inl h2m)
    · exact Or.inl h1m
  rcases hnot_all_nonneg with hJ1 | hJ2 | hJ3
  · obtain ⟨w, hwp, hwne2, hwdvd_a, hleg⟩ :=
      exists_prime_factor_legendre_neg_one_of_jacobi_neg_one ha_odd hJ1
    rcases hwdvd_a with ⟨qA, hqA⟩
    have ha_sq : Squarefree aPart := hUAsq.squarefree_of_dvd ⟨d, by linarith⟩
    have hwnot_qA : ¬ (w ∣ qA) := by
      intro hdiv
      rcases hdiv with ⟨t, rfl⟩
      have hww : w * w ∣ aPart := ⟨t, by rw [hqA]; ring⟩
      exact hwp.ne_one (Nat.isUnit_iff.mp (ha_sq w hww))
    have hwnot_d : ¬ (w ∣ d) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd aPart d := Nat.dvd_gcd ⟨qA, hqA⟩ hdiv
      rw [hcop_ad] at hwg
      exact hwp.not_dvd_one hwg
    have hwnot_b : ¬ (w ∣ bPart) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd aPart bPart := Nat.dvd_gcd ⟨qA, hqA⟩ hdiv
      rw [hcop_ab] at hwg
      exact hwp.not_dvd_one hwg
    refine ⟨w, hwp, hwne2, rA, rB, (UA : ℤ), 2 * ε * (UB : ℤ), hrA, hrB, ?_, ?_, Or.inl ?_⟩
    · exact_mod_cast hAeq
    · exact hBeq
    · refine ⟨(d : ℤ) * (qA : ℤ), ?_, ?_, ?_, ?_⟩
      · have hnat : UA = w * (d * qA) := by
          calc UA = d * aPart := hUA_fact.symm
            _ = d * (w * qA) := by rw [hqA]
            _ = w * (d * qA) := by ring
        exact_mod_cast hnat
      · intro hdvdZ
        rcases int_prime_dvd_mul hwp hdvdZ with hdZ | hqZ
        · exact hwnot_d (Int.ofNat_dvd.mp hdZ)
        · exact hwnot_qA (Int.ofNat_dvd.mp hqZ)
      · intro hdvdB
        have h1 : (w : ℤ) ∣ (2 * ε) * ((d : ℤ) * (bPart : ℤ)) := by
          have heq : 2 * ε * (UB : ℤ) = (2 * ε) * ((d : ℤ) * (bPart : ℤ)) := by
            rw [← hUB_fact]; push_cast; ring
          rwa [← heq]
        rcases int_prime_dvd_mul hwp h1 with h2eps | hdb
        · rcases int_prime_dvd_mul hwp h2eps with h2 | heps
          · have hwn2 : w ∣ 2 := Int.ofNat_dvd.mp h2
            rcases (Nat.dvd_prime Nat.prime_two).mp hwn2 with hw1 | hw2
            · exact hwp.ne_one hw1
            · exact hwne2 hw2
          · rcases hε with rfl | rfl
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp heps)
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp heps))
        · rcases int_prime_dvd_mul hwp hdb with hdZ | hbZ
          · exact hwnot_d (Int.ofNat_dvd.mp hdZ)
          · exact hwnot_b (Int.ofNat_dvd.mp hbZ)
      · have heq : (2 * ε * (UB : ℤ)) = 2 * ε * (d : ℤ) * (bPart : ℤ) := by
          rw [← hUB_fact]; push_cast; ring
        rwa [heq]
  · obtain ⟨w, hwp, hwne2, hwdvd_b, hleg⟩ :=
      exists_prime_factor_legendre_neg_one_of_jacobi_neg_one hb_odd hJ2
    rcases hwdvd_b with ⟨qB, hqB⟩
    have hb_sq : Squarefree bPart := hUBsq.squarefree_of_dvd ⟨d, by linarith⟩
    have hwnot_qB : ¬ (w ∣ qB) := by
      intro hdiv
      rcases hdiv with ⟨t, rfl⟩
      exact hwp.ne_one (Nat.isUnit_iff.mp (hb_sq w ⟨t, by rw [hqB]; ring⟩))
    have hwnot_d : ¬ (w ∣ d) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd bPart d := Nat.dvd_gcd ⟨qB, hqB⟩ hdiv
      rw [hcop_bd] at hwg
      exact hwp.not_dvd_one hwg
    have hwnot_a : ¬ (w ∣ aPart) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd aPart bPart := Nat.dvd_gcd hdiv ⟨qB, hqB⟩
      rw [hcop_ab] at hwg
      exact hwp.not_dvd_one hwg
    refine ⟨w, hwp, hwne2, rA, rB, (UA : ℤ), 2 * ε * (UB : ℤ), hrA, hrB, ?_, hBeq,
      Or.inr (Or.inl ?_)⟩
    · exact_mod_cast hAeq
    · refine ⟨2 * ε * (d : ℤ) * (qB : ℤ), ?_, ?_, ?_, ?_⟩
      · intro hdvdA
        have hUAZ : (UA : ℤ) = (d : ℤ) * (aPart : ℤ) := by exact_mod_cast hUA_fact.symm
        rw [hUAZ] at hdvdA
        rcases int_prime_dvd_mul hwp hdvdA with hdZ | haZ
        · exact hwnot_d (Int.ofNat_dvd.mp hdZ)
        · exact hwnot_a (Int.ofNat_dvd.mp haZ)
      · rw [← hUB_fact, hqB]; push_cast; ring
      · intro hdvdU
        have hrew : 2 * ε * (d : ℤ) * (qB : ℤ) = (2 * ε) * ((d : ℤ) * (qB : ℤ)) := by ring
        rw [hrew] at hdvdU
        rcases int_prime_dvd_mul hwp hdvdU with h2eps | hdq
        · rcases int_prime_dvd_mul hwp h2eps with h2 | heps
          · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) with hw1 | hw2
            · exact hwp.ne_one hw1
            · exact hwne2 hw2
          · rcases hε with rfl | rfl
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp heps)
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp heps))
        · rcases int_prime_dvd_mul hwp hdq with hdZ | hqZ
          · exact hwnot_d (Int.ofNat_dvd.mp hdZ)
          · exact hwnot_qB (Int.ofNat_dvd.mp hqZ)
      · have hUAZ : (UA : ℤ) = (d : ℤ) * (aPart : ℤ) := by exact_mod_cast hUA_fact.symm
        rwa [hUAZ]
  · obtain ⟨w, hwp, hwne2, hwdvd_d, hleg⟩ :=
      exists_prime_factor_legendre_neg_one_of_jacobi_neg_one hd_odd hJ3
    rcases hwdvd_d with ⟨qD, hqD⟩
    have hd_sq : Squarefree d := hUAsq.squarefree_of_dvd hd_dvd_A
    have hwnot_qD : ¬ (w ∣ qD) := by
      intro hdiv
      rcases hdiv with ⟨t, rfl⟩
      exact hwp.ne_one (Nat.isUnit_iff.mp (hd_sq w ⟨t, by rw [hqD]; ring⟩))
    have hwnot_a : ¬ (w ∣ aPart) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd aPart d := Nat.dvd_gcd hdiv ⟨qD, hqD⟩
      rw [hcop_ad] at hwg
      exact hwp.not_dvd_one hwg
    have hwnot_b : ¬ (w ∣ bPart) := by
      intro hdiv
      have hwg : w ∣ Nat.gcd bPart d := Nat.dvd_gcd hdiv ⟨qD, hqD⟩
      rw [hcop_bd] at hwg
      exact hwp.not_dvd_one hwg
    refine ⟨w, hwp, hwne2, rA, rB, (UA : ℤ), 2 * ε * (UB : ℤ), hrA, hrB, ?_, hBeq,
      Or.inr (Or.inr ?_)⟩
    · exact_mod_cast hAeq
    · refine ⟨(qD : ℤ) * (aPart : ℤ), 2 * ε * (qD : ℤ) * (bPart : ℤ), ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hUA_fact, hqD]; push_cast; ring
      · rw [← hUB_fact, hqD]; push_cast; ring
      · intro hdvd1
        rcases int_prime_dvd_mul hwp hdvd1 with hqZ | haZ
        · exact hwnot_qD (Int.ofNat_dvd.mp hqZ)
        · exact hwnot_a (Int.ofNat_dvd.mp haZ)
      · intro hdvd2
        have hrew : 2 * ε * (qD : ℤ) * (bPart : ℤ) = (2 * ε) * ((qD : ℤ) * (bPart : ℤ)) := by ring
        rw [hrew] at hdvd2
        rcases int_prime_dvd_mul hwp hdvd2 with h2eps | hqb
        · rcases int_prime_dvd_mul hwp h2eps with h2 | heps
          · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp h2) with hw1 | hw2
            · exact hwp.ne_one hw1
            · exact hwne2 hw2
          · rcases hε with rfl | rfl
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp heps)
            · exact hwp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp heps))
        · rcases int_prime_dvd_mul hwp hqb with hqZ | hbZ
          · exact hwnot_qD (Int.ofNat_dvd.mp hqZ)
          · exact hwnot_b (Int.ofNat_dvd.mp hbZ)
      · have : Fact w.Prime := ⟨hwp⟩
        have hrew :
            -(((qD : ℤ) * (aPart : ℤ)) * (2 * ε * (qD : ℤ) * (bPart : ℤ))) =
              (-(2 * ε * (aPart : ℤ) * (bPart : ℤ))) * ((qD : ℤ) * (qD : ℤ)) := by ring
        rw [hrew, legendreSym.mul, legendreSym.mul, ← sq]
        have hqD_ne : ((qD : ℤ) : ZMod w) ≠ 0 := by
          intro hz
          have hdvdZ : (w : ℤ) ∣ (qD : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
          exact hwnot_qD (Int.ofNat_dvd.mp hdvdZ)
        rw [legendreSym.sq_one w hqD_ne, mul_one]
        exact hleg

/-! ## Section 3: Local Anisotropy at Ramified Odd Primes and Norm-One Trace-Sum Integrality -/

/-- If `legendreSym w m = -1` for an odd prime `w`, then `x^2 ≡ m * y^2 (mod w)` forces both
`w ∣ x` and `w ∣ y`. -/
lemma dvd_both_of_sq_sub_nonsquare_mul_sq {w : ℕ} (hwp : w.Prime) {m x y : ℤ}
    (hleg : @legendreSym w ⟨hwp⟩ m = -1) (hdvd : (w : ℤ) ∣ x ^ 2 - m * y ^ 2) :
    (w : ℤ) ∣ x ∧ (w : ℤ) ∣ y := by
  have : Fact w.Prime := ⟨hwp⟩
  have hmod : ((x ^ 2 - m * y ^ 2 : ℤ) : ZMod w) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  push_cast at hmod
  have hsq_eq : (x : ZMod w) ^ 2 = (m : ZMod w) * (y : ZMod w) ^ 2 := sub_eq_zero.mp hmod
  have hy0 : (y : ZMod w) = 0 := by
    by_contra hyne
    have hmsq : IsSquare (m : ZMod w) := by
      refine ⟨(x : ZMod w) / (y : ZMod w), ?_⟩
      have hdiv : ((x : ZMod w) / (y : ZMod w)) * ((x : ZMod w) / (y : ZMod w)) =
          (x : ZMod w) ^ 2 / (y : ZMod w) ^ 2 := by ring
      rw [hdiv, hsq_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hyne)]
    have hnot : ¬ IsSquare (m : ZMod w) := (legendreSym.eq_neg_one_iff w).mp hleg
    exact hnot hmsq
  have hx0 : (x : ZMod w) = 0 := by
    rw [hy0] at hsq_eq
    simpa using hsq_eq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy0⟩

/-- Rational characterization of `IsLocalInt p q`: `q ∈ ℤ_{(p)}` iff `¬ (p ∣ q.den)`. -/
lemma isLocalInt_iff_not_dvd_den {p : ℕ} (hp : p.Prime) (q : ℚ) :
    IsLocalInt p q ↔ ¬ (p ∣ q.den) := by
  constructor
  · rintro ⟨u, v, hv, hvz, hq⟩ hdvd
    have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
    have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcross_q : (q.num : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := by
      have h1 : ((q.num : ℚ) / (q.den : ℚ)) = (u : ℚ) / (v : ℚ) := by
        rw [Rat.num_div_den, hq]
      exact (div_eq_div_iff hdq hvq).mp h1
    have hcross : q.num * v = u * (q.den : ℤ) := by exact_mod_cast hcross_q
    have hpZ_den : (p : ℤ) ∣ (q.den : ℤ) := by exact_mod_cast hdvd
    have hpZ_lhs : (p : ℤ) ∣ q.num * v := by
      rw [hcross]
      exact dvd_mul_of_dvd_right hpZ_den u
    rcases int_prime_dvd_mul hp hpZ_lhs with hp_num | hp_v
    · have hp_nat_num : p ∣ q.num.natAbs := Int.natAbs_dvd_natAbs.mpr hp_num
      have hpg : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hp_nat_num hdvd
      rw [q.reduced] at hpg
      exact hp.not_dvd_one hpg
    · exact hv hp_v
  · intro hnot
    refine ⟨q.num, (q.den : ℤ), ?_, Int.natCast_ne_zero.mpr q.den_nz, ?_⟩
    · intro hdvdZ
      exact hnot (Int.ofNat_dvd.mp hdvdZ)
    · exact (Rat.num_div_den q).symm

/-- Scale a finite tuple of rationals `(z₁, z₂, z₃, z₄)` when `z₁ ∉ ℤ_{(w)}` to an integer tuple
`(X₁, X₂, X₃, X₄)` not all divisible by `w` with `w ∣ D` and `D * zᵢ = Xᵢ`. -/
lemma exists_primitive_scaled_quadruple_of_not_localInt {w : ℕ} (hwp : w.Prime)
    {zFirst zSecond zThird zFourth : ℚ} (hnot : ¬ IsLocalInt w zFirst) :
    ∃ (D XFirst XSecond XThird XFourth : ℤ),
      0 < D ∧ (w : ℤ) ∣ D ∧
      (D : ℚ) * zFirst = (XFirst : ℚ) ∧
      (D : ℚ) * zSecond = (XSecond : ℚ) ∧
      (D : ℚ) * zThird = (XThird : ℚ) ∧
      (D : ℚ) * zFourth = (XFourth : ℚ) ∧
      ¬ ((w : ℤ) ∣ XFirst ∧ (w : ℤ) ∣ XSecond ∧ (w : ℤ) ∣ XThird ∧ (w : ℤ) ∣ XFourth) := by
  have hwdvd_den1 : w ∣ zFirst.den := by
    by_contra hnd
    exact hnot ((isLocalInt_iff_not_dvd_den hwp zFirst).mpr hnd)
  let L0 : ℕ := zFirst.den * zSecond.den * zThird.den * zFourth.den
  have hL0_pos : 0 < L0 := by
    dsimp [L0]
    positivity
  -- Divide out the highest power of `w` dividing `(L0, L0*z₁, L0*z₂, L0*z₃, L0*z₄)`!
  let M1 : ℤ := ((L0 / zFirst.den : ℕ) : ℤ) * zFirst.num
  let M2 : ℤ := ((L0 / zSecond.den : ℕ) : ℤ) * zSecond.num
  let M3 : ℤ := ((L0 / zThird.den : ℕ) : ℤ) * zThird.num
  let M4 : ℤ := ((L0 / zFourth.den : ℕ) : ℤ) * zFourth.num
  have hd1 : zFirst.den ∣ L0 := by
    dsimp [L0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hd2 : zSecond.den ∣ L0 := by
    dsimp [L0]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd3 : zThird.den ∣ L0 := by
    dsimp [L0]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd4 : zFourth.den ∣ L0 := by
    dsimp [L0]
    exact dvd_mul_left _ _
  have hM1 : (L0 : ℚ) * zFirst = (M1 : ℚ) := by
    have hmul : (L0 : ℚ) = ((L0 / zFirst.den : ℕ) : ℚ) * (zFirst.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd1).symm
    have hden_ne : (zFirst.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zFirst.den_nz
    calc (L0 : ℚ) * zFirst
        = (((L0 / zFirst.den : ℕ) : ℚ) * (zFirst.den : ℚ)) *
            ((zFirst.num : ℚ) / (zFirst.den : ℚ)) := by
          rw [← hmul, Rat.num_div_den]
      _ = ((L0 / zFirst.den : ℕ) : ℚ) * (zFirst.num : ℚ) := by field_simp [hden_ne]
      _ = (M1 : ℚ) := by dsimp [M1]; push_cast; rfl
  have hM2 : (L0 : ℚ) * zSecond = (M2 : ℚ) := by
    have hmul : (L0 : ℚ) = ((L0 / zSecond.den : ℕ) : ℚ) * (zSecond.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd2).symm
    have hden_ne : (zSecond.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zSecond.den_nz
    calc (L0 : ℚ) * zSecond
        = (((L0 / zSecond.den : ℕ) : ℚ) * (zSecond.den : ℚ)) *
            ((zSecond.num : ℚ) / (zSecond.den : ℚ)) := by
          rw [← hmul, Rat.num_div_den]
      _ = ((L0 / zSecond.den : ℕ) : ℚ) * (zSecond.num : ℚ) := by field_simp [hden_ne]
      _ = (M2 : ℚ) := by dsimp [M2]; push_cast; rfl
  have hM3 : (L0 : ℚ) * zThird = (M3 : ℚ) := by
    have hmul : (L0 : ℚ) = ((L0 / zThird.den : ℕ) : ℚ) * (zThird.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd3).symm
    have hden_ne : (zThird.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zThird.den_nz
    calc (L0 : ℚ) * zThird
        = (((L0 / zThird.den : ℕ) : ℚ) * (zThird.den : ℚ)) *
            ((zThird.num : ℚ) / (zThird.den : ℚ)) := by
          rw [← hmul, Rat.num_div_den]
      _ = ((L0 / zThird.den : ℕ) : ℚ) * (zThird.num : ℚ) := by field_simp [hden_ne]
      _ = (M3 : ℚ) := by dsimp [M3]; push_cast; rfl
  have hM4 : (L0 : ℚ) * zFourth = (M4 : ℚ) := by
    have hmul : (L0 : ℚ) = ((L0 / zFourth.den : ℕ) : ℚ) * (zFourth.den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd4).symm
    have hden_ne : (zFourth.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr zFourth.den_nz
    calc (L0 : ℚ) * zFourth
        = (((L0 / zFourth.den : ℕ) : ℚ) * (zFourth.den : ℚ)) *
            ((zFourth.num : ℚ) / (zFourth.den : ℚ)) := by
          rw [← hmul, Rat.num_div_den]
      _ = ((L0 / zFourth.den : ℕ) : ℚ) * (zFourth.num : ℚ) := by field_simp [hden_ne]
      _ = (M4 : ℚ) := by dsimp [M4]; push_cast; rfl
  let G : ℕ := Nat.gcd L0 (Nat.gcd M1.natAbs (Nat.gcd M2.natAbs (Nat.gcd M3.natAbs M4.natAbs)))
  have hG_dvd_L0 : G ∣ L0 := Nat.gcd_dvd_left ..
  have hG_pos : 0 < G := Nat.pos_of_dvd_of_pos hG_dvd_L0 hL0_pos
  have hG_dvd_M1 : (G : ℤ) ∣ M1 := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  have hG_dvd_M2 : (G : ℤ) ∣ M2 := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)))
  have hG_dvd_M3 : (G : ℤ) ∣ M3 := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (Nat.dvd_trans (Nat.gcd_dvd_right ..)
        (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))))
  have hG_dvd_M4 : (G : ℤ) ∣ M4 := Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (Nat.dvd_trans (Nat.gcd_dvd_right ..)
        (Nat.dvd_trans (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))))
  let Dnat : ℕ := L0 / G
  have hDnat_pos : 0 < Dnat := Nat.div_pos (Nat.le_of_dvd hL0_pos hG_dvd_L0) hG_pos
  rcases hG_dvd_M1 with ⟨X1, hX1⟩
  rcases hG_dvd_M2 with ⟨X2, hX2⟩
  rcases hG_dvd_M3 with ⟨X3, hX3⟩
  rcases hG_dvd_M4 with ⟨X4, hX4⟩
  have hL0_eq : (G : ℚ) * (Dnat : ℚ) = (L0 : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hG_dvd_L0
  have hGq_ne : (G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG_pos)
  have hD1 : ((Dnat : ℤ) : ℚ) * zFirst = (X1 : ℚ) := by
    apply mul_left_cancel₀ hGq_ne
    calc (G : ℚ) * (((Dnat : ℤ) : ℚ) * zFirst)
        = ((G : ℚ) * (Dnat : ℚ)) * zFirst := by push_cast; ring
      _ = (L0 : ℚ) * zFirst := by rw [hL0_eq]
      _ = (M1 : ℚ) := hM1
      _ = (G : ℚ) * (X1 : ℚ) := by rw [hX1]; push_cast; ring
  have hD2 : ((Dnat : ℤ) : ℚ) * zSecond = (X2 : ℚ) := by
    apply mul_left_cancel₀ hGq_ne
    calc (G : ℚ) * (((Dnat : ℤ) : ℚ) * zSecond)
        = ((G : ℚ) * (Dnat : ℚ)) * zSecond := by push_cast; ring
      _ = (L0 : ℚ) * zSecond := by rw [hL0_eq]
      _ = (M2 : ℚ) := hM2
      _ = (G : ℚ) * (X2 : ℚ) := by rw [hX2]; push_cast; ring
  have hD3 : ((Dnat : ℤ) : ℚ) * zThird = (X3 : ℚ) := by
    apply mul_left_cancel₀ hGq_ne
    calc (G : ℚ) * (((Dnat : ℤ) : ℚ) * zThird)
        = ((G : ℚ) * (Dnat : ℚ)) * zThird := by push_cast; ring
      _ = (L0 : ℚ) * zThird := by rw [hL0_eq]
      _ = (M3 : ℚ) := hM3
      _ = (G : ℚ) * (X3 : ℚ) := by rw [hX3]; push_cast; ring
  have hD4 : ((Dnat : ℤ) : ℚ) * zFourth = (X4 : ℚ) := by
    apply mul_left_cancel₀ hGq_ne
    calc (G : ℚ) * (((Dnat : ℤ) : ℚ) * zFourth)
        = ((G : ℚ) * (Dnat : ℚ)) * zFourth := by push_cast; ring
      _ = (L0 : ℚ) * zFourth := by rw [hL0_eq]
      _ = (M4 : ℚ) := hM4
      _ = (G : ℚ) * (X4 : ℚ) := by rw [hX4]; push_cast; ring
  have hw_dvd_D : (w : ℤ) ∣ (Dnat : ℤ) := by
    by_contra hwnd
    have hloc : IsLocalInt w zFirst := by
      refine ⟨X1, (Dnat : ℤ), hwnd, Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDnat_pos), ?_⟩
      have hDq_ne : ((Dnat : ℤ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hDnat_pos)
      rw [eq_div_iff hDq_ne, mul_comm]
      exact hD1
    exact hnot hloc
  refine ⟨(Dnat : ℤ), X1, X2, X3, X4, Int.natCast_pos.mpr hDnat_pos, hw_dvd_D,
    hD1, hD2, hD3, hD4, ?_⟩
  rintro ⟨hw1, hw2, hw3, hw4⟩
  have hgw_L0 : G * w ∣ L0 := by
    have hL0Z : (L0 : ℤ) = (G : ℤ) * (Dnat : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hG_dvd_L0).symm
    have hZ : ((G * w : ℕ) : ℤ) ∣ (L0 : ℤ) := by
      rw [hL0Z]; push_cast; exact mul_dvd_mul_left (G : ℤ) hw_dvd_D
    exact Int.ofNat_dvd.mp hZ
  have hgw_M1 : G * w ∣ M1.natAbs := by
    have hZ : ((G * w : ℕ) : ℤ) ∣ M1 := by rw [hX1]; push_cast; exact mul_dvd_mul_left _ hw1
    exact Int.ofNat_dvd_left.mp hZ
  have hgw_M2 : G * w ∣ M2.natAbs := by
    have hZ : ((G * w : ℕ) : ℤ) ∣ M2 := by rw [hX2]; push_cast; exact mul_dvd_mul_left _ hw2
    exact Int.ofNat_dvd_left.mp hZ
  have hgw_M3 : G * w ∣ M3.natAbs := by
    have hZ : ((G * w : ℕ) : ℤ) ∣ M3 := by rw [hX3]; push_cast; exact mul_dvd_mul_left _ hw3
    exact Int.ofNat_dvd_left.mp hZ
  have hgw_M4 : G * w ∣ M4.natAbs := by
    have hZ : ((G * w : ℕ) : ℤ) ∣ M4 := by rw [hX4]; push_cast; exact mul_dvd_mul_left _ hw4
    exact Int.ofNat_dvd_left.mp hZ
  have hgw_G : G * w ∣ G :=
    Nat.dvd_gcd hgw_L0 (Nat.dvd_gcd hgw_M1 (Nat.dvd_gcd hgw_M2 (Nat.dvd_gcd hgw_M3 hgw_M4)))
  have hle : G * w ≤ G := Nat.le_of_dvd hG_pos hgw_G
  have hwgt : 1 < w := hwp.one_lt
  nlinarith

/-- **Local Norm-One Component Integrality at a Ramified Odd Prime**:
If `(A, B)_ℚ` is locally non-split at an odd prime `w` (`IsLocallyRamifiedOdd w A B`) and
`u^2 - A * v^2 - B * (r^2 - A * s^2) = 1`, then `u ∈ ℤ_{(w)}` (`IsLocalInt w u`). -/
theorem localInt_first_of_quat_norm_eq_one {w : ℕ} {A B u v r s : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hnorm : u ^ 2 - A * v ^ 2 - B * (r ^ 2 - A * s ^ 2) = 1) :
    IsLocalInt w u := by
  rcases hram with ⟨hwp, hwne2, rA, rB, aInt, bInt, hrA, hrB, hAeq, hBeq, hcases⟩
  by_contra hnot
  rcases hcases with ⟨aUnit, haInt, hnaU, hnbI, hlegB⟩ |
      ⟨bUnit, hnaI, hbInt, hnbU, hlegA⟩ |
      ⟨aUnit, bUnit, haInt, hbInt, hnaU, hnbU, hlegAB⟩
  · -- Case 1: `aInt = w * aUnit`, `w ∤ bInt`, `legendreSym w bInt = -1`
    obtain ⟨D, X1, X2, X3, X4, _, hwD, hD1, hD2, hD3, hD4, hprim⟩ :=
      exists_primitive_scaled_quadruple_of_not_localInt hwp (zFirst := u) (zSecond := rA * v)
        (zThird := rB * r) (zFourth := rA * rB * s) hnot
    have heq_q :
        (X1 : ℚ) ^ 2 - (aInt : ℚ) * (X2 : ℚ) ^ 2 - (bInt : ℚ) * (X3 : ℚ) ^ 2 +
          (aInt : ℚ) * (bInt : ℚ) * (X4 : ℚ) ^ 2 = (D : ℚ) ^ 2 := by
      rw [← hD1, ← hD2, ← hD3, ← hD4]
      have hsub :
          ((D : ℚ) * u) ^ 2 - (aInt : ℚ) * ((D : ℚ) * (rA * v)) ^ 2 -
            (bInt : ℚ) * ((D : ℚ) * (rB * r)) ^ 2 +
            (aInt : ℚ) * (bInt : ℚ) * ((D : ℚ) * (rA * rB * s)) ^ 2 =
          (D : ℚ) ^ 2 * (u ^ 2 - (rA ^ 2 * (aInt : ℚ)) * v ^ 2 -
            (rB ^ 2 * (bInt : ℚ)) * (r ^ 2 - (rA ^ 2 * (aInt : ℚ)) * s ^ 2)) := by ring
      rw [hsub, ← hAeq, ← hBeq, hnorm, mul_one]
    have heq_z : X1 ^ 2 - aInt * X2 ^ 2 - bInt * X3 ^ 2 + aInt * bInt * X4 ^ 2 = D ^ 2 := by
      exact_mod_cast heq_q
    rw [haInt] at heq_z
    rcases hwD with ⟨kD, hkD⟩
    have hdvd13 : (w : ℤ) ∣ X1 ^ 2 - bInt * X3 ^ 2 := by
      refine ⟨(w : ℤ) * kD ^ 2 + aUnit * X2 ^ 2 - aUnit * bInt * X4 ^ 2, ?_⟩
      rw [hkD] at heq_z
      linear_combination heq_z
    obtain ⟨hwX1, hwX3⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegB hdvd13
    rcases hwX1 with ⟨Y1, hY1⟩
    rcases hwX3 with ⟨Y3, hY3⟩
    have hw_ne_zero : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hdiv_w : aUnit * (X2 ^ 2 - bInt * X4 ^ 2) = (w : ℤ) * (Y1 ^ 2 - bInt * Y3 ^ 2 - kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne_zero
      rw [hY1, hY3, hkD] at heq_z
      linear_combination -heq_z
    have hw_prod : (w : ℤ) ∣ aUnit * (X2 ^ 2 - bInt * X4 ^ 2) := ⟨_, hdiv_w⟩
    have hdvd24 : (w : ℤ) ∣ X2 ^ 2 - bInt * X4 ^ 2 :=
      (int_prime_dvd_mul hwp hw_prod).resolve_left hnaU
    obtain ⟨hwX2, hwX4⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegB hdvd24
    exact hprim ⟨⟨Y1, hY1⟩, hwX2, ⟨Y3, hY3⟩, hwX4⟩
  · -- Case 2: `w ∤ aInt`, `bInt = w * bUnit`, `legendreSym w aInt = -1`
    obtain ⟨D, X1, X2, X3, X4, _, hwD, hD1, hD2, hD3, hD4, hprim⟩ :=
      exists_primitive_scaled_quadruple_of_not_localInt hwp (zFirst := u) (zSecond := rA * v)
        (zThird := rB * r) (zFourth := rA * rB * s) hnot
    have heq_q :
        (X1 : ℚ) ^ 2 - (aInt : ℚ) * (X2 : ℚ) ^ 2 - (bInt : ℚ) * (X3 : ℚ) ^ 2 +
          (aInt : ℚ) * (bInt : ℚ) * (X4 : ℚ) ^ 2 = (D : ℚ) ^ 2 := by
      rw [← hD1, ← hD2, ← hD3, ← hD4]
      have hsub :
          ((D : ℚ) * u) ^ 2 - (aInt : ℚ) * ((D : ℚ) * (rA * v)) ^ 2 -
            (bInt : ℚ) * ((D : ℚ) * (rB * r)) ^ 2 +
            (aInt : ℚ) * (bInt : ℚ) * ((D : ℚ) * (rA * rB * s)) ^ 2 =
          (D : ℚ) ^ 2 * (u ^ 2 - (rA ^ 2 * (aInt : ℚ)) * v ^ 2 -
            (rB ^ 2 * (bInt : ℚ)) * (r ^ 2 - (rA ^ 2 * (aInt : ℚ)) * s ^ 2)) := by ring
      rw [hsub, ← hAeq, ← hBeq, hnorm, mul_one]
    have heq_z : X1 ^ 2 - aInt * X2 ^ 2 - bInt * X3 ^ 2 + aInt * bInt * X4 ^ 2 = D ^ 2 := by
      exact_mod_cast heq_q
    rw [hbInt] at heq_z
    rcases hwD with ⟨kD, hkD⟩
    have hdvd12 : (w : ℤ) ∣ X1 ^ 2 - aInt * X2 ^ 2 := by
      refine ⟨(w : ℤ) * kD ^ 2 + bUnit * X3 ^ 2 - aInt * bUnit * X4 ^ 2, ?_⟩
      rw [hkD] at heq_z
      linear_combination heq_z
    obtain ⟨hwX1, hwX2⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegA hdvd12
    rcases hwX1 with ⟨Y1, hY1⟩
    rcases hwX2 with ⟨Y2, hY2⟩
    have hw_ne_zero : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hdiv_w : bUnit * (X3 ^ 2 - aInt * X4 ^ 2) = (w : ℤ) * (Y1 ^ 2 - aInt * Y2 ^ 2 - kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne_zero
      rw [hY1, hY2, hkD] at heq_z
      linear_combination -heq_z
    have hdvd34 : (w : ℤ) ∣ X3 ^ 2 - aInt * X4 ^ 2 :=
      (int_prime_dvd_mul hwp ⟨_, hdiv_w⟩).resolve_left hnbU
    obtain ⟨hwX3, hwX4⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegA hdvd34
    exact hprim ⟨⟨Y1, hY1⟩, ⟨Y2, hY2⟩, hwX3, hwX4⟩
  · -- Case 3: `aInt = w * aUnit`, `bInt = w * bUnit`, `legendreSym w (-(aUnit * bUnit)) = -1`
    -- Weight the fourth component by `w` so `(X1, X2, X3, Y4)` has `Y4 = D * (w * rA * rB * s)`.
    obtain ⟨D, X1, X2, X3, Y4, _, hwD, hD1, hD2, hD3, hDY4, hprim⟩ :=
      exists_primitive_scaled_quadruple_of_not_localInt hwp (zFirst := u) (zSecond := rA * v)
        (zThird := rB * r) (zFourth := (w : ℚ) * rA * rB * s) hnot
    have heq_q :
        (X1 : ℚ) ^ 2 - ((w : ℤ) : ℚ) * (aUnit : ℚ) * (X2 : ℚ) ^ 2 -
          ((w : ℤ) : ℚ) * (bUnit : ℚ) * (X3 : ℚ) ^ 2 +
          (aUnit : ℚ) * (bUnit : ℚ) * (Y4 : ℚ) ^ 2 = (D : ℚ) ^ 2 := by
      rw [← hD1, ← hD2, ← hD3, ← hDY4]
      have hA_sub : A = rA ^ 2 * ((w : ℤ) : ℚ) * (aUnit : ℚ) := by
        rw [hAeq, haInt]; push_cast; ring
      have hB_sub : B = rB ^ 2 * ((w : ℤ) : ℚ) * (bUnit : ℚ) := by
        rw [hBeq, hbInt]; push_cast; ring
      have hsub :
          ((D : ℚ) * u) ^ 2 - ((w : ℤ) : ℚ) * (aUnit : ℚ) * ((D : ℚ) * (rA * v)) ^ 2 -
            ((w : ℤ) : ℚ) * (bUnit : ℚ) * ((D : ℚ) * (rB * r)) ^ 2 +
            (aUnit : ℚ) * (bUnit : ℚ) * ((D : ℚ) * ((w : ℚ) * rA * rB * s)) ^ 2 =
          (D : ℚ) ^ 2 * (u ^ 2 - (rA ^ 2 * ((w : ℤ) : ℚ) * (aUnit : ℚ)) * v ^ 2 -
            (rB ^ 2 * ((w : ℤ) : ℚ) * (bUnit : ℚ)) *
              (r ^ 2 - (rA ^ 2 * ((w : ℤ) : ℚ) * (aUnit : ℚ)) * s ^ 2)) := by
        push_cast; ring
      rw [hsub, ← hA_sub, ← hB_sub, hnorm, mul_one]
    have heq_z :
        X1 ^ 2 - (w : ℤ) * aUnit * X2 ^ 2 - (w : ℤ) * bUnit * X3 ^ 2 +
          aUnit * bUnit * Y4 ^ 2 = D ^ 2 := by
      exact_mod_cast heq_q
    rcases hwD with ⟨kD, hkD⟩
    have hdvd14 : (w : ℤ) ∣ X1 ^ 2 - (-(aUnit * bUnit)) * Y4 ^ 2 := by
      refine ⟨(w : ℤ) * kD ^ 2 + aUnit * X2 ^ 2 + bUnit * X3 ^ 2, ?_⟩
      rw [hkD] at heq_z
      linear_combination heq_z
    obtain ⟨hwX1, hwY4⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegAB hdvd14
    rcases hwX1 with ⟨Z1, hZ1⟩
    rcases hwY4 with ⟨Z4, hZ4⟩
    have hw_ne_zero : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
    have hdiv_w :
        aUnit * X2 ^ 2 + bUnit * X3 ^ 2 =
          (w : ℤ) * (Z1 ^ 2 + aUnit * bUnit * Z4 ^ 2 - kD ^ 2) := by
      apply mul_left_cancel₀ hw_ne_zero
      rw [hZ1, hZ4, hkD] at heq_z
      linear_combination -heq_z
    have hdvd23 : (w : ℤ) ∣ (aUnit * X2) ^ 2 - (-(aUnit * bUnit)) * X3 ^ 2 := by
      refine ⟨aUnit * (Z1 ^ 2 + aUnit * bUnit * Z4 ^ 2 - kD ^ 2), ?_⟩
      calc (aUnit * X2) ^ 2 - (-(aUnit * bUnit)) * X3 ^ 2
          = aUnit * (aUnit * X2 ^ 2 + bUnit * X3 ^ 2) := by ring
        _ = (w : ℤ) * (aUnit * (Z1 ^ 2 + aUnit * bUnit * Z4 ^ 2 - kD ^ 2)) := by
          rw [hdiv_w]; ring
    obtain ⟨hwaX2, hwX3⟩ := dvd_both_of_sq_sub_nonsquare_mul_sq hwp hlegAB hdvd23
    have hwX2 : (w : ℤ) ∣ X2 := (int_prime_dvd_mul hwp hwaX2).resolve_left hnaU
    exact hprim ⟨⟨Z1, hZ1⟩, hwX2, hwX3, ⟨Z4, hZ4⟩⟩

/-- **General Fixed-Parameter Quaternion Trace-Sum Integrality Theorem** (Sun `arXiv:2607.28606`,
Proposition 2.1, proved directly via `p`-adic norm-one component integrality):
Whenever `1 - A * τ^2 ≠ 0`, `IsLocallyRamifiedOdd w A B`, and
`(1 - A * τ^2) * (c^2 - A * y^2) - 16 * B * (r^2 - A * s^2) = 16`, we have `c ∈ ℤ_{(w)}`. -/
theorem integral_at_ramified_odd_of_fixed_tau {w : ℕ} {A B τ c y r s : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hδ : 1 - A * τ ^ 2 ≠ 0)
    (heq : (1 - A * τ ^ 2) * (c ^ 2 - A * y ^ 2) - 16 * B * (r ^ 2 - A * s ^ 2) = 16) :
    IsLocalInt w c := by
  have hwp : w.Prime := hram.1
  have hwne2 : w ≠ 2 := hram.2.1
  let δ : ℚ := 1 - A * τ ^ 2
  let uFirst : ℚ := (c - A * τ * y) / 4
  let vFirst : ℚ := (y - τ * c) / 4
  have hnormFirst : uFirst ^ 2 - A * vFirst ^ 2 - B * (r ^ 2 - A * s ^ 2) = 1 := by
    dsimp [uFirst, vFirst]
    have hid :
        ((c - A * τ * y) / 4) ^ 2 - A * ((y - τ * c) / 4) ^ 2 - B * (r ^ 2 - A * s ^ 2) =
          (((1 - A * τ ^ 2) * (c ^ 2 - A * y ^ 2) - 16 * B * (r ^ 2 - A * s ^ 2)) / 16) := by
      ring
    rw [hid, heq]
    norm_num
  -- Second norm-one element `α * γ_τ` where `γ_τ = ((1 + A τ^2) + 2 τ √A) / (1 - A τ^2)`:
  let γRe : ℚ := (1 + A * τ ^ 2) / δ
  let γIm : ℚ := (2 * τ) / δ
  have hγ_norm : γRe ^ 2 - A * γIm ^ 2 = 1 := by
    dsimp [γRe, γIm, δ]
    field_simp [hδ]
    ring
  let uSecond : ℚ := uFirst * γRe + A * vFirst * γIm
  let vSecond : ℚ := uFirst * γIm + vFirst * γRe
  let rSecond : ℚ := r * γRe - A * s * γIm
  let sSecond : ℚ := -r * γIm + s * γRe
  have hnormSecond : uSecond ^ 2 - A * vSecond ^ 2 - B * (rSecond ^ 2 - A * sSecond ^ 2) = 1 := by
    have hmul :
        uSecond ^ 2 - A * vSecond ^ 2 - B * (rSecond ^ 2 - A * sSecond ^ 2) =
          (uFirst ^ 2 - A * vFirst ^ 2 - B * (r ^ 2 - A * s ^ 2)) *
            (γRe ^ 2 - A * γIm ^ 2) := by
      dsimp [uSecond, vSecond, rSecond, sSecond]
      ring
    rw [hmul, hnormFirst, hγ_norm, mul_one]
  have htrace_sum : 2 * uFirst + 2 * uSecond = c := by
    dsimp [uSecond, uFirst, vFirst, γRe, γIm, δ]
    field_simp [hδ]
    ring
  have hu1 : IsLocalInt w uFirst := localInt_first_of_quat_norm_eq_one hram hnormFirst
  have hu2 : IsLocalInt w uSecond := localInt_first_of_quat_norm_eq_one hram hnormSecond
  have htwo_loc : IsLocalInt w 2 := ⟨2, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd),
    one_ne_zero, by simp⟩
  rw [← htrace_sum]
  exact isLocalInt_add hwp (isLocalInt_mul hwp htwo_loc hu1) (isLocalInt_mul hwp htwo_loc hu2)

/-- Specialization `τ = 0` (`c^2 - A y^2 - 16 B (r^2 - A s^2) = 16`). -/
theorem integral_at_ramified_odd_of_tau_zero {w : ℕ} {A B c y r s : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (heq : c ^ 2 - A * y ^ 2 - 16 * B * (r ^ 2 - A * s ^ 2) = 16) :
    IsLocalInt w c := by
  apply integral_at_ramified_odd_of_fixed_tau hram (τ := 0) (y := y) (r := r) (s := s)
  · norm_num
  · simpa using heq

/-- Specialization `τ = 2 a / (1 + 4 a^2)` (`c^2 - A y^2 - 16 A B (r^2 - A s^2) = 16 A`
when `A = 1 + 4 a^2`). -/
theorem integral_at_ramified_odd_of_tau_param {w : ℕ} {a B c y r s : ℚ}
    (hram : IsLocallyRamifiedOdd w (1 + 4 * a ^ 2) B)
    (heq : c ^ 2 - (1 + 4 * a ^ 2) * y ^ 2 -
      16 * (1 + 4 * a ^ 2) * B * (r ^ 2 - (1 + 4 * a ^ 2) * s ^ 2) =
        16 * (1 + 4 * a ^ 2)) :
    IsLocalInt w c := by
  have hApos : (0 : ℚ) < 1 + 4 * a ^ 2 := by positivity
  have hAne : (1 + 4 * a ^ 2 : ℚ) ≠ 0 := ne_of_gt hApos
  let τ : ℚ := (2 * a) / (1 + 4 * a ^ 2)
  have hδ_eq : 1 - (1 + 4 * a ^ 2) * τ ^ 2 = 1 / (1 + 4 * a ^ 2) := by
    dsimp [τ]
    field_simp [hAne]
    ring
  apply integral_at_ramified_odd_of_fixed_tau hram (τ := τ) (y := y) (r := r) (s := s)
  · rw [hδ_eq]
    exact one_div_ne_zero hAne
  · rw [hδ_eq]
    apply mul_left_cancel₀ hAne
    calc (1 + 4 * a ^ 2) * (1 / (1 + 4 * a ^ 2) * (c ^ 2 - (1 + 4 * a ^ 2) * y ^ 2) -
          16 * B * (r ^ 2 - (1 + 4 * a ^ 2) * s ^ 2))
        = c ^ 2 - (1 + 4 * a ^ 2) * y ^ 2 -
            16 * (1 + 4 * a ^ 2) * B * (r ^ 2 - (1 + 4 * a ^ 2) * s ^ 2) := by
          field_simp [hAne]
      _ = (1 + 4 * a ^ 2) * 16 := by rw [heq]; ring

/-- Specialization `τ = 4` (`(1 - 16 A) (c^2 - A y^2) - 16 B (r^2 - A s^2) = 16`
when `1 - 16 A ≠ 0`). -/
theorem integral_at_ramified_odd_of_tau_four {w : ℕ} {A B c y r s : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hδ : 1 - 16 * A ≠ 0)
    (heq : (1 - 16 * A) * (c ^ 2 - A * y ^ 2) - 16 * B * (r ^ 2 - A * s ^ 2) = 16) :
    IsLocalInt w c := by
  apply integral_at_ramified_odd_of_fixed_tau hram (τ := 4) (y := y) (r := r) (s := s)
  · simpa [show (4 : ℚ) ^ 2 = 16 by norm_num, mul_comm] using hδ
  · simpa [show (4 : ℚ) ^ 2 = 16 by norm_num, mul_comm] using heq

/-- At any odd prime `w` with `IsLocallyRamifiedOdd w A B`, `A` cannot equal a square in `ℚ`, nor
can `A` equal `(u / v)^2 * m` with `w ∤ u * v` and `m ≡ 1 (mod w)` (`A` is locally non-square in
`ℚ_w`). Specifically, no `s ∈ ℤ_{(w)}` can satisfy `IsLocalInt w (1 / (s^2 - A))` fails—more
precisely, for any `q ∈ ℚ` and `z ∈ ℤ_{(w)}^\times` (`z = u / v` with `w ∤ u` and `w ∤ v`),
`A` cannot satisfy `IsLocalInt w ((q^2 / A) - 1)` with `q^2 / A - 1 ∈ w ℤ_{(w)}`. -/
theorem not_local_square_congruence_at_ramified_odd {w : ℕ} {A B q : ℚ}
    (hram : IsLocallyRamifiedOdd w A B)
    (hclose : ∃ u v : ℤ, (w : ℤ) ∣ u ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      q ^ 2 - A = A * ((u : ℚ) / (v : ℚ))) :
    False := by
  rcases hram with ⟨hwp, _, rA, _, aInt, bInt, hrA, _, hAeq, _, hcases⟩
  rcases hclose with ⟨u, v, hwu, hnwv, hvz, hqA⟩
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
  -- Then `(q / rA)^2 = aInt * ((v + u) / v)`, where `v + u ≡ v ≢ 0 (mod w)`!
  let y : ℚ := q / rA
  have hy_sq : y ^ 2 = (aInt : ℚ) * (((v + u : ℤ) : ℚ) / (v : ℚ)) := by
    dsimp [y]
    have h1 : q ^ 2 = A * (1 + (u : ℚ) / (v : ℚ)) := by linarith
    rw [div_pow, h1, hAeq]
    push_cast
    field_simp [hrA, hvq]
  have hyden_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hcross_q :
      (y.num : ℚ) ^ 2 * (v : ℚ) = (aInt : ℚ) * ((v + u : ℤ) : ℚ) * (y.den : ℚ) ^ 2 := by
    have hdiv : ((y.num : ℚ) ^ 2 / (y.den : ℚ) ^ 2) =
        ((aInt : ℚ) * ((v + u : ℤ) : ℚ)) / (v : ℚ) := by
      rw [← div_pow, Rat.num_div_den, hy_sq, mul_div_assoc]
    exact (div_eq_div_iff (pow_ne_zero 2 hyden_ne) hvq).mp hdiv
  have hcross : y.num ^ 2 * v = aInt * (v + u) * (y.den : ℤ) ^ 2 := by
    exact_mod_cast hcross_q
  have hnw_vu : ¬ ((w : ℤ) ∣ v + u) := by
    intro hdvd
    exact hnwv (by simpa using dvd_sub hdvd hwu)
  have : Fact w.Prime := ⟨hwp⟩
  -- Compare `w`-valuations on both sides of `y.num^2 * v = aInt * (v + u) * y.den^2`!
  rcases hcases with ⟨aUnit, haInt, hnaU, _, _⟩ |
      ⟨_, hnaI, _, _, hlegA⟩ |
      ⟨aUnit, _, haInt, _, hnaU, _, _⟩
  · -- `aInt = w * aUnit` with `w ∤ aUnit`: RHS has odd `w`-adic valuation, LHS has even!
    have hne_lhs : y.num ^ 2 * v ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with hyn0 | hv0
      · have hyn : y.num = 0 := sq_eq_zero_iff.mp hyn0
        rw [hyn, zero_pow two_ne_zero, zero_mul] at hcross
        rcases mul_eq_zero.mp (mul_eq_zero.mp hcross.symm |>.resolve_right
          (pow_ne_zero 2 (Int.natCast_ne_zero.mpr y.den_nz))) with ha0 | hvu0
        · rw [haInt] at ha0
          rcases mul_eq_zero.mp ha0 with hw0 | hau0
          · exact hwp.ne_zero (Int.ofNat_eq_zero.mp hw0)
          · exact hnaU (hau0 ▸ dvd_zero _)
        · exact hnw_vu (hvu0 ▸ dvd_zero _)
      · exact hvz hv0
    have hval := congrArg (padicValInt w) hcross
    have hval_lhs : Even (padicValInt w (y.num ^ 2 * v)) := by
      have hyn_sq_ne : y.num ^ 2 ≠ 0 := left_ne_zero_of_mul hne_lhs
      have hyn_ne : y.num ≠ 0 := fun h => hyn_sq_ne (by rw [h]; norm_num)
      rw [padicValInt.mul hyn_sq_ne hvz, sq, padicValInt.mul hyn_ne hyn_ne,
        padicValInt.eq_zero_of_not_dvd hnwv, add_zero]
      exact ⟨padicValInt w y.num, rfl⟩
    have hval_rhs : Odd (padicValInt w (aInt * (v + u) * (y.den : ℤ) ^ 2)) := by
      rw [haInt]
      have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
      have hau_ne : aUnit ≠ 0 := fun h => hnaU (h ▸ dvd_zero _)
      have hvu_ne : v + u ≠ 0 := fun h => hnw_vu (h ▸ dvd_zero _)
      have hden_z_ne : (y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr y.den_nz
      have hden_ne : (y.den : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hden_z_ne
      rw [padicValInt.mul (mul_ne_zero (mul_ne_zero hw_ne hau_ne) hvu_ne) hden_ne,
        padicValInt.mul (mul_ne_zero hw_ne hau_ne) hvu_ne,
        padicValInt.mul hw_ne hau_ne,
        padicValInt.self hwp.one_lt,
        padicValInt.eq_zero_of_not_dvd hnaU,
        padicValInt.eq_zero_of_not_dvd hnw_vu,
        sq, padicValInt.mul hden_z_ne hden_z_ne]
      exact ⟨padicValInt w (y.den : ℤ), by ring⟩
    rw [hval] at hval_lhs
    exact (Nat.not_odd_iff_even.mpr hval_lhs) hval_rhs
  · -- `w ∤ aInt` and `legendreSym w aInt = -1`: reduce `y.num^2 * v = aInt * (v + u) * y.den^2` mod `w`!
    have hnot_den : ¬ ((w : ℤ) ∣ (y.den : ℤ)) := by
      intro hdvd_den
      have hdvd_lhs : (w : ℤ) ∣ y.num ^ 2 * v := by
        rw [hcross]
        exact dvd_mul_of_dvd_right (dvd_pow hdvd_den two_ne_zero) _
      rcases int_prime_dvd_mul hwp hdvd_lhs with hwnum2 | hwv
      · have hwnum : (w : ℤ) ∣ y.num :=
          (int_prime_dvd_mul hwp (by simpa [sq] using hwnum2)).elim id id
        have hnat_num : w ∣ y.num.natAbs := Int.natAbs_dvd_natAbs.mpr hwnum
        have hnat_den : w ∣ y.den := Int.ofNat_dvd.mp hdvd_den
        have hwg : w ∣ Nat.gcd y.num.natAbs y.den := Nat.dvd_gcd hnat_num hnat_den
        rw [y.reduced] at hwg
        exact hwp.not_dvd_one hwg
      · exact hnwv hwv
    have hzmod := congrArg (fun n : ℤ => (n : ZMod w)) hcross
    push_cast at hzmod
    have hu0 : (u : ZMod w) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hwu
    have hv_ne : (v : ZMod w) ≠ 0 := fun h => hnwv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have hden_ne : (y.den : ZMod w) ≠ 0 := by
      intro h
      have hZ : ((y.den : ℤ) : ZMod w) = 0 := by simpa using h
      exact hnot_den ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hZ)
    rw [hu0, add_zero] at hzmod
    have hcancel : (y.num : ZMod w) ^ 2 = (aInt : ZMod w) * (y.den : ZMod w) ^ 2 := by
      apply mul_right_cancel₀ hv_ne
      calc (y.num : ZMod w) ^ 2 * (v : ZMod w)
          = (aInt : ZMod w) * (v : ZMod w) * (y.den : ZMod w) ^ 2 := hzmod
        _ = ((aInt : ZMod w) * (y.den : ZMod w) ^ 2) * (v : ZMod w) := by ring
    have hsqA : IsSquare (aInt : ZMod w) := by
      refine ⟨(y.num : ZMod w) / (y.den : ZMod w), ?_⟩
      have hdiv :
          ((y.num : ZMod w) / (y.den : ZMod w)) *
            ((y.num : ZMod w) / (y.den : ZMod w)) =
          (y.num : ZMod w) ^ 2 / (y.den : ZMod w) ^ 2 := by ring
      rw [hdiv, hcancel, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden_ne)]
    exact ((legendreSym.eq_neg_one_iff w).mp hlegA) hsqA
  · -- `aInt = w * aUnit` with `w ∤ aUnit` (same odd-valuation contradiction as Case 1!)
    have hne_lhs : y.num ^ 2 * v ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with hyn0 | hv0
      · have hyn : y.num = 0 := sq_eq_zero_iff.mp hyn0
        rw [hyn, zero_pow two_ne_zero, zero_mul] at hcross
        rcases mul_eq_zero.mp (mul_eq_zero.mp hcross.symm |>.resolve_right
          (pow_ne_zero 2 (Int.natCast_ne_zero.mpr y.den_nz))) with ha0 | hvu0
        · rw [haInt] at ha0
          rcases mul_eq_zero.mp ha0 with hw0 | hau0
          · exact hwp.ne_zero (Int.ofNat_eq_zero.mp hw0)
          · exact hnaU (hau0 ▸ dvd_zero _)
        · exact hnw_vu (hvu0 ▸ dvd_zero _)
      · exact hvz hv0
    have hval := congrArg (padicValInt w) hcross
    have hval_lhs : Even (padicValInt w (y.num ^ 2 * v)) := by
      have hyn_sq_ne : y.num ^ 2 ≠ 0 := left_ne_zero_of_mul hne_lhs
      have hyn_ne : y.num ≠ 0 := fun h => hyn_sq_ne (by rw [h]; norm_num)
      rw [padicValInt.mul hyn_sq_ne hvz, sq, padicValInt.mul hyn_ne hyn_ne,
        padicValInt.eq_zero_of_not_dvd hnwv, add_zero]
      exact ⟨padicValInt w y.num, rfl⟩
    have hval_rhs : Odd (padicValInt w (aInt * (v + u) * (y.den : ℤ) ^ 2)) := by
      rw [haInt]
      have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
      have hau_ne : aUnit ≠ 0 := fun h => hnaU (h ▸ dvd_zero _)
      have hvu_ne : v + u ≠ 0 := fun h => hnw_vu (h ▸ dvd_zero _)
      have hden_z_ne : (y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr y.den_nz
      have hden_ne : (y.den : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hden_z_ne
      rw [padicValInt.mul (mul_ne_zero (mul_ne_zero hw_ne hau_ne) hvu_ne) hden_ne,
        padicValInt.mul (mul_ne_zero hw_ne hau_ne) hvu_ne,
        padicValInt.mul hw_ne hau_ne,
        padicValInt.self hwp.one_lt,
        padicValInt.eq_zero_of_not_dvd hnaU,
        padicValInt.eq_zero_of_not_dvd hnw_vu,
        sq, padicValInt.mul hden_z_ne hden_z_ne]
      exact ⟨padicValInt w (y.den : ℤ), by ring⟩
    rw [hval] at hval_lhs
    exact (Nat.not_odd_iff_even.mpr hval_lhs) hval_rhs

end TruthMines.UniversalDiophantineRationals
