import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Linear Cutoff `n < 2 A` for Non-Square Dabrowski Shifts `n! + A = m^2`

A. Dabrowski (*On the Diophantine equation `n! + A = y^2`*, Nieuw Arch. Wisk. (4) 14 (1996),
321–324) observed that when the positive integer shift `A` is **not** a perfect square, the
shifted Brocard–Ramanujan equation `n! + A = m^2` has only finitely many solutions `(n, m)`, while
conjecturing finiteness unconditionally (and observing finiteness under the weak `abc` conjecture
following M. Overholt, *Bull. London Math. Soc.* 25 (1993), 104) when `A = u^2` is a nonzero square.

In the published literature, the non-square finiteness argument selects a **prime** `q` with
Legendre symbol `(A / q) = -1` via Dirichlet's theorem / Chebotarev density, leaving the resulting
bound on `n` dependent on the least quadratic nonresidue prime (`q ≪ A^L` unconditionally via
Linnik's theorem, or `O((log A)^2)` conditionally on GRH).

This module proves an **unconditional, Dirichlet-free, GRH-free, closed-form linear upper bound**
`n < 2 * A` for **every** non-square natural number `A` (`¬ IsSquare A`) in pure Lean 4 kernel
arithmetic:

1. **Composite CRT Jacobi-Reciprocity Modulus Theorem
   (`exists_composite_jacobi_nonresidue_modulus_lt_two_mul`)**:
   Because factorial divisibility `U ∣ n!` holds for **every** positive integer `1 ≤ U ≤ n` (prime
   or composite!), whenever `D ≥ 5` is odd and squarefree with `D % 4 = 1` and `s ≥ 1` is odd,
   Chinese Remainder gluing of a quadratic nonresidue modulo `p = D.minFac` against `1` modulo
   `2 * Q` constructs an explicit odd modulus `1 ≤ U < 2 * s * D` with `Nat.Coprime (s * D) U` and
   `jacobiSym (D : ℤ) U = -1`.
2. **Universal Linear Cutoff `n < 2 A` (`dabrowski_lt_two_mul_of_not_isSquare`)**:
   For **every** `A, n, m : ℕ`, if `¬ IsSquare A` and `n! + A = m^2`, then `n < 2 * A` (tight up to
   factor `2` at `A = 2, n = 2` and `A = 3, n = 3`).
3. **Non-Weakening Reduction of Dabrowski's Full Conjecture to Pure Square Shifts
   (`dabrowski_all_shifts_iff_square_shifts`)**:
   `(∀ A ≥ 1, {n : ℕ | ∃ m : ℕ, n! + A = m^2}.Finite) ↔ (∀ u ≥ 1, {n : ℕ | ∃ m : ℕ, n! + u^2 = m^2}.Finite)`.
-/

set_option autoImplicit false

namespace TruthMines.BrocardRamanujanFactorialSquares

/-! ## Section 1: Two-Adic Parity Lemmas on Squares -/

private theorem two_pow_succ_dvd_of_two_pow_odd_dvd_sq :
    ∀ (k m : ℕ), 2 ^ (2 * k + 1) ∣ m ^ 2 → 2 ^ (k + 1) ∣ m
  | 0, m, hdvd => by
      have h2 : 2 ∣ m * m := by simpa [sq] using hdvd
      rcases Nat.prime_two.dvd_mul.mp h2 with hm | hm <;> simpa using hm
  | k + 1, m, hdvd => by
      have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have h2_sq : 2 ∣ m * m := by
        refine dvd_trans ⟨2 ^ (2 * (k + 1)), ?_⟩ (by simpa [sq] using hdvd)
        rw [pow_succ']
      have h2m : 2 ∣ m := by
        rcases Nat.prime_two.dvd_mul.mp h2_sq with hm | hm <;> exact hm
      rcases h2m with ⟨m', rfl⟩
      have h4_dvd : 4 * 2 ^ (2 * k + 1) ∣ 4 * m' ^ 2 := by
        have hlhs : 4 * 2 ^ (2 * k + 1) = 2 ^ (2 * (k + 1) + 1) := by
          rw [hexp, pow_add]; ring
        have hrhs : 4 * m' ^ 2 = (2 * m') ^ 2 := by ring
        rw [hlhs, hrhs]
        exact hdvd
      have hsub : 2 ^ (2 * k + 1) ∣ m' ^ 2 :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4_dvd
      have hih : 2 ^ (k + 1) ∣ m' := two_pow_succ_dvd_of_two_pow_odd_dvd_sq k m' hsub
      rcases hih with ⟨w, rfl⟩
      exact ⟨w, by rw [pow_succ']; ring⟩

private theorem two_pow_dvd_of_two_pow_even_dvd_sq :
    ∀ (k m : ℕ), 2 ^ (2 * k) ∣ m ^ 2 → 2 ^ k ∣ m
  | 0, _, _ => by simp
  | k + 1, m, hdvd => by
      have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
      have h2_sq : 2 ∣ m * m := by
        refine dvd_trans ⟨2 ^ (2 * k + 1), ?_⟩ (by simpa [sq] using hdvd)
        rw [hexp, pow_succ']
      have h2m : 2 ∣ m := by
        rcases Nat.prime_two.dvd_mul.mp h2_sq with hm | hm <;> exact hm
      rcases h2m with ⟨m', rfl⟩
      have h4_dvd : 4 * 2 ^ (2 * k) ∣ 4 * m' ^ 2 := by
        have hlhs : 4 * 2 ^ (2 * k) = 2 ^ (2 * (k + 1)) := by
          rw [hexp, pow_add]; ring
        have hrhs : 4 * m' ^ 2 = (2 * m') ^ 2 := by ring
        rw [hlhs, hrhs]
        exact hdvd
      have hsub : 2 ^ (2 * k) ∣ m' ^ 2 :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h4_dvd
      rcases two_pow_dvd_of_two_pow_even_dvd_sq k m' hsub with ⟨w, rfl⟩
      exact ⟨w, by rw [pow_succ']; ring⟩

/-! ## Section 2: Composite CRT Jacobi-Reciprocity Nonresidue Modulus `< 2 s D` -/

/-- **Composite CRT Jacobi-Reciprocity Nonresidue Modulus Theorem**:
For every odd squarefree integer `D ≥ 5` with `D % 4 = 1` and every odd integer `s ≥ 1`, there
exists an odd integer `U` with `1 ≤ U < 2 * s * D`, `Nat.Coprime (s * D) U`, and
`jacobiSym (D : ℤ) U = -1`. -/
theorem exists_composite_jacobi_nonresidue_modulus_lt_two_mul
    {D s : ℕ} (hD5 : 5 ≤ D) (hD_odd : D % 2 = 1) (hD_mod4 : D % 4 = 1)
    (hD_sf : Squarefree D) (_hs_pos : 1 ≤ s) (_hs_odd : s % 2 = 1) :
    ∃ U : ℕ, 1 ≤ U ∧ U < 2 * s * D ∧ U % 2 = 1 ∧
      Nat.Coprime (s * D) U ∧ jacobiSym (D : ℤ) U = -1 := by
  set p := D.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  rcases Nat.minFac_dvd D with ⟨D', hD_eq⟩
  change D = p * D' at hD_eq
  have hD'_pos : 1 ≤ D' := by
    rcases Nat.eq_zero_or_pos D' with rfl | hpos
    · simp at hD_eq; omega
    · exact hpos
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with hp2 | hodd
    · exfalso
      have : D = 2 * D' := by rw [hD_eq, hp2]
      omega
    · exact hodd
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hnp_D' : ¬ p ∣ D' := by
    intro hdvd
    rcases hdvd with ⟨w, hw⟩
    have hpp_D : p * p ∣ D := ⟨w, by rw [hD_eq, hw]; ring⟩
    have hp1 : p = 1 := Nat.isUnit_iff.mp (hD_sf p hpp_D)
    omega
  have hcop_pD' : Nat.Coprime p D' := (hp.coprime_iff_not_dvd).mpr hnp_D'
  rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : s ≠ 0) p hp.ne_one with
    ⟨r, s', hnp_s', hs_eq⟩
  have hs'_pos : 1 ≤ s' := by
    rcases Nat.eq_zero_or_pos s' with rfl | hpos
    · simp at hs_eq; omega
    · exact hpos
  have hs'_le : s' ≤ s := by
    rw [hs_eq]
    exact Nat.le_mul_of_pos_left s' (Nat.pow_pos hp.pos)
  have hcop_ps' : Nat.Coprime p s' := (hp.coprime_iff_not_dvd).mpr hnp_s'
  set Q := D' * s'
  have hQ_pos : 1 ≤ Q := Nat.mul_pos hD'_pos hs'_pos
  have hcop_pQ : Nat.Coprime p Q := hcop_pD'.mul_right hcop_ps'
  have hcop_p2 : Nat.Coprime p 2 := by
    refine (hp.coprime_iff_not_dvd).mpr ?_
    intro hd2
    have := Nat.le_of_dvd (by decide) hd2
    omega
  have hcop_p_2Q : Nat.Coprime p (2 * Q) := hcop_p2.mul_right hcop_pQ
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  rcases FiniteField.exists_nonsquare hchar with ⟨x, hx_nonsq⟩
  set b := x.val
  have hb_lt : b < p := x.val_lt
  have hb_cast : (b : ZMod p) = x := ZMod.natCast_zmod_val x
  have hb_pos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with hb0 | hpos
    · exfalso
      apply hx_nonsq
      have hx0 : x = 0 := by rw [← hb_cast, hb0]; simp
      rw [hx0]
      exact ⟨0, by simp⟩
    · exact hpos
  have hJ_bp : jacobiSym (b : ℤ) p = -1 := by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    have hint_cast : ((b : ℤ) : ZMod p) = x := by
      push_cast
      exact hb_cast
    rwa [hint_cast]
  let crt := Nat.chineseRemainder hcop_p_2Q b 1
  set M := p * (2 * Q)
  have hM_pos : 0 < M := Nat.mul_pos hp.pos (by omega)
  set U := crt.val % M
  have hU_lt_M : U < M := Nat.mod_lt _ hM_pos
  have hU_lt : U < 2 * s * D := by
    have hM_le : M ≤ 2 * s * D := by
      have h1 : M = 2 * s' * (p * D') := by dsimp [M, Q]; ring
      rw [h1, ← hD_eq]
      nlinarith [hs'_le]
    omega
  have hU_mod_p : U % p = b := by
    have h1 : U % p = crt.val % p := Nat.mod_mul_right_mod crt.val p (2 * Q)
    rw [h1, crt.property.1, Nat.mod_eq_of_lt hb_lt]
  have hU_mod_2Q : U % (2 * Q) = 1 := by
    have h1 : U % (2 * Q) = crt.val % (2 * Q) := Nat.mod_mul_left_mod crt.val p (2 * Q)
    have h2Q_gt1 : 1 < 2 * Q := by omega
    rw [h1, crt.property.2, Nat.mod_eq_of_lt h2Q_gt1]
  have hU_pos : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with h0 | hpos
    · rw [h0] at hU_mod_2Q; simp at hU_mod_2Q
    · exact hpos
  have hU_odd : U % 2 = 1 := by
    have h1 : (U % (2 * Q)) % 2 = U % 2 := Nat.mod_mul_right_mod U 2 Q
    rw [hU_mod_2Q] at h1
    omega
  have hcop_Up : Nat.Coprime U p := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hU_mod_p, ← Nat.Coprime]
    refine ((hp.coprime_iff_not_dvd).mpr ?_).symm
    intro hpb
    have := Nat.le_of_dvd hb_pos hpb
    omega
  have hcop_UQ : Nat.Coprime U Q := by
    have hUQ : U % Q = 1 % Q := by
      have h1 : (U % (2 * Q)) % Q = U % Q := Nat.mod_mul_left_mod U 2 Q
      rw [← h1, hU_mod_2Q]
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hUQ]
    by_cases hQ1 : Q = 1
    · rw [hQ1]; simp
    · have : 1 < Q := by omega
      rw [Nat.mod_eq_of_lt this]
      exact Nat.gcd_one_left Q
  have hcop_sD_U : Nat.Coprime (s * D) U := by
    have hsD_eq : s * D = p ^ (r + 1) * Q := by
      dsimp [Q]
      rw [hs_eq, hD_eq, pow_succ]
      ring
    rw [hsD_eq]
    exact (hcop_Up.symm.pow_left (r + 1)).mul_left hcop_UQ.symm
  refine ⟨U, hU_pos, hU_lt, hU_odd, hcop_sD_U, ?_⟩
  have hqr := jacobiSym.quadratic_reciprocity_if hD_odd hU_odd
  have hnot3 : ¬ (D % 4 = 3 ∧ U % 4 = 3) := by omega
  simp only [hnot3, ↓reduceIte] at hqr
  rw [← hqr, hD_eq, jacobiSym.mul_right' (U : ℤ) (by omega) (by omega)]
  have hJ_Up : jacobiSym (U : ℤ) p = -1 := by
    have hmod_int : (U : ℤ) % (p : ℤ) = (b : ℤ) % (p : ℤ) := by
      exact_mod_cast (by rw [hU_mod_p, Nat.mod_eq_of_lt hb_lt] : U % p = b % p)
    rw [jacobiSym.mod_left' hmod_int, hJ_bp]
  have hJ_UD' : jacobiSym (U : ℤ) D' = 1 := by
    have hUD' : U % D' = 1 % D' := by
      have hdvd : D' ∣ 2 * Q := ⟨2 * s', by dsimp [Q]; ring⟩
      rcases hdvd with ⟨w, hw⟩
      have h1 : (U % (D' * w)) % D' = U % D' := Nat.mod_mul_right_mod U D' w
      rw [← hw, hU_mod_2Q] at h1
      exact h1.symm
    have hmod_int : (U : ℤ) % (D' : ℤ) = (1 : ℤ) % (D' : ℤ) := by
      exact_mod_cast hUD'
    rw [jacobiSym.mod_left' hmod_int, jacobiSym.one_left]
  rw [hJ_Up, hJ_UD', mul_one]

/-! ## Section 3: Unconditional Linear Cutoff `n < 2 A` and Pure Square-Shift Equivalence -/

/-- **Unconditional Linear Cutoff `n < 2 A` for All Non-Square Dabrowski Shifts**:
For every natural number `A` that is not a perfect square (`¬ IsSquare A`), every solution `(n, m)`
to `n! + A = m^2` satisfies `n < 2 * A`. -/
theorem dabrowski_lt_two_mul_of_not_isSquare {A n m : ℕ}
    (hnsq : ¬ IsSquare A) (heq : n.factorial + A = m ^ 2) :
    n < 2 * A := by
  have hA_ne0 : A ≠ 0 := by
    rintro rfl
    exact hnsq ⟨0, by simp⟩
  by_contra hge
  have hn_ge : 2 * A ≤ n := by omega
  rcases Nat.exists_eq_pow_mul_and_not_dvd hA_ne0 2 (by decide) with ⟨e, B, hB_not2, hA_eq⟩
  have hB_pos : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · simp at hA_eq
      exact False.elim (hA_ne0 hA_eq)
    · exact hpos
  have hB_odd : B % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
    · exact False.elim (hB_not2 (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  rcases Nat.mod_two_eq_zero_or_one e with he_even | he_odd
  · rcases Nat.dvd_of_mod_eq_zero he_even with ⟨k, rfl⟩
    rcases exists_sq_mul_squarefree B with ⟨s, D, hsD, hD_sf⟩
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · simp at hsD; omega
      · exact hpos
    have hD_pos : 1 ≤ D := by
      rcases Nat.eq_zero_or_pos D with rfl | hpos
      · simp at hsD; omega
      · exact hpos
    have hs_odd : s % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
      · exfalso
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨w, hw⟩
        have : B % 2 = 0 := by
          have : B = 4 * (w ^ 2 * D) := by rw [← hsD, hw]; ring
          omega
        omega
      · exact h1
    have hD_odd : D % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one D with h0 | h1
      · exfalso
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨w, hw⟩
        have : B % 2 = 0 := by
          have : B = 2 * (s ^ 2 * w) := by rw [← hsD, hw]; ring
          omega
        omega
      · exact h1
    have h2k_sq : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    have hD_ne1 : D ≠ 1 := by
      rintro rfl
      apply hnsq
      refine ⟨2 ^ k * s, ?_⟩
      rw [hA_eq, ← hsD, h2k_sq]
      ring
    have hD_ge3 : 3 ≤ D := by omega
    have hD_mod4 : D % 4 = 1 ∨ D % 4 = 3 := by omega
    rcases hD_mod4 with hD1 | hD3
    · have hD5 : 5 ≤ D := by omega
      rcases exists_composite_jacobi_nonresidue_modulus_lt_two_mul
          hD5 hD_odd hD1 hD_sf hs_pos hs_odd with
        ⟨U, hU_pos, hU_lt, hU_odd, hcop_sDU, hJ_DU⟩
      have hU_lt_2A : U < 2 * A := by
        have hsd_le : s * D ≤ A := by
          have h1 : 1 ≤ 2 ^ (2 * k) * s := Nat.mul_pos (Nat.pow_pos (by decide)) hs_pos
          have h2 : 1 * (s * D) ≤ (2 ^ (2 * k) * s) * (s * D) := Nat.mul_le_mul_right _ h1
          have h3 : (2 ^ (2 * k) * s) * (s * D) = A := by
            rw [hA_eq, ← hsD]; ring
          omega
        linarith [hU_lt, hsd_le, show 2 * s * D = 2 * (s * D) by ring]
      have hU_dvd_fact : U ∣ n.factorial := Nat.dvd_factorial hU_pos (by omega)
      have hcop_2ks_U : Nat.Coprime (2 ^ k * s) U := by
        have hcop_2U : Nat.Coprime 2 U := by
          refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_
          rintro ⟨w, hw⟩
          omega
        have hcop_sU : Nat.Coprime s U := hcop_sDU.coprime_dvd_left (dvd_mul_right s D)
        exact (hcop_2U.pow_left k).mul_left hcop_sU
      have hJ_AU : jacobiSym (A : ℤ) U = -1 := by
        have hA_int : (A : ℤ) = (((2 ^ k * s : ℕ) : ℤ) ^ 2) * (D : ℤ) := by
          have : A = (2 ^ k * s) ^ 2 * D := by rw [hA_eq, ← hsD, h2k_sq]; ring
          exact_mod_cast this
        rw [hA_int, jacobiSym.mul_left]
        have hgcd1 : Int.gcd ((2 ^ k * s : ℕ) : ℤ) U = 1 := by
          rw [Int.gcd_natCast_natCast]
          exact hcop_2ks_U
        rw [jacobiSym.sq_one' hgcd1, one_mul, hJ_DU]
      have hnot_sq_modU : ¬ IsSquare ((A : ℤ) : ZMod U) :=
        ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ_AU
      apply hnot_sq_modU
      refine ⟨(m : ZMod U), ?_⟩
      have hfact_zero : (n.factorial : ZMod U) = 0 :=
        (ZMod.natCast_eq_zero_iff n.factorial U).mpr hU_dvd_fact
      have hcast_eq : ((n.factorial + A : ℕ) : ZMod U) = ((m ^ 2 : ℕ) : ZMod U) :=
        congrArg (fun x : ℕ => (x : ZMod U)) heq
      push_cast at hcast_eq ⊢
      rw [hfact_zero, zero_add, sq] at hcast_eq
      exact hcast_eq
    · set M := 4 * 2 ^ (2 * k)
      have hM_pos : 1 ≤ M := by
        have : 1 ≤ 2 ^ (2 * k) := Nat.pow_pos (by decide)
        dsimp [M]; omega
      have hM_le_2A : M ≤ 2 * A := by
        have hs2D : 3 ≤ s ^ 2 * D := by
          have : 1 * 3 ≤ s ^ 2 * D := Nat.mul_le_mul (Nat.pow_pos hs_pos) hD_ge3
          omega
        have hA_rew : A = 2 ^ (2 * k) * (s ^ 2 * D) := by rw [hA_eq, ← hsD]
        rw [hA_rew]
        dsimp [M]
        nlinarith [hs2D]
      rcases Nat.dvd_factorial hM_pos (le_trans hM_le_2A hn_ge) with ⟨q, hfact_q⟩
      have h2k_dvd_m2 : 2 ^ (2 * k) ∣ m ^ 2 := by
        rw [← heq, hfact_q, hA_eq]
        exact ⟨4 * q + B, by dsimp [M]; ring⟩
      rcases two_pow_dvd_of_two_pow_even_dvd_sq k m h2k_dvd_m2 with ⟨m₀, rfl⟩
      have hcanc : 4 * q + s ^ 2 * D = m₀ ^ 2 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ (2 * k))
        calc
          2 ^ (2 * k) * (4 * q + s ^ 2 * D)
              = (4 * 2 ^ (2 * k)) * q + 2 ^ (2 * k) * (s ^ 2 * D) := by ring
          _ = n.factorial + A := by rw [← hfact_q, hsD, ← hA_eq]
          _ = (2 ^ k * m₀) ^ 2 := heq
          _ = 2 ^ (2 * k) * m₀ ^ 2 := by rw [mul_pow, ← h2k_sq]
      have hs2_mod4 : (s ^ 2) % 4 = 1 := by
        set r := s % 4
        have hr_lt : r < 4 := Nat.mod_lt _ (by decide)
        have hr_odd : r % 2 = 1 := by omega
        rw [Nat.pow_mod]
        change (r ^ 2) % 4 = 1
        interval_cases r <;> omega
      have hlhs_mod4 : (4 * q + s ^ 2 * D) % 4 = 3 := by
        have h1 : (s ^ 2 * D) % 4 = 3 := by
          rw [Nat.mul_mod, hs2_mod4, hD3]
        omega
      rw [hcanc] at hlhs_mod4
      set rm := m₀ % 4
      have hrm_lt : rm < 4 := Nat.mod_lt _ (by decide)
      rw [Nat.pow_mod] at hlhs_mod4
      change (rm ^ 2) % 4 = 3 at hlhs_mod4
      interval_cases rm <;> omega
  · have hk_eq : e = 2 * (e / 2) + 1 := by omega
    set k := e / 2
    set M := 2 ^ (2 * k + 2)
    have hM_step : M = 2 * 2 ^ (2 * k + 1) := by dsimp [M]; rw [pow_succ']
    have hM_pos : 1 ≤ M := Nat.pow_pos (by decide)
    have hM_le_2A : M ≤ 2 * A := by
      rw [hM_step, hA_eq, hk_eq]
      nlinarith [hB_pos]
    rcases Nat.dvd_factorial hM_pos (le_trans hM_le_2A hn_ge) with ⟨q, hfact_q⟩
    have h_odd_dvd_m2 : 2 ^ (2 * k + 1) ∣ m ^ 2 := by
      rw [← heq, hfact_q, hM_step, hA_eq, hk_eq]
      exact ⟨2 * q + B, by ring⟩
    rcases two_pow_succ_dvd_of_two_pow_odd_dvd_sq k m h_odd_dvd_m2 with ⟨m₀, rfl⟩
    have h_pow_k1 : (2 ^ (k + 1)) ^ 2 = 2 ^ (2 * k + 1) * 2 := by
      rw [← pow_mul]
      have : (k + 1) * 2 = (2 * k + 1) + 1 := by omega
      rw [this, pow_succ]
    have h2_dvd_B : 2 ∣ B := by
      refine ⟨m₀ ^ 2 - q, ?_⟩
      have h_eq : 2 ^ (2 * k + 1) * (2 * q + B) = 2 ^ (2 * k + 1) * (2 * m₀ ^ 2) := by
        calc
          2 ^ (2 * k + 1) * (2 * q + B)
              = (2 * 2 ^ (2 * k + 1)) * q + 2 ^ e * B := by rw [hk_eq]; ring
          _ = n.factorial + A := by rw [← hM_step, ← hfact_q, ← hA_eq]
          _ = (2 ^ (k + 1) * m₀) ^ 2 := heq
          _ = 2 ^ (2 * k + 1) * (2 * m₀ ^ 2) := by rw [mul_pow, h_pow_k1]; ring
      have hcanc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h_eq
      omega
    exact hB_not2 h2_dvd_B

/-- Unconditional finiteness of Dabrowski solutions `{n | ∃ m, n! + A = m^2}` for every non-square
shift `A : ℕ`. -/
theorem dabrowski_finite_of_not_isSquare {A : ℕ} (hnsq : ¬ IsSquare A) :
    {n : ℕ | ∃ m : ℕ, n.factorial + A = m ^ 2}.Finite := by
  refine (Set.finite_lt_nat (2 * A)).subset ?_
  rintro n ⟨m, hm⟩
  exact dabrowski_lt_two_mul_of_not_isSquare hnsq hm

/-- **Non-Weakening Equivalence Reducing Dabrowski's Full Shifted Factorial-Square Conjecture to
Pure Square Shifts `A = u ^ 2` (`u ≥ 1`)**:
`n! + A = m^2` has finitely many solutions for all `A ≥ 1` if and only if `n! + u^2 = m^2` has
finitely many solutions for all `u ≥ 1`. -/
theorem dabrowski_all_shifts_iff_square_shifts :
    (∀ A : ℕ, 1 ≤ A → {n : ℕ | ∃ m : ℕ, n.factorial + A = m ^ 2}.Finite) ↔
      ∀ u : ℕ, 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite := by
  constructor
  · intro hall u hu
    exact hall (u ^ 2) (Nat.pow_pos hu)
  · intro hsq A hA
    by_cases hisq : IsSquare A
    · rcases hisq with ⟨u, rfl⟩
      have hu_pos : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · simp at hA
        · exact hpos
      simpa [sq] using hsq u hu_pos
    · exact dabrowski_finite_of_not_isSquare hisq

end TruthMines.BrocardRamanujanFactorialSquares
