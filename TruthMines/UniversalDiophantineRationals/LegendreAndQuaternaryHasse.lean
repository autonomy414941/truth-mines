/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UniversalDiophantineRationals.DyadicParametersAndTargetWitnesses
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Legendre's Ternary Theorem, Dyadic Three-Square Splitting, and Quaternary Hasse Gluing

This module proves all constructive local-to-global quadratic-form existence theorems needed for
the five-unknown Diophantine definition of `ℚ \ ℤ` over `ℚ`:

1. **Cassels's Geometry-of-Numbers Proof of Legendre's Ternary Theorem
   (`legendre_ternary_isotropic`, `ternary_move_both_outer_nonzero`)**:
   Using a `Nat.sqrt` finite-box pigeonhole map into `ZMod a × ZMod b × ZMod d` with zero real or
   analytic quadratic-form prerequisites, any pairwise-coprime positive squarefree integers
   `a, b, d` satisfying the three modular square congruences admit an integer solution `(X, Y, Z)`
   to `a X^2 + b Y^2 = d Z^2` with `Z ≠ 0`.
2. **Exact Dyadic Three-Square Equivalence (`dyadic_three_squares_iff`)**:
   `¬ IsLocalInt 2 x ↔ ∃ yFirst ySecond yThird : ℚ, yFirst^2 + ySecond^2 + yThird^2 = 7 + 8 * x^2`,
   proved in full via `2`-power denominator descent modulo `8` (soundness) and a single Dirichlet
   prime `p ≡ -1 (mod D_odd)` glued across two applications of `legendre_ternary_isotropic`
   (completeness).
3. **Stereographic Weak Approximation at `{2, w}` (`exists_param_s_case_first`,
   `exists_param_s_case_second`, `exists_param_s_case_fourth`)**:
   Choosing one Dirichlet prime `ℓ` and applying 3D stereographic projection on
   `X^2 + m Y^2 = U_D Z^2` modulo `64 * w` produces a rational parameter `s` whose dehomogenized
   value `b = dehomogB D_L s` is simultaneously a `2`-adic unit, carries the exact target `w`-adic
   valuation (`1` or `0`), and makes `(A, 2 * b)_ℚ` ramified at `w`.
4. **Serre Two-Ternary Dirichlet Gluing (`exists_quaternary_solution_tau_zero`,
   `exists_quaternary_solution_tau_param`, `exists_quaternary_solution_tau_four`)**:
   For fixed `(A, B, c)` satisfying the local valuation invariants at `2` and `w`, choosing a
   single Dirichlet prime `P` glues the left and right ternary subforms to produce a global
   rational solution `(y, r, s') ∈ ℚ^3` to the corresponding fixed-`τ` quaternion trace-sum
   equation.
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

open scoped NumberTheorySymbols

/-! ## Section 1: Cassels's Finite-Box Proof of Legendre's Ternary Theorem -/

/-- A squarefree natural number `n > 1` is not a square in `ℕ`. -/
lemma prime_squarefree {p : ℕ} (hp : p.Prime) : Squarefree p := by
  rintro d hd
  rcases (Nat.dvd_prime hp).mp (dvd_trans ⟨d, rfl⟩ hd) with rfl | hd_eq
  · exact isUnit_one
  · exfalso
    subst d
    have hle : p * p ≤ p := Nat.le_of_dvd hp.pos hd
    have := hp.two_le
    nlinarith

lemma not_isSquare_nat_of_gt_one_of_squarefree {n : ℕ} (hgt : 1 < n) (hsq : Squarefree n) :
    ¬ IsSquare n := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hsq m (dvd_refl (m * m))
  have hm1 : m = 1 := Nat.isUnit_iff.mp hu
  subst hm1
  omega

/-- For any squarefree `n > 1`, `(Nat.sqrt n)^2 < n`. -/
lemma sqrt_sq_lt_of_gt_one_of_squarefree {n : ℕ} (hgt : 1 < n) (hsq : Squarefree n) :
    (Nat.sqrt n) ^ 2 < n := by
  have hle : (Nat.sqrt n) ^ 2 ≤ n := by
    simpa [sq] using Nat.sqrt_le n
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact not_isSquare_nat_of_gt_one_of_squarefree hgt hsq ⟨Nat.sqrt n, by simpa [sq] using heq.symm⟩

/-- For every natural number `n`, `n < (Nat.sqrt n + 1)^2`. -/
lemma lt_succ_sqrt_sq (n : ℕ) : n < (Nat.sqrt n + 1) ^ 2 := by
  simpa [sq] using Nat.lt_succ_sqrt n

/-- Squarefree CRT gluing: if `M` is squarefree and `c : ℤ` is a square modulo every prime divisor
`p` of `M`, then there exists `u : ℤ` with `(M : ℤ) ∣ (u^2 - c)`. -/
lemma exists_sq_sub_dvd_of_squarefree_primes :
    ∀ {M : ℕ}, Squarefree M → ∀ (c : ℤ),
      (∀ p : ℕ, p.Prime → p ∣ M → ∃ u : ℤ, (p : ℤ) ∣ (u ^ 2 - c)) →
      ∃ u : ℤ, (M : ℤ) ∣ (u ^ 2 - c) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hsq c hprimes
    rcases eq_or_ne M 0 with rfl | hM0
    · exact absurd hsq not_squarefree_zero
    rcases eq_or_ne M 1 with rfl | hM1
    · exact ⟨0, one_dvd _⟩
    have hMgt1 : 1 < M := by omega
    let p : ℕ := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpdvd : p ∣ M := Nat.minFac_dvd M
    let K : ℕ := M / p
    have hpK : p * K = M := Nat.mul_div_cancel' hpdvd
    have hKlt : K < M := Nat.div_lt_self (by omega) hp.one_lt
    have hKsq : Squarefree K := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpK]⟩
    have hnot_p_K : ¬ (p ∣ K) := by
      rintro ⟨t, ht⟩
      have hmul : (p * p) ∣ M := ⟨t, by rw [← hpK, ht]; ring⟩
      have hu : IsUnit p := hsq p hmul
      exact hp.ne_one (Nat.isUnit_iff.mp hu)
    have hcop : Nat.Coprime p K := (hp.coprime_iff_not_dvd).mpr hnot_p_K
    obtain ⟨up, hup⟩ := hprimes p hp hpdvd
    obtain ⟨uK, huK⟩ := ih K hKlt hKsq c (fun q hq hqK =>
      hprimes q hq (dvd_trans hqK ⟨p, by rw [mul_comm, hpK]⟩))
    have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hKpos : 0 < K := Nat.pos_of_ne_zero fun hKz => hM0 (by rw [← hpK, hKz, mul_zero])
    have hKposZ : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hKpos
    let ap : ℕ := (up % (p : ℤ)).toNat
    let aK : ℕ := (uK % (K : ℤ)).toNat
    have hap_cast : (ap : ℤ) = up % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg up (ne_of_gt hppos))
    have haK_cast : (aK : ℤ) = uK % (K : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg uK (ne_of_gt hKposZ))
    let crt := Nat.chineseRemainder hcop ap aK
    let u : ℤ := (crt.val : ℤ)
    refine ⟨u, ?_⟩
    have hup_dvd : (p : ℤ) ∣ (u - up) := by
      have hmod_nat : crt.val % p = ap % p := crt.property.1
      have hap_lt : ap < p := by
        have : (ap : ℤ) < (p : ℤ) := by rw [hap_cast]; exact Int.emod_lt_of_pos up hppos
        omega
      rw [Nat.mod_eq_of_lt hap_lt] at hmod_nat
      have hu_mod : u % (p : ℤ) = up % (p : ℤ) := by
        rw [← hap_cast]
        dsimp [u]
        exact_mod_cast hmod_nat
      exact Int.ModEq.dvd (Int.ModEq.symm hu_mod)
    have huK_dvd : (K : ℤ) ∣ (u - uK) := by
      have hmod_nat : crt.val % K = aK % K := crt.property.2
      have haK_lt : aK < K := by
        have : (aK : ℤ) < (K : ℤ) := by rw [haK_cast]; exact Int.emod_lt_of_pos uK hKposZ
        omega
      rw [Nat.mod_eq_of_lt haK_lt] at hmod_nat
      have hu_mod : u % (K : ℤ) = uK % (K : ℤ) := by
        rw [← haK_cast]
        dsimp [u]
        exact_mod_cast hmod_nat
      exact Int.ModEq.dvd (Int.ModEq.symm hu_mod)
    have hpdvd_sq : (p : ℤ) ∣ (u ^ 2 - c) := by
      have hid : u ^ 2 - c = (u - up) * (u + up) + (up ^ 2 - c) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hup_dvd _) hup
    have hKdvd_sq : (K : ℤ) ∣ (u ^ 2 - c) := by
      have hid : u ^ 2 - c = (u - uK) * (u + uK) + (uK ^ 2 - c) := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left huK_dvd _) huK
    have hcopZ : IsCoprime (p : ℤ) (K : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    rw [← hpK]
    push_cast
    exact hcopZ.mul_dvd hpdvd_sq hKdvd_sq

/-- Helper: if `|x| ≤ B`, then `x^2 ≤ B^2`. -/
lemma sq_le_sq_of_sub_fin {n : ℕ} (i j : Fin (n + 1)) :
    ((i.val : ℤ) - (j.val : ℤ)) ^ 2 ≤ (n : ℤ) ^ 2 := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  have h1 : -(n : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) := by omega
  have h2 : (i.val : ℤ) - (j.val : ℤ) ≤ (n : ℤ) := by omega
  nlinarith

/-- Cassels's algebraic composition identity in an isolated context for instantaneous ring proof. -/
lemma cassels_composition_id (a b d X Y Z : ℤ) :
    a * (X * Z + b * Y) ^ 2 + b * (Y * Z - a * X) ^ 2 - d * (Z ^ 2 + a * b) ^ 2 =
      (Z ^ 2 + a * b) * ((a * X ^ 2 + b * Y ^ 2 - d * Z ^ 2) - a * b * d) := by
  ring

lemma cassels_composition_eq (a b d X Y Z : ℤ)
    (h : a * X ^ 2 + b * Y ^ 2 - d * Z ^ 2 = a * b * d) :
    a * (X * Z + b * Y) ^ 2 + b * (Y * Z - a * X) ^ 2 = d * (Z ^ 2 + a * b) ^ 2 := by
  linear_combination cassels_composition_id a b d X Y Z + (Z ^ 2 + a * b) * h

private lemma cassels_box_witness {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hbd_gt : 1 < b * d) (had_gt : 1 < a * d) (hab_gt : 1 < a * b)
    (hbd_sq : Squarefree (b * d)) (had_sq : Squarefree (a * d)) (hab_sq : Squarefree (a * b))
    (uA uB uD : ℤ) :
    ∃ X Y Z : ℤ,
      (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
      X ^ 2 < (b : ℤ) * (d : ℤ) ∧
      Y ^ 2 < (a : ℤ) * (d : ℤ) ∧
      Z ^ 2 < (a : ℤ) * (b : ℤ) ∧
      (a : ℤ) ∣ ((b : ℤ) * Y - uA * Z) ∧
      (b : ℤ) ∣ ((a : ℤ) * X - uB * Z) ∧
      (d : ℤ) ∣ ((a : ℤ) * X - uD * Y) := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  let BX : ℕ := Nat.sqrt (b * d)
  let BY : ℕ := Nat.sqrt (a * d)
  let BZ : ℕ := Nat.sqrt (a * b)
  have hBX_lt : BX ^ 2 < b * d := sqrt_sq_lt_of_gt_one_of_squarefree hbd_gt hbd_sq
  have hBY_lt : BY ^ 2 < a * d := sqrt_sq_lt_of_gt_one_of_squarefree had_gt had_sq
  have hBZ_lt : BZ ^ 2 < a * b := sqrt_sq_lt_of_gt_one_of_squarefree hab_gt hab_sq
  let Box := Fin (BX + 1) × Fin (BY + 1) × Fin (BZ + 1)
  let Cod := ZMod a × ZMod b × ZMod d
  have hcard_lt : Fintype.card Cod < Fintype.card Box := by
    have hcod : Fintype.card Cod = a * b * d := by
      dsimp [Cod]
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card a, ZMod.card b, ZMod.card d]
      ring
    have hbox : Fintype.card Box = (BX + 1) * (BY + 1) * (BZ + 1) := by
      dsimp [Box]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
      ring
    rw [hcod, hbox]
    have h1 : b * d < (BX + 1) ^ 2 := lt_succ_sqrt_sq (b * d)
    have h2 : a * d < (BY + 1) ^ 2 := lt_succ_sqrt_sq (a * d)
    have h3 : a * b < (BZ + 1) ^ 2 := lt_succ_sqrt_sq (a * b)
    have hsq_lt : (a * b * d) ^ 2 < ((BX + 1) * (BY + 1) * (BZ + 1)) ^ 2 := by
      have lhs_eq : (a * b * d) ^ 2 = (b * d) * ((a * d) * (a * b)) := by ring
      have rhs_eq :
          ((BX + 1) * (BY + 1) * (BZ + 1)) ^ 2 =
            (BX + 1) ^ 2 * ((BY + 1) ^ 2 * (BZ + 1) ^ 2) := by ring
      rw [lhs_eq, rhs_eq]
      have h23 : (a * d) * (a * b) < (BY + 1) ^ 2 * (BZ + 1) ^ 2 :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by positivity)
      exact Nat.mul_lt_mul_of_lt_of_le h1 (le_of_lt h23) (by positivity)
    nlinarith
  let φ : Box → Cod := fun p =>
    ((b : ZMod a) * (p.2.1.val : ZMod a) - (uA : ZMod a) * (p.2.2.val : ZMod a),
     (a : ZMod b) * (p.1.val : ZMod b) - (uB : ZMod b) * (p.2.2.val : ZMod b),
     (a : ZMod d) * (p.1.val : ZMod d) - (uD : ZMod d) * (p.2.1.val : ZMod d))
  obtain ⟨p1, p2, hpne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  refine ⟨(p1.1.val : ℤ) - (p2.1.val : ℤ), (p1.2.1.val : ℤ) - (p2.2.1.val : ℤ),
    (p1.2.2.val : ℤ) - (p2.2.2.val : ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hX0 : (p1.1.val : ℤ) - (p2.1.val : ℤ) = 0
    · by_cases hY0 : (p1.2.1.val : ℤ) - (p2.2.1.val : ℤ) = 0
      · right; right
        intro hZ0
        apply hpne
        ext <;> omega
      · exact Or.inr (Or.inl hY0)
    · exact Or.inl hX0
  · have h1 := sq_le_sq_of_sub_fin p1.1 p2.1
    have h2 : (BX : ℤ) ^ 2 < (b : ℤ) * (d : ℤ) := by exact_mod_cast hBX_lt
    linarith
  · have h1 := sq_le_sq_of_sub_fin p1.2.1 p2.2.1
    have h2 : (BY : ℤ) ^ 2 < (a : ℤ) * (d : ℤ) := by exact_mod_cast hBY_lt
    linarith
  · have h1 := sq_le_sq_of_sub_fin p1.2.2 p2.2.2
    have h2 : (BZ : ℤ) ^ 2 < (a : ℤ) * (b : ℤ) := by exact_mod_cast hBZ_lt
    linarith
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).mp
    have h1 : (φ p1).1 = (φ p2).1 := congrArg Prod.fst hφeq
    dsimp [φ] at h1; push_cast; linear_combination h1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp
    have h2 : (φ p1).2.1 = (φ p2).2.1 := congrArg (fun x => x.2.1) hφeq
    dsimp [φ] at h2; push_cast; linear_combination h2
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    have h3 : (φ p1).2.2 = (φ p2).2.2 := congrArg (fun x => x.2.2) hφeq
    dsimp [φ] at h3; push_cast; linear_combination h3

/-- Cassels's finite-box geometry-of-numbers proof of Legendre's ternary quadratic form theorem:
if `a, b, d : ℕ` are positive, squarefree, and pairwise coprime, and the three modular square
congruences hold (`a ∣ (u_A^2 - d * b)`, `b ∣ (u_B^2 - d * a)`, `d ∣ (u_D^2 + a * b)`), then there
exist integers `X, Y, Z` with `Z ≠ 0` and `a * X^2 + b * Y^2 = d * Z^2`. -/
theorem legendre_ternary_isotropic {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hasq : Squarefree a) (hbsq : Squarefree b) (hdsq : Squarefree d)
    (hab : Nat.Coprime a b) (had : Nat.Coprime a d) (hbd : Nat.Coprime b d)
    {uA uB uD : ℤ}
    (huA : (a : ℤ) ∣ (uA ^ 2 - (d : ℤ) * (b : ℤ)))
    (huB : (b : ℤ) ∣ (uB ^ 2 - (d : ℤ) * (a : ℤ)))
    (huD : (d : ℤ) ∣ (uD ^ 2 + (a : ℤ) * (b : ℤ))) :
    ∃ X Y Z : ℤ, Z ≠ 0 ∧ (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 = (d : ℤ) * Z ^ 2 := by
  -- Trivial Case 1: `b * d = 1` (`b = 1 ∧ d = 1`).
  by_cases hbd1 : b * d ≤ 1
  · have hb1 : b = 1 := by nlinarith
    have hd1 : d = 1 := by nlinarith
    subst hb1; subst hd1
    exact ⟨0, 1, 1, one_ne_zero, by ring⟩
  -- Trivial Case 2: `a * d = 1` (`a = 1 ∧ d = 1`).
  by_cases had1 : a * d ≤ 1
  · have ha1 : a = 1 := by nlinarith
    have hd1 : d = 1 := by nlinarith
    subst ha1; subst hd1
    exact ⟨1, 0, 1, one_ne_zero, by ring⟩
  -- Trivial Case 3: `a * b = 1` (`a = 1 ∧ b = 1`, `d > 1`), proved by 2D Thue pigeonhole.
  by_cases hab1 : a * b ≤ 1
  · have ha1 : a = 1 := by nlinarith
    have hb1 : b = 1 := by nlinarith
    subst ha1; subst hb1
    have hdgt1 : 1 < d := by omega
    have : NeZero d := ⟨by omega⟩
    let B : ℕ := Nat.sqrt d
    have hBsq_lt : B ^ 2 < d := sqrt_sq_lt_of_gt_one_of_squarefree hdgt1 hdsq
    obtain ⟨X, Y, hXY_ne, hXsq, hYsq, hd_lin⟩ :
        ∃ X Y : ℤ, (X ≠ 0 ∨ Y ≠ 0) ∧ X ^ 2 ≤ (B : ℤ) ^ 2 ∧ Y ^ 2 ≤ (B : ℤ) ^ 2 ∧
          (d : ℤ) ∣ (X - uD * Y) := by
      have hcard_lt : Fintype.card (ZMod d) < Fintype.card (Fin (B + 1) × Fin (B + 1)) := by
        rw [ZMod.card d, Fintype.card_prod, Fintype.card_fin]
        simpa [sq] using lt_succ_sqrt_sq d
      let φ : Fin (B + 1) × Fin (B + 1) → ZMod d :=
        fun p => (p.1.val : ZMod d) - (uD : ZMod d) * (p.2.val : ZMod d)
      obtain ⟨p1, p2, hpne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
      refine ⟨(p1.1.val : ℤ) - (p2.1.val : ℤ), (p1.2.val : ℤ) - (p2.2.val : ℤ), ?_,
        sq_le_sq_of_sub_fin p1.1 p2.1, sq_le_sq_of_sub_fin p1.2 p2.2, ?_⟩
      · by_cases hX : (p1.1.val : ℤ) - (p2.1.val : ℤ) = 0
        · right
          intro hY
          apply hpne
          ext <;> omega
        · exact Or.inl hX
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
        push_cast
        dsimp [φ] at hφeq
        linear_combination hφeq
    have hpos : 0 < X ^ 2 + Y ^ 2 := by
      rcases hXY_ne with hX | hY
      · have : 0 < X ^ 2 := sq_pos_of_ne_zero hX
        nlinarith [sq_nonneg Y]
      · have : 0 < Y ^ 2 := sq_pos_of_ne_zero hY
        nlinarith [sq_nonneg X]
    have hlt2d : X ^ 2 + Y ^ 2 < 2 * (d : ℤ) := by
      have hBltZ : (B : ℤ) ^ 2 < (d : ℤ) := by exact_mod_cast hBsq_lt
      linarith
    have hd_sum : (d : ℤ) ∣ (X ^ 2 + Y ^ 2) := by
      have hid :
          X ^ 2 + Y ^ 2 = (X - uD * Y) * (X + uD * Y) + Y ^ 2 * (uD ^ 2 + 1) := by ring
      rw [hid]
      refine dvd_add (dvd_mul_of_dvd_left hd_lin _) (dvd_mul_of_dvd_right ?_ _)
      simpa using huD
    rcases hd_sum with ⟨k, hk⟩
    have hk1 : k = 1 := by
      have hdposZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
      nlinarith
    refine ⟨X, Y, 1, one_ne_zero, ?_⟩
    rw [hk1] at hk
    push_cast
    linarith
  -- General Case: `1 < b * d`, `1 < a * d`, and `1 < a * b`.
  have hbd_gt : 1 < b * d := by omega
  have had_gt : 1 < a * d := by omega
  have hab_gt : 1 < a * b := by omega
  have hbd_sq : Squarefree (b * d) := (Nat.squarefree_mul hbd).mpr ⟨hbsq, hdsq⟩
  have had_sq : Squarefree (a * d) := (Nat.squarefree_mul had).mpr ⟨hasq, hdsq⟩
  have hab_sq : Squarefree (a * b) := (Nat.squarefree_mul hab).mpr ⟨hasq, hbsq⟩
  obtain ⟨X, Y, Z, hXYZ_ne, hXsq, hYsq, hZsq, ha_lin, hb_lin, hd_lin⟩ :=
    cassels_box_witness ha hb hd hbd_gt had_gt hab_gt hbd_sq had_sq hab_sq uA uB uD
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℤ, Q = (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 - (d : ℤ) * Z ^ 2 :=
    ⟨_, rfl⟩
  have ha_Q : (a : ℤ) ∣ Q := by
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
    refine hcopZ.dvd_of_dvd_mul_left ?_
    have hid :
        (b : ℤ) * Q =
          (a : ℤ) * ((b : ℤ) * X ^ 2) +
            ((b : ℤ) * Y - uA * Z) * ((b : ℤ) * Y + uA * Z) +
            Z ^ 2 * (uA ^ 2 - (d : ℤ) * (b : ℤ)) := by
      rw [hQdef]; ring
    rw [hid]
    exact dvd_add
      (dvd_add (dvd_mul_right (a : ℤ) _) (dvd_mul_of_dvd_left ha_lin _))
      (dvd_mul_of_dvd_right huA _)
  have hb_Q : (b : ℤ) ∣ Q := by
    have hcopZ : IsCoprime (b : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr hab.symm
    refine hcopZ.dvd_of_dvd_mul_left ?_
    have hid :
        (a : ℤ) * Q =
          (b : ℤ) * ((a : ℤ) * Y ^ 2) +
            ((a : ℤ) * X - uB * Z) * ((a : ℤ) * X + uB * Z) +
            Z ^ 2 * (uB ^ 2 - (d : ℤ) * (a : ℤ)) := by
      rw [hQdef]; ring
    rw [hid]
    exact dvd_add
      (dvd_add (dvd_mul_right (b : ℤ) _) (dvd_mul_of_dvd_left hb_lin _))
      (dvd_mul_of_dvd_right huB _)
  have hd_Q : (d : ℤ) ∣ Q := by
    have hcopZ : IsCoprime (d : ℤ) (a : ℤ) := Nat.isCoprime_iff_coprime.mpr had.symm
    refine hcopZ.dvd_of_dvd_mul_left ?_
    have hid :
        (a : ℤ) * Q =
          -(d : ℤ) * ((a : ℤ) * Z ^ 2) +
            ((a : ℤ) * X - uD * Y) * ((a : ℤ) * X + uD * Y) +
            Y ^ 2 * (uD ^ 2 + (a : ℤ) * (b : ℤ)) := by
      rw [hQdef]; ring
    rw [hid]
    have hfirst : (d : ℤ) ∣ (-(d : ℤ) * ((a : ℤ) * Z ^ 2)) :=
      ⟨-((a : ℤ) * Z ^ 2), by ring⟩
    exact dvd_add
      (dvd_add hfirst (dvd_mul_of_dvd_left hd_lin _))
      (dvd_mul_of_dvd_right huD _)
  have hab_Q : ((a * b : ℕ) : ℤ) ∣ Q := by
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd ha_Q hb_Q
  have habd_Q : ((a * b * d : ℕ) : ℤ) ∣ Q := by
    have hcop_abd : Nat.Coprime (a * b) d := Nat.Coprime.mul_left had hbd
    have hcast : ((a * b * d : ℕ) : ℤ) = ((a * b : ℕ) : ℤ) * (d : ℤ) := by push_cast; ring
    rw [hcast]
    exact (Nat.isCoprime_iff_coprime.mpr hcop_abd).mul_dvd hab_Q hd_Q
  obtain ⟨M, hMeq⟩ : ∃ M : ℤ, M = (a : ℤ) * (b : ℤ) * (d : ℤ) := ⟨_, rfl⟩
  have hMcast : ((a * b * d : ℕ) : ℤ) = M := by rw [hMeq]; push_cast; ring
  rw [hMcast] at habd_Q
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hQ_gt : -M < Q := by
    have hdZsq : (d : ℤ) * Z ^ 2 < M := by
      rw [hMeq]
      have : (d : ℤ) * Z ^ 2 < (d : ℤ) * ((a : ℤ) * (b : ℤ)) :=
        mul_lt_mul_of_pos_left hZsq hdZ
      linarith
    have hnonneg : 0 ≤ (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 := by positivity
    rw [hQdef]
    linarith
  have hQ_lt : Q < 2 * M := by
    have haXsq : (a : ℤ) * X ^ 2 < M := by
      rw [hMeq]
      have : (a : ℤ) * X ^ 2 < (a : ℤ) * ((b : ℤ) * (d : ℤ)) :=
        mul_lt_mul_of_pos_left hXsq haZ
      linarith
    have hbYsq : (b : ℤ) * Y ^ 2 < M := by
      rw [hMeq]
      have : (b : ℤ) * Y ^ 2 < (b : ℤ) * ((a : ℤ) * (d : ℤ)) :=
        mul_lt_mul_of_pos_left hYsq hbZ
      linarith
    have hdZ_nonneg : 0 ≤ (d : ℤ) * Z ^ 2 := by positivity
    rw [hQdef]
    linarith
  rcases habd_Q with ⟨k, hk⟩
  have hMpos : 0 < M := by rw [hMeq]; positivity
  have hk_cases : k = 0 ∨ k = 1 := by
    have hk_gt : -1 < k := by
      by_contra hle
      have hk_le : k ≤ -1 := by omega
      have hMk : M * k ≤ M * (-1) := Int.mul_le_mul_of_nonneg_left hk_le (le_of_lt hMpos)
      linarith
    have hk_lt : k < 2 := by
      by_contra hge
      have hk_ge : 2 ≤ k := by omega
      have hMk : M * 2 ≤ M * k := Int.mul_le_mul_of_nonneg_left hk_ge (le_of_lt hMpos)
      linarith
    omega
  rcases hk_cases with rfl | rfl
  · -- Subcase `Q = 0`: `(X, Y, Z)` is already isotropic, and `Z ≠ 0` since `a, b > 0`!
    rw [mul_zero] at hk
    have hZne : Z ≠ 0 := by
      intro hZ0
      have hsum0 : (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 = 0 := by
        rw [hQdef, hZ0] at hk; linarith
      rcases hXYZ_ne with hX | hY | hZ
      · have : 0 < (a : ℤ) * X ^ 2 := mul_pos haZ (sq_pos_of_ne_zero hX)
        have : 0 ≤ (b : ℤ) * Y ^ 2 := by positivity
        linarith
      · have : 0 < (b : ℤ) * Y ^ 2 := mul_pos hbZ (sq_pos_of_ne_zero hY)
        have : 0 ≤ (a : ℤ) * X ^ 2 := by positivity
        linarith
      · exact hZ hZ0
    refine ⟨X, Y, Z, hZne, ?_⟩
    rw [hQdef] at hk
    linarith
  · -- Subcase `Q = M`: Cassels's composition `(X Z + b Y, Y Z - a X, Z^2 + a b)`!
    rw [mul_one] at hk
    have hZ'_pos : 0 < Z ^ 2 + (a : ℤ) * (b : ℤ) :=
      add_pos_of_nonneg_of_pos (sq_nonneg Z) (mul_pos haZ hbZ)
    refine ⟨X * Z + (b : ℤ) * Y, Y * Z - (a : ℤ) * X, Z ^ 2 + (a : ℤ) * (b : ℤ),
      ne_of_gt hZ'_pos, ?_⟩
    exact cassels_composition_eq (a : ℤ) (b : ℤ) (d : ℤ) X Y Z (by linarith)

/-- Primitive normalization of a ternary quadratic solution: dividing `(X, Y, Z)` by their integer
`gcd` preserves `a X^2 + b Y^2 = d Z^2` and `Z ≠ 0`, and ensures no prime divides all three. -/
lemma exists_primitive_ternary_solution {a b d : ℤ} {X Y Z : ℤ}
    (hZ : Z ≠ 0) (heq : a * X ^ 2 + b * Y ^ 2 = d * Z ^ 2) :
    ∃ X' Y' Z' : ℤ,
      Z' ≠ 0 ∧
      a * X' ^ 2 + b * Y' ^ 2 = d * Z' ^ 2 ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ X' ∧ (p : ℤ) ∣ Y' ∧ (p : ℤ) ∣ Z') := by
  let g1 : ℕ := Nat.gcd X.natAbs Y.natAbs
  let g : ℕ := Nat.gcd g1 Z.natAbs
  have hZabs_pos : 0 < Z.natAbs := Int.natAbs_pos.mpr hZ
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right g1 hZabs_pos
  have hgZ_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos)
  have hg_g1 : g ∣ g1 := Nat.gcd_dvd_left g1 Z.natAbs
  have hgX : (g : ℤ) ∣ X :=
    Int.ofNat_dvd_left.mpr (dvd_trans hg_g1 (Nat.gcd_dvd_left X.natAbs Y.natAbs))
  have hgY : (g : ℤ) ∣ Y :=
    Int.ofNat_dvd_left.mpr (dvd_trans hg_g1 (Nat.gcd_dvd_right X.natAbs Y.natAbs))
  have hgZ : (g : ℤ) ∣ Z :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right g1 Z.natAbs)
  rcases hgX with ⟨X', hX'⟩
  rcases hgY with ⟨Y', hY'⟩
  rcases hgZ with ⟨Z', hZ'⟩
  have hZ'ne : Z' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hZ'; exact hZ hZ'
  refine ⟨X', Y', Z', hZ'ne, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hgZ_ne)
    calc (g : ℤ) ^ 2 * (a * X' ^ 2 + b * Y' ^ 2)
        = a * ((g : ℤ) * X') ^ 2 + b * ((g : ℤ) * Y') ^ 2 := by ring
      _ = a * X ^ 2 + b * Y ^ 2 := by rw [← hX', ← hY']
      _ = d * Z ^ 2 := heq
      _ = d * ((g : ℤ) * Z') ^ 2 := by rw [hZ']
      _ = (g : ℤ) ^ 2 * (d * Z' ^ 2) := by ring
  · intro p hp ⟨hpX, hpY, hpZ⟩
    have hpgX : g * p ∣ X.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hX']; push_cast; exact mul_dvd_mul_left (g : ℤ) hpX)
    have hpgY : g * p ∣ Y.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hY']; push_cast; exact mul_dvd_mul_left (g : ℤ) hpY)
    have hpgZ : g * p ∣ Z.natAbs :=
      Int.ofNat_dvd_left.mp (by rw [hZ']; push_cast; exact mul_dvd_mul_left (g : ℤ) hpZ)
    have hpg_g1 : g * p ∣ g1 := Nat.dvd_gcd hpgX hpgY
    have hpg_g : g * p ∣ g := Nat.dvd_gcd hpg_g1 hpgZ
    rcases hpg_g with ⟨k, hk⟩
    have hpk1 : p * k = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hg_pos
      linarith
    have hp1 : p = 1 := Nat.eq_one_of_mul_eq_one_right hpk1
    exact hp.ne_one hp1

/-- Algebraic conic moving lemma: any non-trivial integer solution `(W, Y, Z) ≠ (0, 0, 0)` to
`α * W^2 + β * Y^2 + γ * Z^2 = 0` with `α, β, γ ≠ 0` and `α ≠ γ` can be transformed into an integer
solution `(W', Y', Z')` with **both** `W' ≠ 0` and `Z' ≠ 0`. -/
theorem ternary_move_both_outer_nonzero {α β γ W Y Z : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hne : α ≠ γ)
    (hnotzero : W ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0)
    (heq : α * W ^ 2 + β * Y ^ 2 + γ * Z ^ 2 = 0) :
    ∃ W' Y' Z' : ℤ,
      W' ≠ 0 ∧ Z' ≠ 0 ∧ α * W' ^ 2 + β * Y' ^ 2 + γ * Z' ^ 2 = 0 := by
  by_cases hW : W = 0
  · have hZ : Z ≠ 0 := by
      intro hZ0
      rw [hW, hZ0] at heq
      have hY2 : β * Y ^ 2 = 0 := by linarith
      have hY0 : Y = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hY2).resolve_left hβ)
      rcases hnotzero with h1 | h2 | h3
      · exact h1 hW
      · exact h2 hY0
      · exact h3 hZ0
    refine ⟨-2 * γ * Z, (α + γ) * Y, (α - γ) * Z, ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (by norm_num) hγ) hZ
    · exact mul_ne_zero (sub_ne_zero.mpr hne) hZ
    · rw [hW] at heq
      linear_combination (α + γ) ^ 2 * heq
  · by_cases hZ : Z = 0
    · refine ⟨(γ - α) * W, (γ + α) * Y, -2 * α * W, ?_, ?_, ?_⟩
      · exact mul_ne_zero (sub_ne_zero.mpr hne.symm) hW
      · exact mul_ne_zero (mul_ne_zero (by norm_num) hα) hW
      · rw [hZ] at heq
        linear_combination (γ + α) ^ 2 * heq
    · exact ⟨W, Y, Z, hW, hZ, heq⟩

/-! ## Section 2: Exact Dyadic Three-Square Equivalence (`dyadic_three_squares_iff`) -/

/-- No three integers have squares summing to `7 (mod 8)`. -/
lemma three_squares_mod_eight_ne_seven (A B C : ℤ) :
    (A ^ 2 + B ^ 2 + C ^ 2) % 8 ≠ 7 := by
  have sq8 : ∀ z : ℤ, z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
    intro z
    have hz : z % 8 = 0 ∨ z % 8 = 1 ∨ z % 8 = 2 ∨ z % 8 = 3 ∨
              z % 8 = 4 ∨ z % 8 = 5 ∨ z % 8 = 6 ∨ z % 8 = 7 := by omega
    rw [sq, Int.mul_emod]
    rcases hz with h | h | h | h | h | h | h | h <;> rw [h] <;> omega
  have hA := sq8 A
  have hB := sq8 B
  have hC := sq8 C
  omega

/-- If `A^2 + B^2 + C^2` is divisible by `4`, then `2` divides each of `A, B, C`. -/
lemma two_dvd_each_of_four_dvd_sum_three_sq {A B C : ℤ}
    (h4 : (4 : ℤ) ∣ (A ^ 2 + B ^ 2 + C ^ 2)) :
    (2 : ℤ) ∣ A ∧ (2 : ℤ) ∣ B ∧ (2 : ℤ) ∣ C := by
  have sq4 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hz with h | h
    · left
      rcases Int.dvd_of_emod_eq_zero h with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this, Int.mul_emod_right]
    · right
      have hodd : ¬ ((2 : ℤ) ∣ z) := by
        intro hdvd; have := Int.emod_eq_zero_of_dvd hdvd; omega
      have h8 := odd_sq_mod_eight_int hodd
      omega
  have hm0 : (A ^ 2 + B ^ 2 + C ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h4
  have hA := sq4 A
  have hB := sq4 B
  have hC := sq4 C
  have h0s : A ^ 2 % 4 = 0 ∧ B ^ 2 % 4 = 0 ∧ C ^ 2 % 4 = 0 := by omega
  have hdvd2 : ∀ z : ℤ, z ^ 2 % 4 = 0 → (2 : ℤ) ∣ z := by
    intro z hz
    by_contra hnot
    have h8 := odd_sq_mod_eight_int hnot
    omega
  exact ⟨hdvd2 A h0s.1, hdvd2 B h0s.2.1, hdvd2 C h0s.2.2⟩

/-- Descent on `2^m` in `(A^2 + B^2 + C^2) = 2^(2 m) * R` when `R % 8 = 7` is impossible. -/
lemma not_sum_three_sq_eq_pow_four_mul_seven_mod_eight :
    ∀ (m : ℕ) (A B C R : ℤ), R % 8 = 7 →
      A ^ 2 + B ^ 2 + C ^ 2 ≠ (4 : ℤ) ^ m * R := by
  intro m
  induction m with
  | zero =>
    intro A B C R hR heq
    rw [pow_zero, one_mul] at heq
    have hm : (A ^ 2 + B ^ 2 + C ^ 2) % 8 = 7 := by rw [heq, hR]
    exact three_squares_mod_eight_ne_seven A B C hm
  | succ m ih =>
    intro A B C R hR heq
    have h4 : (4 : ℤ) ∣ (A ^ 2 + B ^ 2 + C ^ 2) := by
      rw [heq, pow_succ']
      exact ⟨(4 : ℤ) ^ m * R, by ring⟩
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := two_dvd_each_of_four_dvd_sum_three_sq h4
    apply ih a b c R hR
    have hmul : (4 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2) = (4 : ℤ) * ((4 : ℤ) ^ m * R) := by
      calc (4 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2)
          = (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * c) ^ 2 := by ring
        _ = (4 : ℤ) ^ (m + 1) * R := heq
        _ = (4 : ℤ) * ((4 : ℤ) ^ m * R) := by rw [pow_succ']; ring
    exact mul_left_cancel₀ (by norm_num) hmul

/-- Soundness of the dyadic three-square branch: if `yFirst^2 + ySecond^2 + yThird^2 = 7 + 8 * x^2`
has a rational solution, then `x ∉ ℤ_{(2)}`. -/
theorem not_isLocalInt_two_of_three_squares {x yFirst ySecond yThird : ℚ}
    (heq : yFirst ^ 2 + ySecond ^ 2 + yThird ^ 2 = 7 + 8 * x ^ 2) :
    ¬ IsLocalInt 2 x := by
  rintro ⟨u, v, hvodd, hvz, rfl⟩
  let D : ℕ := yFirst.den * ySecond.den * yThird.den
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos yFirst.pos ySecond.pos) yThird.pos
  -- Factor `D = 2^m * dOdd` with `Odd dOdd`:
  let m : ℕ := padicValNat 2 D
  have h2m_dvd : 2 ^ m ∣ D := pow_padicValNat_dvd
  let dOdd : ℕ := D / 2 ^ m
  have hD_eq : 2 ^ m * dOdd = D := Nat.mul_div_cancel' h2m_dvd
  have hdOdd_odd : Odd dOdd := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2 : 2 ∣ dOdd := by omega
    rcases h2 with ⟨k, hk⟩
    have h2m1 : 2 ^ (m + 1) ∣ D := ⟨k, by rw [← hD_eq, hk, pow_succ]; ring⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle : m + 1 ≤ padicValNat 2 D :=
      (padicValNat_dvd_iff_le (Nat.pos_iff_ne_zero.mp hDpos)).mp h2m1
    dsimp [m] at hle
    omega
  let Y1 : ℤ := yFirst.num * ((ySecond.den * yThird.den : ℕ) : ℤ) * v
  let Y2 : ℤ := ySecond.num * ((yFirst.den * yThird.den : ℕ) : ℤ) * v
  let Y3 : ℤ := yThird.num * ((yFirst.den * ySecond.den : ℕ) : ℤ) * v
  let R : ℤ := ((dOdd : ℤ) ^ 2) * (7 * v ^ 2 + 8 * u ^ 2)
  have hR_mod : R % 8 = 7 := by
    have hd8 : ((dOdd : ℤ) ^ 2) % 8 = 1 := by
      have hnat := odd_sq_mod_eight_nat hdOdd_odd
      exact_mod_cast hnat
    have hv8 : v ^ 2 % 8 = 1 := odd_sq_mod_eight_int hvodd
    dsimp [R]
    have h7 : (7 * v ^ 2 + 8 * u ^ 2) % 8 = 7 := by omega
    rw [Int.mul_emod, hd8, h7]
    norm_num
  have hclear : Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 = (4 : ℤ) ^ m * R := by
    have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz
    have hd1 : (yFirst.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yFirst.den_nz
    have hd2 : (ySecond.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ySecond.den_nz
    have hd3 : (yThird.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yThird.den_nz
    have hmul1 : yFirst * (yFirst.den : ℚ) = (yFirst.num : ℚ) :=
      ((div_eq_iff hd1).mp (Rat.num_div_den yFirst)).symm
    have hmul2 : ySecond * (ySecond.den : ℚ) = (ySecond.num : ℚ) :=
      ((div_eq_iff hd2).mp (Rat.num_div_den ySecond)).symm
    have hmul3 : yThird * (yThird.den : ℚ) = (yThird.num : ℚ) :=
      ((div_eq_iff hd3).mp (Rat.num_div_den yThird)).symm
    have hY1q : (Y1 : ℚ) = yFirst * (D : ℚ) * (v : ℚ) := by
      dsimp [Y1, D]; push_cast
      linear_combination -((ySecond.den : ℚ) * (yThird.den : ℚ) * (v : ℚ)) * hmul1
    have hY2q : (Y2 : ℚ) = ySecond * (D : ℚ) * (v : ℚ) := by
      dsimp [Y2, D]; push_cast
      linear_combination -((yFirst.den : ℚ) * (yThird.den : ℚ) * (v : ℚ)) * hmul2
    have hY3q : (Y3 : ℚ) = yThird * (D : ℚ) * (v : ℚ) := by
      dsimp [Y3, D]; push_cast
      linear_combination -((yFirst.den : ℚ) * (ySecond.den : ℚ) * (v : ℚ)) * hmul3
    have hDq : (D : ℚ) ^ 2 = (4 : ℚ) ^ m * (dOdd : ℚ) ^ 2 := by
      have h1 : (D : ℚ) = (2 : ℚ) ^ m * (dOdd : ℚ) := by exact_mod_cast hD_eq.symm
      rw [h1, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    have hrat :
        ((Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2 : ℤ) : ℚ) = (((4 : ℤ) ^ m * R : ℤ) : ℚ) := by
      push_cast
      rw [hY1q, hY2q, hY3q]
      have hlhs :
          (yFirst * (D : ℚ) * (v : ℚ)) ^ 2 + (ySecond * (D : ℚ) * (v : ℚ)) ^ 2 +
            (yThird * (D : ℚ) * (v : ℚ)) ^ 2 =
          (yFirst ^ 2 + ySecond ^ 2 + yThird ^ 2) * (D : ℚ) ^ 2 * (v : ℚ) ^ 2 := by ring
      rw [hlhs, heq, hDq]
      dsimp [R]
      push_cast
      have h78 :
          (7 + 8 * ((u : ℚ) / (v : ℚ)) ^ 2) * (v : ℚ) ^ 2 =
            7 * (v : ℚ) ^ 2 + 8 * (u : ℚ) ^ 2 := by
        rw [add_mul, div_pow, mul_assoc 8, div_mul_cancel₀ _ (pow_ne_zero 2 hvq)]
      linear_combination (4 : ℚ) ^ m * (dOdd : ℚ) ^ 2 * h78
    exact_mod_cast hrat
  exact not_sum_three_sq_eq_pow_four_mul_seven_mod_eight m Y1 Y2 Y3 R hR_mod hclear

/-- Every positive integer of the form `2 * D_odd` with `D_odd` odd and squarefree is a sum of
three rational squares, proved constructively by applying `legendre_ternary_isotropic` twice across
a single Dirichlet prime `p ≡ -1 (mod D_odd)`. -/
theorem exists_three_squares_two_mul_odd_squarefree {Dodd : ℕ}
    (hpos : 0 < Dodd) (hodd : Odd Dodd) (hsq : Squarefree Dodd) :
    ∃ qFirst qSecond qThird : ℚ,
      qFirst ^ 2 + qSecond ^ 2 + qThird ^ 2 = ((2 * Dodd : ℕ) : ℚ) := by
  rcases eq_or_ne Dodd 1 with rfl | hne1
  · refine ⟨1, 1, 0, ?_⟩
    norm_num
  have hgt1 : 1 < Dodd := by omega
  have hcop8 : Nat.Coprime 8 Dodd := by
    have hcop2 : Nat.Coprime 2 Dodd := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hodd with ⟨k, hk⟩; omega)
    simpa using hcop2.pow_left 3
  let r8 : ℕ := if Dodd % 4 = 1 then 1 else 5
  have hr8_cop : Nat.Coprime r8 8 := by
    dsimp [r8]
    split_ifs <;> decide
  have hdm1_cop : Nat.Coprime (Dodd - 1) Dodd := by
    obtain ⟨d1, hd1⟩ : ∃ d1 : ℕ, Dodd = d1 + 1 := ⟨Dodd - 1, by omega⟩
    rw [hd1, Nat.add_sub_cancel]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d1)
  let crt := Nat.chineseRemainder hcop8 r8 (Dodd - 1)
  have hcrt_cop8 : Nat.Coprime crt.val 8 := by
    have hm : crt.val % 8 = r8 % 8 := crt.property.1
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hr8_cop.symm
  have hcrt_copD : Nat.Coprime crt.val Dodd := by
    have hm : crt.val % Dodd = (Dodd - 1) % Dodd := crt.property.2
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hdm1_cop.symm
  have hcrt_cop : Nat.Coprime crt.val (8 * Dodd) := hcrt_cop8.mul_right hcrt_copD
  obtain ⟨p, hpgt, hpp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * Dodd) (q := 8 * Dodd) (a := crt.val)
      (by omega) hcrt_cop
  have hp_mod8 : p % 8 = r8 := by
    have h1 : p ≡ crt.val [MOD 8] := hpmod.of_dvd ⟨Dodd, rfl⟩
    have h2 : crt.val ≡ r8 [MOD 8] := crt.property.1
    have h3 : p % 8 = r8 % 8 := h1.trans h2
    have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
    rwa [Nat.mod_eq_of_lt hr8_lt] at h3
  have hp_modD : p % Dodd = Dodd - 1 := by
    have h1 : p ≡ crt.val [MOD Dodd] := hpmod.of_dvd ⟨8, by ring⟩
    have h2 : crt.val ≡ Dodd - 1 [MOD Dodd] := crt.property.2
    have h3 : p % Dodd = (Dodd - 1) % Dodd := h1.trans h2
    have hdm1_lt : Dodd - 1 < Dodd := Nat.sub_lt hpos zero_lt_one
    rwa [Nat.mod_eq_of_lt hdm1_lt] at h3
  have hp_mod4 : p % 4 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 5 := by
      rw [hp_mod8]; dsimp [r8]; split_ifs <;> omega
    omega
  have : Fact p.Prime := ⟨hpp⟩
  -- Step 1: `p = q_a^2 + q_b^2` via `legendre_ternary_isotropic` on `(1, 1, p)`.
  obtain ⟨uP, huP⟩ : ∃ uP : ℤ, (p : ℤ) ∣ (uP ^ 2 + 1 * 1) := by
    have hmod4_ne : p % 4 ≠ 3 := by omega
    obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hmod4_ne
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, sq, ← hz]
    ring
  obtain ⟨X1, Y1, Z1, hZ1, heq1⟩ :=
    legendre_ternary_isotropic zero_lt_one zero_lt_one hpp.pos
      squarefree_one squarefree_one (prime_squarefree hpp)
      (Nat.coprime_one_left 1) (Nat.coprime_one_left p) (Nat.coprime_one_left p)
      (uA := 0) (uB := 0) (uD := uP) (one_dvd _) (one_dvd _) huP
  let qa : ℚ := (X1 : ℚ) / (Z1 : ℚ)
  let qb : ℚ := (Y1 : ℚ) / (Z1 : ℚ)
  have hZ1q : (Z1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ1
  have hqa_qb : qa ^ 2 + qb ^ 2 = (p : ℚ) := by
    dsimp [qa, qb]
    apply mul_right_cancel₀ (pow_ne_zero 2 hZ1q)
    have h1 : ((X1 : ℚ) / (Z1 : ℚ)) ^ 2 * (Z1 : ℚ) ^ 2 = (X1 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1q)]
    have h2 : ((Y1 : ℚ) / (Z1 : ℚ)) ^ 2 * (Z1 : ℚ) ^ 2 = (Y1 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1q)]
    rw [add_mul, h1, h2]
    have hrat : (X1 : ℚ) ^ 2 + (Y1 : ℚ) ^ 2 = (p : ℚ) * (Z1 : ℚ) ^ 2 := by
      have : (1 : ℤ) * X1 ^ 2 + (1 : ℤ) * Y1 ^ 2 = (p : ℤ) * Z1 ^ 2 := heq1
      exact_mod_cast (show X1 ^ 2 + Y1 ^ 2 = (p : ℤ) * Z1 ^ 2 by linarith)
    exact hrat
  -- Step 2: `2 * Dodd = p * q_c^2 + q_3^2` via `legendre_ternary_isotropic` on `(p, 1, 2 * Dodd)`.
  have h2D_pos : 0 < 2 * Dodd := by omega
  have hcop_2_D : Nat.Coprime 2 Dodd :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hodd with ⟨k, hk⟩; omega)
  have h2D_sq : Squarefree (2 * Dodd) :=
    (Nat.squarefree_mul hcop_2_D).mpr ⟨(prime_squarefree Nat.prime_two), hsq⟩
  have hcop_p_2D : Nat.Coprime p (2 * Dodd) :=
    hpp.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd h2D_pos hdvd; omega)
  have hD_dvd_p1 : Dodd ∣ (p + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod_step : (p + 1) % Dodd = ((p % Dodd) + (1 % Dodd)) % Dodd := Nat.add_mod p 1 Dodd
    rw [hmod_step, hp_modD, Nat.mod_eq_of_lt hgt1,
      show Dodd - 1 + 1 = Dodd by omega, Nat.mod_self]
  have huD_two : ((2 * Dodd : ℕ) : ℤ) ∣ ((1 : ℤ) ^ 2 + (p : ℤ) * 1) := by
    have h2_dvd : (2 : ℤ) ∣ ((p : ℤ) + 1) := by
      have hp_odd : p % 2 = 1 := by omega
      omega
    have hD_dvd : (Dodd : ℤ) ∣ ((p : ℤ) + 1) := by exact_mod_cast hD_dvd_p1
    have hmul := (Nat.isCoprime_iff_coprime.mpr hcop_2_D).mul_dvd h2_dvd hD_dvd
    have heq_p1 : ((1 : ℤ) ^ 2 + (p : ℤ) * 1) = (p : ℤ) + 1 := by ring
    rw [heq_p1]
    push_cast
    exact hmul
  -- Check `legendreSym p (2 * Dodd) = 1` via Jacobi reciprocity!
  have hleg_2D : legendreSym p (2 * (Dodd : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mul_left 2 (Dodd : ℤ) p]
    have hodd_p : Odd p := by rw [Nat.odd_iff]; omega
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp_mod4 hodd]
    have hp_cong : (p : ℤ) ≡ -1 [ZMOD (Dodd : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : -1 - (p : ℤ) = -((p : ℤ) + 1) := by ring
      rw [this]
      exact dvd_neg.mpr (by exact_mod_cast hD_dvd_p1)
    rw [jacobiSym.mod_left' hp_cong, jacobiSym.at_two hodd_p, jacobiSym.at_neg_one hodd]
    have hD_mod4 : Dodd % 4 = 1 ∨ Dodd % 4 = 3 := by
      rcases hodd with ⟨k, hk⟩; omega
    rcases hD_mod4 with hD1 | hD3
    · have hr1 : r8 = 1 := by dsimp [r8]; simp [hD1]
      have hp8 : p % 8 = 1 := hp_mod8.trans hr1
      rw [ZMod.χ₈_nat_mod_eight p, hp8, ZMod.χ₄_nat_mod_four Dodd, hD1]
      decide
    · have hr5 : r8 = 5 := by dsimp [r8]; simp [show ¬ Dodd % 4 = 1 by omega]
      have hp8 : p % 8 = 5 := hp_mod8.trans hr5
      rw [ZMod.χ₈_nat_mod_eight p, hp8, ZMod.χ₄_nat_mod_four Dodd, hD3]
      decide
  obtain ⟨uA2, huA2⟩ : ∃ uA2 : ℤ, (p : ℤ) ∣ (uA2 ^ 2 - ((2 * Dodd : ℕ) : ℤ) * 1) := by
    have hsq_zmod : IsSquare (((2 * (Dodd : ℤ) : ℤ) : ZMod p)) :=
      (legendreSym.eq_one_iff p (by
        intro hz
        have hdvd : (p : ℤ) ∣ (2 * (Dodd : ℤ)) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
        have hnat : p ∣ 2 * Dodd := Int.ofNat_dvd.mp (by simpa using hdvd)
        have := Nat.le_of_dvd h2D_pos hnat
        omega)).mp hleg_2D
    rcases hsq_zmod with ⟨z, hz⟩
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, sq, ← hz]
    push_cast
    ring
  obtain ⟨X2, Y2, Z2, hZ2, heq2⟩ :=
    legendre_ternary_isotropic hpp.pos zero_lt_one h2D_pos
      (prime_squarefree hpp) squarefree_one h2D_sq
      (Nat.coprime_one_right p) hcop_p_2D (Nat.coprime_one_left (2 * Dodd))
      (uA := uA2) (uB := 0) (uD := 1) huA2 (one_dvd _) huD_two
  let qc : ℚ := (X2 : ℚ) / (Z2 : ℚ)
  let qThird : ℚ := (Y2 : ℚ) / (Z2 : ℚ)
  have hZ2q : (Z2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ2
  have hqc_q3 : (p : ℚ) * qc ^ 2 + qThird ^ 2 = ((2 * Dodd : ℕ) : ℚ) := by
    dsimp [qc, qThird]
    apply mul_right_cancel₀ (pow_ne_zero 2 hZ2q)
    have h1 : (p : ℚ) * ((X2 : ℚ) / (Z2 : ℚ)) ^ 2 * (Z2 : ℚ) ^ 2 = (p : ℚ) * (X2 : ℚ) ^ 2 := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hZ2q)]
    have h2 : ((Y2 : ℚ) / (Z2 : ℚ)) ^ 2 * (Z2 : ℚ) ^ 2 = (Y2 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ2q)]
    rw [add_mul, h1, h2]
    have hZeq : (p : ℤ) * X2 ^ 2 + Y2 ^ 2 = ((2 * Dodd : ℕ) : ℤ) * Z2 ^ 2 := by
      simpa using heq2
    exact_mod_cast hZeq
  refine ⟨qa * qc, qb * qc, qThird, ?_⟩
  calc (qa * qc) ^ 2 + (qb * qc) ^ 2 + qThird ^ 2
      = (qa ^ 2 + qb ^ 2) * qc ^ 2 + qThird ^ 2 := by ring
    _ = (p : ℚ) * qc ^ 2 + qThird ^ 2 := by rw [hqa_qb]
    _ = ((2 * Dodd : ℕ) : ℚ) := hqc_q3

/-- Every positive squarefree integer `D_odd ≡ 1 (mod 4)` is a sum of three rational squares,
proved constructively via a single Dirichlet prime `p ≡ 1 (mod 4)`, `p ≡ -1 (mod D_odd)` and
two applications of `legendre_ternary_isotropic`. -/
theorem exists_three_squares_odd_one_mod_four {Dodd : ℕ}
    (hpos : 0 < Dodd) (hmod4 : Dodd % 4 = 1) (hsq : Squarefree Dodd) :
    ∃ qFirst qSecond qThird : ℚ,
      qFirst ^ 2 + qSecond ^ 2 + qThird ^ 2 = (Dodd : ℚ) := by
  rcases eq_or_ne Dodd 1 with rfl | hne1
  · refine ⟨1, 0, 0, ?_⟩
    norm_num
  have hgt1 : 1 < Dodd := by omega
  have hodd : Odd Dodd := by rw [Nat.odd_iff]; omega
  have hcop4 : Nat.Coprime 4 Dodd := by
    have hcop2 : Nat.Coprime 2 Dodd :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa using hcop2.pow_left 2
  have hdm1_cop : Nat.Coprime (Dodd - 1) Dodd := by
    obtain ⟨d1, hd1⟩ : ∃ d1 : ℕ, Dodd = d1 + 1 := ⟨Dodd - 1, by omega⟩
    rw [hd1, Nat.add_sub_cancel]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d1)
  let crt := Nat.chineseRemainder hcop4 1 (Dodd - 1)
  have hcrt_cop4 : Nat.Coprime crt.val 4 := by
    have hm : crt.val % 4 = 1 % 4 := crt.property.1
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    decide
  have hcrt_copD : Nat.Coprime crt.val Dodd := by
    have hm : crt.val % Dodd = (Dodd - 1) % Dodd := crt.property.2
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hdm1_cop.symm
  obtain ⟨p, hpgt, hpp, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq Dodd (q := 4 * Dodd) (a := crt.val)
      (by omega) (hcrt_cop4.mul_right hcrt_copD)
  have hp_mod4 : p % 4 = 1 := by
    have h1 : p ≡ crt.val [MOD 4] := hpmod.of_dvd ⟨Dodd, rfl⟩
    have h2 : crt.val ≡ 1 [MOD 4] := crt.property.1
    have h3 : p % 4 = 1 % 4 := h1.trans h2
    omega
  have hp_modD : p % Dodd = Dodd - 1 := by
    have h1 : p ≡ crt.val [MOD Dodd] := hpmod.of_dvd ⟨4, by ring⟩
    have h2 : crt.val ≡ Dodd - 1 [MOD Dodd] := crt.property.2
    have h3 : p % Dodd = (Dodd - 1) % Dodd := h1.trans h2
    rwa [Nat.mod_eq_of_lt (Nat.sub_lt hpos zero_lt_one)] at h3
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨uP, huP⟩ : ∃ uP : ℤ, (p : ℤ) ∣ (uP ^ 2 + 1 * 1) := by
    obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, sq, ← hz]
    ring
  obtain ⟨X1, Y1, Z1, hZ1, heq1⟩ :=
    legendre_ternary_isotropic zero_lt_one zero_lt_one hpp.pos
      squarefree_one squarefree_one (prime_squarefree hpp)
      (Nat.coprime_one_left 1) (Nat.coprime_one_left p) (Nat.coprime_one_left p)
      (uA := 0) (uB := 0) (uD := uP) (one_dvd _) (one_dvd _) huP
  let qa : ℚ := (X1 : ℚ) / (Z1 : ℚ)
  let qb : ℚ := (Y1 : ℚ) / (Z1 : ℚ)
  have hZ1q : (Z1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ1
  have hqa_qb : qa ^ 2 + qb ^ 2 = (p : ℚ) := by
    dsimp [qa, qb]
    apply mul_right_cancel₀ (pow_ne_zero 2 hZ1q)
    have h1 : ((X1 : ℚ) / (Z1 : ℚ)) ^ 2 * (Z1 : ℚ) ^ 2 = (X1 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1q)]
    have h2 : ((Y1 : ℚ) / (Z1 : ℚ)) ^ 2 * (Z1 : ℚ) ^ 2 = (Y1 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1q)]
    rw [add_mul, h1, h2]
    have hZeq : X1 ^ 2 + Y1 ^ 2 = (p : ℤ) * Z1 ^ 2 := by simpa using heq1
    exact_mod_cast hZeq
  have hD_dvd_p1 : Dodd ∣ (p + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod_step : (p + 1) % Dodd = ((p % Dodd) + (1 % Dodd)) % Dodd := Nat.add_mod p 1 Dodd
    rw [hmod_step, hp_modD, Nat.mod_eq_of_lt hgt1,
      show Dodd - 1 + 1 = Dodd by omega, Nat.mod_self]
  have huD_one : (Dodd : ℤ) ∣ ((1 : ℤ) ^ 2 + (p : ℤ) * 1) := by
    have heq_p1 : ((1 : ℤ) ^ 2 + (p : ℤ) * 1) = (p : ℤ) + 1 := by ring
    rw [heq_p1]
    exact_mod_cast hD_dvd_p1
  have hleg_D : legendreSym p (Dodd : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp_mod4 hodd]
    have hp_cong : (p : ℤ) ≡ -1 [ZMOD (Dodd : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : -1 - (p : ℤ) = -((p : ℤ) + 1) := by ring
      rw [this]
      exact dvd_neg.mpr (by exact_mod_cast hD_dvd_p1)
    rw [jacobiSym.mod_left' hp_cong, jacobiSym.at_neg_one hodd,
      ZMod.χ₄_nat_mod_four Dodd, hmod4]
    decide
  obtain ⟨uA2, huA2⟩ : ∃ uA2 : ℤ, (p : ℤ) ∣ (uA2 ^ 2 - (Dodd : ℤ) * 1) := by
    have hsq_zmod : IsSquare (((Dodd : ℤ) : ZMod p)) :=
      (legendreSym.eq_one_iff p (by
        intro hz
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
        have := Nat.le_of_dvd hpos (Int.ofNat_dvd.mp hdvd)
        omega)).mp hleg_D
    rcases hsq_zmod with ⟨z, hz⟩
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, sq, ← hz]
    push_cast
    ring
  have hcop_p_D : Nat.Coprime p Dodd :=
    hpp.coprime_iff_not_dvd.mpr (fun hdvd => by have := Nat.le_of_dvd hpos hdvd; omega)
  obtain ⟨X2, Y2, Z2, hZ2, heq2⟩ :=
    legendre_ternary_isotropic hpp.pos zero_lt_one hpos
      (prime_squarefree hpp) squarefree_one hsq
      (Nat.coprime_one_right p) hcop_p_D (Nat.coprime_one_left Dodd)
      (uA := uA2) (uB := 0) (uD := 1) huA2 (one_dvd _) huD_one
  let qc : ℚ := (X2 : ℚ) / (Z2 : ℚ)
  let qThird : ℚ := (Y2 : ℚ) / (Z2 : ℚ)
  have hZ2q : (Z2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ2
  have hqc_q3 : (p : ℚ) * qc ^ 2 + qThird ^ 2 = (Dodd : ℚ) := by
    dsimp [qc, qThird]
    apply mul_right_cancel₀ (pow_ne_zero 2 hZ2q)
    have h1 : (p : ℚ) * ((X2 : ℚ) / (Z2 : ℚ)) ^ 2 * (Z2 : ℚ) ^ 2 = (p : ℚ) * (X2 : ℚ) ^ 2 := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hZ2q)]
    have h2 : ((Y2 : ℚ) / (Z2 : ℚ)) ^ 2 * (Z2 : ℚ) ^ 2 = (Y2 : ℚ) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZ2q)]
    rw [add_mul, h1, h2]
    have hZeq : (p : ℤ) * X2 ^ 2 + Y2 ^ 2 = (Dodd : ℤ) * Z2 ^ 2 := by simpa using heq2
    exact_mod_cast hZeq
  refine ⟨qa * qc, qb * qc, qThird, ?_⟩
  calc (qa * qc) ^ 2 + (qb * qc) ^ 2 + qThird ^ 2
      = (qa ^ 2 + qb ^ 2) * qc ^ 2 + qThird ^ 2 := by ring
    _ = (p : ℚ) * qc ^ 2 + qThird ^ 2 := by rw [hqa_qb]
    _ = (Dodd : ℚ) := hqc_q3

/-- Completeness of the dyadic three-square branch: whenever `x ∉ ℤ_{(2)}`, `7 + 8 * x^2` is a sum
of three rational squares. -/
theorem exists_three_squares_of_not_isLocalInt_two {x : ℚ}
    (hx : ¬ IsLocalInt 2 x) :
    ∃ yFirst ySecond yThird : ℚ,
      yFirst ^ 2 + ySecond ^ 2 + yThird ^ 2 = 7 + 8 * x ^ 2 := by
  have h2_den : 2 ∣ x.den := by
    by_contra hnot
    exact hx ((isLocalInt_iff_not_dvd_den Nat.prime_two x).mpr hnot)
  rcases h2_den with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    have := x.pos; omega
  let ux : ℤ := x.num
  have hu_odd : ¬ ((2 : ℤ) ∣ ux) := by
    intro hdvd2
    have hnat2 : 2 ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hdvd2
    have h2_both : 2 ∣ Nat.gcd x.num.natAbs x.den :=
      Nat.dvd_gcd hnat2 ⟨k, hk⟩
    rw [x.reduced] at h2_both
    omega
  have hx_eq : x = (ux : ℚ) / ((2 * k : ℕ) : ℚ) := by
    dsimp [ux]
    conv_lhs => rw [← Rat.num_div_den x, hk]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k_ne : ((2 * k : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show 2 * k ≠ 0 by omega)
  have hrhs_eq : 7 + 8 * x ^ 2 = (7 * (k : ℚ) ^ 2 + 2 * (ux : ℚ) ^ 2) / (k : ℚ) ^ 2 := by
    rw [hx_eq]
    apply mul_right_cancel₀ (pow_ne_zero 2 h2k_ne)
    have h4 : ((2 * k : ℕ) : ℚ) ^ 2 = 4 * (k : ℚ) ^ 2 := by push_cast; ring
    rw [add_mul, div_pow, mul_assoc 8, div_mul_cancel₀ _ (pow_ne_zero 2 h2k_ne), h4]
    have hright :
        (7 * (k : ℚ) ^ 2 + 2 * (ux : ℚ) ^ 2) / (k : ℚ) ^ 2 * (4 * (k : ℚ) ^ 2) =
          4 * ((7 * (k : ℚ) ^ 2 + 2 * (ux : ℚ) ^ 2) / (k : ℚ) ^ 2 * (k : ℚ) ^ 2) := by ring
    rw [hright, div_mul_cancel₀ _ (pow_ne_zero 2 hk_ne)]
    ring
  by_cases hk_even : 2 ∣ k
  · -- Subcase `2 ∣ k` (`k = 2 * k1`): `7 * k^2 + 2 * ux^2 = 2 * (14 * k1^2 + ux^2)` with odd part!
    rcases hk_even with ⟨k1, rfl⟩
    let Modd : ℕ := (ux ^ 2 + 14 * (k1 : ℤ) ^ 2).toNat
    have hModd_cast : (Modd : ℤ) = ux ^ 2 + 14 * (k1 : ℤ) ^ 2 :=
      Int.toNat_of_nonneg (by positivity)
    have hModd_pos : 0 < Modd := by
      have husq : ux ^ 2 % 8 = 1 := odd_sq_mod_eight_int hu_odd
      have hux_ne : ux ≠ 0 := fun h0 => by rw [h0] at husq; norm_num at husq
      have hux_pos : (0 : ℤ) < ux ^ 2 := sq_pos_of_ne_zero hux_ne
      have hposZ : (0 : ℤ) < ux ^ 2 + 14 * (k1 : ℤ) ^ 2 :=
        add_pos_of_pos_of_nonneg hux_pos (by positivity)
      have : (0 : ℤ) < (Modd : ℤ) := by rwa [hModd_cast]
      omega
    have hModd_odd : Odd Modd := by
      rw [Nat.odd_iff]
      have husq : ux ^ 2 % 8 = 1 := odd_sq_mod_eight_int hu_odd
      have hmodZ : (Modd : ℤ) % 2 = 1 := by rw [hModd_cast]; omega
      omega
    obtain ⟨Dodd, m, hDodd_pos, _, hmD, hDodd_sq⟩ :=
      Nat.sq_mul_squarefree_of_pos hModd_pos
    have hDodd_odd : Odd Dodd :=
      odd_of_dvd_odd hModd_odd ⟨m ^ 2, by rw [← hmD, mul_comm]⟩
    obtain ⟨q1, q2, q3, hqsum⟩ :=
      exists_three_squares_two_mul_odd_squarefree hDodd_pos hDodd_odd hDodd_sq
    let scale : ℚ := (m : ℚ) / ((2 * k1 : ℕ) : ℚ)
    refine ⟨scale * q1, scale * q2, scale * q3, ?_⟩
    rw [hrhs_eq]
    have hsum_scaled :
        (scale * q1) ^ 2 + (scale * q2) ^ 2 + (scale * q3) ^ 2 =
          scale ^ 2 * ((2 * Dodd : ℕ) : ℚ) := by
      calc (scale * q1) ^ 2 + (scale * q2) ^ 2 + (scale * q3) ^ 2
          = scale ^ 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by ring
        _ = scale ^ 2 * ((2 * Dodd : ℕ) : ℚ) := by rw [hqsum]
    rw [hsum_scaled]
    dsimp [scale]
    have hmDq : (m : ℚ) ^ 2 * ((2 * Dodd : ℕ) : ℚ) =
        7 * ((2 * k1 : ℕ) : ℚ) ^ 2 + 2 * (ux : ℚ) ^ 2 := by
      have h1 : ((2 * (m ^ 2 * Dodd) : ℕ) : ℤ) = 2 * (ux ^ 2 + 14 * (k1 : ℤ) ^ 2) := by
        rw [hmD]; push_cast; rw [hModd_cast]
      have h2 : ((2 * (m ^ 2 * Dodd) : ℕ) : ℚ) = 2 * ((ux : ℚ) ^ 2 + 14 * (k1 : ℚ) ^ 2) := by
        exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    rw [div_pow, div_mul_eq_mul_div, hmDq]
  · -- Subcase `Odd k`: `7 * k^2 + 2 * ux^2 ≡ 7 + 2 = 9 ≡ 1 (mod 8)`!
    have hk_odd : Odd k := by rw [Nat.odd_iff]; omega
    let N : ℕ := (7 * (k : ℤ) ^ 2 + 2 * ux ^ 2).toNat
    have hN_cast : (N : ℤ) = 7 * (k : ℤ) ^ 2 + 2 * ux ^ 2 :=
      Int.toNat_of_nonneg (by positivity)
    have hN_pos : 0 < N := by
      have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk_pos
      have hposZ : (0 : ℤ) < 7 * (k : ℤ) ^ 2 + 2 * ux ^ 2 := by positivity
      have : (0 : ℤ) < (N : ℤ) := by rwa [hN_cast]
      omega
    have hN_mod8 : N % 8 = 1 := by
      have husq : ux ^ 2 % 8 = 1 := odd_sq_mod_eight_int hu_odd
      have hksq : ((k : ℤ) ^ 2) % 8 = 1 := by
        exact_mod_cast odd_sq_mod_eight_nat hk_odd
      have hmodZ : (N : ℤ) % 8 = 1 := by rw [hN_cast]; omega
      omega
    have hN_odd : Odd N := by rw [Nat.odd_iff]; omega
    obtain ⟨Dodd, m, hDodd_pos, _, hmD, hDodd_sq⟩ :=
      Nat.sq_mul_squarefree_of_pos hN_pos
    have hm_odd : Odd m :=
      odd_of_dvd_odd hN_odd ⟨m * Dodd, by rw [← hmD]; ring⟩
    have hm_sq8 : m ^ 2 % 8 = 1 := odd_sq_mod_eight_nat hm_odd
    have hDodd_mod4 : Dodd % 4 = 1 := by
      have h8 : (m ^ 2 * Dodd) % 8 = 1 := by rwa [hmD]
      rw [Nat.mul_mod, hm_sq8, one_mul, Nat.mod_mod] at h8
      omega
    obtain ⟨q1, q2, q3, hqsum⟩ :=
      exists_three_squares_odd_one_mod_four hDodd_pos hDodd_mod4 hDodd_sq
    let scale : ℚ := (m : ℚ) / (k : ℚ)
    refine ⟨scale * q1, scale * q2, scale * q3, ?_⟩
    rw [hrhs_eq]
    have hsum_scaled :
        (scale * q1) ^ 2 + (scale * q2) ^ 2 + (scale * q3) ^ 2 = scale ^ 2 * (Dodd : ℚ) := by
      calc (scale * q1) ^ 2 + (scale * q2) ^ 2 + (scale * q3) ^ 2
          = scale ^ 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) := by ring
        _ = scale ^ 2 * (Dodd : ℚ) := by rw [hqsum]
    rw [hsum_scaled]
    dsimp [scale]
    have hmDq : (m : ℚ) ^ 2 * (Dodd : ℚ) = 7 * (k : ℚ) ^ 2 + 2 * (ux : ℚ) ^ 2 := by
      have h1 : ((m ^ 2 * Dodd : ℕ) : ℤ) = 7 * (k : ℤ) ^ 2 + 2 * ux ^ 2 := by
        rw [hmD, hN_cast]
      exact_mod_cast h1
    rw [div_pow, div_mul_eq_mul_div, hmDq]

/-- Exact dyadic three-square equivalence: `x ∉ ℤ_{(2)}` if and only if `7 + 8 * x^2` is a sum of
three rational squares. -/
theorem dyadic_three_squares_iff (x : ℚ) :
    ¬ IsLocalInt 2 x ↔
      ∃ yFirst ySecond yThird : ℚ,
        yFirst ^ 2 + ySecond ^ 2 + yThird ^ 2 = 7 + 8 * x ^ 2 :=
  ⟨exists_three_squares_of_not_isLocalInt_two,
   fun ⟨_, _, _, h⟩ => not_isLocalInt_two_of_three_squares h⟩

/-! ## Section 3: Stereographic Weak Approximation at `{2, w}` and Parameter `s` Construction -/

/-- Every even integer `-k` is hit modulo `16` by `s^2 + s` for some `s ∈ {0, ..., 7}`. -/
lemma exists_dyadic_quad_lift_mod_sixteen {k : ℤ} (heven : (2 : ℤ) ∣ k) :
    ∃ s : ℤ, (16 : ℤ) ∣ (s ^ 2 + s + k) := by
  rcases heven with ⟨m, rfl⟩
  have hm : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
            m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  rcases hm with h | h | h | h | h | h | h | h
  · refine ⟨0, ?_⟩; omega
  · refine ⟨5, ?_⟩; omega
  · refine ⟨3, ?_⟩; omega
  · refine ⟨6, ?_⟩; omega
  · refine ⟨7, ?_⟩; omega
  · refine ⟨2, ?_⟩; omega
  · refine ⟨4, ?_⟩; omega
  · refine ⟨1, ?_⟩; omega

/-- Dyadic stereographic local choice modulo `64`: given a `2`-primitive solution `(X0, Y0, Z0)` of
`X0^2 + m * Y0^2 = UD * Z0^2` with `UD % 8 = 5` and `Odd m`, there exists `uTwo < 64` such that
every integer triple `(u, v, t) ≡ (uTwo, 2, 1) (mod 64)` produces stereographic coordinates
`Y' = 2 * B0 * v - QR * Y0`, `Z' = 2 * B0 * t - QR * Z0` with `Z' ≠ 0` and `(Y' : ℚ) / (2 * Z')`
equal to a quotient of odd integers (`2`-adic unit). -/
lemma exists_dyadic_stereographic_vector {UD m : ℕ}
    (hUD8 : UD % 8 = 5) (hmodd : Odd m) {X0 Y0 Z0 : ℤ}
    (heq0 : X0 ^ 2 + (m : ℤ) * Y0 ^ 2 = (UD : ℤ) * Z0 ^ 2)
    (hprim2 : ¬ ((2 : ℤ) ∣ X0 ∧ (2 : ℤ) ∣ Y0 ∧ (2 : ℤ) ∣ Z0)) :
    ∃ uTwo : ℕ, uTwo < 64 ∧
      ∀ u v t : ℤ,
        u % 64 = (uTwo : ℤ) → v % 64 = 2 → t % 64 = 1 →
        let B0 : ℤ := X0 * u + (m : ℤ) * Y0 * v - (UD : ℤ) * Z0 * t
        let QR : ℤ := u ^ 2 + (m : ℤ) * v ^ 2 - (UD : ℤ) * t ^ 2
        let Y' : ℤ := 2 * B0 * v - QR * Y0
        let Z' : ℤ := 2 * B0 * t - QR * Z0
        Z' ≠ 0 ∧
        ∃ numTwo denTwo : ℤ,
          ¬ ((2 : ℤ) ∣ numTwo) ∧ ¬ ((2 : ℤ) ∣ denTwo) ∧
          (Y' : ℚ) / (2 * (Z' : ℚ)) = (numTwo : ℚ) / (denTwo : ℚ) := by
  have hUD_sub : (4 : ℤ) ∣ ((UD : ℤ) - 1) := by omega
  rcases hUD_sub with ⟨qUD, hqUD⟩
  have hqUD_odd : qUD % 2 = 1 := by omega
  have hm_oddZ : (m : ℤ) % 2 = 1 := by
    rcases hmodd with ⟨km, rfl⟩; omega
  have heven_k : (2 : ℤ) ∣ ((m : ℤ) - qUD) := by omega
  obtain ⟨s0, hs0⟩ := exists_dyadic_quad_lift_mod_sixteen heven_k
  have hQ64_base : ∀ eps : ℤ, (eps = 1 ∨ eps = -1) →
      (64 : ℤ) ∣ ((eps * (2 * s0 + 1)) ^ 2 + 4 * (m : ℤ) - (UD : ℤ)) := by
    intro eps heps
    have heps_sq : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
    rcases hs0 with ⟨k16, hk16⟩
    refine ⟨k16, ?_⟩
    have h1 : (eps * (2 * s0 + 1)) ^ 2 = 4 * (s0 ^ 2 + s0) + 1 := by
      calc (eps * (2 * s0 + 1)) ^ 2
          = eps ^ 2 * (4 * (s0 ^ 2 + s0) + 1) := by ring
        _ = 4 * (s0 ^ 2 + s0) + 1 := by rw [heps_sq, one_mul]
    linarith
  have hQ64_cong : ∀ (uBase u v t : ℤ),
      (64 : ℤ) ∣ (uBase ^ 2 + 4 * (m : ℤ) - (UD : ℤ)) →
      (64 : ℤ) ∣ (u - uBase) → v % 64 = 2 → t % 64 = 1 →
      (64 : ℤ) ∣ (u ^ 2 + (m : ℤ) * v ^ 2 - (UD : ℤ) * t ^ 2) := by
    intro uBase u v t hbase hu hv ht
    have hv64 : (64 : ℤ) ∣ (v - 2) := by omega
    have ht64 : (64 : ℤ) ∣ (t - 1) := by omega
    have hid :
        (u ^ 2 + (m : ℤ) * v ^ 2 - (UD : ℤ) * t ^ 2) =
          (uBase ^ 2 + 4 * (m : ℤ) - (UD : ℤ)) +
            (u - uBase) * (u + uBase) +
            (m : ℤ) * (v - 2) * (v + 2) -
            (UD : ℤ) * (t - 1) * (t + 1) := by ring
    rw [hid]
    refine dvd_sub (dvd_add (dvd_add hbase (dvd_mul_of_dvd_left hu _)) ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv64 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ht64 _) _
  by_cases hpar : (X0 - Z0) % 2 ≠ 0
  · -- Opposite parity of `X0` and `Z0`: `B0` is odd for `uBase = 2 * s0 + 1`.
    let uBase : ℤ := 2 * s0 + 1
    let uTwo : ℕ := (uBase % 64).toNat
    have huTwo_cast : (uTwo : ℤ) = uBase % 64 := Int.toNat_of_nonneg (by omega)
    have huTwo_lt : uTwo < 64 := by
      have : (uTwo : ℤ) < 64 := by rw [huTwo_cast]; omega
      omega
    refine ⟨uTwo, huTwo_lt, ?_⟩
    intro u v t hu hv ht B0 QR Y' Z'
    have hu_sub : (64 : ℤ) ∣ (u - uBase) := by
      have : u % 64 = uBase % 64 := hu.trans huTwo_cast
      omega
    have hQR64 : (64 : ℤ) ∣ QR :=
      hQ64_cong uBase u v t (by simpa [uBase] using hQ64_base 1 (Or.inl rfl)) hu_sub hv ht
    rcases hQR64 with ⟨kR, hkR⟩
    have hv_odd2 : ∃ kv : ℤ, v = 2 + 64 * kv := ⟨v / 64, by omega⟩
    have ht_odd1 : ∃ kt : ℤ, t = 1 + 64 * kt := ⟨t / 64, by omega⟩
    rcases hv_odd2 with ⟨kv, hkv⟩
    rcases ht_odd1 with ⟨kt, hkt⟩
    have hB0_odd : B0 % 2 = 1 := by
      have hu_odd : u % 2 = 1 := by
        have : uBase % 2 = 1 := by dsimp [uBase]; omega
        omega
      have hUD_odd : (UD : ℤ) % 2 = 1 := by omega
      dsimp [B0]
      rw [hkv, hkt]
      have h1 : (X0 * u) % 2 = X0 % 2 := by rw [Int.mul_emod, hu_odd]; omega
      have h2 : ((UD : ℤ) * Z0 * (1 + 64 * kt)) % 2 = Z0 % 2 := by
        have h164 : (1 + 64 * kt) % 2 = 1 := by omega
        have : ((UD : ℤ) * (1 + 64 * kt)) % 2 = 1 := by
          rw [Int.mul_emod, hUD_odd, h164]; norm_num
        have hmul : (UD : ℤ) * Z0 * (1 + 64 * kt) = Z0 * ((UD : ℤ) * (1 + 64 * kt)) := by ring
        rw [hmul, Int.mul_emod, this]; omega
      have h3 : ((m : ℤ) * Y0 * (2 + 64 * kv)) % 2 = 0 := by
        have hmul : (m : ℤ) * Y0 * (2 + 64 * kv) = ((m : ℤ) * Y0) * (2 + 64 * kv) := by ring
        have h264 : (2 + 64 * kv) % 2 = 0 := by omega
        rw [hmul, Int.mul_emod, h264, mul_zero]; norm_num
      omega
    let numTwo : ℤ := B0 * (1 + 32 * kv) - 16 * kR * Y0
    let denTwo : ℤ := B0 * (1 + 64 * kt) - 32 * kR * Z0
    have hY'eq : Y' = 4 * numTwo := by
      dsimp [Y', numTwo]; rw [hkv, hkR]; ring
    have hZ'eq : 2 * Z' = 4 * denTwo := by
      dsimp [Z', denTwo]; rw [hkt, hkR]; ring
    have hnum_odd : ¬ ((2 : ℤ) ∣ numTwo) := by
      intro hdvd; have hm0 := Int.emod_eq_zero_of_dvd hdvd
      dsimp [numTwo] at hm0
      have h132 : (1 + 32 * kv) % 2 = 1 := by omega
      have hBmul : (B0 * (1 + 32 * kv)) % 2 = 1 := by
        rw [Int.mul_emod, hB0_odd, h132]; norm_num
      have h16k : (16 * kR * Y0) % 2 = 0 := by
        have hr : 16 * kR * Y0 = 2 * (8 * kR * Y0) := by ring
        rw [hr]; omega
      omega
    have hden_odd : ¬ ((2 : ℤ) ∣ denTwo) := by
      intro hdvd; have hm0 := Int.emod_eq_zero_of_dvd hdvd
      dsimp [denTwo] at hm0
      have h164 : (1 + 64 * kt) % 2 = 1 := by omega
      have hBmul : (B0 * (1 + 64 * kt)) % 2 = 1 := by
        rw [Int.mul_emod, hB0_odd, h164]; norm_num
      have h32k : (32 * kR * Z0) % 2 = 0 := by
        have hr : 32 * kR * Z0 = 2 * (16 * kR * Z0) := by ring
        rw [hr]; omega
      omega
    have hden_ne : denTwo ≠ 0 := fun h0 => hden_odd (h0 ▸ dvd_zero 2)
    have hZ'ne : Z' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hZ'eq
      exact hden_ne (by omega)
    refine ⟨hZ'ne, numTwo, denTwo, hnum_odd, hden_odd, ?_⟩
    have h2Z_ne : (2 * (Z' : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hZ'ne)
    have hdenq_ne : (denTwo : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
    rw [div_eq_div_iff h2Z_ne hdenq_ne]
    have hYq : (Y' : ℚ) = 4 * (numTwo : ℚ) := by exact_mod_cast hY'eq
    have h2Zq : 2 * (Z' : ℚ) = 4 * (denTwo : ℚ) := by exact_mod_cast hZ'eq
    rw [hYq, h2Zq]
    ring
  · -- Same parity of `X0` and `Z0`: both must be odd (else `2 ∣ Y0` too, contradicting `hprim2`)!
    have hX0_odd : X0 % 2 = 1 := by
      by_contra hX0_even
      have hX2 : (2 : ℤ) ∣ X0 := by omega
      have hZ2 : (2 : ℤ) ∣ Z0 := by omega
      rcases hX2 with ⟨x1, hx1⟩
      rcases hZ2 with ⟨z1, hz1⟩
      have hmY2 : (4 : ℤ) ∣ ((m : ℤ) * Y0 ^ 2) := by
        refine ⟨(UD : ℤ) * z1 ^ 2 - x1 ^ 2, ?_⟩
        rw [hx1, hz1] at heq0
        linarith
      have hY2_even : (2 : ℤ) ∣ Y0 := by
        by_contra hY_odd
        have hYsq8 : Y0 ^ 2 % 8 = 1 := odd_sq_mod_eight_int hY_odd
        have hmod2 : ((m : ℤ) * Y0 ^ 2) % 2 = 1 := by
          rw [Int.mul_emod, hm_oddZ]; omega
        rcases hmY2 with ⟨ky, hky⟩
        omega
      exact hprim2 ⟨⟨x1, hx1⟩, hY2_even, ⟨z1, hz1⟩⟩
    have hZ0_odd : Z0 % 2 = 1 := by omega
    -- Compare `eps = 1` and `eps = -1` for `u_eps = eps * (2 * s0 + 1)`:
    let Bplus : ℤ := X0 * (2 * s0 + 1) + 2 * (m : ℤ) * Y0 - (UD : ℤ) * Z0
    let Bminus : ℤ := X0 * (-(2 * s0 + 1)) + 2 * (m : ℤ) * Y0 - (UD : ℤ) * Z0
    have hBp_even : Bplus % 2 = 0 := by
      dsimp [Bplus]
      have h2s : (2 * s0 + 1) % 2 = 1 := by omega
      have h1 : (X0 * (2 * s0 + 1)) % 2 = 1 := by rw [Int.mul_emod, hX0_odd, h2s]; norm_num
      have h2 : ((UD : ℤ) * Z0) % 2 = 1 := by
        rw [Int.mul_emod, show (UD : ℤ) % 2 = 1 by omega, hZ0_odd]; norm_num
      have h3 : (2 * (m : ℤ) * Y0) % 2 = 0 := by
        have hr : 2 * (m : ℤ) * Y0 = 2 * ((m : ℤ) * Y0) := by ring
        rw [hr]; omega
      omega
    have hdiff_mod4 : (Bplus - Bminus) % 4 = 2 := by
      have hdiff : Bplus - Bminus = 2 * (X0 * (2 * s0 + 1)) := by dsimp [Bplus, Bminus]; ring
      rw [hdiff]
      have h2s : (2 * s0 + 1) % 2 = 1 := by omega
      have hprod_odd : (X0 * (2 * s0 + 1)) % 2 = 1 := by rw [Int.mul_emod, hX0_odd, h2s]; norm_num
      omega
    obtain ⟨eps, heps, hBeps_mod4⟩ :
        ∃ eps : ℤ, (eps = 1 ∨ eps = -1) ∧
          (X0 * (eps * (2 * s0 + 1)) + 2 * (m : ℤ) * Y0 - (UD : ℤ) * Z0) % 4 = 2 := by
      by_cases hBp4 : Bplus % 4 = 2
      · exact ⟨1, Or.inl rfl, by simpa [Bplus] using hBp4⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have hBm4 : Bminus % 4 = 2 := by omega
        simpa [Bminus] using hBm4
    let uBase : ℤ := eps * (2 * s0 + 1)
    let uTwo : ℕ := (uBase % 64).toNat
    have huTwo_cast : (uTwo : ℤ) = uBase % 64 := Int.toNat_of_nonneg (by omega)
    have huTwo_lt : uTwo < 64 := by
      have : (uTwo : ℤ) < 64 := by rw [huTwo_cast]; omega
      omega
    refine ⟨uTwo, huTwo_lt, ?_⟩
    intro u v t hu hv ht B0 QR Y' Z'
    have hu_sub : (64 : ℤ) ∣ (u - uBase) := by
      have : u % 64 = uBase % 64 := hu.trans huTwo_cast
      omega
    have hQR64 : (64 : ℤ) ∣ QR :=
      hQ64_cong uBase u v t (hQ64_base eps heps) hu_sub hv ht
    rcases hQR64 with ⟨kR, hkR⟩
    have hv_odd2 : ∃ kv : ℤ, v = 2 + 64 * kv := ⟨v / 64, by omega⟩
    have ht_odd1 : ∃ kt : ℤ, t = 1 + 64 * kt := ⟨t / 64, by omega⟩
    rcases hv_odd2 with ⟨kv, hkv⟩
    rcases ht_odd1 with ⟨kt, hkt⟩
    rcases hu_sub with ⟨ku, hku⟩
    have hB0_mod4 : B0 % 4 = 2 := by
      have hu_eq : u = uBase + 64 * ku := by linarith
      obtain ⟨kB, hkB⟩ : ∃ kB : ℤ,
          B0 = (X0 * uBase + 2 * (m : ℤ) * Y0 - (UD : ℤ) * Z0) + 4 * kB :=
        ⟨16 * (X0 * ku + (m : ℤ) * Y0 * kv - (UD : ℤ) * Z0 * kt), by
          dsimp [B0]; rw [hu_eq, hkv, hkt]; ring⟩
      rw [hkB]
      dsimp [uBase]
      omega
    obtain ⟨b0Odd, hb0Odd_eq, hb0Odd_mod2⟩ : ∃ b0Odd : ℤ, B0 = 2 * b0Odd ∧ b0Odd % 2 = 1 :=
      ⟨B0 / 2, by omega, by omega⟩
    let numTwo : ℤ := b0Odd * (1 + 32 * kv) - 8 * kR * Y0
    let denTwo : ℤ := b0Odd * (1 + 64 * kt) - 16 * kR * Z0
    have hY'eq : Y' = 8 * numTwo := by
      dsimp [Y', numTwo]; rw [hb0Odd_eq, hkv, hkR]; ring
    have hZ'eq : 2 * Z' = 8 * denTwo := by
      dsimp [Z', denTwo]; rw [hb0Odd_eq, hkt, hkR]; ring
    have hnum_odd : ¬ ((2 : ℤ) ∣ numTwo) := by
      intro hdvd; have hm0 := Int.emod_eq_zero_of_dvd hdvd
      dsimp [numTwo] at hm0
      have h132 : (1 + 32 * kv) % 2 = 1 := by omega
      have hbm : (b0Odd * (1 + 32 * kv)) % 2 = 1 := by
        rw [Int.mul_emod, hb0Odd_mod2, h132]; norm_num
      have h8k : (8 * kR * Y0) % 2 = 0 := by
        have hr : 8 * kR * Y0 = 2 * (4 * kR * Y0) := by ring
        rw [hr]; omega
      omega
    have hden_odd : ¬ ((2 : ℤ) ∣ denTwo) := by
      intro hdvd; have hm0 := Int.emod_eq_zero_of_dvd hdvd
      dsimp [denTwo] at hm0
      have h164 : (1 + 64 * kt) % 2 = 1 := by omega
      have hbm : (b0Odd * (1 + 64 * kt)) % 2 = 1 := by
        rw [Int.mul_emod, hb0Odd_mod2, h164]; norm_num
      have h16k : (16 * kR * Z0) % 2 = 0 := by
        have hr : 16 * kR * Z0 = 2 * (8 * kR * Z0) := by ring
        rw [hr]; omega
      omega
    have hden_ne : denTwo ≠ 0 := fun h0 => hden_odd (h0 ▸ dvd_zero 2)
    have hZ'ne : Z' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hZ'eq
      exact hden_ne (by omega)
    refine ⟨hZ'ne, numTwo, denTwo, hnum_odd, hden_odd, ?_⟩
    have h2Z_ne : (2 * (Z' : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hZ'ne)
    have hdenq_ne : (denTwo : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
    rw [div_eq_div_iff h2Z_ne hdenq_ne]
    have hYq : (Y' : ℚ) = 8 * (numTwo : ℚ) := by exact_mod_cast hY'eq
    have h2Zq : 2 * (Z' : ℚ) = 8 * (denTwo : ℚ) := by exact_mod_cast hZ'eq
    rw [hYq, h2Zq]
    ring

/-- Modular linear inversion helper: for `M > 0` and integers `c, target` both coprime to `M`,
there exists a residue `r < M` with `Nat.Coprime r M` such that every `n ≡ r [MOD M]` satisfies
`(M : ℤ) ∣ (c * (n : ℤ) - target)`. -/
lemma exists_nat_residue_mul_cong {M : ℕ} (hM : 0 < M) {c target : ℤ}
    (hc : IsCoprime c (M : ℤ)) (ht : IsCoprime target (M : ℤ)) :
    ∃ r : ℕ, r < M ∧ Nat.Coprime r M ∧
      ∀ n : ℕ, n ≡ r [MOD M] → (M : ℤ) ∣ (c * (n : ℤ) - target) := by
  rcases eq_or_ne M 1 with rfl | hM1
  · refine ⟨0, zero_lt_one, Nat.coprime_one_right 0, ?_⟩
    intro n _; exact one_dvd _
  have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  rcases hc with ⟨aInv, bInv, hab⟩
  have ha_cop : IsCoprime aInv (M : ℤ) := ⟨c, bInv, by linarith⟩
  have hprod_cop : IsCoprime (aInv * target) (M : ℤ) := ha_cop.mul_left ht
  let r : ℕ := ((aInv * target) % (M : ℤ)).toNat
  have hr_cast : (r : ℤ) = (aInv * target) % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hMZ_pos))
  have hr_lt : r < M := by
    have : (r : ℤ) < (M : ℤ) := by rw [hr_cast]; exact Int.emod_lt_of_pos _ hMZ_pos
    omega
  have hr_copZ : IsCoprime (r : ℤ) (M : ℤ) := by
    rcases hprod_cop with ⟨u1, v1, huv⟩
    refine ⟨u1, v1 + u1 * ((aInv * target) / (M : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (aInv * target) (M : ℤ)
    rw [← hr_cast] at hdiv
    linear_combination huv + u1 * hdiv
  have hr_cop : Nat.Coprime r M := Nat.isCoprime_iff_coprime.mp hr_copZ
  refine ⟨r, hr_lt, hr_cop, ?_⟩
  intro n hn
  have hnr : (M : ℤ) ∣ ((n : ℤ) - (r : ℤ)) := by
    have hmod : n % M = r := by
      have h1 : n % M = r % M := hn
      rwa [Nat.mod_eq_of_lt hr_lt] at h1
    have hZ : (n : ℤ) % (M : ℤ) = (r : ℤ) % (M : ℤ) := by
      have hnm : ((n % M : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hmod
      have hr_mod : (r : ℤ) % (M : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt)
      rw [hr_mod, ← hnm]
      exact (Int.natCast_emod n M).symm
    exact Int.ModEq.dvd (Int.ModEq.symm hZ)
  have hr_sub : (M : ℤ) ∣ ((r : ℤ) - aInv * target) := by
    refine ⟨-((aInv * target) / (M : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (aInv * target) (M : ℤ)
    rw [← hr_cast] at hdiv
    linarith
  have hid :
      c * (n : ℤ) - target =
        c * ((n : ℤ) - (r : ℤ)) + c * ((r : ℤ) - aInv * target) -
          target * bInv * (M : ℤ) := by
    linear_combination target * hab
  rw [hid]
  exact dvd_sub
    (dvd_add (dvd_mul_of_dvd_right hnr c) (dvd_mul_of_dvd_right hr_sub c))
    (dvd_mul_left (M : ℤ) (target * bInv))

/-- Conic point modulo `w` avoiding the tangent/secant line `B0 = 0` in Case II (`UD = 5`):
for any odd prime `w ≠ 5`, `w ∤ ℓ`, `(w = 3 → legendreSym 3 (-2 * ℓ) = -1)`, and `w`-primitive
solution `(X0, Y0, Z0)` of `X0^2 + ℓ * Y0^2 ≡ 5 * Z0^2 (mod w)`, there exist `uw, vw < w` with
`vw ≠ 0` such that `(uw, vw, 1)` lies on the conic modulo `w` and avoids `X0 * uw + ℓ * Y0 * vw ≡ 5 * Z0 (mod w)`. -/
lemma exists_conic_point_zmod_avoiding_line {w ℓ : ℕ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hwne5 : w ≠ 5) (hnot_w_ell : ¬ (w ∣ ℓ))
    (hw3 : w = 3 → @legendreSym 3 ⟨by decide⟩ (-2 * (ℓ : ℤ)) = -1)
    {X0 Y0 Z0 : ℤ}
    (hconic0 : (w : ℤ) ∣ (X0 ^ 2 + (ℓ : ℤ) * Y0 ^ 2 - 5 * Z0 ^ 2))
    (hprimw : ¬ ((w : ℤ) ∣ X0 ∧ (w : ℤ) ∣ Y0 ∧ (w : ℤ) ∣ Z0)) :
    ∃ uw vw : ℕ, uw < w ∧ vw < w ∧ 0 < vw ∧
      (w : ℤ) ∣ ((uw : ℤ) ^ 2 + (ℓ : ℤ) * (vw : ℤ) ^ 2 - 5) ∧
      ¬ ((w : ℤ) ∣ (X0 * (uw : ℤ) + (ℓ : ℤ) * Y0 * (vw : ℤ) - 5 * Z0)) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hw2_lt : 2 < w := Nat.lt_of_le_of_ne hwp.two_le hwne2.symm
  have htwo_zmod : (2 : ZMod w) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt 2 (by omega) hw2_lt
  have hell_zmod : (ℓ : ZMod w) ≠ 0 := by
    intro hz
    exact hnot_w_ell ((ZMod.natCast_eq_zero_iff ℓ w).mp hz)
  have hfive_zmod : (5 : ZMod w) ≠ 0 := by
    intro hz
    have hdvd : w ∣ 5 := (ZMod.natCast_eq_zero_iff 5 w).mp hz
    rcases (Nat.dvd_prime (by decide)).mp hdvd with hw1 | hw5
    · exact hwp.ne_one hw1
    · exact hwne5 hw5
  have h0_eq : (X0 : ZMod w) ^ 2 + (ℓ : ZMod w) * (Y0 : ZMod w) ^ 2 = 5 * (Z0 : ZMod w) ^ 2 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hconic0
    push_cast at hz
    linear_combination hz
  have hXYZ_ne : (X0 : ZMod w) ≠ 0 ∨ (Y0 : ZMod w) ≠ 0 ∨ (Z0 : ZMod w) ≠ 0 := by
    by_cases hX : (X0 : ZMod w) = 0
    · by_cases hY : (Y0 : ZMod w) = 0
      · right; right
        intro hZ
        exact hprimw ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hX,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hY,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hZ⟩
      · exact Or.inr (Or.inl hY)
    · exact Or.inl hX
  -- Helper packaging `(uMod, vMod) : ZMod w` into `(uw, vw) : ℕ`:
  suffices hmod : ∃ uMod vMod : ZMod w,
      vMod ≠ 0 ∧ uMod ^ 2 + (ℓ : ZMod w) * vMod ^ 2 = 5 ∧
      (X0 : ZMod w) * uMod + (ℓ : ZMod w) * (Y0 : ZMod w) * vMod - 5 * (Z0 : ZMod w) ≠ 0 by
    rcases hmod with ⟨uMod, vMod, hvne, hceq, hBne⟩
    refine ⟨uMod.val, vMod.val, uMod.val_lt, vMod.val_lt, ?_, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      intro hv0
      apply hvne
      rw [← ZMod.natCast_zmod_val vMod, hv0, Nat.cast_zero]
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
      push_cast
      rw [ZMod.natCast_zmod_val uMod, ZMod.natCast_zmod_val vMod, hceq, sub_self]
    · intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      push_cast at hz
      rw [ZMod.natCast_zmod_val uMod, ZMod.natCast_zmod_val vMod] at hz
      exact hBne hz
  rcases eq_or_ne w 3 with rfl | hwne3
  · -- Case `w = 3`: `legendreSym 3 (-2 * ℓ) = -1` implies `(ℓ : ZMod 3) = 2`!
    have hleg3 := hw3 rfl
    have hell2 : (ℓ : ZMod 3) = 2 := by
      let e3 : ZMod 3 := (ℓ : ZMod 3)
      have hlt : e3.val < 3 := e3.val_lt
      have hcases : e3.val = 0 ∨ e3.val = 1 ∨ e3.val = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exfalso
        apply hell_zmod
        change e3 = 0
        rw [← ZMod.natCast_zmod_val e3, h0, Nat.cast_zero]
      · exfalso
        have he1 : (ℓ : ZMod 3) = 1 := by
          change e3 = 1
          rw [← ZMod.natCast_zmod_val e3, h1, Nat.cast_one]
        have hnsq : ¬ IsSquare (((-2 * (ℓ : ℤ) : ℤ) : ZMod 3)) :=
          (legendreSym.eq_neg_one_iff 3).mp hleg3
        apply hnsq
        refine ⟨1, ?_⟩
        push_cast; rw [he1]
        have h30 : (3 : ZMod 3) = 0 := by simpa using (ZMod.natCast_self 3)
        linear_combination -h30
      · change e3 = 2
        rw [← ZMod.natCast_zmod_val e3, h2]
        rfl
    have hY0_ne' : (Y0 : ZMod 3) ≠ 0 := by
      intro hY0
      have h3Y : (3 : ℤ) ∣ Y0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Y0 3).mp hY0
      have h3XZ : (3 : ℤ) ∣ (X0 ^ 2 - 5 * Z0 ^ 2) := by
        rcases h3Y with ⟨ky, hky⟩
        have hid : X0 ^ 2 - 5 * Z0 ^ 2 =
            (X0 ^ 2 + (ℓ : ℤ) * Y0 ^ 2 - 5 * Z0 ^ 2) - (3 : ℤ) * ((ℓ : ℤ) * (3 * ky ^ 2)) := by
          rw [hky]; ring
        rw [hid]
        exact dvd_sub hconic0 (dvd_mul_right 3 _)
      have hm0 : (X0 ^ 2 - 5 * Z0 ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h3XZ
      have hx3 : X0 % 3 = 0 ∨ X0 % 3 = 1 ∨ X0 % 3 = 2 := by omega
      have hz3 : Z0 % 3 = 0 ∨ Z0 % 3 = 1 ∨ Z0 % 3 = 2 := by omega
      have hsub_mod : (X0 ^ 2 - 5 * Z0 ^ 2) % 3 =
          (((X0 % 3) * (X0 % 3)) - 5 * ((Z0 % 3) * (Z0 % 3))) % 3 := by
        rw [sq, sq, Int.sub_emod, Int.mul_emod X0, Int.mul_emod 5, Int.mul_emod Z0]
        simp [Int.sub_emod, Int.mul_emod]
      rw [hsub_mod] at hm0
      have hboth_dvd : (3 : ℤ) ∣ X0 ∧ (3 : ℤ) ∣ Z0 := by
        refine ⟨Int.dvd_of_emod_eq_zero ?_, Int.dvd_of_emod_eq_zero ?_⟩ <;>
          (rcases hx3 with hx | hx | hx <;> rcases hz3 with hz | hz | hz <;>
            (rw [hx, hz] at hm0; omega))
      exact hprimw ⟨hboth_dvd.1, h3Y, hboth_dvd.2⟩
    -- Points `(0, 1)` and `(0, -1)` both satisfy `0^2 + 2 * (±1)^2 = 2 = (5 : ZMod 3)`!
    have h30_zmod : (3 : ZMod 3) = 0 := by simpa using (ZMod.natCast_self 3)
    by_cases hB1 :
        (X0 : ZMod 3) * 0 + (ℓ : ZMod 3) * (Y0 : ZMod 3) * 1 - 5 * (Z0 : ZMod 3) ≠ 0
    · refine ⟨0, 1, one_ne_zero, ?_, hB1⟩
      rw [hell2]; linear_combination -h30_zmod
    · have hB1_zero :
          (X0 : ZMod 3) * 0 + (ℓ : ZMod 3) * (Y0 : ZMod 3) * 1 - 5 * (Z0 : ZMod 3) = 0 :=
        not_not.mp hB1
      refine ⟨0, -1, neg_ne_zero.mpr one_ne_zero, ?_, ?_⟩
      · rw [hell2]; linear_combination -h30_zmod
      · intro hBm1
        have hdiff :
            ((X0 : ZMod 3) * 0 + (ℓ : ZMod 3) * (Y0 : ZMod 3) * 1 - 5 * (Z0 : ZMod 3)) -
              ((X0 : ZMod 3) * 0 + (ℓ : ZMod 3) * (Y0 : ZMod 3) * (-1) - 5 * (Z0 : ZMod 3)) =
            2 * (ℓ : ZMod 3) * (Y0 : ZMod 3) := by ring
        rw [hB1_zero, hBm1, sub_zero] at hdiff
        exact mul_ne_zero (mul_ne_zero htwo_zmod hell_zmod) hY0_ne' hdiff.symm
  · -- Case `w > 3` with `w ≠ 5`, hence `w ≥ 7`:
    have hw4_ne : w ≠ 4 := fun h => absurd (h ▸ hwp) (by decide)
    have hw6_ne : w ≠ 6 := fun h => absurd (h ▸ hwp) (by decide)
    have hwge7 : 7 ≤ w := by omega
    -- Helper: if `u1 ≠ 0` and `v1 ≠ 0` satisfy `u1^2 + ℓ * v1^2 = 5`, one of `(±u1, ±v1)` avoids `B0 = 0`!
    have hfour_signs : ∀ u1 v1 : ZMod w,
        u1 ≠ 0 → v1 ≠ 0 → u1 ^ 2 + (ℓ : ZMod w) * v1 ^ 2 = 5 →
        ∃ uMod vMod : ZMod w,
          vMod ≠ 0 ∧ uMod ^ 2 + (ℓ : ZMod w) * vMod ^ 2 = 5 ∧
          (X0 : ZMod w) * uMod + (ℓ : ZMod w) * (Y0 : ZMod w) * vMod - 5 * (Z0 : ZMod w) ≠ 0 := by
      intro u1 v1 hu1 hv1 hceq1
      by_contra hnone
      have hall : ∀ e1 e2 : ZMod w, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
          (X0 : ZMod w) * (e1 * u1) + (ℓ : ZMod w) * (Y0 : ZMod w) * (e2 * v1) -
            5 * (Z0 : ZMod w) = 0 := by
        intro e1 e2 he1 he2
        by_contra hne
        apply hnone
        have he1_sq : e1 ^ 2 = 1 := by rcases he1 with rfl | rfl <;> ring
        have he2_sq : e2 ^ 2 = 1 := by rcases he2 with rfl | rfl <;> ring
        have he2_ne : e2 ≠ 0 := by
          rcases he2 with rfl | rfl
          · exact one_ne_zero
          · exact neg_ne_zero.mpr one_ne_zero
        refine ⟨e1 * u1, e2 * v1, mul_ne_zero he2_ne hv1, ?_, hne⟩
        calc (e1 * u1) ^ 2 + (ℓ : ZMod w) * (e2 * v1) ^ 2
            = e1 ^ 2 * u1 ^ 2 + (ℓ : ZMod w) * (e2 ^ 2 * v1 ^ 2) := by ring
          _ = u1 ^ 2 + (ℓ : ZMod w) * v1 ^ 2 := by rw [he1_sq, he2_sq]; ring
          _ = 5 := hceq1
      have hpp_eq := hall 1 1 (Or.inl rfl) (Or.inl rfl)
      have hmp_eq := hall (-1) 1 (Or.inr rfl) (Or.inl rfl)
      have hpm_eq := hall 1 (-1) (Or.inl rfl) (Or.inr rfl)
      have hX0_zero : (X0 : ZMod w) = 0 := by
        have hsub : 2 * (X0 : ZMod w) * u1 = 0 := by linear_combination hpp_eq - hmp_eq
        have h1 : 2 * (X0 : ZMod w) = 0 := (mul_eq_zero.mp hsub).resolve_right hu1
        exact (mul_eq_zero.mp h1).resolve_left htwo_zmod
      have hY0_zero : (Y0 : ZMod w) = 0 := by
        have hsub : 2 * (ℓ : ZMod w) * (Y0 : ZMod w) * v1 = 0 := by
          linear_combination hpp_eq - hpm_eq
        have h1 : 2 * (ℓ : ZMod w) * (Y0 : ZMod w) = 0 := (mul_eq_zero.mp hsub).resolve_right hv1
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero htwo_zmod hell_zmod)
      have hZ0_zero : (Z0 : ZMod w) = 0 := by
        rw [hX0_zero, hY0_zero] at hpp_eq
        have h5Z : -5 * (Z0 : ZMod w) = 0 := by linear_combination hpp_eq
        exact (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [neg_mul] using h5Z))).resolve_left
          hfive_zmod
      rcases hXYZ_ne with hX | hY | hZ
      · exact hX hX0_zero
      · exact hY hY0_zero
      · exact hZ hZ0_zero
    by_cases hsq5 : IsSquare (5 : ZMod w)
    · -- Subcase `5 = s0^2`: among `tParam ∈ {1, 2, 3}`, squares `1, 4, 9` are distinct for `w ≥ 7`!
      rcases hsq5 with ⟨s0, hs0⟩
      have hs0_ne : s0 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hs0; exact hfive_zmod hs0
      have h14 : (1 : ZMod w) ^ 2 ≠ (2 : ZMod w) ^ 2 := by
        intro heq
        have h3 : ((3 : ℕ) : ZMod w) = 0 := by
          have : (3 : ZMod w) = 0 := by linear_combination -heq
          simpa using this
        exact zmod_natCast_ne_zero_of_lt 3 (by omega) (by omega) h3
      have h19 : (1 : ZMod w) ^ 2 ≠ (3 : ZMod w) ^ 2 := by
        intro heq
        have h8 : (8 : ZMod w) = 0 := by linear_combination -heq
        have hdvd8 : w ∣ 8 := (ZMod.natCast_eq_zero_iff 8 w).mp (by simpa using h8)
        have hle := Nat.le_of_dvd (by omega) hdvd8
        -- Wait: `w ≥ 7` and `w ∣ 8` implies `w = 7` or `w = 8`, neither divides/is prime!
        rcases (Nat.Prime.dvd_of_dvd_pow hwp (show w ∣ 2 ^ 3 from hdvd8)) with hw2
        have := Nat.le_of_dvd (by omega) hw2
        omega
      have h49 : (2 : ZMod w) ^ 2 ≠ (3 : ZMod w) ^ 2 := by
        intro heq
        have h5 : (5 : ZMod w) = 0 := by linear_combination -heq
        exact hfive_zmod h5
      obtain ⟨tP, htP_ne, hplus_ne, hminus_ne⟩ :
          ∃ tP : ZMod w, tP ≠ 0 ∧ (ℓ : ZMod w) + tP ^ 2 ≠ 0 ∧ (ℓ : ZMod w) - tP ^ 2 ≠ 0 := by
        by_cases h1 : (ℓ : ZMod w) + (1 : ZMod w) ^ 2 ≠ 0 ∧ (ℓ : ZMod w) - (1 : ZMod w) ^ 2 ≠ 0
        · exact ⟨1, one_ne_zero, h1.1, h1.2⟩
        by_cases h2 : (ℓ : ZMod w) + (2 : ZMod w) ^ 2 ≠ 0 ∧ (ℓ : ZMod w) - (2 : ZMod w) ^ 2 ≠ 0
        · exact ⟨2, htwo_zmod, h2.1, h2.2⟩
        refine ⟨3, zmod_natCast_ne_zero_of_lt 3 (by omega) (by omega), ?_, ?_⟩
        · intro hp3
          -- If `ℓ + 3^2 = 0`, then `ℓ = -9`, so for `1` and `2`, `ℓ + 1^2 ≠ 0` and `ℓ + 2^2 ≠ 0`,
          -- forcing BOTH `ℓ - 1^2 = 0` and `ℓ - 2^2 = 0`, contradicting `1^2 ≠ 2^2`!
          have hp1 : (ℓ : ZMod w) + (1 : ZMod w) ^ 2 ≠ 0 := fun hp1 =>
            h19 (by linear_combination hp1 - hp3)
          have hp2 : (ℓ : ZMod w) + (2 : ZMod w) ^ 2 ≠ 0 := fun hp2 =>
            h49 (by linear_combination hp2 - hp3)
          have hm1 : (ℓ : ZMod w) - (1 : ZMod w) ^ 2 = 0 :=
            not_not.mp fun hm1 => h1 ⟨hp1, hm1⟩
          have hm2 : (ℓ : ZMod w) - (2 : ZMod w) ^ 2 = 0 :=
            not_not.mp fun hm2 => h2 ⟨hp2, hm2⟩
          exact h14 (by linear_combination hm2 - hm1)
        · intro hm3
          have hm1 : (ℓ : ZMod w) - (1 : ZMod w) ^ 2 ≠ 0 := fun hm1 =>
            h19 (by linear_combination hm3 - hm1)
          have hm2 : (ℓ : ZMod w) - (2 : ZMod w) ^ 2 ≠ 0 := fun hm2 =>
            h49 (by linear_combination hm3 - hm2)
          have hp1 : (ℓ : ZMod w) + (1 : ZMod w) ^ 2 = 0 :=
            not_not.mp fun hp1 => h1 ⟨hp1, hm1⟩
          have hp2 : (ℓ : ZMod w) + (2 : ZMod w) ^ 2 = 0 :=
            not_not.mp fun hp2 => h2 ⟨hp2, hm2⟩
          exact h14 (by linear_combination hp1 - hp2)
      let u1 : ZMod w := (s0 * ((ℓ : ZMod w) - tP ^ 2)) / ((ℓ : ZMod w) + tP ^ 2)
      let v1 : ZMod w := (2 * s0 * tP) / ((ℓ : ZMod w) + tP ^ 2)
      have hu1_ne : u1 ≠ 0 :=
        div_ne_zero (mul_ne_zero hs0_ne hminus_ne) hplus_ne
      have hv1_ne : v1 ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero htwo_zmod hs0_ne) htP_ne) hplus_ne
      have hceq1' : u1 ^ 2 + (ℓ : ZMod w) * v1 ^ 2 = 5 := by
        dsimp [u1, v1]
        apply mul_right_cancel₀ (pow_ne_zero 2 hplus_ne)
        rw [add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hplus_ne),
          div_pow, mul_assoc (ℓ : ZMod w), div_mul_cancel₀ _ (pow_ne_zero 2 hplus_ne)]
        have hs0_sq : s0 ^ 2 = 5 := by rw [sq, ← hs0]
        calc (s0 * ((ℓ : ZMod w) - tP ^ 2)) ^ 2 + (ℓ : ZMod w) * (2 * s0 * tP) ^ 2
            = s0 ^ 2 * ((ℓ : ZMod w) + tP ^ 2) ^ 2 := by ring
          _ = 5 * ((ℓ : ZMod w) + tP ^ 2) ^ 2 := by rw [hs0_sq]
      exact hfour_signs u1 v1 hu1_ne hv1_ne hceq1'
    · -- Subcase `¬ IsSquare (5 : ZMod w)`: Cauchy-Davenport pigeonhole on `Squares`!
      let Sq : Finset (ZMod w) := Finset.univ.image (fun x : ZMod w => x ^ 2)
      have hSq_card : Sq.card = (w + 1) / 2 := card_squares_zmod hwne2
      let fShift : ZMod w → ZMod w := fun z => 5 - (ℓ : ZMod w) * z
      have hf_inj : Function.Injective fShift := by
        intro z1 z2 hfeq
        dsimp [fShift] at hfeq
        have hmul : (ℓ : ZMod w) * (z1 - z2) = 0 := by linear_combination -hfeq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hell_zmod)
      let Shifted : Finset (ZMod w) := Sq.image fShift
      have hSh_card : Shifted.card = (w + 1) / 2 := by
        rw [Finset.card_image_of_injective Sq hf_inj, hSq_card]
      have hinter_pos : 0 < (Sq ∩ Shifted).card := by
        have hunion_le : (Sq ∪ Shifted).card ≤ w := by
          simpa [ZMod.card w] using Finset.card_le_univ (Sq ∪ Shifted)
        have hsum := Finset.card_union_add_card_inter Sq Shifted
        rw [hSq_card, hSh_card] at hsum
        have hodd_w : w % 2 = 1 := by
          have := hwp.eq_two_or_odd; omega
        omega
      obtain ⟨val, hval⟩ := Finset.card_pos.mp hinter_pos
      rcases Finset.mem_inter.mp hval with ⟨hval1, hval2⟩
      rcases Finset.mem_image.mp hval1 with ⟨u1, _, hu1_eq⟩
      rcases Finset.mem_image.mp hval2 with ⟨sqv, hsqv_mem, hshift_eq⟩
      rcases Finset.mem_image.mp hsqv_mem with ⟨v1, _, hv1_eq⟩
      have hceq1 : u1 ^ 2 + (ℓ : ZMod w) * v1 ^ 2 = 5 := by
        dsimp [fShift] at hshift_eq
        rw [← hv1_eq, ← hu1_eq] at hshift_eq
        linear_combination -hshift_eq
      have hv1_ne : v1 ≠ 0 := by
        intro hv0
        rw [hv0] at hceq1
        exact hsq5 ⟨u1, by rw [← sq]; linear_combination -hceq1⟩
      by_cases hu1_ne : u1 ≠ 0
      · exact hfour_signs u1 v1 hu1_ne hv1_ne hceq1
      · -- `u1 = 0`: since `¬ IsSquare 5`, `(Y0 : ZMod w) ≠ 0`, so `(0, ±v1)` works!
        have hY0_ne : (Y0 : ZMod w) ≠ 0 := by
          intro hY0
          rw [hY0] at h0_eq
          have hX5Z : (X0 : ZMod w) ^ 2 = 5 * (Z0 : ZMod w) ^ 2 := by linear_combination h0_eq
          by_cases hZ0 : (Z0 : ZMod w) = 0
          · rw [hZ0] at hX5Z
            have hX0 : (X0 : ZMod w) = 0 := sq_eq_zero_iff.mp (by linear_combination hX5Z)
            rcases hXYZ_ne with hX | hY | hZ
            · exact hX hX0
            · exact hY hY0
            · exact hZ hZ0
          · exfalso
            apply hsq5
            refine ⟨(X0 : ZMod w) / (Z0 : ZMod w), ?_⟩
            rw [div_mul_div_comm, ← sq, ← sq, hX5Z, mul_div_cancel_right₀ _ (pow_ne_zero 2 hZ0)]
        have hu1_0 : u1 = 0 := not_not.mp hu1_ne
        have hc0 : (0 : ZMod w) ^ 2 + (ℓ : ZMod w) * v1 ^ 2 = 5 := by
          rw [← hu1_0]; exact hceq1
        by_cases hBp :
            (X0 : ZMod w) * 0 + (ℓ : ZMod w) * (Y0 : ZMod w) * v1 - 5 * (Z0 : ZMod w) ≠ 0
        · exact ⟨0, v1, hv1_ne, hc0, hBp⟩
        · have hBp0 :
              (X0 : ZMod w) * 0 + (ℓ : ZMod w) * (Y0 : ZMod w) * v1 - 5 * (Z0 : ZMod w) = 0 :=
            not_not.mp hBp
          refine ⟨0, -v1, neg_ne_zero.mpr hv1_ne, by simpa using hc0, ?_⟩
          intro hBm0
          have hdiff : 2 * (ℓ : ZMod w) * (Y0 : ZMod w) * v1 = 0 := by
            linear_combination hBp0 - hBm0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero htwo_zmod hell_zmod) hY0_ne) hv1_ne hdiff

/-- Every odd prime `w` admits a quadratic non-residue `gw` with `0 < gw < w`, `Nat.Coprime gw w`,
and `legendreSym w gw = -1`. -/
lemma exists_nonresidue_nat {w : ℕ} (hwp : w.Prime) (hwne2 : w ≠ 2) :
    ∃ gw : ℕ, 0 < gw ∧ gw < w ∧ IsCoprime (gw : ℤ) (w : ℤ) ∧
      @legendreSym w ⟨hwp⟩ (gw : ℤ) = -1 := by
  have : Fact w.Prime := ⟨hwp⟩
  let Sq : Finset (ZMod w) := Finset.univ.image (fun x : ZMod w => x ^ 2)
  have hSq_card : Sq.card = (w + 1) / 2 := card_squares_zmod hwne2
  have hlt : Sq.card < (Finset.univ : Finset (ZMod w)).card := by
    rw [hSq_card, Finset.card_univ, ZMod.card w]
    have := hwp.two_le
    omega
  have hdiff_pos : 0 < (Finset.univ \ Sq).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    omega
  obtain ⟨gMod, hgMod⟩ := Finset.card_pos.mp hdiff_pos
  rcases Finset.mem_sdiff.mp hgMod with ⟨_, hnot_mem⟩
  have hnsq : ¬ IsSquare gMod := by
    rintro ⟨r, rfl⟩
    apply hnot_mem
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by ring⟩
  have hgne0 : gMod ≠ 0 := by
    intro h0; subst h0; exact hnsq ⟨0, by ring⟩
  have hgpos : 0 < gMod.val := by
    apply Nat.pos_of_ne_zero
    intro h0
    apply hgne0
    rw [← ZMod.natCast_zmod_val gMod, h0, Nat.cast_zero]
  have hcop : Nat.Coprime gMod.val w :=
    (hwp.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd hgpos hdvd
      have := gMod.val_lt
      omega).symm
  refine ⟨gMod.val, hgpos, gMod.val_lt, Nat.isCoprime_iff_coprime.mpr hcop, ?_⟩
  apply (legendreSym.eq_neg_one_iff w).mpr
  simpa [ZMod.natCast_zmod_val] using hnsq

/-- Unified 3D stereographic weak approximation at `{2, w}` on `X^2 + m * Y^2 = UD * Z^2`:
given any global nonzero solution `(X1, Y1, Z1)`, produces a global solution `(X', Y', Z')` with
`Z' ≠ 0`, `Y' / (2 * Z')` a `2`-adic unit, and `w ∤ Y'`, `w ∤ Z'`. -/
theorem stereographic_weak_approx_two_and_odd {UD m w : ℕ}
    (hUD8 : UD % 8 = 5) (hmodd : Odd m) (hwp : w.Prime) (hwne2 : w ≠ 2)
    {X1 Y1 Z1 : ℤ} (hZ1 : Z1 ≠ 0)
    (heq1 : (1 : ℤ) * X1 ^ 2 + (m : ℤ) * Y1 ^ 2 = (UD : ℤ) * Z1 ^ 2)
    (hlocal_w :
      ((w ∣ m) ∧ ¬ ((w : ℤ) ^ 2 ∣ (m : ℤ)) ∧ ¬ (w ∣ UD) ∧ @legendreSym w ⟨hwp⟩ (UD : ℤ) = 1) ∨
      (¬ (w ∣ m) ∧ UD = 5 ∧ w ≠ 5 ∧ (w = 3 → @legendreSym 3 ⟨by decide⟩ (-2 * (m : ℤ)) = -1))) :
    ∃ X' Y' Z' : ℤ,
      Z' ≠ 0 ∧
      X' ^ 2 + (m : ℤ) * Y' ^ 2 = (UD : ℤ) * Z' ^ 2 ∧
      ¬ ((w : ℤ) ∣ Y') ∧ ¬ ((w : ℤ) ∣ Z') ∧
      ∃ numTwo denTwo : ℤ,
        ¬ ((2 : ℤ) ∣ numTwo) ∧ ¬ ((2 : ℤ) ∣ denTwo) ∧
        (Y' : ℚ) / (2 * (Z' : ℚ)) = (numTwo : ℚ) / (denTwo : ℚ) := by
  obtain ⟨X0, Y0, Z0, _, heq0_one, hprim⟩ := exists_primitive_ternary_solution hZ1 heq1
  have heq0 : X0 ^ 2 + (m : ℤ) * Y0 ^ 2 = (UD : ℤ) * Z0 ^ 2 := by linarith
  obtain ⟨uTwo, huTwo_lt, hTwo_prop⟩ :=
    exists_dyadic_stereographic_vector hUD8 hmodd heq0 (hprim 2 Nat.prime_two)
  -- Obtain `(uw, vw) < w` with `0 < vw`, `(w : ℤ) ∣ (uw^2 + m * vw^2 - UD)`,
  -- and `¬ ((w : ℤ) ∣ (X0 * uw + m * Y0 * vw - UD * Z0))`:
  obtain ⟨uw, vw, huw_lt, hvw_lt, hvw_pos, hw_conic, hw_B0⟩ :
      ∃ uw vw : ℕ, uw < w ∧ vw < w ∧ 0 < vw ∧
        (w : ℤ) ∣ ((uw : ℤ) ^ 2 + (m : ℤ) * (vw : ℤ) ^ 2 - (UD : ℤ)) ∧
        ¬ ((w : ℤ) ∣ (X0 * (uw : ℤ) + (m : ℤ) * Y0 * (vw : ℤ) - (UD : ℤ) * Z0)) := by
    rcases hlocal_w with ⟨hw_m, hnot_wsq_m, hnot_w_UD, hleg_UD⟩ | ⟨hnot_w_m, rfl, hwne5, hw3⟩
    · -- Branch (a): `w ∣ m`, `¬ (w^2 ∣ m)`, `legendreSym w UD = 1`!
      have : Fact w.Prime := ⟨hwp⟩
      have hwgt2 : 2 < w := by have := hwp.two_le; omega
      have hUD_ne0 : ((UD : ℤ) : ZMod w) ≠ 0 := by
        intro hz
        exact hnot_w_UD (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz))
      obtain ⟨rMod, hrMod⟩ := (legendreSym.eq_one_iff w hUD_ne0).mp hleg_UD
      have hr_ne0 : rMod ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrMod; exact hUD_ne0 hrMod
      -- Note `w ∤ X0` (since `w ∣ m` and `X0^2 + m Y0^2 = UD Z0^2`: if `w ∣ X0`, then `w ∣ Z0`,
      -- so `w^2 ∣ m Y0^2`, hence `w ∣ Y0`, contradicting `hprim w hwp`!):
      have hnot_w_X0 : ¬ ((w : ℤ) ∣ X0) := by
        intro hwX
        rcases hwX with ⟨kx, hkx⟩
        have hw_UDZ : (w : ℤ) ∣ ((UD : ℤ) * Z0 ^ 2) := by
          have hid : (UD : ℤ) * Z0 ^ 2 = X0 ^ 2 + (m : ℤ) * Y0 ^ 2 := heq0.symm
          rw [hid, hkx]
          rcases hw_m with ⟨km, hkm⟩
          exact dvd_add ⟨(w : ℤ) * kx ^ 2, by ring⟩ ⟨(km : ℤ) * Y0 ^ 2, by push_cast [hkm]; ring⟩
        have hcop_w_UD : IsCoprime (w : ℤ) (UD : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hwp.coprime_iff_not_dvd.mpr hnot_w_UD)
        have hw_Zsq : (w : ℤ) ∣ Z0 ^ 2 := hcop_w_UD.dvd_of_dvd_mul_left hw_UDZ
        have hwZ : (w : ℤ) ∣ Z0 :=
          (int_prime_dvd_mul hwp (by simpa [sq] using hw_Zsq)).elim id id
        rcases hwZ with ⟨kz, hkz⟩
        have hwsq_mY : (w : ℤ) ^ 2 ∣ ((m : ℤ) * Y0 ^ 2) := by
          refine ⟨(UD : ℤ) * kz ^ 2 - kx ^ 2, ?_⟩
          have heq_sub : X0 ^ 2 + (m : ℤ) * Y0 ^ 2 = (UD : ℤ) * Z0 ^ 2 := heq0
          rw [hkx, hkz] at heq_sub
          have hring :
              (w : ℤ) ^ 2 * ((UD : ℤ) * kz ^ 2 - kx ^ 2) =
                (UD : ℤ) * ((w : ℤ) * kz) ^ 2 - ((w : ℤ) * kx) ^ 2 := by ring
          linarith
        rcases hw_m with ⟨km, hkm⟩
        have hnot_w_km : ¬ ((w : ℤ) ∣ (km : ℤ)) := by
          intro hwkm
          apply hnot_wsq_m
          rcases hwkm with ⟨k2, hk2⟩
          refine ⟨k2, ?_⟩
          push_cast [hkm]
          rw [hk2]; ring
        rcases hwsq_mY with ⟨ky, hky⟩
        have hw_kmY : (w : ℤ) ∣ ((km : ℤ) * Y0 ^ 2) := by
          refine ⟨ky, ?_⟩
          have hw_ne : (w : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
          apply mul_left_cancel₀ hw_ne
          have h1 : (w : ℤ) * ((km : ℤ) * Y0 ^ 2) = (m : ℤ) * Y0 ^ 2 := by
            push_cast [hkm]; ring
          have h2 : (w : ℤ) * ((w : ℤ) * ky) = (w : ℤ) ^ 2 * ky := by ring
          linarith
        have hcop_w_km : IsCoprime (w : ℤ) (km : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr
            (hwp.coprime_iff_not_dvd.mpr fun h => hnot_w_km (Int.ofNat_dvd.mpr h))
        have hw_Ysq : (w : ℤ) ∣ Y0 ^ 2 := hcop_w_km.dvd_of_dvd_mul_left hw_kmY
        have hwY : (w : ℤ) ∣ Y0 :=
          (int_prime_dvd_mul hwp (by simpa [sq] using hw_Ysq)).elim id id
        exact hprim w hwp ⟨⟨kx, hkx⟩, hwY, ⟨kz, hkz⟩⟩
      -- Pick `uMod ∈ {rMod, -rMod}` so `(X0 : ZMod w) * uMod + ... ≠ 0`:
      let B_plus : ZMod w :=
        (X0 : ZMod w) * rMod + (m : ZMod w) * (Y0 : ZMod w) * 1 - (UD : ZMod w) * (Z0 : ZMod w)
      let B_minus : ZMod w :=
        (X0 : ZMod w) * (-rMod) + (m : ZMod w) * (Y0 : ZMod w) * 1 - (UD : ZMod w) * (Z0 : ZMod w)
      obtain ⟨uMod, huMod_sq, huMod_B⟩ :
          ∃ uMod : ZMod w, uMod ^ 2 = ((UD : ℤ) : ZMod w) ∧
            (X0 : ZMod w) * uMod + (m : ZMod w) * (Y0 : ZMod w) * 1 -
              (UD : ZMod w) * (Z0 : ZMod w) ≠ 0 := by
        by_cases hBp : B_plus ≠ 0
        · exact ⟨rMod, by rw [sq, ← hrMod], hBp⟩
        · have hBp0 : B_plus = 0 := not_not.mp hBp
          refine ⟨-rMod, by rw [neg_sq, sq, ← hrMod], ?_⟩
          intro hBm0
          have hdiff : 2 * (X0 : ZMod w) * rMod = 0 := by
            dsimp [B_plus, B_minus] at hBp0 hBm0
            linear_combination hBp0 - hBm0
          have htwo_ne : (2 : ZMod w) ≠ 0 := zmod_natCast_ne_zero_of_lt 2 (by omega) hwgt2
          have hX0_ne : (X0 : ZMod w) ≠ 0 := fun hz =>
            hnot_w_X0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
          exact mul_ne_zero (mul_ne_zero htwo_ne hX0_ne) hr_ne0 hdiff
      refine ⟨uMod.val, 1, uMod.val_lt, hwp.one_lt, zero_lt_one, ?_, ?_⟩
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
        have hm0 : (m : ZMod w) = 0 := (ZMod.natCast_eq_zero_iff m w).mpr hw_m
        push_cast
        rw [ZMod.natCast_zmod_val uMod, hm0, huMod_sq]
        push_cast
        ring
      · intro hdvd
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
        push_cast at hz
        rw [ZMod.natCast_zmod_val uMod] at hz
        exact huMod_B (by simpa using hz)
    · -- Branch (b): `¬ (w ∣ m)`, `UD = 5`, `w ≠ 5`!
      have hconic0 : (w : ℤ) ∣ (X0 ^ 2 + (m : ℤ) * Y0 ^ 2 - 5 * Z0 ^ 2) := by
        have h0 : X0 ^ 2 + (m : ℤ) * Y0 ^ 2 - 5 * Z0 ^ 2 = 0 := by
          simpa using sub_eq_zero.mpr heq0
        rw [h0]; exact dvd_zero _
      exact exists_conic_point_zmod_avoiding_line hwp hwne2 hwne5 hnot_w_m hw3 hconic0
        (hprim w hwp)
  -- Combine `(uTwo, 2, 1) mod 64` and `(uw, vw, 1) mod w` via `Nat.chineseRemainder`!
  have hcop64 : Nat.Coprime 64 w := by
    have hcop2 : Nat.Coprime 2 w :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h2w =>
        hwne2 ((Nat.dvd_prime hwp).mp h2w |>.resolve_left (by decide)).symm
    simpa using hcop2.pow_left 6
  let crtU := Nat.chineseRemainder hcop64 uTwo uw
  let crtV := Nat.chineseRemainder hcop64 2 vw
  let u : ℤ := (crtU.val : ℤ)
  let v : ℤ := (crtV.val : ℤ)
  let t : ℤ := 1
  let B0 : ℤ := X0 * u + (m : ℤ) * Y0 * v - (UD : ℤ) * Z0 * t
  let QR : ℤ := u ^ 2 + (m : ℤ) * v ^ 2 - (UD : ℤ) * t ^ 2
  let X' : ℤ := 2 * B0 * u - QR * X0
  let Y' : ℤ := 2 * B0 * v - QR * Y0
  let Z' : ℤ := 2 * B0 * t - QR * Z0
  have hu64 : u % 64 = (uTwo : ℤ) := by
    have h1 : crtU.val % 64 = uTwo % 64 := crtU.property.1
    rw [Nat.mod_eq_of_lt huTwo_lt] at h1
    dsimp [u]
    exact_mod_cast h1
  have hv64 : v % 64 = 2 := by
    have h1 : crtV.val % 64 = 2 % 64 := crtV.property.1
    dsimp [v]; omega
  have ht64 : t % 64 = 1 := rfl
  obtain ⟨hZ'ne, numTwo, denTwo, hnum_odd, hden_odd, hdiv2⟩ :=
    hTwo_prop u v t hu64 hv64 ht64
  have hQ_ident : X' ^ 2 + (m : ℤ) * Y' ^ 2 - (UD : ℤ) * Z' ^ 2 =
      QR ^ 2 * (X0 ^ 2 + (m : ℤ) * Y0 ^ 2 - (UD : ℤ) * Z0 ^ 2) := by
    dsimp [X', Y', Z', B0, QR]
    ring
  have heq' : X' ^ 2 + (m : ℤ) * Y' ^ 2 = (UD : ℤ) * Z' ^ 2 := by
    have h0 : X0 ^ 2 + (m : ℤ) * Y0 ^ 2 - (UD : ℤ) * Z0 ^ 2 = 0 := sub_eq_zero.mpr heq0
    rw [h0, mul_zero] at hQ_ident
    linarith
  -- Check `w ∤ Y'` and `w ∤ Z'`:
  have hu_w : (w : ℤ) ∣ (u - (uw : ℤ)) := by
    have h1 : crtU.val % w = uw % w := crtU.property.2
    rw [Nat.mod_eq_of_lt huw_lt] at h1
    have hZ : u % (w : ℤ) = (uw : ℤ) % (w : ℤ) := by
      have huw_mod : (uw : ℤ) % (w : ℤ) = (uw : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast huw_lt)
      dsimp [u]
      rw [huw_mod, ← Int.natCast_emod]
      exact_mod_cast h1
    exact Int.ModEq.dvd (Int.ModEq.symm hZ)
  have hv_w : (w : ℤ) ∣ (v - (vw : ℤ)) := by
    have h1 : crtV.val % w = vw % w := crtV.property.2
    rw [Nat.mod_eq_of_lt hvw_lt] at h1
    have hZ : v % (w : ℤ) = (vw : ℤ) % (w : ℤ) := by
      have hvw_mod : (vw : ℤ) % (w : ℤ) = (vw : ℤ) :=
        Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hvw_lt)
      dsimp [v]
      rw [hvw_mod, ← Int.natCast_emod]
      exact_mod_cast h1
    exact Int.ModEq.dvd (Int.ModEq.symm hZ)
  have hw_QR : (w : ℤ) ∣ QR := by
    have hid :
        QR = ((uw : ℤ) ^ 2 + (m : ℤ) * (vw : ℤ) ^ 2 - (UD : ℤ)) +
          (u - (uw : ℤ)) * (u + (uw : ℤ)) +
          (m : ℤ) * (v - (vw : ℤ)) * (v + (vw : ℤ)) := by
      dsimp [QR, t]; ring
    rw [hid]
    exact dvd_add
      (dvd_add hw_conic (dvd_mul_of_dvd_left hu_w _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv_w _) _)
  have hnot_w_B0 : ¬ ((w : ℤ) ∣ B0) := by
    intro hwB
    apply hw_B0
    have hid :
        X0 * (uw : ℤ) + (m : ℤ) * Y0 * (vw : ℤ) - (UD : ℤ) * Z0 =
          B0 - X0 * (u - (uw : ℤ)) - (m : ℤ) * Y0 * (v - (vw : ℤ)) := by
      dsimp [B0, t]; ring
    rw [hid]
    exact dvd_sub
      (dvd_sub hwB (dvd_mul_of_dvd_right hu_w X0))
      (dvd_mul_of_dvd_right hv_w ((m : ℤ) * Y0))
  have hnot_w_two : ¬ ((w : ℤ) ∣ (2 : ℤ)) := by
    intro hdvd
    have hnat : w ∣ 2 := Int.ofNat_dvd.mp hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hnat with hw1 | hw2
    · exact hwp.ne_one hw1
    · exact hwne2 hw2
  have hnot_w_v : ¬ ((w : ℤ) ∣ v) := by
    intro hwv
    have hvw_dvd : (w : ℤ) ∣ (vw : ℤ) := by
      have : (vw : ℤ) = v - (v - (vw : ℤ)) := by ring
      rw [this]; exact dvd_sub hwv hv_w
    have := Nat.le_of_dvd hvw_pos (Int.ofNat_dvd.mp hvw_dvd)
    omega
  have hnot_w_Y' : ¬ ((w : ℤ) ∣ Y') := by
    intro hwY'
    have hw_2B0v : (w : ℤ) ∣ (2 * B0 * v) := by
      have : 2 * B0 * v = Y' + QR * Y0 := by dsimp [Y']; ring
      rw [this]; exact dvd_add hwY' (dvd_mul_of_dvd_left hw_QR Y0)
    rcases int_prime_dvd_mul hwp hw_2B0v with hw_2B0 | hw_v
    · rcases int_prime_dvd_mul hwp hw_2B0 with hw2 | hwB
      · exact hnot_w_two hw2
      · exact hnot_w_B0 hwB
    · exact hnot_w_v hw_v
  have hnot_w_Z' : ¬ ((w : ℤ) ∣ Z') := by
    intro hwZ'
    have hw_2B0 : (w : ℤ) ∣ (2 * B0) := by
      have : 2 * B0 = Z' + QR * Z0 := by dsimp [Z', t]; ring
      rw [this]; exact dvd_add hwZ' (dvd_mul_of_dvd_left hw_QR Z0)
    rcases int_prime_dvd_mul hwp hw_2B0 with hw2 | hwB
    · exact hnot_w_two hw2
    · exact hnot_w_B0 hwB
  exact ⟨X', Y', Z', hZ'ne, heq', hnot_w_Y', hnot_w_Z', numTwo, denTwo, hnum_odd, hden_odd, hdiv2⟩


/-- Shared parameter-`s` extraction from a `{2, w}`-approximated conic point `(X', Y', Z')` on
`X'^2 + m * Y'^2 = UD * Z'^2`: setting `s = (rD * X' - Z') / (2 * Z')` yields
`dehomogB DL s = -m * rB^2` with `rB ≠ 0`, `2`-adic unit representation, and exact `w`-adic unit
factorization. -/
lemma dehomogB_from_conic_point {DL rD : ℚ} {UD m w : ℕ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hmodd : Odd m)
    (hDL_eq : DL = rD ^ 2 * (UD : ℚ))
    {urTwo vrTwo urW vrW : ℤ}
    (hur2 : ¬ ((2 : ℤ) ∣ urTwo)) (hvr2 : ¬ ((2 : ℤ) ∣ vrTwo))
    (hrD_two : rD = (urTwo : ℚ) / (vrTwo : ℚ))
    (hurw : ¬ ((w : ℤ) ∣ urW)) (hvrw : ¬ ((w : ℤ) ∣ vrW))
    (hrD_w : rD = (urW : ℚ) / (vrW : ℚ))
    {X' Y' Z' numTwo denTwo : ℤ}
    (hZ' : Z' ≠ 0)
    (hconic : X' ^ 2 + (m : ℤ) * Y' ^ 2 = (UD : ℤ) * Z' ^ 2)
    (hnot_w_Y : ¬ ((w : ℤ) ∣ Y')) (hnot_w_Z : ¬ ((w : ℤ) ∣ Z'))
    (hnum2 : ¬ ((2 : ℤ) ∣ numTwo)) (hden2 : ¬ ((2 : ℤ) ∣ denTwo))
    (hdiv2 : (Y' : ℚ) / (2 * (Z' : ℚ)) = (numTwo : ℚ) / (denTwo : ℚ)) :
    ∃ (s rB : ℚ) (ubTwo vbTwo yUnitW zUnitW : ℤ),
      rB ≠ 0 ∧
      dehomogB DL s = -(m : ℚ) * rB ^ 2 ∧
      2 * dehomogB DL s = (-2 * (m : ℚ)) * rB ^ 2 ∧
      ¬ ((2 : ℤ) ∣ ubTwo) ∧ ¬ ((2 : ℤ) ∣ vbTwo) ∧
      dehomogB DL s = (ubTwo : ℚ) / (vbTwo : ℚ) ∧
      ¬ ((w : ℤ) ∣ yUnitW) ∧ ¬ ((w : ℤ) ∣ zUnitW) ∧
      rB = (yUnitW : ℚ) / (zUnitW : ℚ) := by
  have hZq : (Z' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZ'
  have h2Zq : (2 * (Z' : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) hZq
  have hY'ne : Y' ≠ 0 := fun h0 => hnot_w_Y (h0 ▸ dvd_zero (w : ℤ))
  have hrD_ne : rD ≠ 0 := by
    rw [hrD_two]
    exact div_ne_zero
      (Int.cast_ne_zero.mpr fun h0 => hur2 (h0 ▸ dvd_zero 2))
      (Int.cast_ne_zero.mpr fun h0 => hvr2 (h0 ▸ dvd_zero 2))
  let s : ℚ := (rD * (X' : ℚ) - (Z' : ℚ)) / (2 * (Z' : ℚ))
  let rB : ℚ := rD * ((Y' : ℚ) / (2 * (Z' : ℚ)))
  have hrB_ne : rB ≠ 0 :=
    mul_ne_zero hrD_ne (div_ne_zero (Int.cast_ne_zero.mpr hY'ne) h2Zq)
  have h2s1 : 2 * s + 1 = rD * (X' : ℚ) / (Z' : ℚ) := by
    dsimp [s]
    apply mul_right_cancel₀ h2Zq
    have h1 : (2 * ((rD * (X' : ℚ) - (Z' : ℚ)) / (2 * (Z' : ℚ))) + 1) * (2 * (Z' : ℚ)) =
        2 * (((rD * (X' : ℚ) - (Z' : ℚ)) / (2 * (Z' : ℚ))) * (2 * (Z' : ℚ))) + 2 * (Z' : ℚ) := by
      ring
    rw [h1, div_mul_cancel₀ _ h2Zq]
    have h2 : rD * (X' : ℚ) / (Z' : ℚ) * (2 * (Z' : ℚ)) =
        2 * (rD * (X' : ℚ) / (Z' : ℚ) * (Z' : ℚ)) := by ring
    rw [h2, div_mul_cancel₀ _ hZq]
    ring
  have hb_eq : dehomogB DL s = -(m : ℚ) * rB ^ 2 := by
    have hdeh : dehomogB DL s = ((2 * s + 1) ^ 2 - DL) / 4 := by
      unfold dehomogB; ring
    rw [hdeh, h2s1, hDL_eq]
    dsimp [rB]
    have hconic_q : (X' : ℚ) ^ 2 - (UD : ℚ) * (Z' : ℚ) ^ 2 = -(m : ℚ) * (Y' : ℚ) ^ 2 := by
      have hZ : X' ^ 2 - (UD : ℤ) * Z' ^ 2 = -(m : ℤ) * Y' ^ 2 := by linarith
      exact_mod_cast hZ
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (4 : ℚ) ≠ 0) (pow_ne_zero 2 hZq))
    have hlhs :
        ((rD * (X' : ℚ) / (Z' : ℚ)) ^ 2 - rD ^ 2 * (UD : ℚ)) / 4 * (4 * (Z' : ℚ) ^ 2) =
          rD ^ 2 * ((X' : ℚ) ^ 2 - (UD : ℚ) * (Z' : ℚ) ^ 2) := by
      have hstep :
          ((rD * (X' : ℚ) / (Z' : ℚ)) ^ 2 - rD ^ 2 * (UD : ℚ)) * (Z' : ℚ) ^ 2 =
            rD ^ 2 * ((X' : ℚ) ^ 2 - (UD : ℚ) * (Z' : ℚ) ^ 2) := by
        rw [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hZq)]
        ring
      calc ((rD * (X' : ℚ) / (Z' : ℚ)) ^ 2 - rD ^ 2 * (UD : ℚ)) / 4 * (4 * (Z' : ℚ) ^ 2)
          = (((rD * (X' : ℚ) / (Z' : ℚ)) ^ 2 - rD ^ 2 * (UD : ℚ)) / 4 * 4) * (Z' : ℚ) ^ 2 := by
            ring
        _ = ((rD * (X' : ℚ) / (Z' : ℚ)) ^ 2 - rD ^ 2 * (UD : ℚ)) * (Z' : ℚ) ^ 2 := by
            rw [div_mul_cancel₀ _ (by norm_num)]
        _ = rD ^ 2 * ((X' : ℚ) ^ 2 - (UD : ℚ) * (Z' : ℚ) ^ 2) := hstep
    have hrhs :
        -(m : ℚ) * (rD * ((Y' : ℚ) / (2 * (Z' : ℚ)))) ^ 2 * (4 * (Z' : ℚ) ^ 2) =
          rD ^ 2 * (-(m : ℚ) * (Y' : ℚ) ^ 2) := by
      rw [mul_pow, div_pow]
      have h4Z : (2 * (Z' : ℚ)) ^ 2 = 4 * (Z' : ℚ) ^ 2 := by ring
      rw [h4Z]
      calc -(m : ℚ) * (rD ^ 2 * ((Y' : ℚ) ^ 2 / (4 * (Z' : ℚ) ^ 2))) * (4 * (Z' : ℚ) ^ 2)
          = -(m : ℚ) * rD ^ 2 * (((Y' : ℚ) ^ 2 / (4 * (Z' : ℚ) ^ 2)) * (4 * (Z' : ℚ) ^ 2)) := by
            ring
        _ = -(m : ℚ) * rD ^ 2 * (Y' : ℚ) ^ 2 := by
            rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hZq))]
        _ = rD ^ 2 * (-(m : ℚ) * (Y' : ℚ) ^ 2) := by ring
    rw [hlhs, hrhs, hconic_q]
  have h2b_eq : 2 * dehomogB DL s = (-2 * (m : ℚ)) * rB ^ 2 := by
    rw [hb_eq]; ring
  let ubTwo : ℤ := -(m : ℤ) * (urTwo * numTwo) ^ 2
  let vbTwo : ℤ := (vrTwo * denTwo) ^ 2
  have hub2_odd : ¬ ((2 : ℤ) ∣ ubTwo) := by
    intro hdvd
    have hm_odd : ¬ ((2 : ℤ) ∣ (m : ℤ)) := by
      rcases hmodd with ⟨km, rfl⟩; omega
    rcases int_prime_dvd_mul Nat.prime_two (by simpa [ubTwo, neg_mul] using dvd_neg.mpr hdvd) with
      hm2 | hsq2
    · exact hm_odd hm2
    · have hp1 := (int_prime_dvd_mul Nat.prime_two (by simpa [sq] using hsq2)).elim id id
      rcases int_prime_dvd_mul Nat.prime_two hp1 with h1 | h2
      · exact hur2 h1
      · exact hnum2 h2
  have hvb2_odd : ¬ ((2 : ℤ) ∣ vbTwo) := by
    intro hdvd
    have hp1 := (int_prime_dvd_mul Nat.prime_two (by simpa [vbTwo, sq] using hdvd)).elim id id
    rcases int_prime_dvd_mul Nat.prime_two hp1 with h1 | h2
    · exact hvr2 h1
    · exact hden2 h2
  have hb_two : dehomogB DL s = (ubTwo : ℚ) / (vbTwo : ℚ) := by
    rw [hb_eq]
    dsimp [rB, ubTwo, vbTwo]
    rw [hrD_two, hdiv2, div_mul_div_comm, div_pow]
    push_cast
    ring
  let yUnitW : ℤ := urW * Y'
  let zUnitW : ℤ := 2 * vrW * Z'
  have hyW : ¬ ((w : ℤ) ∣ yUnitW) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp hdvd with h1 | h2
    · exact hurw h1
    · exact hnot_w_Y h2
  have hzW : ¬ ((w : ℤ) ∣ zUnitW) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp hdvd with h12 | h3
    · rcases int_prime_dvd_mul hwp h12 with h2 | hvr
      · have hnat : w ∣ 2 := Int.ofNat_dvd.mp h2
        rcases (Nat.dvd_prime Nat.prime_two).mp hnat with hw1 | hw2
        · exact hwp.ne_one hw1
        · exact hwne2 hw2
      · exact hvrw hvr
    · exact hnot_w_Z h3
  have hrB_w : rB = (yUnitW : ℚ) / (zUnitW : ℚ) := by
    dsimp [rB, yUnitW, zUnitW]
    rw [hrD_w, div_mul_div_comm]
    push_cast
    ring
  exact ⟨s, rB, ubTwo, vbTwo, yUnitW, zUnitW, hrB_ne, hb_eq, h2b_eq,
    hub2_odd, hvb2_odd, hb_two, hyW, hzW, hrB_w⟩

/-- If `r^2 * U = num / den` where `p` is prime and `p` divides none of `U, num, den`, then `r` is
a `p`-adic unit (`p ∤ r.num` and `p ∤ r.den`). -/
lemma unit_at_prime_of_sq_mul_unit_frac {p U : ℕ} (hp : p.Prime)
    (hnotU : ¬ (p ∣ U)) {r : ℚ} {num den : ℤ}
    (hnot_num : ¬ ((p : ℤ) ∣ num)) (hnot_den : ¬ ((p : ℤ) ∣ den)) (hden_ne : den ≠ 0)
    (heq : r ^ 2 * (U : ℚ) = (num : ℚ) / (den : ℚ)) :
    ¬ ((p : ℤ) ∣ r.num) ∧ ¬ ((p : ℤ) ∣ (r.den : ℤ)) := by
  have hrden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hdenq_ne : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_ne
  have hcross : r.num ^ 2 * (U : ℤ) * den = num * (r.den : ℤ) ^ 2 := by
    have hrat :
        ((r.num ^ 2 * (U : ℤ) * den : ℤ) : ℚ) = ((num * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr_eq, div_pow, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 2 hrden_ne) hdenq_ne] at heq
      push_cast
      linarith
    exact_mod_cast hrat
  have hnot_both : ¬ ((p : ℤ) ∣ r.num ∧ (p : ℤ) ∣ (r.den : ℤ)) := by
    rintro ⟨h1, h2⟩
    have hn1 : p ∣ r.num.natAbs := Int.ofNat_dvd_left.mp h1
    have hn2 : p ∣ r.den := Int.ofNat_dvd.mp h2
    have hpg : p ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hn1 hn2
    rw [r.reduced] at hpg
    exact hp.not_dvd_one hpg
  refine ⟨?_, ?_⟩
  · intro hp_rnum
    have hp_rhs : (p : ℤ) ∣ (num * (r.den : ℤ) ^ 2) := by
      rw [← hcross]
      rcases hp_rnum with ⟨k, hk⟩
      exact ⟨k * r.num * (U : ℤ) * den, by rw [hk]; ring⟩
    rcases int_prime_dvd_mul hp hp_rhs with hpn | hp_dsq
    · exact hnot_num hpn
    · have hp_rden := (int_prime_dvd_mul hp (by simpa [sq] using hp_dsq)).elim id id
      exact hnot_both ⟨hp_rnum, hp_rden⟩
  · intro hp_rden
    have hp_lhs : (p : ℤ) ∣ ((r.num ^ 2 * (U : ℤ)) * den) := by
      rw [hcross]
      rcases hp_rden with ⟨k, hk⟩
      exact ⟨num * k * (r.den : ℤ), by rw [hk]; ring⟩
    rcases int_prime_dvd_mul hp hp_lhs with hp_ru | hpd
    · rcases int_prime_dvd_mul hp hp_ru with hp_rsq | hpU
      · have hp_rnum := (int_prime_dvd_mul hp (by simpa [sq] using hp_rsq)).elim id id
        exact hnot_both ⟨hp_rnum, hp_rden⟩
      · exact hnotU (Int.ofNat_dvd.mp hpU)
    · exact hnot_den hpd

/-- Case I parameter `s` construction (`w ∤ UA`, `legendreSym w UA = -1`, `UD ∈ {5, 29}`,
`Nat.Coprime UA UD`, `w ∤ UD`, `legendreSym w UD = 1`): chooses an odd prime `ℓ > UA + UD + w`
and `s ∈ ℚ` such that `b = dehomogB UD s` is an odd `2`-adic unit, has exact `w`-adic valuation `1`,
satisfies `2 * b = (-2 * w * ℓ) * rB^2` with `(-2 * w * ℓ) ≡ 1 (mod UA)` and
`legendreSym ℓ UA = 1`, and makes `IsLocallyRamifiedOdd w A (2 * b)` hold. -/
theorem exists_param_s_case_first {w UA UD : ℕ} {A rA : ℚ} {εSign : ℤ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hε : εSign = 1 ∨ εSign = -1)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5)
    (hUD_pos : 0 < UD) (hUD_sq : Squarefree UD) (hUD8 : UD % 8 = 5)
    (hcop_AD : Nat.Coprime UA UD)
    (hnot_w_UA : ¬ (w ∣ UA)) (hleg_w_UA : @legendreSym w ⟨hwp⟩ (UA : ℤ) = -1)
    (hnot_w_UD : ¬ (w ∣ UD)) (hleg_w_UD : @legendreSym w ⟨hwp⟩ (UD : ℤ) = 1)
    (hrA_ne : rA ≠ 0) (hA_eq : A = rA ^ 2 * (UA : ℚ)) :
    ∃ (ℓ : ℕ) (hℓp : ℓ.Prime) (s rB : ℚ) (ubTwo vbTwo ubW vbW : ℤ),
      UA + UD + w < ℓ ∧
      rB ≠ 0 ∧
      (UA : ℤ) ∣ (2 * εSign * (w : ℤ) * (ℓ : ℤ) - 1) ∧
      @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1 ∧
      2 * dehomogB (UD : ℚ) s = (-2 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2 ∧
      ¬ ((2 : ℤ) ∣ ubTwo) ∧ ¬ ((2 : ℤ) ∣ vbTwo) ∧
      dehomogB (UD : ℚ) s = (ubTwo : ℚ) / (vbTwo : ℚ) ∧
      ¬ ((w : ℤ) ∣ ubW) ∧ ¬ ((w : ℤ) ∣ vbW) ∧
      dehomogB (UD : ℚ) s = (w : ℚ) * ((ubW : ℚ) / (vbW : ℚ)) ∧
      IsLocallyRamifiedOdd w A (2 * dehomogB (UD : ℚ) s) := by
  have hUA_odd : Odd UA := by rw [Nat.odd_iff]; omega
  have hUD_odd : Odd UD := by rw [Nat.odd_iff]; omega
  have hw_odd : Odd w := by
    rcases hwp.eq_two_or_odd with hw2 | hwo
    · exact absurd hw2 hwne2
    · rw [Nat.odd_iff]; exact hwo
  -- Modular residues for `ℓ` mod `UA` (`2 * εSign * w * ℓ ≡ 1`) and mod `UD` (`-w * ℓ ≡ 1`):
  have hcop_2w_UA : IsCoprime (2 * εSign * (w : ℤ)) (UA : ℤ) := by
    have hc2 : Nat.Coprime 2 UA := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hcw : Nat.Coprime w UA := hwp.coprime_iff_not_dvd.mpr hnot_w_UA
    have hc2w : IsCoprime ((2 * w : ℕ) : ℤ) (UA : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hc2.mul_left hcw)
    push_cast at hc2w
    rcases hε with rfl | rfl
    · simpa using hc2w
    · simpa [neg_mul] using hc2w.neg_left
  obtain ⟨rUA, _, hrUA_cop, hrUA_cong⟩ :=
    exists_nat_residue_mul_cong hUA_pos hcop_2w_UA isCoprime_one_left
  have hcop_w_UD : IsCoprime (-(w : ℤ)) (UD : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hwp.coprime_iff_not_dvd.mpr hnot_w_UD)).neg_left
  obtain ⟨rUD, _, hrUD_cop, hrUD_cong⟩ :=
    exists_nat_residue_mul_cong hUD_pos hcop_w_UD isCoprime_one_left
  let crt := Nat.chineseRemainder hcop_AD rUA rUD
  have hcrt_copA : Nat.Coprime crt.val UA := by
    have hm : crt.val % UA = rUA % UA := crt.property.1
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hrUA_cop.symm
  have hcrt_copD : Nat.Coprime crt.val UD := by
    have hm : crt.val % UD = rUD % UD := crt.property.2
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]
    exact hrUD_cop.symm
  obtain ⟨ℓ, hℓgt, hℓp, hℓmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (UA + UD + w) (q := UA * UD) (a := crt.val)
      (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hUA_pos hUD_pos)) (hcrt_copA.mul_right hcrt_copD)
  have hℓ_odd : Odd ℓ := by
    rcases hℓp.eq_two_or_odd with h2 | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have hUA_cong_ℓ : (UA : ℤ) ∣ (2 * εSign * (w : ℤ) * (ℓ : ℤ) - 1) :=
    hrUA_cong ℓ ((hℓmod.of_dvd ⟨UD, rfl⟩).trans crt.property.1)
  have hUD_cong_ℓ : (UD : ℤ) ∣ (-(w : ℤ) * (ℓ : ℤ) - 1) :=
    hrUD_cong ℓ ((hℓmod.of_dvd ⟨UA, by ring⟩).trans crt.property.2)
  have hcop_UA_wℓ : Nat.Coprime UA (w * ℓ) :=
    (hwp.coprime_iff_not_dvd.mpr hnot_w_UA).symm.mul_right
      (hℓp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hUA_pos hd; omega).symm
  have hcop_UD_wℓ : Nat.Coprime UD (w * ℓ) :=
    (hwp.coprime_iff_not_dvd.mpr hnot_w_UD).symm.mul_right
      (hℓp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hUD_pos hd; omega).symm
  -- Deduce `legendreSym ℓ UA = 1` from `jacobi_product_five_mod_eight_eq_neg_one`:
  have hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : Fact w.Prime := ⟨hwp⟩
    have hjprod := jacobi_product_five_mod_eight_eq_neg_one
      (d := 1) (a := UA) (b := w * ℓ) (ε := εSign)
      odd_one hUA_odd (hw_odd.mul hℓ_odd) hcop_UA_wℓ (Nat.coprime_one_right UA)
      (Nat.coprime_one_right (w * ℓ)) (by simpa using hUA8) hε
    simp only [Nat.cast_one] at hjprod
    have hj1 : J(2 * εSign * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ) | UA) = 1 := by
      have hc : (2 * εSign * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ)) ≡ 1 [ZMOD (UA : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have : 1 - (2 * εSign * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ)) =
            -((2 * εSign * (w : ℤ) * (ℓ : ℤ) - 1)) := by push_cast; ring
        rw [this]; exact dvd_neg.mpr hUA_cong_ℓ
      rw [jacobiSym.mod_left' hc, jacobiSym.one_left]
    have hj3 : J(-(2 * εSign * (UA : ℤ) * ((w * ℓ : ℕ) : ℤ)) | 1) = 1 :=
      jacobiSym.one_right _
    rw [hj1, hj3, one_mul, mul_one, one_mul] at hjprod
    rw [jacobiSym.mul_right' (UA : ℤ) hwp.ne_zero hℓp.ne_zero,
      ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      hleg_w_UA] at hjprod
    linarith
  -- Deduce `legendreSym ℓ UD = 1` from `UD % 4 = 1` quadratic reciprocity:
  have hleg_ℓ_UD : @legendreSym ℓ ⟨hℓp⟩ (UD : ℤ) = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : Fact w.Prime := ⟨hwp⟩
    have hUD4 : UD % 4 = 1 := by omega
    have hj_wℓ : J((UD : ℤ) | w * ℓ) = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hUD4 (hw_odd.mul hℓ_odd)]
      have hc : ((w * ℓ : ℕ) : ℤ) ≡ -1 [ZMOD (UD : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have : -1 - ((w * ℓ : ℕ) : ℤ) = (-(w : ℤ) * (ℓ : ℤ) - 1) := by push_cast; ring
        rw [this]; exact hUD_cong_ℓ
      rw [jacobiSym.mod_left' hc, jacobiSym.at_neg_one hUD_odd,
        ZMod.χ₄_nat_mod_four UD, hUD4]
      decide
    rw [jacobiSym.mul_right' (UD : ℤ) hwp.ne_zero hℓp.ne_zero,
      ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      hleg_w_UD, one_mul] at hj_wℓ
    exact hj_wℓ
  -- Solve `X1^2 + (w * ℓ) * Y1^2 = UD * Z1^2` via `legendre_ternary_isotropic`!
  have hwℓ_sq : Squarefree (w * ℓ) :=
    (Nat.squarefree_mul (hwp.coprime_iff_not_dvd.mpr fun hd => by
      rcases (Nat.dvd_prime hℓp).mp hd with hw1 | hwℓ
      · exact hwp.ne_one hw1
      · omega)).mpr ⟨prime_squarefree hwp, prime_squarefree hℓp⟩
  obtain ⟨uB_conic, huB_conic⟩ :
      ∃ uB_conic : ℤ, ((w * ℓ : ℕ) : ℤ) ∣ (uB_conic ^ 2 - (UD : ℤ) * 1) := by
    apply exists_sq_sub_dvd_of_squarefree_primes hwℓ_sq ((UD : ℤ) * 1)
    intro p hpp hp_dvd
    have hp_cases : p = w ∨ p = ℓ := by
      rcases hpp.dvd_mul.mp hp_dvd with hpw | hpℓ
      · exact Or.inl ((Nat.dvd_prime hwp).mp hpw |>.resolve_left hpp.ne_one)
      · exact Or.inr ((Nat.dvd_prime hℓp).mp hpℓ |>.resolve_left hpp.ne_one)
    rcases hp_cases with hpeq | hpeq
    · rw [hpeq]
      have : Fact w.Prime := ⟨hwp⟩
      have hne0 : ((UD : ℤ) : ZMod w) ≠ 0 := fun hz =>
        hnot_w_UD (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz))
      rcases (legendreSym.eq_one_iff w hne0).mp hleg_w_UD with ⟨z, hz⟩
      refine ⟨(z.val : ℤ), ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
      push_cast at hz ⊢; rw [ZMod.natCast_zmod_val z, sq, ← hz]; ring
    · rw [hpeq]
      have : Fact ℓ.Prime := ⟨hℓp⟩
      have hne0 : ((UD : ℤ) : ZMod ℓ) ≠ 0 := fun hz => by
        have hd := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hz)
        have := Nat.le_of_dvd hUD_pos hd; omega
      rcases (legendreSym.eq_one_iff ℓ hne0).mp hleg_ℓ_UD with ⟨z, hz⟩
      refine ⟨(z.val : ℤ), ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
      push_cast at hz ⊢; rw [ZMod.natCast_zmod_val z, sq, ← hz]; ring
  have huD_conic : (UD : ℤ) ∣ ((1 : ℤ) ^ 2 + 1 * ((w * ℓ : ℕ) : ℤ)) := by
    have : (1 : ℤ) ^ 2 + 1 * ((w * ℓ : ℕ) : ℤ) = -(-(w : ℤ) * (ℓ : ℤ) - 1) := by push_cast; ring
    rw [this]; exact dvd_neg.mpr hUD_cong_ℓ
  obtain ⟨X1, Y1, Z1, hZ1, heq1⟩ :=
    legendre_ternary_isotropic zero_lt_one (Nat.mul_pos hwp.pos hℓp.pos) hUD_pos
      squarefree_one hwℓ_sq hUD_sq
      (Nat.coprime_one_left (w * ℓ)) (Nat.coprime_one_left UD) hcop_UD_wℓ.symm
      (uA := 0) (uB := uB_conic) (uD := 1) (one_dvd _) huB_conic huD_conic
  -- Apply `{2, w}` stereographic weak approximation!
  have hnot_wsq_wℓ : ¬ ((w : ℤ) ^ 2 ∣ ((w * ℓ : ℕ) : ℤ)) := by
    intro hsq
    have hnat : w * w ∣ w * ℓ := Int.ofNat_dvd.mp (by simpa [sq] using hsq)
    have hw_ℓ : w ∣ ℓ := (Nat.mul_dvd_mul_iff_left hwp.pos).mp hnat
    rcases (Nat.dvd_prime hℓp).mp hw_ℓ with hw1 | hwℓ_eq
    · exact hwp.ne_one hw1
    · omega
  obtain ⟨X', Y', Z', hZ', heq', hnot_w_Y', hnot_w_Z', numTwo, denTwo, hnum2, hden2, hdiv2⟩ :=
    stereographic_weak_approx_two_and_odd hUD8 (hw_odd.mul hℓ_odd) hwp hwne2 hZ1 heq1
      (Or.inl ⟨⟨ℓ, rfl⟩, hnot_wsq_wℓ, hnot_w_UD, hleg_w_UD⟩)
  have hnot_w_one : ¬ ((w : ℤ) ∣ 1) := fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd)
  obtain ⟨s, rB, ubTwo, vbTwo, yUnitW, zUnitW, hrB_ne, hb_eq, h2b_eq,
      hub2, hvb2, hb_two, hyW, hzW, hrB_w⟩ :=
    dehomogB_from_conic_point (DL := (UD : ℚ)) (rD := 1) hwp hwne2 (hw_odd.mul hℓ_odd)
      (by ring) (by norm_num) (by norm_num) (show (1 : ℚ) = (1 : ℤ) / (1 : ℤ) by norm_num)
      hnot_w_one hnot_w_one (show (1 : ℚ) = (1 : ℤ) / (1 : ℤ) by norm_num)
      hZ' heq' hnot_w_Y' hnot_w_Z' hnum2 hden2 hdiv2
  let ubW : ℤ := -(ℓ : ℤ) * yUnitW ^ 2
  let vbW : ℤ := zUnitW ^ 2
  have hubW_ndvd : ¬ ((w : ℤ) ∣ ubW) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp (by simpa [ubW, neg_mul] using dvd_neg.mpr hdvd) with h1 | h2
    · have hw_ℓ : w ∣ ℓ := Int.ofNat_dvd.mp h1
      rcases (Nat.dvd_prime hℓp).mp hw_ℓ with hw1 | hwℓ_eq
      · exact hwp.ne_one hw1
      · omega
    · exact hyW ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have hvbW_ndvd : ¬ ((w : ℤ) ∣ vbW) := fun hdvd =>
    hzW ((int_prime_dvd_mul hwp (by simpa [vbW, sq] using hdvd)).elim id id)
  have hb_w_eq : dehomogB (UD : ℚ) s = (w : ℚ) * ((ubW : ℚ) / (vbW : ℚ)) := by
    rw [hb_eq, hrB_w, div_pow]
    dsimp [ubW, vbW]
    push_cast
    ring
  have h2b_cast : 2 * dehomogB (UD : ℚ) s = (-2 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2 := by
    rw [h2b_eq]; push_cast; ring
  have hram : IsLocallyRamifiedOdd w A (2 * dehomogB (UD : ℚ) s) := by
    refine ⟨hwp, hwne2, rA, rB, (UA : ℤ), -2 * (w : ℤ) * (ℓ : ℤ), hrA_ne, hrB_ne,
      by simpa using hA_eq, by rw [h2b_cast]; push_cast; ring,
      Or.inr (Or.inl ⟨-2 * (ℓ : ℤ), fun hd => hnot_w_UA (Int.ofNat_dvd.mp hd), by ring, ?_, hleg_w_UA⟩)⟩
    intro hw_2ℓ
    rcases int_prime_dvd_mul hwp (by simpa [neg_mul] using dvd_neg.mpr hw_2ℓ) with hw2 | hwℓ
    · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hw2) with hw1 | hw2_eq
      · exact hwp.ne_one hw1
      · exact hwne2 hw2_eq
    · rcases (Nat.dvd_prime hℓp).mp (Int.ofNat_dvd.mp hwℓ) with hw1 | hwℓ_eq
      · exact hwp.ne_one hw1
      · omega
  exact ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓgt, hrB_ne, hUA_cong_ℓ, hleg_ℓ_UA,
    h2b_cast, hub2, hvb2, hb_two, hubW_ndvd, hvbW_ndvd, hb_w_eq, hram⟩

/-- Case II parameter `s` construction (`UA = w * UA'`, `¬ (5 ∣ UA)`, `UD = 5`): chooses an odd
prime `ℓ > UA + 5 + w` and `s ∈ ℚ` such that `b = dehomogB 5 s` is both an odd `2`-adic unit and a
`w`-adic unit, satisfies `2 * b = (-2 * ℓ) * rB^2` with `(-2 * ℓ) ≡ 1 (mod UA')`,
`legendreSym w (-2 * ℓ) = -1`, and `legendreSym ℓ UA = 1`, and makes
`IsLocallyRamifiedOdd w A (2 * b)` hold. -/
theorem exists_param_s_case_second {w UA : ℕ} {A rA : ℚ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hwne5 : w ≠ 5)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5)
    (hw_dvd_UA : w ∣ UA) (hnot_5_UA : ¬ (5 ∣ UA))
    (hrA_ne : rA ≠ 0) (hA_eq : A = rA ^ 2 * (UA : ℚ)) :
    ∃ (ℓ : ℕ) (hℓp : ℓ.Prime) (s rB : ℚ) (ubTwo vbTwo ubW vbW : ℤ),
      UA + 5 + w < ℓ ∧
      rB ≠ 0 ∧
      ((UA / w : ℕ) : ℤ) ∣ (-2 * (ℓ : ℤ) - 1) ∧
      @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1 ∧
      2 * dehomogB 5 s = (-2 * (ℓ : ℚ)) * rB ^ 2 ∧
      ¬ ((2 : ℤ) ∣ ubTwo) ∧ ¬ ((2 : ℤ) ∣ vbTwo) ∧
      dehomogB 5 s = (ubTwo : ℚ) / (vbTwo : ℚ) ∧
      ¬ ((w : ℤ) ∣ ubW) ∧ ¬ ((w : ℤ) ∣ vbW) ∧
      dehomogB 5 s = (ubW : ℚ) / (vbW : ℚ) ∧
      IsLocallyRamifiedOdd w A (2 * dehomogB 5 s) := by
  have hUA_odd : Odd UA := by rw [Nat.odd_iff]; omega
  have hw_odd : Odd w := by
    rcases hwp.eq_two_or_odd with hw2 | hwo
    · exact absurd hw2 hwne2
    · rw [Nat.odd_iff]; exact hwo
  let UAp : ℕ := UA / w
  have hw_UAp : w * UAp = UA := Nat.mul_div_cancel' hw_dvd_UA
  have hUAp_pos : 0 < UAp := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hw_UAp; omega
  have hUAp_sq : Squarefree UAp := hUA_sq.squarefree_of_dvd ⟨w, by rw [mul_comm, hw_UAp]⟩
  have hnot_w_UAp : ¬ (w ∣ UAp) := by
    rintro ⟨t, ht⟩
    have hmul : (w * w) ∣ UA := ⟨t, by rw [← hw_UAp, ht]; ring⟩
    exact hwp.ne_one (Nat.isUnit_iff.mp (hUA_sq w hmul))
  have hcop_w_UAp : Nat.Coprime w UAp := hwp.coprime_iff_not_dvd.mpr hnot_w_UAp
  have hnot_5_UAp : ¬ (5 ∣ UAp) := fun hd => hnot_5_UA (dvd_trans hd ⟨w, by rw [mul_comm, hw_UAp]⟩)
  have hcop_5_w : Nat.Coprime 5 w :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr fun hd =>
      hwne5 ((Nat.dvd_prime hwp).mp hd |>.resolve_left (by decide)).symm
  have hcop_5_UAp : Nat.Coprime 5 UAp :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hnot_5_UAp
  -- Quadratic non-residue `gw` mod `w`, and residues mod `w`, `UAp`, `5`:
  obtain ⟨gw, _, _, hgw_cop, hgw_leg⟩ := exists_nonresidue_nat hwp hwne2
  have hcop_m2_w : IsCoprime (-2 : ℤ) (w : ℤ) := by
    have hc : Nat.Coprime 2 w := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
      hwne2 ((Nat.dvd_prime hwp).mp hd |>.resolve_left (by decide)).symm
    exact (Nat.isCoprime_iff_coprime.mpr hc).neg_left
  obtain ⟨rw_res, _, hrw_cop, hrw_cong⟩ :=
    exists_nat_residue_mul_cong hwp.pos hcop_m2_w hgw_cop
  have hUAp_odd : Odd UAp := odd_of_dvd_odd hUA_odd ⟨w, by rw [mul_comm, hw_UAp]⟩
  have hcop_m2_UAp : IsCoprime (-2 : ℤ) (UAp : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hUAp_odd with ⟨k, hk⟩; omega))).neg_left
  obtain ⟨rUAp, _, hrUAp_cop, hrUAp_cong⟩ :=
    exists_nat_residue_mul_cong hUAp_pos hcop_m2_UAp isCoprime_one_left
  -- Modulo `5`: `-ℓ ≡ 1 (mod 5)`, i.e., `ℓ ≡ 4 (mod 5)`!
  let crt1 := Nat.chineseRemainder hcop_w_UAp rw_res rUAp
  have hcrt1_cop : Nat.Coprime crt1.val (w * UAp) := by
    have hc1 : Nat.Coprime crt1.val w := by
      have hm : crt1.val % w = rw_res % w := crt1.property.1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrw_cop.symm
    have hc2 : Nat.Coprime crt1.val UAp := by
      have hm : crt1.val % UAp = rUAp % UAp := crt1.property.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrUAp_cop.symm
    exact hc1.mul_right hc2
  have hcop_wUAp_5 : Nat.Coprime (w * UAp) 5 := (hcop_5_w.mul_right hcop_5_UAp).symm
  let crt := Nat.chineseRemainder hcop_wUAp_5 crt1.val 4
  have hcrt_cop : Nat.Coprime crt.val ((w * UAp) * 5) := by
    have hc1 : Nat.Coprime crt.val (w * UAp) := by
      have hm : crt.val % (w * UAp) = crt1.val % (w * UAp) := crt.property.1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hcrt1_cop.symm
    have hc2 : Nat.Coprime crt.val 5 := by
      have hm : crt.val % 5 = 4 % 5 := crt.property.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; decide
    exact hc1.mul_right hc2
  obtain ⟨ℓ, hℓgt, hℓp, hℓmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (UA + 5 + w) (q := (w * UAp) * 5) (a := crt.val)
      (by have := hwp.pos; omega) hcrt_cop
  have hℓ_odd : Odd ℓ := by
    rcases hℓp.eq_two_or_odd with h2 | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have hℓ_mod_wUAp : ℓ ≡ crt1.val [MOD w * UAp] :=
    (hℓmod.of_dvd ⟨5, rfl⟩).trans crt.property.1
  have hℓ_mod_w : (w : ℤ) ∣ (-2 * (ℓ : ℤ) - (gw : ℤ)) :=
    hrw_cong ℓ ((hℓ_mod_wUAp.of_dvd ⟨UAp, rfl⟩).trans crt1.property.1)
  have hℓ_mod_UAp : (UAp : ℤ) ∣ (-2 * (ℓ : ℤ) - 1) :=
    hrUAp_cong ℓ ((hℓ_mod_wUAp.of_dvd ⟨w, by ring⟩).trans crt1.property.2)
  have hℓ_mod_5 : ℓ % 5 = 4 := by
    have h1 : ℓ % 5 = 4 % 5 := (hℓmod.of_dvd ⟨w * UAp, by ring⟩).trans crt.property.2
    omega
  have hleg_w_m2ℓ : @legendreSym w ⟨hwp⟩ (-2 * (ℓ : ℤ)) = -1 := by
    have : Fact w.Prime := ⟨hwp⟩
    have hc : (-2 * (ℓ : ℤ)) ≡ (gw : ℤ) [ZMOD (w : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : (gw : ℤ) - (-2 * (ℓ : ℤ)) = -(-2 * (ℓ : ℤ) - (gw : ℤ)) := by ring
      rw [this]; exact dvd_neg.mpr hℓ_mod_w
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_left' hc,
      ← jacobiSym.legendreSym.to_jacobiSym]
    exact hgw_leg
  have hcop_UA_ℓ : Nat.Coprime UA ℓ :=
    (hℓp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hUA_pos hd; omega).symm
  -- Deduce `legendreSym ℓ UA = 1` from `jacobi_product_five_mod_eight_eq_neg_one`:
  have hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : Fact w.Prime := ⟨hwp⟩
    have hjprod := jacobi_product_five_mod_eight_eq_neg_one
      (d := 1) (a := UA) (b := ℓ) (ε := -1)
      odd_one hUA_odd hℓ_odd hcop_UA_ℓ (Nat.coprime_one_right UA)
      (Nat.coprime_one_right ℓ) (by simpa using hUA8) (Or.inr rfl)
    simp only [Nat.cast_one] at hjprod
    have hj1 : J(2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ) | UA) = -1 := by
      rw [← hw_UAp, jacobiSym.mul_right' _ hwp.ne_zero (Nat.pos_iff_ne_zero.mp hUAp_pos)]
      have h1 : J(2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ) | w) = -1 := by
        have hrew : (2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ)) = -2 * (ℓ : ℤ) := by ring
        rw [hrew, ← jacobiSym.legendreSym.to_jacobiSym]
        exact hleg_w_m2ℓ
      have h2 : J(2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ) | UAp) = 1 := by
        have hc : (2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ)) ≡ 1 [ZMOD (UAp : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have : 1 - (2 * (-1 : ℤ) * (1 : ℤ) * (ℓ : ℤ)) = -(-2 * (ℓ : ℤ) - 1) := by ring
          rw [this]; exact dvd_neg.mpr hℓ_mod_UAp
        rw [jacobiSym.mod_left' hc, jacobiSym.one_left]
      rw [h1, h2]; norm_num
    have hj3 : J(-(2 * (-1 : ℤ) * (UA : ℤ) * (ℓ : ℤ)) | 1) = 1 := jacobiSym.one_right _
    rw [hj1, hj3, one_mul, mul_one, ← jacobiSym.legendreSym.to_jacobiSym] at hjprod
    linarith
  -- Deduce `legendreSym ℓ 5 = 1` from `ℓ % 5 = 4`:
  have hℓZ5 : (ℓ : ℤ) % 5 = 4 := by
    have h1 := Int.natCast_emod ℓ 5
    change (ℓ : ℤ) % 5 = ((ℓ % 5 : ℕ) : ℤ) at h1
    rw [h1, hℓ_mod_5]; rfl
  have hleg_ℓ_5 : @legendreSym ℓ ⟨hℓp⟩ 5 = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    rw [jacobiSym.legendreSym.to_jacobiSym]
    change J(((5 : ℕ) : ℤ) | ℓ) = 1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (show 5 % 4 = 1 by decide) hℓ_odd]
    have hc : (ℓ : ℤ) ≡ 2 * 2 [ZMOD 5] := by
      rw [Int.modEq_iff_dvd]
      exact Int.dvd_of_emod_eq_zero (by omega)
    rw [jacobiSym.mod_left' hc, jacobiSym.mul_left,
      jacobiSym.at_two (show Odd 5 by decide), ZMod.χ₈_nat_mod_eight 5]
    decide
  -- Solve `X1^2 + ℓ * Y1^2 = 5 * Z1^2` via `legendre_ternary_isotropic`!
  obtain ⟨uB_conic, huB_conic⟩ : ∃ uB_conic : ℤ, (ℓ : ℤ) ∣ (uB_conic ^ 2 - 5 * 1) := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have h5ne : ((5 : ℤ) : ZMod ℓ) ≠ 0 := fun hz => by
      have hd := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hz)
      have hle5 : ℓ ≤ 5 := Nat.le_of_dvd (by decide) hd; omega
    rcases (legendreSym.eq_one_iff ℓ h5ne).mp hleg_ℓ_5 with ⟨z, hz⟩
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
    push_cast at hz ⊢; rw [ZMod.natCast_zmod_val z, sq, ← hz]; ring
  have huD_conic : (5 : ℤ) ∣ ((1 : ℤ) ^ 2 + 1 * (ℓ : ℤ)) :=
    Int.dvd_of_emod_eq_zero (by omega)
  have hcop_ℓ_5 : Nat.Coprime ℓ 5 :=
    hℓp.coprime_iff_not_dvd.mpr fun hd => by
      have hle5 : ℓ ≤ 5 := Nat.le_of_dvd (by decide) hd; omega
  obtain ⟨X1, Y1, Z1, hZ1, heq1⟩ :=
    legendre_ternary_isotropic zero_lt_one hℓp.pos (by decide)
      squarefree_one (prime_squarefree hℓp) (prime_squarefree (by decide))
      (Nat.coprime_one_left ℓ) (Nat.coprime_one_left 5) hcop_ℓ_5
      (uA := 0) (uB := uB_conic) (uD := 1) (one_dvd _) huB_conic huD_conic
  have hnot_w_ℓ : ¬ (w ∣ ℓ) := fun hd => by
    rcases (Nat.dvd_prime hℓp).mp hd with hw1 | hwℓ
    · exact hwp.ne_one hw1
    · omega
  obtain ⟨X', Y', Z', hZ', heq', hnot_w_Y', hnot_w_Z', numTwo, denTwo, hnum2, hden2, hdiv2⟩ :=
    stereographic_weak_approx_two_and_odd (UD := 5) (m := ℓ) (w := w)
      (by decide) hℓ_odd hwp hwne2 hZ1 heq1
      (Or.inr ⟨hnot_w_ℓ, rfl, hwne5, fun hw3 => by subst hw3; exact hleg_w_m2ℓ⟩)
  have hnot_w_one : ¬ ((w : ℤ) ∣ 1) := fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd)
  obtain ⟨s, rB, ubTwo, vbTwo, yUnitW, zUnitW, hrB_ne, hb_eq, h2b_eq,
      hub2, hvb2, hb_two, hyW, hzW, hrB_w⟩ :=
    dehomogB_from_conic_point (DL := 5) (rD := 1) (UD := 5) hwp hwne2 hℓ_odd
      (by norm_num) (by norm_num) (by norm_num) (show (1 : ℚ) = (1 : ℤ) / (1 : ℤ) by norm_num)
      hnot_w_one hnot_w_one (show (1 : ℚ) = (1 : ℤ) / (1 : ℤ) by norm_num)
      hZ' heq' hnot_w_Y' hnot_w_Z' hnum2 hden2 hdiv2
  let ubW : ℤ := -(ℓ : ℤ) * yUnitW ^ 2
  let vbW : ℤ := zUnitW ^ 2
  have hubW_ndvd : ¬ ((w : ℤ) ∣ ubW) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp (by simpa [ubW, neg_mul] using dvd_neg.mpr hdvd) with h1 | h2
    · exact hnot_w_ℓ (Int.ofNat_dvd.mp h1)
    · exact hyW ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have hvbW_ndvd : ¬ ((w : ℤ) ∣ vbW) := fun hdvd =>
    hzW ((int_prime_dvd_mul hwp (by simpa [vbW, sq] using hdvd)).elim id id)
  have hb_w_eq : dehomogB 5 s = (ubW : ℚ) / (vbW : ℚ) := by
    rw [hb_eq, hrB_w, div_pow]
    dsimp [ubW, vbW]
    push_cast
    ring
  have hram : IsLocallyRamifiedOdd w A (2 * dehomogB 5 s) := by
    refine ⟨hwp, hwne2, rA, rB, (UA : ℤ), -2 * (ℓ : ℤ), hrA_ne, hrB_ne,
      by simpa using hA_eq, by rw [h2b_eq]; push_cast; ring,
      Or.inl ⟨(UAp : ℤ), by exact_mod_cast hw_UAp.symm,
        fun hd => hnot_w_UAp (Int.ofNat_dvd.mp hd), ?_, hleg_w_m2ℓ⟩⟩
    intro hdvd
    rcases int_prime_dvd_mul hwp (by simpa [neg_mul] using dvd_neg.mpr hdvd) with hw2 | hwℓ
    · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hw2) with hw1 | hw2_eq
      · exact hwp.ne_one hw1
      · exact hwne2 hw2_eq
    · exact hnot_w_ℓ (Int.ofNat_dvd.mp hwℓ)
  exact ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓgt, hrB_ne, hℓ_mod_UAp, hleg_ℓ_UA,
    by simpa using h2b_eq, hub2, hvb2, hb_two, hubW_ndvd, hvbW_ndvd, hb_w_eq, hram⟩

/-- Case IV parameter `s` construction (`A = 5`, `w > 5`, `legendreSym w 5 = -1`,
`DL = DLFourthParam tNat` with `tNat % 5 = 4`, `w`-adic unit `DL = uDW / vDW`, `w ∤ UD`,
`legendreSym w UD = 1`): chooses an odd prime `ℓ > 5 + UD + w` and `s ∈ ℚ` such that
`b = dehomogB DL s` is an odd `2`-adic unit, has exact `w`-adic valuation `1`, satisfies
`2 * b = (-10 * w * ℓ) * rB^2` with `2 * w * ℓ ≡ 1 (mod 5)` and `legendreSym ℓ 5 = 1`, and makes
`IsLocallyRamifiedOdd w 5 (2 * b)` hold. -/
theorem exists_param_s_case_fourth {w tNat UD : ℕ} {rD : ℚ} {uDW vDW : ℤ}
    (hwp : w.Prime) (hwgt5 : 5 < w)
    (hleg_w_5 : @legendreSym w ⟨hwp⟩ 5 = -1)
    (ht5 : tNat % 5 = 4)
    (hUD_pos : 0 < UD) (hUD_sq : Squarefree UD) (hUD8 : UD % 8 = 5)
    (hnot_w_UD : ¬ (w ∣ UD)) (hleg_w_UD : @legendreSym w ⟨hwp⟩ (UD : ℤ) = 1)
    (hrD_ne : rD ≠ 0) (hDL_eq : DLFourthParam (tNat : ℚ) = rD ^ 2 * (UD : ℚ))
    (huDW : ¬ ((w : ℤ) ∣ uDW)) (hvDW : ¬ ((w : ℤ) ∣ vDW))
    (hDL_w : DLFourthParam (tNat : ℚ) = (uDW : ℚ) / (vDW : ℚ)) :
    ∃ (ℓ : ℕ) (hℓp : ℓ.Prime) (s rB : ℚ) (ubTwo vbTwo ubW vbW : ℤ),
      5 + UD + w < ℓ ∧
      rB ≠ 0 ∧
      (5 : ℤ) ∣ (2 * (w : ℤ) * (ℓ : ℤ) - 1) ∧
      @legendreSym ℓ ⟨hℓp⟩ 5 = 1 ∧
      2 * dehomogB (DLFourthParam (tNat : ℚ)) s = (-10 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2 ∧
      ¬ ((2 : ℤ) ∣ ubTwo) ∧ ¬ ((2 : ℤ) ∣ vbTwo) ∧
      dehomogB (DLFourthParam (tNat : ℚ)) s = (ubTwo : ℚ) / (vbTwo : ℚ) ∧
      ¬ ((w : ℤ) ∣ ubW) ∧ ¬ ((w : ℤ) ∣ vbW) ∧
      dehomogB (DLFourthParam (tNat : ℚ)) s = (w : ℚ) * ((ubW : ℚ) / (vbW : ℚ)) ∧
      IsLocallyRamifiedOdd w 5 (2 * dehomogB (DLFourthParam (tNat : ℚ)) s) := by
  have hwne2 : w ≠ 2 := by omega
  have hw_odd : Odd w := by
    rcases hwp.eq_two_or_odd with hw2 | hwo
    · omega
    · rw [Nat.odd_iff]; exact hwo
  have hUD_odd : Odd UD := by rw [Nat.odd_iff]; omega
  -- Show `5 ∣ UD` and `UD = 5 * UDp` with `UDp % 8 = 1` and `legendreSym 5 UDp = -1`!
  let tZ : ℤ := (tNat : ℤ)
  let num0 : ℤ := 33 * tZ ^ 2 + 25 * tZ + 25
  let den0 : ℤ := tZ ^ 2 + tZ + 1
  have hDL_pole5 : DLFourthParam (tNat : ℚ) = (num0 : ℚ) / ((5 : ℚ) * (den0 : ℚ)) := by
    unfold DLFourthParam
    have hden_ne : (tNat : ℚ) ^ 2 + (tNat : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
    have h5den_ne : (5 : ℚ) * (den0 : ℚ) ≠ 0 := by
      dsimp [den0, tZ]; push_cast; exact mul_ne_zero (by norm_num) hden_ne
    rw [eq_div_iff h5den_ne]
    dsimp [num0, den0, tZ]
    push_cast
    field_simp [hden_ne]
    ring
  have htZ_mod5 : tZ % 5 = 4 := by dsimp [tZ]; omega
  have hnum0_mod5 : num0 % 5 = 3 := by
    dsimp [num0]
    have htsq : tZ ^ 2 % 5 = 1 := by rw [sq, Int.mul_emod, htZ_mod5]; norm_num
    omega
  have hden0_mod5 : den0 % 5 = 1 := by
    dsimp [den0]
    have htsq : tZ ^ 2 % 5 = 1 := by rw [sq, Int.mul_emod, htZ_mod5]; norm_num
    omega
  have hnot5_num0 : ¬ ((5 : ℤ) ∣ num0) := fun hd => by
    have := Int.emod_eq_zero_of_dvd hd; omega
  have hnot5_den0 : ¬ ((5 : ℤ) ∣ den0) := fun hd => by
    have := Int.emod_eq_zero_of_dvd hd; omega
  have hden0_ne : den0 ≠ 0 := fun h0 => hnot5_den0 (h0 ▸ dvd_zero 5)
  have h5_dvd_UD : 5 ∣ UD :=
    prime_dvd_squarefree_of_simple_pole_frac (p := 5) (by decide) hrD_ne hUD_pos
      hDL_eq hDL_pole5 hnot5_num0 hnot5_den0
  let UDp : ℕ := UD / 5
  have h5_UDp : 5 * UDp = UD := Nat.mul_div_cancel' h5_dvd_UD
  have hUDp_pos : 0 < UDp := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at h5_UDp; omega
  have hUDp_sq : Squarefree UDp := hUD_sq.squarefree_of_dvd ⟨5, by rw [mul_comm, h5_UDp]⟩
  have hnot5_UDp : ¬ (5 ∣ UDp) := by
    rintro ⟨k, hk⟩
    have hmul : (5 * 5) ∣ UD := ⟨k, by rw [← h5_UDp, hk]; ring⟩
    exact (show (5 : ℕ) ≠ 1 by decide) (Nat.isUnit_iff.mp (hUD_sq 5 hmul))
  have hcop_5_UDp : Nat.Coprime 5 UDp :=
    (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hnot5_UDp
  have hUDp_mod8 : UDp % 8 = 1 := by
    have : (5 * UDp) % 8 = 5 := by rwa [h5_UDp]
    omega
  have hUDp_odd : Odd UDp := by rw [Nat.odd_iff]; omega
  -- Compute `(UDp : ℤ) % 5 ∈ {2, 3}`, so `legendreSym 5 UDp = -1`!
  have hUDp_leg5 : @legendreSym 5 ⟨by decide⟩ (UDp : ℤ) = -1 := by
    -- `(5 * rD)^2 * UDp = (5 * num0) / den0` -> `(5 * num0) / (5 * den0)?`
    -- Simpler: `(5 * rD)^2 * UDp = (5 * DLFourthParam tNat) = (num0 * den0) / den0^2`!
    have h5DL : (5 * rD) ^ 2 * (UDp : ℚ) = ((num0 * den0 : ℤ) : ℚ) / (den0 : ℚ) ^ 2 := by
      have h1 : (5 * rD) ^ 2 * (UDp : ℚ) = 5 * (rD ^ 2 * ((5 * UDp : ℕ) : ℚ)) := by
        push_cast; ring
      rw [h1, h5_UDp, ← hDL_eq, hDL_pole5]
      have hden0_q : (den0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden0_ne
      push_cast
      field_simp [hden0_q]
    have h5rD_ne : 5 * rD ≠ 0 := mul_ne_zero (by norm_num) hrD_ne
    have hnot5_prod : ¬ ((5 : ℤ) ∣ (num0 * den0)) := fun hd =>
      (int_prime_dvd_mul (by decide) hd).elim hnot5_num0 hnot5_den0
    have hres := legendre_squarefree_of_sq_den_frac (p := 5) (by decide) hUDp_sq h5rD_ne
      h5DL.symm rfl hnot5_prod hnot5_den0
    have hleg_prod : @legendreSym 5 ⟨by decide⟩ (num0 * den0) = -1 := by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hc : (num0 * den0) ≡ (-1) * 2 [ZMOD 5] := by
        rw [Int.modEq_iff_dvd]
        have hm : (num0 * den0) % 5 = 3 := by
          rw [Int.mul_emod, hnum0_mod5, hden0_mod5]; norm_num
        exact Int.dvd_of_emod_eq_zero (by omega)
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_left' hc, jacobiSym.mul_left,
        jacobiSym.at_neg_one (show Odd 5 by decide), jacobiSym.at_two (show Odd 5 by decide),
        ZMod.χ₄_nat_mod_four 5, ZMod.χ₈_nat_mod_eight 5]
      decide
    exact hres.2.trans hleg_prod
  -- Choose Dirichlet prime `ℓ > 5 + UD + w` with `2 * w * ℓ ≡ 1 (mod 5)` and `-5 * w * ℓ ≡ 1 (mod UDp)`:
  have hnot_5_w : ¬ (5 ∣ w) := fun hd => by
    rcases (Nat.dvd_prime hwp).mp hd with h1 | h5
    · omega
    · omega
  have hcop_2w_5 : IsCoprime (2 * (w : ℤ)) 5 := by
    have hc2 : Nat.Coprime 2 5 := by decide
    have hcw : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    exact_mod_cast (hc2.mul_left hcw)
  obtain ⟨r5, _, hr5_cop, hr5_cong⟩ :=
    exists_nat_residue_mul_cong (M := 5) (by decide) hcop_2w_5 isCoprime_one_left
  have hnot_w_UDp : ¬ (w ∣ UDp) := fun hd =>
    hnot_w_UD (dvd_trans hd ⟨5, by rw [mul_comm, h5_UDp]⟩)
  have hcop_m5w_UDp : IsCoprime (-5 * (w : ℤ)) (UDp : ℤ) := by
    have hc : Nat.Coprime (5 * w) UDp :=
      hcop_5_UDp.mul_left (hwp.coprime_iff_not_dvd.mpr hnot_w_UDp)
    have hcZ : IsCoprime ((5 * w : ℕ) : ℤ) (UDp : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    push_cast at hcZ
    simpa [neg_mul] using hcZ.neg_left
  obtain ⟨rUDp, _, hrUDp_cop, hrUDp_cong⟩ :=
    exists_nat_residue_mul_cong hUDp_pos hcop_m5w_UDp isCoprime_one_left
  let crt := Nat.chineseRemainder hcop_5_UDp r5 rUDp
  have hcrt_cop : Nat.Coprime crt.val (5 * UDp) := by
    have hc1 : Nat.Coprime crt.val 5 := by
      have hm : crt.val % 5 = r5 % 5 := crt.property.1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hr5_cop.symm
    have hc2 : Nat.Coprime crt.val UDp := by
      have hm : crt.val % UDp = rUDp % UDp := crt.property.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrUDp_cop.symm
    exact hc1.mul_right hc2
  obtain ⟨ℓ, hℓgt, hℓp, hℓmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (5 + UD + w) (q := 5 * UDp) (a := crt.val)
      (by omega) hcrt_cop
  have hℓ_odd : Odd ℓ := by
    rcases hℓp.eq_two_or_odd with h2 | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have h5_cong_ℓ : (5 : ℤ) ∣ (2 * (w : ℤ) * (ℓ : ℤ) - 1) :=
    hr5_cong ℓ ((hℓmod.of_dvd ⟨UDp, rfl⟩).trans crt.property.1)
  have hUDp_cong_ℓ : (UDp : ℤ) ∣ (-5 * (w : ℤ) * (ℓ : ℤ) - 1) :=
    hrUDp_cong ℓ ((hℓmod.of_dvd ⟨5, by ring⟩).trans crt.property.2)
  -- Deduce `legendreSym ℓ 5 = 1` from `jacobi_product_five_mod_eight_eq_neg_one`:
  have hcop_5_wℓ : Nat.Coprime 5 (w * ℓ) :=
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hnot_5_w).mul_right
      ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hℓp.pos hd
        rcases (Nat.dvd_prime hℓp).mp hd with h1 | h5
        · omega
        · omega)
  have hleg_ℓ_5 : @legendreSym ℓ ⟨hℓp⟩ 5 = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : Fact w.Prime := ⟨hwp⟩
    have hjprod := jacobi_product_five_mod_eight_eq_neg_one
      (d := 1) (a := 5) (b := w * ℓ) (ε := 1)
      odd_one (by decide) (hw_odd.mul hℓ_odd) hcop_5_wℓ (by decide)
      (Nat.coprime_one_right (w * ℓ)) (by decide) (Or.inl rfl)
    simp only [Nat.cast_one, Nat.cast_ofNat] at hjprod
    have hj1 : J(2 * (1 : ℤ) * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ) | 5) = 1 := by
      have hc : (2 * (1 : ℤ) * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ)) ≡ 1 [ZMOD 5] := by
        rw [Int.modEq_iff_dvd]
        have : 1 - (2 * (1 : ℤ) * (1 : ℤ) * ((w * ℓ : ℕ) : ℤ)) =
            -(2 * (w : ℤ) * (ℓ : ℤ) - 1) := by push_cast; ring
        rw [this]; exact dvd_neg.mpr h5_cong_ℓ
      rw [jacobiSym.mod_left' hc, jacobiSym.one_left]
    have hj3 : J(-(2 * (1 : ℤ) * (5 : ℤ) * ((w * ℓ : ℕ) : ℤ)) | 1) = 1 := jacobiSym.one_right _
    rw [hj1, hj3, one_mul, mul_one, one_mul] at hjprod
    rw [jacobiSym.mul_right' 5 hwp.ne_zero hℓp.ne_zero,
      ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      hleg_w_5] at hjprod
    linarith
  -- Deduce `legendreSym ℓ UD = 1`:
  have hleg_ℓ_UD : @legendreSym ℓ ⟨hℓp⟩ (UD : ℤ) = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have : Fact w.Prime := ⟨hwp⟩
    have hUDp4 : UDp % 4 = 1 := by omega
    have hj_5_UDp : J(5 | UDp) = -1 := by
      change J(((5 : ℕ) : ℤ) | UDp) = -1
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (show 5 % 4 = 1 by decide) hUDp_odd]
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      exact hUDp_leg5
    have hj_UDp_wℓ : J((UDp : ℤ) | w * ℓ) = -1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hUDp4 (hw_odd.mul hℓ_odd)]
      have h5_mul : J(5 | UDp) * J(((w * ℓ : ℕ) : ℤ) | UDp) = 1 := by
        rw [← jacobiSym.mul_left]
        have hc : (5 * ((w * ℓ : ℕ) : ℤ)) ≡ -1 [ZMOD (UDp : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have : -1 - (5 * ((w * ℓ : ℕ) : ℤ)) = (-5 * (w : ℤ) * (ℓ : ℤ) - 1) := by
            push_cast; ring
          rw [this]; exact hUDp_cong_ℓ
        rw [jacobiSym.mod_left' hc, jacobiSym.at_neg_one hUDp_odd,
          ZMod.χ₄_nat_mod_four UDp, hUDp4]
        decide
      rw [hj_5_UDp] at h5_mul
      linarith
    have hleg_w_UDp : @legendreSym w ⟨hwp⟩ (UDp : ℤ) = -1 := by
      have hmul : @legendreSym w ⟨hwp⟩ 5 * @legendreSym w ⟨hwp⟩ (UDp : ℤ) = 1 := by
        rw [← legendreSym.mul, show (5 : ℤ) * (UDp : ℤ) = (UD : ℤ) by
          exact_mod_cast h5_UDp]
        exact hleg_w_UD
      rw [hleg_w_5] at hmul
      linarith
    rw [jacobiSym.mul_right' (UDp : ℤ) hwp.ne_zero hℓp.ne_zero,
      ← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym,
      hleg_w_UDp] at hj_UDp_wℓ
    have hleg_ℓ_UDp : @legendreSym ℓ ⟨hℓp⟩ (UDp : ℤ) = 1 := by linarith
    have hUD_cast : (UD : ℤ) = 5 * (UDp : ℤ) := by exact_mod_cast h5_UDp.symm
    rw [hUD_cast, legendreSym.mul, hleg_ℓ_5, hleg_ℓ_UDp, mul_one]
  -- Solve `5 * Xsub^2 + (w * ℓ) * Y1^2 = UDp * Z1^2` via `legendre_ternary_isotropic`!
  have hwℓ_sq : Squarefree (w * ℓ) :=
    (Nat.squarefree_mul (hwp.coprime_iff_not_dvd.mpr fun hd => by
      rcases (Nat.dvd_prime hℓp).mp hd with hw1 | hwℓ
      · exact hwp.ne_one hw1
      · omega)).mpr ⟨prime_squarefree hwp, prime_squarefree hℓp⟩
  obtain ⟨uA_conic, huA_conic⟩ :
      ∃ uA_conic : ℤ, (5 : ℤ) ∣ (uA_conic ^ 2 - (UDp : ℤ) * ((w * ℓ : ℕ) : ℤ)) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hleg_wℓ_5 : @legendreSym 5 ⟨by decide⟩ ((w * ℓ : ℕ) : ℤ) = -1 := by
      have hc : ((w * ℓ : ℕ) : ℤ) ≡ (-1) * 2 [ZMOD 5] := by
        rw [Int.modEq_iff_dvd]
        rcases h5_cong_ℓ with ⟨k5, hk5⟩
        refine ⟨(w : ℤ) * (ℓ : ℤ) - 3 * k5 - 1, ?_⟩
        push_cast; linarith
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_left' hc, jacobiSym.mul_left,
        jacobiSym.at_neg_one (show Odd 5 by decide), jacobiSym.at_two (show Odd 5 by decide),
        ZMod.χ₄_nat_mod_four 5, ZMod.χ₈_nat_mod_eight 5]
      decide
    have hleg_prod5 : @legendreSym 5 ⟨by decide⟩ ((UDp : ℤ) * ((w * ℓ : ℕ) : ℤ)) = 1 := by
      rw [legendreSym.mul, hUDp_leg5, hleg_wℓ_5]; norm_num
    have hne0 : ((((UDp : ℤ) * ((w * ℓ : ℕ) : ℤ) : ℤ)) : ZMod 5) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz
      rcases int_prime_dvd_mul (by decide) hdvd with h1 | h2
      · exact hnot5_UDp (Int.ofNat_dvd.mp h1)
      · have h5wℓ : 5 ∣ w * ℓ := Int.ofNat_dvd.mp h2
        exact absurd (hcop_5_wℓ.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 5) h5wℓ) (by decide)
    rcases (legendreSym.eq_one_iff 5 hne0).mp hleg_prod5 with ⟨z, hz⟩
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    push_cast; rw [ZMod.natCast_zmod_val z, sq, ← hz]; push_cast; ring
  obtain ⟨uB_conic, huB_conic⟩ :
      ∃ uB_conic : ℤ, ((w * ℓ : ℕ) : ℤ) ∣ (uB_conic ^ 2 - (UDp : ℤ) * 5) := by
    apply exists_sq_sub_dvd_of_squarefree_primes hwℓ_sq ((UDp : ℤ) * 5)
    intro p hpp hp_dvd
    have hUD_eq5 : (UDp : ℤ) * 5 = (UD : ℤ) := by
      have : UDp * 5 = UD := by rw [mul_comm, h5_UDp]
      exact_mod_cast this
    rw [hUD_eq5]
    have hp_cases : p = w ∨ p = ℓ := by
      rcases hpp.dvd_mul.mp hp_dvd with hpw | hpℓ
      · exact Or.inl ((Nat.dvd_prime hwp).mp hpw |>.resolve_left hpp.ne_one)
      · exact Or.inr ((Nat.dvd_prime hℓp).mp hpℓ |>.resolve_left hpp.ne_one)
    rcases hp_cases with hpeq | hpeq
    · rw [hpeq]
      have : Fact w.Prime := ⟨hwp⟩
      have hne0 : ((UD : ℤ) : ZMod w) ≠ 0 := fun hz =>
        hnot_w_UD (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz))
      rcases (legendreSym.eq_one_iff w hne0).mp hleg_w_UD with ⟨z, hz⟩
      refine ⟨(z.val : ℤ), ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
      push_cast at hz ⊢; rw [ZMod.natCast_zmod_val z, sq, ← hz]; ring
    · rw [hpeq]
      have : Fact ℓ.Prime := ⟨hℓp⟩
      have hne0 : ((UD : ℤ) : ZMod ℓ) ≠ 0 := fun hz => by
        have hd := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hz)
        have := Nat.le_of_dvd hUD_pos hd; omega
      rcases (legendreSym.eq_one_iff ℓ hne0).mp hleg_ℓ_UD with ⟨z, hz⟩
      refine ⟨(z.val : ℤ), ?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
      push_cast at hz ⊢; rw [ZMod.natCast_zmod_val z, sq, ← hz]; ring
  have huD_conic : (UDp : ℤ) ∣ ((1 : ℤ) ^ 2 + 5 * ((w * ℓ : ℕ) : ℤ)) := by
    have : (1 : ℤ) ^ 2 + 5 * ((w * ℓ : ℕ) : ℤ) = -(-5 * (w : ℤ) * (ℓ : ℤ) - 1) := by
      push_cast; ring
    rw [this]; exact dvd_neg.mpr hUDp_cong_ℓ
  have hcop_wℓ_UDp : Nat.Coprime (w * ℓ) UDp :=
    (hwp.coprime_iff_not_dvd.mpr hnot_w_UDp).mul_left
      (hℓp.coprime_iff_not_dvd.mpr fun hd => by
        have hd2 : ℓ ∣ UD := dvd_trans hd ⟨5, by rw [mul_comm, h5_UDp]⟩
        have := Nat.le_of_dvd hUD_pos hd2; omega)
  obtain ⟨Xsub, Y1, Z1, hZ1, heq_sub⟩ :=
    legendre_ternary_isotropic (by decide) (Nat.mul_pos hwp.pos hℓp.pos) hUDp_pos
      (prime_squarefree (by decide)) hwℓ_sq hUDp_sq
      hcop_5_wℓ hcop_5_UDp hcop_wℓ_UDp
      (uA := uA_conic) (uB := uB_conic) (uD := 1) huA_conic huB_conic huD_conic
  -- Multiply `5 * Xsub^2 + (w * ℓ) * Y1^2 = UDp * Z1^2` by `5` to get
  -- `(5 * Xsub)^2 + (5 * w * ℓ) * Y1^2 = UD * Z1^2`!
  have heq1 : (1 : ℤ) * (5 * Xsub) ^ 2 + ((5 * w * ℓ : ℕ) : ℤ) * Y1 ^ 2 = (UD : ℤ) * Z1 ^ 2 := by
    have hUD_cast : (UD : ℤ) = 5 * (UDp : ℤ) := by exact_mod_cast h5_UDp.symm
    rw [hUD_cast]
    push_cast at heq_sub ⊢
    linear_combination 5 * heq_sub
  have h5wℓ_odd : Odd (5 * w * ℓ) := ((show Odd 5 by decide).mul hw_odd).mul hℓ_odd
  have hnot_wsq_5wℓ : ¬ ((w : ℤ) ^ 2 ∣ ((5 * w * ℓ : ℕ) : ℤ)) := by
    intro hsq
    have hnat : w * w ∣ w * (5 * ℓ) := by
      have h1 : w * w ∣ 5 * w * ℓ := Int.ofNat_dvd.mp (by simpa [sq] using hsq)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    have hw_5ℓ : w ∣ 5 * ℓ := (Nat.mul_dvd_mul_iff_left hwp.pos).mp hnat
    rcases hwp.dvd_mul.mp hw_5ℓ with hw5 | hwℓ
    · have := Nat.le_of_dvd (by omega) hw5; omega
    · rcases (Nat.dvd_prime hℓp).mp hwℓ with hw1 | hwℓ_eq
      · exact hwp.ne_one hw1
      · omega
  obtain ⟨X', Y', Z', hZ', heq', hnot_w_Y', hnot_w_Z', numTwo, denTwo, hnum2, hden2, hdiv2⟩ :=
    stereographic_weak_approx_two_and_odd hUD8 h5wℓ_odd hwp hwne2 hZ1 heq1
      (Or.inl ⟨⟨5 * ℓ, by ring⟩, hnot_wsq_5wℓ, hnot_w_UD, hleg_w_UD⟩)
  -- `rD` is both a `2`-adic unit and a `w`-adic unit:
  obtain ⟨_, u2, v2, hv2_odd, hv2_ne, hDL_2⟩ := isDyadicFiveModEight_DLFourthParam (tNat : ℚ)
  have hu2_odd : ¬ ((2 : ℤ) ∣ (5 * v2 + 8 * u2)) := by
    intro hdvd; apply hv2_odd
    have hm := Int.emod_eq_zero_of_dvd hdvd; omega
  have hrD_u2 := unit_at_prime_of_sq_mul_unit_frac Nat.prime_two (by omega)
    hu2_odd hv2_odd hv2_ne (hDL_eq.symm.trans hDL_2)
  have hvDW_ne : vDW ≠ 0 := fun h0 => hvDW (h0 ▸ dvd_zero (w : ℤ))
  have hrD_uw := unit_at_prime_of_sq_mul_unit_frac hwp hnot_w_UD
    huDW hvDW hvDW_ne (hDL_eq.symm.trans hDL_w)
  have hrD_frac : rD = (rD.num : ℚ) / ((rD.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den rD).symm
  obtain ⟨s, rB, ubTwo, vbTwo, yUnitW, zUnitW, hrB_ne, hb_eq, h2b_eq,
      hub2, hvb2, hb_two, hyW, hzW, hrB_w⟩ :=
    dehomogB_from_conic_point hwp hwne2 h5wℓ_odd hDL_eq
      hrD_u2.1 hrD_u2.2 hrD_frac hrD_uw.1 hrD_uw.2 hrD_frac
      hZ' heq' hnot_w_Y' hnot_w_Z' hnum2 hden2 hdiv2
  let ubW : ℤ := -(5 * (ℓ : ℤ)) * yUnitW ^ 2
  let vbW : ℤ := zUnitW ^ 2
  have hubW_ndvd : ¬ ((w : ℤ) ∣ ubW) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp (by simpa [ubW, neg_mul] using dvd_neg.mpr hdvd) with h5ℓ | h2
    · rcases int_prime_dvd_mul hwp h5ℓ with hw5 | hwℓ
      · have hle5 : w ≤ 5 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hw5); omega
      · rcases (Nat.dvd_prime hℓp).mp (Int.ofNat_dvd.mp hwℓ) with hw1 | hwℓ_eq
        · exact hwp.ne_one hw1
        · omega
    · exact hyW ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have hvbW_ndvd : ¬ ((w : ℤ) ∣ vbW) := fun hdvd =>
    hzW ((int_prime_dvd_mul hwp (by simpa [vbW, sq] using hdvd)).elim id id)
  have hb_w_eq : dehomogB (DLFourthParam (tNat : ℚ)) s = (w : ℚ) * ((ubW : ℚ) / (vbW : ℚ)) := by
    rw [hb_eq, hrB_w, div_pow]
    dsimp [ubW, vbW]
    push_cast
    ring
  have h2b_cast :
      2 * dehomogB (DLFourthParam (tNat : ℚ)) s = (-10 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2 := by
    rw [h2b_eq]; push_cast; ring
  have hram : IsLocallyRamifiedOdd w 5 (2 * dehomogB (DLFourthParam (tNat : ℚ)) s) := by
    refine ⟨hwp, hwne2, 1, rB, 5, -10 * (w : ℤ) * (ℓ : ℤ), one_ne_zero, hrB_ne,
      by norm_num, by rw [h2b_cast]; push_cast; ring,
      Or.inr (Or.inl ⟨-10 * (ℓ : ℤ),
        fun hdvd => by
          have hle5 : w ≤ 5 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd); omega,
        by ring, ?_, hleg_w_5⟩)⟩
    intro hw_10ℓ
    rcases int_prime_dvd_mul hwp (by simpa [neg_mul] using dvd_neg.mpr hw_10ℓ) with hw10 | hwℓ
    · have hw10_nat : w ∣ 2 * 5 := Int.ofNat_dvd.mp hw10
      rcases hwp.dvd_mul.mp hw10_nat with hw2 | hw5
      · have hle2 : w ≤ 2 := Nat.le_of_dvd (by decide) hw2; omega
      · have hle5 : w ≤ 5 := Nat.le_of_dvd (by decide) hw5; omega
    · rcases (Nat.dvd_prime hℓp).mp (Int.ofNat_dvd.mp hwℓ) with hw1 | hwℓ_eq
      · exact hwp.ne_one hw1
      · omega
  exact ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓgt, hrB_ne, h5_cong_ℓ, hleg_ℓ_5,
    h2b_cast, hub2, hvb2, hb_two, hubW_ndvd, hvbW_ndvd, hb_w_eq, hram⟩

/-! ## Section 4: Serre Two-Ternary Dirichlet Gluing for the Fixed-`τ` Quaternary Equations -/

/-- Any `2`-adic unit rational `T0 = u2 / v2` (`2 ∤ u2`, `2 ∤ v2`) decomposes as
`T0 = εT * rT^2 * UT` with `rT ≠ 0`, `εT ∈ {1, -1}`, `UT` positive odd squarefree, and
`(εT * UT) % 8 = (u2 * v2) % 8` (and `εT = 1` whenever `0 < T0`). -/
lemma exists_signed_squarefree_odd_of_dyadic_unit {T0 : ℚ} {u2 v2 : ℤ}
    (hu2 : ¬ ((2 : ℤ) ∣ u2)) (hv2 : ¬ ((2 : ℤ) ∣ v2)) (hT0 : T0 = (u2 : ℚ) / (v2 : ℚ)) :
    ∃ (rT : ℚ) (εT : ℤ) (UT : ℕ),
      rT ≠ 0 ∧ (εT = 1 ∨ εT = -1) ∧ (0 < T0 → εT = 1) ∧
      0 < UT ∧ Odd UT ∧ Squarefree UT ∧
      (εT * (UT : ℤ)) % 8 = (u2 * v2) % 8 ∧
      T0 = (εT : ℚ) * rT ^ 2 * (UT : ℚ) := by
  have hu2_ne : u2 ≠ 0 := fun h0 => hu2 (h0 ▸ dvd_zero 2)
  have hv2_ne : v2 ≠ 0 := fun h0 => hv2 (h0 ▸ dvd_zero 2)
  have hv2_q : (v2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv2_ne
  let N : ℕ := (u2 * v2).natAbs
  have hNpos : 0 < N := Int.natAbs_pos.mpr (mul_ne_zero hu2_ne hv2_ne)
  have hNodd : Odd N := by
    rw [Nat.odd_iff]
    have hprod_odd : ¬ ((2 : ℤ) ∣ (u2 * v2)) := fun hd =>
      (int_prime_dvd_mul Nat.prime_two hd).elim hu2 hv2
    by_contra heven
    have h2N : 2 ∣ N := by omega
    exact hprod_odd (Int.dvd_natAbs.mp (by exact_mod_cast h2N))
  obtain ⟨UT, m, hUT_pos, hm_pos, hmUT, hUT_sq⟩ := Nat.sq_mul_squarefree_of_pos hNpos
  have hUT_odd : Odd UT := odd_of_dvd_odd hNodd ⟨m ^ 2, by rw [← hmUT, mul_comm]⟩
  have hm_odd : Odd m := odd_of_dvd_odd hNodd ⟨m * UT, by rw [← hmUT]; ring⟩
  have hm_sq8 : ((m : ℤ) ^ 2) % 8 = 1 := by exact_mod_cast odd_sq_mod_eight_nat hm_odd
  let rT : ℚ := (m : ℚ) / (v2 : ℚ)
  have hrT_ne : rT ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)) hv2_q
  by_cases hpos_uv : 0 < u2 * v2
  · have hNcast : (N : ℤ) = u2 * v2 := Int.natAbs_of_nonneg (le_of_lt hpos_uv)
    have hmUT_Z : (m : ℤ) ^ 2 * (UT : ℤ) = u2 * v2 := by
      have : ((m ^ 2 * UT : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast hmUT
      push_cast at this; exact this.trans hNcast
    refine ⟨rT, 1, UT, hrT_ne, Or.inl rfl, fun _ => rfl, hUT_pos, hUT_odd, hUT_sq, ?_, ?_⟩
    · rw [one_mul, ← hmUT_Z, Int.mul_emod, hm_sq8, one_mul, Int.emod_emod]
    · rw [hT0]
      dsimp [rT]
      have hmUT_Q : (m : ℚ) ^ 2 * (UT : ℚ) = (u2 : ℚ) * (v2 : ℚ) := by exact_mod_cast hmUT_Z
      field_simp [hv2_q]
      linear_combination -hmUT_Q
  · have hneg_uv : u2 * v2 < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos_uv) (mul_ne_zero hu2_ne hv2_ne)
    have hNcast : (N : ℤ) = -(u2 * v2) := by
      have : (u2 * v2).natAbs = (-(u2 * v2)).toNat := by omega
      omega
    have hmUT_Z : (m : ℤ) ^ 2 * (UT : ℤ) = -(u2 * v2) := by
      have : ((m ^ 2 * UT : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast hmUT
      push_cast at this; exact this.trans hNcast
    have hT0_not_pos : ¬ (0 < T0) := by
      intro hTpos
      rw [hT0] at hTpos
      have hmul_pos : (0 : ℚ) < ((u2 : ℚ) / (v2 : ℚ)) * (v2 : ℚ) ^ 2 :=
        mul_pos hTpos (sq_pos_of_ne_zero hv2_q)
      have hrew : ((u2 : ℚ) / (v2 : ℚ)) * (v2 : ℚ) ^ 2 = ((u2 * v2 : ℤ) : ℚ) := by
        push_cast; rw [sq, ← mul_assoc, div_mul_cancel₀ _ hv2_q]
      rw [hrew] at hmul_pos
      have : (0 : ℤ) < u2 * v2 := by exact_mod_cast hmul_pos
      omega
    refine ⟨rT, -1, UT, hrT_ne, Or.inr rfl, fun hp => absurd hp hT0_not_pos,
      hUT_pos, hUT_odd, hUT_sq, ?_, ?_⟩
    · have huv_eq : u2 * v2 = (m : ℤ) ^ 2 * (-1 * (UT : ℤ)) := by linarith
      rw [huv_eq, Int.mul_emod ((m : ℤ) ^ 2), hm_sq8, one_mul, Int.emod_emod]
    · rw [hT0]
      dsimp [rT]
      have hmUT_Q : -((m : ℚ) ^ 2 * (UT : ℚ)) = (u2 : ℚ) * (v2 : ℚ) := by
        have : -((m : ℤ) ^ 2 * (UT : ℤ)) = u2 * v2 := by linarith
        exact_mod_cast this
      field_simp [hv2_q]
      push_cast
      linear_combination -hmUT_Q

/-- Splits any positive squarefree `U` into `G * Urem` where `G` contains all prime factors of `U`
satisfying `Pred` and `Urem` contains all prime factors of `U` satisfying `¬ Pred`. -/
lemma exists_squarefree_factor_split :
    ∀ {U : ℕ}, 0 < U → Squarefree U → ∀ (Pred : ℕ → Prop),
      ∃ G Urem : ℕ,
        0 < G ∧ 0 < Urem ∧ Squarefree G ∧ Squarefree Urem ∧
        Nat.Coprime G Urem ∧ G * Urem = U ∧
        (∀ p : ℕ, p.Prime → p ∣ G → Pred p) ∧
        (∀ p : ℕ, p.Prime → p ∣ Urem → ¬ Pred p) := by
  intro U
  induction U using Nat.strong_induction_on with
  | h U ih =>
    intro hpos hsq Pred
    rcases eq_or_ne U 1 with rfl | hne1
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, squarefree_one, squarefree_one,
        Nat.coprime_one_left 1, rfl, ?_, ?_⟩
      · intro p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one
      · intro p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one
    let p : ℕ := U.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpdvd : p ∣ U := Nat.minFac_dvd U
    let K : ℕ := U / p
    have hpK : p * K = U := Nat.mul_div_cancel' hpdvd
    have hKlt : K < U := Nat.div_lt_self hpos hp.one_lt
    have hKpos : 0 < K := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpK; omega
    have hKsq : Squarefree K := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpK]⟩
    have hnot_p_K : ¬ (p ∣ K) := by
      rintro ⟨t, ht⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by rw [← hpK, ht]; ring⟩))
    have hcop_pK : Nat.Coprime p K := hp.coprime_iff_not_dvd.mpr hnot_p_K
    obtain ⟨GK, UremK, hGK_pos, hUr_pos, hGK_sq, hUr_sq, hcop_GU, hGUK, hGK_P, hUr_nP⟩ :=
      ih K hKlt hKpos hKsq Pred
    have hcop_p_GK : Nat.Coprime p GK :=
      hp.coprime_iff_not_dvd.mpr fun hd => hnot_p_K (dvd_trans hd ⟨UremK, hGUK.symm⟩)
    have hcop_p_Ur : Nat.Coprime p UremK :=
      hp.coprime_iff_not_dvd.mpr fun hd => hnot_p_K (dvd_trans hd ⟨GK, by rw [mul_comm, hGUK]⟩)
    rcases Classical.em (Pred p) with hPp | hnPp
    · refine ⟨p * GK, UremK, Nat.mul_pos hp.pos hGK_pos, hUr_pos,
        (Nat.squarefree_mul hcop_p_GK).mpr ⟨(prime_squarefree hp), hGK_sq⟩, hUr_sq,
        hcop_p_Ur.mul_left hcop_GU, by rw [mul_assoc, hGUK, hpK], ?_, hUr_nP⟩
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with hqp | hqGK
      · have hqe : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
        rwa [hqe]
      · exact hGK_P q hq hqGK
    · refine ⟨GK, p * UremK, hGK_pos, Nat.mul_pos hp.pos hUr_pos, hGK_sq,
        (Nat.squarefree_mul hcop_p_Ur).mpr ⟨(prime_squarefree hp), hUr_sq⟩,
        hcop_p_GK.symm.mul_right hcop_GU, by rw [← mul_assoc, mul_comm GK p, mul_assoc, hGUK, hpK],
        hGK_P, ?_⟩
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with hqp | hqUr
      · have hqe : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
        rwa [hqe]
      · exact hUr_nP q hq hqUr

/-- Squarefree residue construction for Dirichlet gluing: given any odd squarefree `M` and any
assignment `f : ℕ → ℤ` with `p ∤ f p` for all primes `p ∣ M`, setting `r ≡ f p (mod p)` via CRT
yields `Nat.Coprime r M` such that every `n ≡ r [MOD M]` satisfies `legendreSym p (f p * n) = 1`
at all primes `p ∣ M`. -/
lemma exists_residue_legendre_one_at_primes :
    ∀ {M : ℕ}, Odd M → Squarefree M → ∀ (f : ℕ → ℤ),
      (∀ p : ℕ, p.Prime → p ∣ M → ¬ ((p : ℤ) ∣ f p)) →
      ∃ r : ℕ, Nat.Coprime r M ∧
        ∀ n : ℕ, n ≡ r [MOD M] →
          ∀ p : ℕ, ∀ (hp : p.Prime), p ∣ M →
            @legendreSym p ⟨hp⟩ (f p * (n : ℤ)) = 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hodd hsq f hf
    have hMpos : 0 < M := Odd.pos hodd
    rcases eq_or_ne M 1 with rfl | hM1
    · refine ⟨1, Nat.coprime_one_right 1, ?_⟩
      intro _ _ p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.ne_one
    let p : ℕ := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpdvd : p ∣ M := Nat.minFac_dvd M
    let K : ℕ := M / p
    have hpK : p * K = M := Nat.mul_div_cancel' hpdvd
    have hKlt : K < M := Nat.div_lt_self hMpos hp.one_lt
    have hKodd : Odd K := odd_of_dvd_odd hodd ⟨p, by rw [mul_comm, hpK]⟩
    have hKsq : Squarefree K := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpK]⟩
    have hnot_p_K : ¬ (p ∣ K) := by
      rintro ⟨t, ht⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by rw [← hpK, ht]; ring⟩))
    have hcop_pK : Nat.Coprime p K := hp.coprime_iff_not_dvd.mpr hnot_p_K
    obtain ⟨rK, hrK_cop, hrK_prop⟩ := ih K hKlt hKodd hKsq f fun q hq hqK =>
      hf q hq (dvd_trans hqK ⟨p, by rw [mul_comm, hpK]⟩)
    have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    let rp : ℕ := ((f p) % (p : ℤ)).toNat
    have hrp_cast : (rp : ℤ) = (f p) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hpZ_pos))
    have hrp_lt : rp < p := by
      have : (rp : ℤ) < (p : ℤ) := by rw [hrp_cast]; exact Int.emod_lt_of_pos _ hpZ_pos
      omega
    have hrp_pos : 0 < rp := by
      apply Nat.pos_of_ne_zero
      intro h0
      apply hf p hp hpdvd
      have hm0 : (f p) % (p : ℤ) = 0 := by rw [← hrp_cast, h0]; rfl
      exact Int.dvd_of_emod_eq_zero hm0
    have hrp_cop : Nat.Coprime rp p :=
      (hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hrp_pos hd; omega).symm
    let crt := Nat.chineseRemainder hcop_pK rp rK
    have hcrt_cop : Nat.Coprime crt.val M := by
      rw [← hpK]
      have hc1 : Nat.Coprime crt.val p := by
        have hm : crt.val % p = rp % p := crt.property.1
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrp_cop.symm
      have hc2 : Nat.Coprime crt.val K := by
        have hm : crt.val % K = rK % K := crt.property.2
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrK_cop.symm
      exact hc1.mul_right hc2
    refine ⟨crt.val, hcrt_cop, ?_⟩
    intro n hn q hq hqM
    rw [← hpK] at hqM
    rcases hq.dvd_mul.mp hqM with hqp | hqK
    · have hqe : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      subst q
      have : Fact p.Prime := ⟨hq⟩
      have hn_mod_p : n % p = rp := by
        have h1 : n ≡ crt.val [MOD p] := hn.of_dvd ⟨K, hpK.symm⟩
        have h2 : crt.val % p = rp % p := crt.property.1
        have h3 : n % p = rp % p := h1.trans h2
        rwa [Nat.mod_eq_of_lt hrp_lt] at h3
      have hfq_ne : ((f p : ZMod p)) ≠ 0 := fun hz =>
        hf p hq hpdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
      have hn_zmod : (n : ZMod p) = (f p : ZMod p) := by
        have h1 : (n : ZMod p) = ((n % p : ℕ) : ZMod p) := (ZMod.natCast_mod n p).symm
        rw [h1, hn_mod_p]
        have h2 : ((rp : ℕ) : ZMod p) = (((rp : ℤ)) : ZMod p) := by push_cast; rfl
        rw [h2, hrp_cast]
        simp
      apply (legendreSym.eq_one_iff p (by
        push_cast
        rw [hn_zmod]
        exact mul_ne_zero hfq_ne hfq_ne)).mpr
      refine ⟨(f p : ZMod p), ?_⟩
      push_cast
      rw [hn_zmod]
    · exact hrK_prop n ((hn.of_dvd ⟨p, by rw [mul_comm, hpK]⟩).trans crt.property.2) q hq hqK

/-- Product of `+1` Legendre symbols across all prime divisors of a squarefree `M` gives
`J(c | M) = 1`. -/
lemma jacobi_eq_one_of_squarefree_primes :
    ∀ {M : ℕ}, Squarefree M → ∀ (c : ℤ),
      (∀ p : ℕ, ∀ (hp : p.Prime), p ∣ M → @legendreSym p ⟨hp⟩ c = 1) →
      J(c | M) = 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hsq c hprimes
    rcases eq_or_ne M 0 with rfl | hM0
    · exact absurd hsq not_squarefree_zero
    rcases eq_or_ne M 1 with rfl | hM1
    · exact jacobiSym.one_right c
    let p : ℕ := M.minFac
    have hp : p.Prime := Nat.minFac_prime hM1
    have hpdvd : p ∣ M := Nat.minFac_dvd M
    let K : ℕ := M / p
    have hpK : p * K = M := Nat.mul_div_cancel' hpdvd
    have hKlt : K < M := Nat.div_lt_self (Nat.pos_of_ne_zero hM0) hp.one_lt
    have hKsq : Squarefree K := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpK]⟩
    have hK0 : K ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpK; exact hM0 hpK.symm
    have : Fact p.Prime := ⟨hp⟩
    rw [← hpK, jacobiSym.mul_right' c hp.ne_zero hK0,
      ← jacobiSym.legendreSym.to_jacobiSym, hprimes p hp hpdvd, one_mul]
    exact ih K hKlt hKsq c fun q hq hqK =>
      hprimes q hq (dvd_trans hqK ⟨p, by rw [mul_comm, hpK]⟩)

/-- Left-ternary Jacobi reciprocity at the glue prime `P`: whenever `a, d` are odd positive coprime
with `(a * d) % 4 = 1`, `J(a * d | ℓ) = 1`, `J(d * ℓ * P | a) = 1`, and `J(-a * ℓ * P | d) = 1`,
we have `legendreSym P (a * d) = 1`. -/
lemma jacobi_left_prime_eq_one {a d ℓ P : ℕ}
    (ha_odd : Odd a) (hd_odd : Odd d) (hℓ_odd : Odd ℓ) (hP_odd : Odd P)
    (hPp : P.Prime) (hmod4 : (a * d) % 4 = 1)
    (hj_ℓ : J(((a * d : ℕ) : ℤ) | ℓ) = 1)
    (hj_a : J((d : ℤ) * (ℓ : ℤ) * (P : ℤ) | a) = 1)
    (hj_d : J(-(a : ℤ) * (ℓ : ℤ) * (P : ℤ) | d) = 1) :
    @legendreSym P ⟨hPp⟩ ((a * d : ℕ) : ℤ) = 1 := by
  have : Fact P.Prime := ⟨hPp⟩
  rw [jacobiSym.legendreSym.to_jacobiSym,
    jacobiSym.quadratic_reciprocity_one_mod_four hmod4 hP_odd]
  have ha_ne : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Odd.pos ha_odd)
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Odd.pos hd_odd)
  have hℓ_ad : J((ℓ : ℤ) | a * d) = 1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hmod4 hℓ_odd]
    exact hj_ℓ
  have hprod_ad :
      J((d : ℤ) * (ℓ : ℤ) * (P : ℤ) | a) * J(-(a : ℤ) * (ℓ : ℤ) * (P : ℤ) | d) =
        (J((d : ℤ) | a) * J(-1 | d) * J((a : ℤ) | d)) *
          J((ℓ : ℤ) | a * d) * J((P : ℤ) | a * d) := by
    have h1 : ((d : ℤ) * (ℓ : ℤ) * (P : ℤ)) = (d : ℤ) * ((ℓ : ℤ) * (P : ℤ)) := by ring
    have h2 : (-(a : ℤ) * (ℓ : ℤ) * (P : ℤ)) = (-1 : ℤ) * ((a : ℤ) * ((ℓ : ℤ) * (P : ℤ))) := by
      ring
    rw [h1, h2, jacobiSym.mul_left, jacobiSym.mul_left,
      jacobiSym.mul_left (-1), jacobiSym.mul_left (a : ℤ), jacobiSym.mul_left (ℓ : ℤ),
      jacobiSym.mul_right' (ℓ : ℤ) ha_ne hd_ne, jacobiSym.mul_right' (P : ℤ) ha_ne hd_ne]
    ring
  have hrec_ad : J((d : ℤ) | a) * J(-1 | d) * J((a : ℤ) | d) = 1 := by
    have had_cases : (a % 4 = 1 ∧ d % 4 = 1) ∨ (a % 4 = 3 ∧ d % 4 = 3) := by
      have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by rcases ha_odd with ⟨ka, hka⟩; omega
      have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by rcases hd_odd with ⟨kd, hkd⟩; omega
      have hm : ((a % 4) * (d % 4)) % 4 = 1 := by rwa [← Nat.mul_mod]
      rcases ha4 with h1 | h1 <;> rcases hd4 with h2 | h2 <;>
        (rw [h1, h2] at hm; omega)
    rcases had_cases with ⟨ha1, hd1⟩ | ⟨ha3, hd3⟩
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hd1 ha_odd,
        jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_mod_four d, hd1]
      change J((a : ℤ) | d) * 1 * J((a : ℤ) | d) = 1
      -- Note `J(a | d) ≠ 0` since `hj_d = 1` implies `J(a | d) ≠ 0`:
      have hne0 : J((a : ℤ) | d) ≠ 0 := by
        intro h0
        have : J(-(a : ℤ) * (ℓ : ℤ) * (P : ℤ) | d) = 0 := by
          have hr : -(a : ℤ) * (ℓ : ℤ) * (P : ℤ) = (a : ℤ) * (-(ℓ : ℤ) * (P : ℤ)) := by ring
          rw [hr, jacobiSym.mul_left, h0, zero_mul]
        omega
      rcases jacobiSym.trichotomy (a : ℤ) d with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hd3 ha3,
        jacobiSym.at_neg_one hd_odd, ZMod.χ₄_nat_mod_four d, hd3]
      change -J((a : ℤ) | d) * (-1) * J((a : ℤ) | d) = 1
      have hne0 : J((a : ℤ) | d) ≠ 0 := by
        intro h0
        have : J(-(a : ℤ) * (ℓ : ℤ) * (P : ℤ) | d) = 0 := by
          have hr : -(a : ℤ) * (ℓ : ℤ) * (P : ℤ) = (a : ℤ) * (-(ℓ : ℤ) * (P : ℤ)) := by ring
          rw [hr, jacobiSym.mul_left, h0, zero_mul]
        omega
      rcases jacobiSym.trichotomy (a : ℤ) d with h0 | h1 | hm1
      · exact absurd h0 hne0
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
  rw [hj_a, hj_d, hrec_ad, hℓ_ad, one_mul, one_mul] at hprod_ad
  exact hprod_ad.symm

/-- Nonzero Jacobi symbol squared equals `1`. -/
lemma sq_eq_one_of_jacobi_ne_zero {a : ℤ} {b : ℕ} (hne : J(a | b) ≠ 0) :
    J(a | b) * J(a | b) = 1 := by
  rcases jacobiSym.trichotomy a b with h0 | h1 | hm1
  · exact absurd h0 hne
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- Quadratic reciprocity sign `(-1)^(((x - 1)/2) * ((y - 1)/2))` depending only on `x % 8, y % 8`. -/
def qrSignModEight (rx ry : ℕ) : ℤ :=
  if rx % 4 = 3 ∧ ry % 4 = 3 then -1 else 1

/-- Unit character `J(s | n)` for `s ∈ {1, -1}` depending only on `s` and `n % 8`. -/
def unitSignModEight (s : ℤ) (rn : ℕ) : ℤ :=
  if s = -1 ∧ rn % 4 = 3 then -1 else 1

/-- Dyadic character `J(2 | n)` depending only on `n % 8`. -/
def twoSignModEight (rn : ℕ) : ℤ :=
  if rn = 1 ∨ rn = 7 then 1 else -1

lemma jacobi_mul_swap_odd {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hne : J((x : ℤ) | y) ≠ 0) :
    J((x : ℤ) | y) * J((y : ℤ) | x) = qrSignModEight (x % 8) (y % 8) := by
  have hx4 : (x % 8) % 4 = x % 4 := by omega
  have hy4 : (y % 8) % 4 = y % 4 := by omega
  unfold qrSignModEight
  rw [hx4, hy4]
  by_cases hboth3 : x % 4 = 3 ∧ y % 4 = 3
  · simp only [hboth3, and_self, ↓reduceIte]
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hboth3.1 hboth3.2]
    have hne_yx : J((y : ℤ) | x) ≠ 0 := by
      intro h0
      rw [jacobiSym.quadratic_reciprocity_three_mod_four hboth3.1 hboth3.2, h0, neg_zero] at hne
      exact hne rfl
    have hsq := sq_eq_one_of_jacobi_ne_zero hne_yx
    linarith
  · simp only [hboth3, ↓reduceIte]
    have hx_cases : x % 4 = 1 ∨ y % 4 = 1 := by
      rcases hx with ⟨kx, rfl⟩
      rcases hy with ⟨ky, rfl⟩
      omega
    rcases hx_cases with hx1 | hy1
    · rw [← jacobiSym.quadratic_reciprocity_one_mod_four hx1 hy]
      exact sq_eq_one_of_jacobi_ne_zero hne
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hy1 hx]
      exact sq_eq_one_of_jacobi_ne_zero hne

/-- Universal right-ternary Jacobi reciprocity at the glue prime `P` for
`(s1 * N1) X1^2 + (s2 * N2) X2^2 + (2 * mp * P) X3^2 = 0`. -/
lemma jacobi_right_prime_eq_one {N1 N2 mp P : ℕ} {s1 s2 : ℤ}
    (hN1 : Odd N1) (hN2 : Odd N2) (hmp : Odd mp) (hP : Odd P) (hPp : P.Prime)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hnot_pos : ¬ (s1 = 1 ∧ s2 = 1))
    (hmod8 : (s1 * (N1 : ℤ) + s2 * (N2 : ℤ) + 2 * (mp : ℤ) * (P : ℤ)) % 8 = 0)
    (hcop_P1 : Nat.Coprime N1 P) (hcop_P2 : Nat.Coprime N2 P)
    (hj_mp : J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | mp) = 1)
    (hj_N1 : J(-2 * (mp : ℤ) * (s2 * (N2 : ℤ)) * (P : ℤ) | N1) = 1)
    (hj_N2 : J(-2 * (mp : ℤ) * (s1 * (N1 : ℤ)) * (P : ℤ) | N2) = 1) :
    @legendreSym P ⟨hPp⟩ (-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ))) = 1 := by
  have : Fact P.Prime := ⟨hPp⟩
  rw [jacobiSym.legendreSym.to_jacobiSym]
  have hs12 : (-s1 * s2) = 1 ∨ (-s1 * s2) = -1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
  have hms1 : (-s1) = 1 ∨ (-s1) = -1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hms2 : (-s2) = 1 ∨ (-s2) = -1 := by rcases hs2 with rfl | rfl <;> norm_num
  have htwo_sign : ∀ {n : ℕ}, Odd n → J(2 | n) = twoSignModEight (n % 8) := by
    intro n hn
    rw [jacobiSym.at_two hn, ZMod.χ₈_nat_mod_eight n]
    unfold twoSignModEight
    have hc : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
      rcases hn with ⟨k, rfl⟩; omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  have hunit_sign : ∀ {s : ℤ} {n : ℕ}, (s = 1 ∨ s = -1) → Odd n →
      J(s | n) = unitSignModEight s (n % 8) := by
    intro s n hs hn
    have hn4 : (n % 8) % 4 = n % 4 := by omega
    unfold unitSignModEight
    rw [hn4]
    rcases hs with rfl | rfl
    · simp [jacobiSym.one_left]
    · rw [jacobiSym.at_neg_one hn, ZMod.χ₄_nat_mod_four n]
      have hc : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn with ⟨k, rfl⟩; omega
      rcases hc with h | h <;> rw [h] <;> decide
  -- Expand each of the four Jacobi symbols into prime/odd factors:
  have hexp_P :
      J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | P) =
        J(-s1 * s2 | P) * J((N1 : ℤ) | P) * J((N2 : ℤ) | P) := by
    have hr : -(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) = (-s1 * s2) * ((N1 : ℤ) * (N2 : ℤ)) := by ring
    rw [hr, jacobiSym.mul_left (-s1 * s2), jacobiSym.mul_left (N1 : ℤ)]
    ring
  have hexp_mp :
      J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | mp) =
        J(-s1 * s2 | mp) * J((N1 : ℤ) | mp) * J((N2 : ℤ) | mp) := by
    have hr : -(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) = (-s1 * s2) * ((N1 : ℤ) * (N2 : ℤ)) := by ring
    rw [hr, jacobiSym.mul_left (-s1 * s2), jacobiSym.mul_left (N1 : ℤ)]
    ring
  have hexp_N1 :
      J(-2 * (mp : ℤ) * (s2 * (N2 : ℤ)) * (P : ℤ) | N1) =
        J(-s2 | N1) * J(2 | N1) * J((mp : ℤ) | N1) * J((N2 : ℤ) | N1) * J((P : ℤ) | N1) := by
    have hr : -2 * (mp : ℤ) * (s2 * (N2 : ℤ)) * (P : ℤ) =
        (-s2) * (2 * ((mp : ℤ) * ((N2 : ℤ) * (P : ℤ)))) := by ring
    rw [hr, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
    ring
  have hexp_N2 :
      J(-2 * (mp : ℤ) * (s1 * (N1 : ℤ)) * (P : ℤ) | N2) =
        J(-s1 | N2) * J(2 | N2) * J((mp : ℤ) | N2) * J((N1 : ℤ) | N2) * J((P : ℤ) | N2) := by
    have hr : -2 * (mp : ℤ) * (s1 * (N1 : ℤ)) * (P : ℤ) =
        (-s1) * (2 * ((mp : ℤ) * ((N1 : ℤ) * (P : ℤ)))) := by ring
    rw [hr, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
    ring
  -- Non-vanishing of the five paired Jacobi factors:
  have hne_N1_P : J((N1 : ℤ) | P) ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    intro h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp ((legendreSym.eq_zero_iff P _).mp h0)
    have hP_dvd : P ∣ N1 := Int.ofNat_dvd.mp hdvd
    exact hPp.ne_one (hcop_P1.gcd_eq_one ▸ Nat.dvd_gcd hP_dvd (dvd_refl P) |> Nat.dvd_one.mp)
  have hne_N2_P : J((N2 : ℤ) | P) ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    intro h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp ((legendreSym.eq_zero_iff P _).mp h0)
    have hP_dvd : P ∣ N2 := Int.ofNat_dvd.mp hdvd
    exact hPp.ne_one (hcop_P2.gcd_eq_one ▸ Nat.dvd_gcd hP_dvd (dvd_refl P) |> Nat.dvd_one.mp)
  have hne_N1_mp : J((N1 : ℤ) | mp) ≠ 0 := by
    intro h0; rw [hexp_mp, h0] at hj_mp; norm_num at hj_mp
  have hne_N2_mp : J((N2 : ℤ) | mp) ≠ 0 := by
    intro h0; rw [hexp_mp, h0] at hj_mp; norm_num at hj_mp
  have hne_N1_N2 : J((N1 : ℤ) | N2) ≠ 0 := by
    intro h0; rw [hexp_N2, h0] at hj_N2; norm_num at hj_N2
  -- Multiply target by `1 = hj_mp * hj_N1 * hj_N2` and pair all five reciprocity swaps!
  calc J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | P)
      = J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | P) *
          J(-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ)) | mp) *
          J(-2 * (mp : ℤ) * (s2 * (N2 : ℤ)) * (P : ℤ) | N1) *
          J(-2 * (mp : ℤ) * (s1 * (N1 : ℤ)) * (P : ℤ) | N2) := by
        rw [hj_mp, hj_N1, hj_N2]; ring
    _ = J(-s1 * s2 | P) * J(-s1 * s2 | mp) * J(-s2 | N1) * J(2 | N1) * J(-s1 | N2) * J(2 | N2) *
          (J((N1 : ℤ) | P) * J((P : ℤ) | N1)) *
          (J((N2 : ℤ) | P) * J((P : ℤ) | N2)) *
          (J((N1 : ℤ) | mp) * J((mp : ℤ) | N1)) *
          (J((N2 : ℤ) | mp) * J((mp : ℤ) | N2)) *
          (J((N1 : ℤ) | N2) * J((N2 : ℤ) | N1)) := by
        rw [hexp_P, hexp_mp, hexp_N1, hexp_N2]; ring
    _ = unitSignModEight (-s1 * s2) (P % 8) *
          unitSignModEight (-s1 * s2) (mp % 8) *
          unitSignModEight (-s2) (N1 % 8) *
          twoSignModEight (N1 % 8) *
          unitSignModEight (-s1) (N2 % 8) *
          twoSignModEight (N2 % 8) *
          qrSignModEight (N1 % 8) (P % 8) *
          qrSignModEight (N2 % 8) (P % 8) *
          qrSignModEight (N1 % 8) (mp % 8) *
          qrSignModEight (N2 % 8) (mp % 8) *
          qrSignModEight (N1 % 8) (N2 % 8) := by
        rw [hunit_sign hs12 hP, hunit_sign hs12 hmp, hunit_sign hms2 hN1, htwo_sign hN1,
          hunit_sign hms1 hN2, htwo_sign hN2,
          jacobi_mul_swap_odd hN1 hP hne_N1_P,
          jacobi_mul_swap_odd hN2 hP hne_N2_P,
          jacobi_mul_swap_odd hN1 hmp hne_N1_mp,
          jacobi_mul_swap_odd hN2 hmp hne_N2_mp,
          jacobi_mul_swap_odd hN1 hN2 hne_N1_N2]
    _ = 1 := by
        -- Pure finite case check on `(N1 % 8, N2 % 8, mp % 8, P % 8) ∈ {1, 3, 5, 7}^4` and `s1, s2`:
        have hmod8_rem :
            (s1 * ((N1 % 8 : ℕ) : ℤ) + s2 * ((N2 % 8 : ℕ) : ℤ) +
              2 * ((mp % 8 : ℕ) : ℤ) * ((P % 8 : ℕ) : ℤ)) % 8 = 0 := by
          have hdvd8 : (8 : ℤ) ∣
              ((s1 * ((N1 % 8 : ℕ) : ℤ) + s2 * ((N2 % 8 : ℕ) : ℤ) +
                  2 * ((mp % 8 : ℕ) : ℤ) * ((P % 8 : ℕ) : ℤ)) -
               (s1 * (N1 : ℤ) + s2 * (N2 : ℤ) + 2 * (mp : ℤ) * (P : ℤ))) := by
            have h1 : (8 : ℤ) ∣ (((N1 % 8 : ℕ) : ℤ) - (N1 : ℤ)) := by
              have hz := Int.natCast_emod N1 8
              change (N1 : ℤ) % 8 = ((N1 % 8 : ℕ) : ℤ) at hz
              exact Int.dvd_of_emod_eq_zero (by omega)
            have h2 : (8 : ℤ) ∣ (((N2 % 8 : ℕ) : ℤ) - (N2 : ℤ)) := by
              have hz := Int.natCast_emod N2 8
              change (N2 : ℤ) % 8 = ((N2 % 8 : ℕ) : ℤ) at hz
              exact Int.dvd_of_emod_eq_zero (by omega)
            have h3 : (8 : ℤ) ∣ (((mp % 8 : ℕ) : ℤ) - (mp : ℤ)) := by
              have hz := Int.natCast_emod mp 8
              change (mp : ℤ) % 8 = ((mp % 8 : ℕ) : ℤ) at hz
              exact Int.dvd_of_emod_eq_zero (by omega)
            have h4 : (8 : ℤ) ∣ (((P % 8 : ℕ) : ℤ) - (P : ℤ)) := by
              have hz := Int.natCast_emod P 8
              change (P : ℤ) % 8 = ((P % 8 : ℕ) : ℤ) at hz
              exact Int.dvd_of_emod_eq_zero (by omega)
            have hid :
                (s1 * ((N1 % 8 : ℕ) : ℤ) + s2 * ((N2 % 8 : ℕ) : ℤ) +
                    2 * ((mp % 8 : ℕ) : ℤ) * ((P % 8 : ℕ) : ℤ)) -
                  (s1 * (N1 : ℤ) + s2 * (N2 : ℤ) + 2 * (mp : ℤ) * (P : ℤ)) =
                s1 * (((N1 % 8 : ℕ) : ℤ) - (N1 : ℤ)) +
                s2 * (((N2 % 8 : ℕ) : ℤ) - (N2 : ℤ)) +
                2 * ((mp % 8 : ℕ) : ℤ) * (((P % 8 : ℕ) : ℤ) - (P : ℤ)) +
                2 * (P : ℤ) * (((mp % 8 : ℕ) : ℤ) - (mp : ℤ)) := by ring
            rw [hid]
            exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _))
              (dvd_mul_of_dvd_right h4 _)) (dvd_mul_of_dvd_right h3 _)
          rcases hdvd8 with ⟨k, hk⟩
          omega
        have hc1 : N1 % 8 = 1 ∨ N1 % 8 = 3 ∨ N1 % 8 = 5 ∨ N1 % 8 = 7 := by
          rcases hN1 with ⟨k, rfl⟩; omega
        have hc2 : N2 % 8 = 1 ∨ N2 % 8 = 3 ∨ N2 % 8 = 5 ∨ N2 % 8 = 7 := by
          rcases hN2 with ⟨k, rfl⟩; omega
        have hcm : mp % 8 = 1 ∨ mp % 8 = 3 ∨ mp % 8 = 5 ∨ mp % 8 = 7 := by
          rcases hmp with ⟨k, rfl⟩; omega
        have hcP : P % 8 = 1 ∨ P % 8 = 3 ∨ P % 8 = 5 ∨ P % 8 = 7 := by
          rcases hP with ⟨k, rfl⟩; omega
        generalize N1 % 8 = r1 at hc1 hmod8_rem ⊢
        generalize N2 % 8 = r2 at hc2 hmod8_rem ⊢
        generalize mp % 8 = rm at hcm hmod8_rem ⊢
        generalize P % 8 = rP at hcP hmod8_rem ⊢
        have hfin : ∀ (a1 a2 am aP : Fin 8) (e1 e2 : Bool),
            let v1 := a1.val; let v2 := a2.val; let vm := am.val; let vP := aP.val
            let z1 : ℤ := if e1 then 1 else -1
            let z2 : ℤ := if e2 then 1 else -1
            v1 % 2 = 1 → v2 % 2 = 1 → vm % 2 = 1 → vP % 2 = 1 →
            ¬ (e1 = true ∧ e2 = true) →
            (z1 * (v1 : ℤ) + z2 * (v2 : ℤ) + 2 * (vm : ℤ) * (vP : ℤ)) % 8 = 0 →
            unitSignModEight (-z1 * z2) vP *
              unitSignModEight (-z1 * z2) vm *
              unitSignModEight (-z2) v1 *
              twoSignModEight v1 *
              unitSignModEight (-z1) v2 *
              twoSignModEight v2 *
              qrSignModEight v1 vP *
              qrSignModEight v2 vP *
              qrSignModEight v1 vm *
              qrSignModEight v2 vm *
              qrSignModEight v1 v2 = 1 := by decide
        have hr1_lt : r1 < 8 := by rcases hc1 with h | h | h | h <;> omega
        have hr2_lt : r2 < 8 := by rcases hc2 with h | h | h | h <;> omega
        have hrm_lt : rm < 8 := by rcases hcm with h | h | h | h <;> omega
        have hrP_lt : rP < 8 := by rcases hcP with h | h | h | h <;> omega
        have hr1_odd : r1 % 2 = 1 := by rcases hc1 with h | h | h | h <;> omega
        have hr2_odd : r2 % 2 = 1 := by rcases hc2 with h | h | h | h <;> omega
        have hrm_odd : rm % 2 = 1 := by rcases hcm with h | h | h | h <;> omega
        have hrP_odd : rP % 2 = 1 := by rcases hcP with h | h | h | h <;> omega
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
        · exact absurd ⟨rfl, rfl⟩ hnot_pos
        · exact hfin ⟨r1, hr1_lt⟩ ⟨r2, hr2_lt⟩ ⟨rm, hrm_lt⟩ ⟨rP, hrP_lt⟩ true false
            hr1_odd hr2_odd hrm_odd hrP_odd (by decide) hmod8_rem
        · exact hfin ⟨r1, hr1_lt⟩ ⟨r2, hr2_lt⟩ ⟨rm, hrm_lt⟩ ⟨rP, hrP_lt⟩ false true
            hr1_odd hr2_odd hrm_odd hrP_odd (by decide) hmod8_rem
        · exact hfin ⟨r1, hr1_lt⟩ ⟨r2, hr2_lt⟩ ⟨rm, hrm_lt⟩ ⟨rP, hrP_lt⟩ false false
            hr1_odd hr2_odd hrm_odd hrP_odd (by decide) hmod8_rem


/-- Wrapper around `legendre_ternary_isotropic` accepting `+1` Legendre symbols at prime divisors of
`a, b, d`. -/
lemma legendre_ternary_of_prime_symbols {a b d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hasq : Squarefree a) (hbsq : Squarefree b) (hdsq : Squarefree d)
    (hab : Nat.Coprime a b) (had : Nat.Coprime a d) (hbd : Nat.Coprime b d)
    (hpa : ∀ p : ℕ, ∀ (hp : p.Prime), p ∣ a → @legendreSym p ⟨hp⟩ ((d : ℤ) * (b : ℤ)) = 1)
    (hpb : ∀ p : ℕ, ∀ (hp : p.Prime), p ∣ b → @legendreSym p ⟨hp⟩ ((d : ℤ) * (a : ℤ)) = 1)
    (hpd : ∀ p : ℕ, ∀ (hp : p.Prime), p ∣ d → @legendreSym p ⟨hp⟩ (-(a : ℤ) * (b : ℤ)) = 1) :
    ∃ X Y Z : ℤ, Z ≠ 0 ∧ (a : ℤ) * X ^ 2 + (b : ℤ) * Y ^ 2 = (d : ℤ) * Z ^ 2 := by
  have hsq_of_leg : ∀ {p : ℕ} (hp : p.Prime) {c : ℤ},
      @legendreSym p ⟨hp⟩ c = 1 → ∃ u : ℤ, (p : ℤ) ∣ (u ^ 2 - c) := by
    intro p hp c hleg
    have : Fact p.Prime := ⟨hp⟩
    have hc_ne : (c : ZMod p) ≠ 0 := by
      intro h0
      have := (legendreSym.eq_zero_iff p c).mpr h0
      omega
    obtain ⟨z, hz⟩ := (legendreSym.eq_one_iff p hc_ne).mp hleg
    refine ⟨(z.val : ℤ), ?_⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [ZMod.natCast_zmod_val z, sq, ← hz, sub_self]
  obtain ⟨uA, huA⟩ := exists_sq_sub_dvd_of_squarefree_primes hasq ((d : ℤ) * (b : ℤ))
    fun p hp hpdvd => hsq_of_leg hp (hpa p hp hpdvd)
  obtain ⟨uB, huB⟩ := exists_sq_sub_dvd_of_squarefree_primes hbsq ((d : ℤ) * (a : ℤ))
    fun p hp hpdvd => hsq_of_leg hp (hpb p hp hpdvd)
  obtain ⟨uD, huD_sub⟩ := exists_sq_sub_dvd_of_squarefree_primes hdsq (-(a : ℤ) * (b : ℤ))
    fun p hp hpdvd => hsq_of_leg hp (hpd p hp hpdvd)
  have huD : (d : ℤ) ∣ (uD ^ 2 + (a : ℤ) * (b : ℤ)) := by
    have : uD ^ 2 + (a : ℤ) * (b : ℤ) = uD ^ 2 - (-(a : ℤ) * (b : ℤ)) := by ring
    rwa [this]
  exact legendre_ternary_isotropic ha hb hd hasq hbsq hdsq hab had hbd huA huB huD

/-- Left-ternary solver producing `(X, Y, Z)` with **`Z ≠ 0`** solving
`a * X^2 + (ℓ * P) * Z^2 = d * Y^2` once `legendreSym ℓ (a * d) = 1` and the prime-factor Legendre
symbols modulo `a` and `d` hold. -/
lemma left_ternary_isotropic_with_nonzero_glue {a d ℓ P : ℕ}
    (ha_odd : Odd a) (hd_odd : Odd d) (hℓp : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hPp : P.Prime) (hP_odd : Odd P) (hℓ_ne_P : ℓ ≠ P)
    (hasq : Squarefree a) (hdsq : Squarefree d)
    (had : Nat.Coprime a d) (haℓ : Nat.Coprime a ℓ) (hdℓ : Nat.Coprime d ℓ)
    (haP : Nat.Coprime a P) (hdP : Nat.Coprime d P)
    (hmod4 : (a * d) % 4 = 1)
    (hleg_ℓ : @legendreSym ℓ ⟨hℓp⟩ ((a * d : ℕ) : ℤ) = 1)
    (hpa : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ a →
      @legendreSym q ⟨hq⟩ ((d : ℤ) * (ℓ : ℤ) * (P : ℤ)) = 1)
    (hpd : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ d →
      @legendreSym q ⟨hq⟩ (-(a : ℤ) * (ℓ : ℤ) * (P : ℤ)) = 1) :
    ∃ X Y Z : ℤ, Z ≠ 0 ∧
      (a : ℤ) * X ^ 2 + ((ℓ * P : ℕ) : ℤ) * Z ^ 2 = (d : ℤ) * Y ^ 2 := by
  have ha_pos : 0 < a := Odd.pos ha_odd
  have hd_pos : 0 < d := Odd.pos hd_odd
  have hcop_ℓP : Nat.Coprime ℓ P := hℓp.coprime_iff_not_dvd.mpr fun hdvd =>
    hℓ_ne_P ((Nat.dvd_prime hPp).mp hdvd |>.resolve_left hℓp.ne_one)
  have hb_pos : 0 < ℓ * P := Nat.mul_pos hℓp.pos hPp.pos
  have hb_sq : Squarefree (ℓ * P) :=
    (Nat.squarefree_mul hcop_ℓP).mpr ⟨(prime_squarefree hℓp), (prime_squarefree hPp)⟩
  have hj_ℓ : J(((a * d : ℕ) : ℤ) | ℓ) = 1 := by
    have : Fact ℓ.Prime := ⟨hℓp⟩
    rwa [← jacobiSym.legendreSym.to_jacobiSym]
  have hj_a : J((d : ℤ) * (ℓ : ℤ) * (P : ℤ) | a) = 1 :=
    jacobi_eq_one_of_squarefree_primes hasq _ hpa
  have hj_d : J(-(a : ℤ) * (ℓ : ℤ) * (P : ℤ) | d) = 1 :=
    jacobi_eq_one_of_squarefree_primes hdsq _ hpd
  have hleg_P : @legendreSym P ⟨hPp⟩ ((a * d : ℕ) : ℤ) = 1 :=
    jacobi_left_prime_eq_one ha_odd hd_odd hℓ_odd hP_odd hPp hmod4 hj_ℓ hj_a hj_d
  obtain ⟨X0, Z0, Y0, hY0_ne, heq0⟩ := legendre_ternary_of_prime_symbols
    ha_pos hb_pos hd_pos hasq hb_sq hdsq
    (haℓ.mul_right haP) had (hdℓ.symm.mul_left hdP.symm)
    (fun q hq hqd => by
      have : ((d : ℤ) * ((ℓ * P : ℕ) : ℤ)) = (d : ℤ) * (ℓ : ℤ) * (P : ℤ) := by push_cast; ring
      rw [this]; exact hpa q hq hqd)
    (fun q hq hqd => by
      have hr : (d : ℤ) * (a : ℤ) = ((a * d : ℕ) : ℤ) := by push_cast; ring
      rw [hr]
      rcases hq.dvd_mul.mp hqd with hqℓ | hqP
      · have hqe : q = ℓ := (Nat.dvd_prime hℓp).mp hqℓ |>.resolve_left hq.ne_one
        subst q; exact hleg_ℓ
      · have hqe : q = P := (Nat.dvd_prime hPp).mp hqP |>.resolve_left hq.ne_one
        subst q; exact hleg_P)
    (fun q hq hqd => by
      have : (-(a : ℤ) * ((ℓ * P : ℕ) : ℤ)) = -(a : ℤ) * (ℓ : ℤ) * (P : ℤ) := by push_cast; ring
      rw [this]; exact hpd q hq hqd)
  -- Move to `Z ≠ 0` via `ternary_move_both_outer_nonzero` on `(-d) * Y^2 + a * X^2 + (ℓ * P) * Z^2 = 0`:
  have haZ : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha_pos)
  have hdZ : (-(d : ℤ)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd_pos))
  have hbZ : ((ℓ * P : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb_pos)
  have hne_outer : (-(d : ℤ)) ≠ ((ℓ * P : ℕ) : ℤ) := by
    have : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    have : (0 : ℤ) < ((ℓ * P : ℕ) : ℤ) := by exact_mod_cast hb_pos
    omega
  obtain ⟨Y1, X1, Z1, _, hZ1_ne, heq1⟩ :=
    ternary_move_both_outer_nonzero (W := Y0) (Y := X0) (Z := Z0)
      hdZ haZ hbZ hne_outer (Or.inl hY0_ne) (by linarith)
  exact ⟨X1, Y1, Z1, hZ1_ne, by linarith⟩

/-- Right-ternary solver producing `(W, Y, Z)` with **both `W ≠ 0` and `Z ≠ 0`** solving
`(s1 * N1) * W^2 + (s2 * N2) * Y^2 + (2 * mp * P) * Z^2 = 0`. -/
lemma signed_right_ternary_isotropic {N1 N2 mp P : ℕ} {s1 s2 : ℤ}
    (hN1_odd : Odd N1) (hN2_odd : Odd N2) (hmp_odd : Odd mp)
    (hPp : P.Prime) (hP_odd : Odd P)
    (hN1_sq : Squarefree N1) (hN2_sq : Squarefree N2) (hmp_sq : Squarefree mp)
    (hcop12 : Nat.Coprime N1 N2) (hcop1m : Nat.Coprime N1 mp) (hcop2m : Nat.Coprime N2 mp)
    (hcop1P : Nat.Coprime N1 P) (hcop2P : Nat.Coprime N2 P) (hcopmP : Nat.Coprime mp P)
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hnot_pos : ¬ (s1 = 1 ∧ s2 = 1))
    (hmod8 : (s1 * (N1 : ℤ) + s2 * (N2 : ℤ) + 2 * (mp : ℤ) * (P : ℤ)) % 8 = 0)
    (hpmp : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ mp →
      @legendreSym q ⟨hq⟩ (-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ))) = 1)
    (hpN1 : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ N1 →
      @legendreSym q ⟨hq⟩ (-2 * (mp : ℤ) * (s2 * (N2 : ℤ)) * (P : ℤ)) = 1)
    (hpN2 : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ N2 →
      @legendreSym q ⟨hq⟩ (-2 * (mp : ℤ) * (s1 * (N1 : ℤ)) * (P : ℤ)) = 1) :
    ∃ W Y Z : ℤ, W ≠ 0 ∧ Z ≠ 0 ∧
      (s1 * (N1 : ℤ)) * W ^ 2 + (s2 * (N2 : ℤ)) * Y ^ 2 +
        (2 * (mp : ℤ) * (P : ℤ)) * Z ^ 2 = 0 := by
  have hN1_pos : 0 < N1 := Odd.pos hN1_odd
  have hN2_pos : 0 < N2 := Odd.pos hN2_odd
  have hmp_pos : 0 < mp := Odd.pos hmp_odd
  have hj_mp := jacobi_eq_one_of_squarefree_primes hmp_sq _ hpmp
  have hj_N1 := jacobi_eq_one_of_squarefree_primes hN1_sq _ hpN1
  have hj_N2 := jacobi_eq_one_of_squarefree_primes hN2_sq _ hpN2
  have hleg_P : @legendreSym P ⟨hPp⟩ (-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ))) = 1 :=
    jacobi_right_prime_eq_one hN1_odd hN2_odd hmp_odd hP_odd hPp hs1 hs2 hnot_pos hmod8
      hcop1P hcop2P hj_mp hj_N1 hj_N2
  let M3 : ℕ := 2 * mp * P
  have hM3_pos : 0 < M3 := Nat.mul_pos (Nat.mul_pos (by omega) hmp_pos) hPp.pos
  have hcop_2_mp : Nat.Coprime 2 mp := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    rcases hmp_odd with ⟨k, hk⟩; omega
  have hcop_2_P : Nat.Coprime 2 P := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    rcases hP_odd with ⟨k, hk⟩; omega
  have hM3_sq : Squarefree M3 := by
    have hs1_sq : Squarefree (2 * mp) :=
      (Nat.squarefree_mul hcop_2_mp).mpr ⟨(prime_squarefree Nat.prime_two), hmp_sq⟩
    exact (Nat.squarefree_mul (hcop_2_P.mul_left hcopmP)).mpr ⟨hs1_sq, (prime_squarefree hPp)⟩
  have hcop_1_2 : Nat.Coprime N1 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    rcases hN1_odd with ⟨k, hk⟩; omega).symm
  have hcop_2_2 : Nat.Coprime N2 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    rcases hN2_odd with ⟨k, hk⟩; omega).symm
  have hcop1_M3 : Nat.Coprime N1 M3 := (hcop_1_2.mul_right hcop1m).mul_right hcop1P
  have hcop2_M3 : Nat.Coprime N2 M3 := (hcop_2_2.mul_right hcop2m).mul_right hcop2P
  have hleg_two_odd : ∀ {c : ℤ}, c % 2 ≠ 0 → @legendreSym 2 ⟨Nat.prime_two⟩ c = 1 := by
    intro c hcodd
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc1 : (c : ZMod 2) = 1 := by
      have hm : c % 2 = 1 := by omega
      have hdiv := (Int.emod_add_mul_ediv c 2).symm
      rw [hm] at hdiv
      have hz := congrArg (fun x : ℤ => (x : ZMod 2)) hdiv
      push_cast at hz
      have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h20, zero_mul, add_zero] at hz
      exact hz
    apply (legendreSym.eq_one_iff 2 (by rw [hc1]; exact one_ne_zero)).mpr
    exact ⟨1, by rw [hc1, mul_one]⟩
  have hM3_prime : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ M3 →
      @legendreSym q ⟨hq⟩ (-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ))) = 1 := by
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with hq2m | hqP
    · rcases hq.dvd_mul.mp hq2m with hq2 | hqmp
      · have hqe : q = 2 := (Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one
        subst q
        apply hleg_two_odd
        have hprod_odd : Odd (N1 * N2) := hN1_odd.mul hN2_odd
        have h12 : ((N1 : ℤ) * (N2 : ℤ)) % 2 = 1 := by
          have : (((N1 * N2 : ℕ) : ℤ)) % 2 = 1 := by
            rcases hprod_odd with ⟨k, hk⟩; omega
          push_cast at this; exact this
        have hsign : (-(s1 * (N1 : ℤ)) * (s2 * (N2 : ℤ))) =
            ((-s1 * s2) : ℤ) * ((N1 : ℤ) * (N2 : ℤ)) := by ring
        rw [hsign]
        have hs_cases : (-s1 * s2) = 1 ∨ (-s1 * s2) = -1 := by
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
        rcases hs_cases with hs_eq | hs_eq <;> rw [hs_eq] <;> omega
      · exact hpmp q hq hqmp
    · have hqe : q = P := (Nat.dvd_prime hPp).mp hqP |>.resolve_left hq.ne_one
      subst q
      exact hleg_P
  obtain ⟨W0, Y0, Z0, hnz0, heq0⟩ :
      ∃ W0 Y0 Z0 : ℤ, (W0 ≠ 0 ∨ Y0 ≠ 0 ∨ Z0 ≠ 0) ∧
        (s1 * (N1 : ℤ)) * W0 ^ 2 + (s2 * (N2 : ℤ)) * Y0 ^ 2 +
          (2 * (mp : ℤ) * (P : ℤ)) * Z0 ^ 2 = 0 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hnot_pos
    · -- `s1 = 1, s2 = -1`: `N1 * W^2 + M3 * Z^2 = N2 * Y^2`
      obtain ⟨W, Z, Y, hYne, heq⟩ := legendre_ternary_of_prime_symbols
        hN1_pos hM3_pos hN2_pos hN1_sq hM3_sq hN2_sq hcop1_M3 hcop12 hcop2_M3.symm
        (fun q hq hqd => by
          have hr : (N2 : ℤ) * (M3 : ℤ) = -2 * (mp : ℤ) * ((-1 : ℤ) * (N2 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN1 q hq hqd)
        (fun q hq hqd => by
          have hr : (N2 : ℤ) * (N1 : ℤ) = -((1 : ℤ) * (N1 : ℤ)) * ((-1 : ℤ) * (N2 : ℤ)) := by ring
          rw [hr]; exact hM3_prime q hq hqd)
        (fun q hq hqd => by
          have hr : -(N1 : ℤ) * (M3 : ℤ) = -2 * (mp : ℤ) * ((1 : ℤ) * (N1 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN2 q hq hqd)
      refine ⟨W, Y, Z, Or.inr (Or.inl hYne), ?_⟩
      have hM3Z : (M3 : ℤ) = 2 * (mp : ℤ) * (P : ℤ) := by simp [M3]
      rw [hM3Z] at heq; linarith
    · -- `s1 = -1, s2 = 1`: `N2 * Y^2 + M3 * Z^2 = N1 * W^2`
      obtain ⟨Y, Z, W, hWne, heq⟩ := legendre_ternary_of_prime_symbols
        hN2_pos hM3_pos hN1_pos hN2_sq hM3_sq hN1_sq hcop2_M3 hcop12.symm hcop1_M3.symm
        (fun q hq hqd => by
          have hr : (N1 : ℤ) * (M3 : ℤ) = -2 * (mp : ℤ) * ((-1 : ℤ) * (N1 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN2 q hq hqd)
        (fun q hq hqd => by
          have hr : (N1 : ℤ) * (N2 : ℤ) = -((-1 : ℤ) * (N1 : ℤ)) * ((1 : ℤ) * (N2 : ℤ)) := by ring
          rw [hr]; exact hM3_prime q hq hqd)
        (fun q hq hqd => by
          have hr : -(N2 : ℤ) * (M3 : ℤ) = -2 * (mp : ℤ) * ((1 : ℤ) * (N2 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN1 q hq hqd)
      refine ⟨W, Y, Z, Or.inl hWne, ?_⟩
      have hM3Z : (M3 : ℤ) = 2 * (mp : ℤ) * (P : ℤ) := by simp [M3]
      rw [hM3Z] at heq; linarith
    · -- `s1 = -1, s2 = -1`: `N1 * W^2 + N2 * Y^2 = M3 * Z^2`
      obtain ⟨W, Y, Z, hZne, heq⟩ := legendre_ternary_of_prime_symbols
        hN1_pos hN2_pos hM3_pos hN1_sq hN2_sq hM3_sq hcop12 hcop1_M3 hcop2_M3
        (fun q hq hqd => by
          have hr : (M3 : ℤ) * (N2 : ℤ) = -2 * (mp : ℤ) * ((-1 : ℤ) * (N2 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN1 q hq hqd)
        (fun q hq hqd => by
          have hr : (M3 : ℤ) * (N1 : ℤ) = -2 * (mp : ℤ) * ((-1 : ℤ) * (N1 : ℤ)) * (P : ℤ) := by
            dsimp [M3]; push_cast; ring
          rw [hr]; exact hpN2 q hq hqd)
        (fun q hq hqd => by
          have hr : -(N1 : ℤ) * (N2 : ℤ) = -((-1 : ℤ) * (N1 : ℤ)) * ((-1 : ℤ) * (N2 : ℤ)) := by
            ring
          rw [hr]; exact hM3_prime q hq hqd)
      refine ⟨W, Y, Z, Or.inr (Or.inr hZne), ?_⟩
      have hM3Z : (M3 : ℤ) = 2 * (mp : ℤ) * (P : ℤ) := by simp [M3]
      rw [hM3Z] at heq; linarith
  have hα_ne : s1 * (N1 : ℤ) ≠ 0 :=
    mul_ne_zero (by rcases hs1 with rfl | rfl <;> norm_num)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN1_pos))
  have hβ_ne : s2 * (N2 : ℤ) ≠ 0 :=
    mul_ne_zero (by rcases hs2 with rfl | rfl <;> norm_num)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN2_pos))
  have hγ_ne : (2 * (mp : ℤ) * (P : ℤ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmp_pos)))
      (Nat.cast_ne_zero.mpr hPp.ne_zero)
  have hα_ne_γ : s1 * (N1 : ℤ) ≠ 2 * (mp : ℤ) * (P : ℤ) := by
    intro heq_par
    have h1 : (N1 : ℤ) % 2 = 1 := by rcases hN1_odd with ⟨k, hk⟩; omega
    have h2 : (2 * (mp : ℤ) * (P : ℤ)) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 ((mp : ℤ) * (P : ℤ))
    rcases hs1 with rfl | rfl <;> omega
  exact ternary_move_both_outer_nonzero (W := W0) (Y := Y0) (Z := Z0)
    hα_ne hβ_ne hγ_ne hα_ne_γ hnz0 heq0

/-- Odd residue mod `8` helper: whenever `(s1 * N1 + s2 * N2) % 4 = 2` and `mp` is odd, there exists
an odd residue `r8 < 8` (`Nat.Coprime r8 8`) such that every `P ≡ r8 [MOD 8]` satisfies
`(s1 * N1 + s2 * N2 + 2 * mp * P) % 8 = 0`. -/
lemma exists_mod_eight_glue_residue {N1 N2 mp : ℕ} {s1 s2 : ℤ}
    (hmp : Odd mp) (hmod4 : (s1 * (N1 : ℤ) + s2 * (N2 : ℤ)) % 4 = 2) :
    ∃ r8 : ℕ, r8 < 8 ∧ Nat.Coprime r8 8 ∧
      ∀ P : ℕ, P ≡ r8 [MOD 8] →
        (s1 * (N1 : ℤ) + s2 * (N2 : ℤ) + 2 * (mp : ℤ) * (P : ℤ)) % 8 = 0 := by
  let Δ : ℤ := s1 * (N1 : ℤ) + s2 * (N2 : ℤ)
  have hΔ8 : Δ % 8 = 2 ∨ Δ % 8 = 6 := by dsimp [Δ] at *; omega
  have hmp8 : (mp : ℤ) % 8 = 1 ∨ (mp : ℤ) % 8 = 3 ∨ (mp : ℤ) % 8 = 5 ∨ (mp : ℤ) % 8 = 7 := by
    rcases hmp with ⟨k, rfl⟩; omega
  obtain ⟨r8, hr8_cases, hr8_eq⟩ :
      ∃ r8 : ℕ, (r8 = 1 ∨ r8 = 3) ∧ (Δ + 2 * (mp : ℤ) * (r8 : ℤ)) % 8 = 0 := by
    by_cases h1 : (Δ + 2 * (mp : ℤ) * 1) % 8 = 0
    · exact ⟨1, Or.inl rfl, h1⟩
    · refine ⟨3, Or.inr rfl, ?_⟩
      rcases hΔ8 with ha | ha <;> rcases hmp8 with hb | hb | hb | hb <;> omega
  have hr8_lt : r8 < 8 := by rcases hr8_cases with rfl | rfl <;> omega
  have hr8_cop : Nat.Coprime r8 8 := by rcases hr8_cases with rfl | rfl <;> decide
  refine ⟨r8, hr8_lt, hr8_cop, ?_⟩
  intro P hP
  have hP8 : (P : ℤ) % 8 = (r8 : ℤ) := by
    have hm : P % 8 = r8 % 8 := hP
    rw [Nat.mod_eq_of_lt hr8_lt] at hm
    have hz := Int.natCast_emod P 8
    change (P : ℤ) % 8 = ((P % 8 : ℕ) : ℤ) at hz
    rw [hz, hm]
  have hdiff : (8 : ℤ) ∣ ((Δ + 2 * (mp : ℤ) * (P : ℤ)) - (Δ + 2 * (mp : ℤ) * (r8 : ℤ))) := by
    have hr : (Δ + 2 * (mp : ℤ) * (P : ℤ)) - (Δ + 2 * (mp : ℤ) * (r8 : ℤ)) =
        2 * (mp : ℤ) * ((P : ℤ) - (r8 : ℤ)) := by ring
    rw [hr]
    have h8P : (8 : ℤ) ∣ ((P : ℤ) - (r8 : ℤ)) := by
      apply Int.dvd_of_emod_eq_zero
      omega
    exact dvd_mul_of_dvd_right h8P _
  rcases hdiff with ⟨k, hk⟩
  dsimp [Δ] at hr8_eq hk
  omega

/-- Unified Serre two-ternary Dirichlet gluing solver for Cases I & IV (both `τ = 0` and `τ = τ₁`):
solves `(2 * εK * w * ℓ) * (R^2 - UA * S^2) = T0 - UA * Y^2` over `ℚ`. -/
theorem exists_canonical_quaternary_gluing {w ℓ UA : ℕ} {εK : ℤ}
    {T0 : ℚ} {uT2 vT2 uTW vTW : ℤ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hℓp : ℓ.Prime) (hℓ_gt : UA + w < ℓ)
    (hεK : εK = 1 ∨ εK = -1)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5)
    (hnot_w_UA : ¬ (w ∣ UA)) (hleg_w_UA : @legendreSym w ⟨hwp⟩ (UA : ℤ) = -1)
    (hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1)
    (hcong_UA : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ UA →
      @legendreSym q ⟨hq⟩ (2 * εK * (w : ℤ) * (ℓ : ℤ)) = 1)
    (huT2 : ¬ ((2 : ℤ) ∣ uT2)) (hvT2 : ¬ ((2 : ℤ) ∣ vT2))
    (hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ))
    (hT0_mod4 : (uT2 * vT2) % 4 = 3)
    (huTW : ¬ ((w : ℤ) ∣ uTW)) (hvTW : ¬ ((w : ℤ) ∣ vTW))
    (hT0_w : T0 = (uTW : ℚ) / (vTW : ℚ))
    (hleg_w_T0 : @legendreSym w ⟨hwp⟩ (uTW * vTW) = -1) :
    ∃ R S Y : ℚ,
      (2 * (εK : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (R ^ 2 - (UA : ℚ) * S ^ 2) =
        T0 - (UA : ℚ) * Y ^ 2 := by
  have hw_odd : Odd w := by
    rcases hwp.eq_two_or_odd with hw2 | hwo
    · exact absurd hw2 hwne2
    · rw [Nat.odd_iff]; exact hwo
  have hℓ_odd : Odd ℓ := by
    rcases hℓp.eq_two_or_odd with h2 | ho
    · have := hwp.two_le; omega
    · rw [Nat.odd_iff]; exact ho
  have hUA_odd : Odd UA := by rw [Nat.odd_iff]; omega
  obtain ⟨rT, εT, UT, hrT_ne, hεT, _, hUT_pos, hUT_odd, hUT_sq, hUT_mod8, hT0_eq⟩ :=
    exists_signed_squarefree_odd_of_dyadic_unit huT2 hvT2 hT0_two
  have hεT_sq : εT ^ 2 = 1 := by rcases hεT with rfl | rfl <;> norm_num
  have hεT_q_sq : (εT : ℚ) * (εT : ℚ) = 1 := by rcases hεT with rfl | rfl <;> norm_num
  -- Verify `¬ (w ∣ UT)` and `legendreSym w (εT * UT) = -1`:
  have hT0_pos_eq : (εT : ℚ) * T0 = rT ^ 2 * (UT : ℚ) := by
    rw [hT0_eq]
    calc (εT : ℚ) * ((εT : ℚ) * rT ^ 2 * (UT : ℚ))
        = ((εT : ℚ) * (εT : ℚ)) * (rT ^ 2 * (UT : ℚ)) := by ring
      _ = rT ^ 2 * (UT : ℚ) := by rw [hεT_q_sq, one_mul]
  have hT0_w_sqden : (εT : ℚ) * T0 = ((εT * uTW * vTW : ℤ) : ℚ) / (vTW : ℚ) ^ 2 := by
    have hv_ne : (vTW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvTW (h0 ▸ dvd_zero _)
    rw [hT0_w]
    push_cast
    rw [sq, mul_div_mul_right _ _ hv_ne, mul_div_assoc]
  have hnot_w_numT : ¬ ((w : ℤ) ∣ (εT * uTW * vTW)) := by
    intro hdvd
    rcases int_prime_dvd_mul hwp hdvd with h1 | h2
    · rcases int_prime_dvd_mul hwp h1 with hεw | huw
      · have h1_dvd : (w : ℤ) ∣ (1 : ℤ) := by
          rcases hεT with rfl | rfl
          · exact hεw
          · simpa using dvd_neg.mpr hεw
        exact hwp.not_dvd_one (Int.ofNat_dvd.mp h1_dvd)
      · exact huTW huw
    · exact hvTW h2
  obtain ⟨hnot_w_UT, hleg_UT_raw⟩ :=
    legendre_squarefree_of_sq_den_frac hwp hUT_sq hrT_ne hT0_pos_eq hT0_w_sqden hnot_w_numT hvTW
  have hleg_w_εUT : @legendreSym w ⟨hwp⟩ (εT * (UT : ℤ)) = -1 := by
    rw [legendreSym.mul, hleg_UT_raw, ← legendreSym.mul]
    have hr : εT * (εT * uTW * vTW) = εT ^ 2 * (uTW * vTW) := by ring
    rw [hr, hεT_sq, one_mul]
    exact hleg_w_T0
  -- Split `UA = GU * Urem`:
  let Pred : ℕ → Prop := fun q =>
    (q ∣ UT) ∨ ∃ hq : q.Prime, @legendreSym q ⟨hq⟩ (εT * (UT : ℤ)) = -1
  obtain ⟨GU, Urem, hGU_pos, hUr_pos, hGU_sq, hUr_sq, hcop_GU_Ur, hGU_Ur_eq, hGU_P, hUr_nP⟩ :=
    exists_squarefree_factor_split hUA_pos hUA_sq Pred
  have hGU_odd : Odd GU := odd_of_dvd_odd hUA_odd ⟨Urem, hGU_Ur_eq.symm⟩
  have hUr_odd : Odd Urem := odd_of_dvd_odd hUA_odd ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩
  have hUr_prime_prop : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ Urem →
      ¬ (q ∣ UT) ∧ @legendreSym q ⟨hq⟩ (εT * (UT : ℤ)) = 1 := by
    intro q hq hqd
    have hnotP := hUr_nP q hq hqd
    have hnot_dvd : ¬ (q ∣ UT) := fun hd => hnotP (Or.inl hd)
    have hnot_neg1 : @legendreSym q ⟨hq⟩ (εT * (UT : ℤ)) ≠ -1 := fun hm =>
      hnotP (Or.inr ⟨hq, hm⟩)
    have hnot_zero : @legendreSym q ⟨hq⟩ (εT * (UT : ℤ)) ≠ 0 := by
      have : Fact q.Prime := ⟨hq⟩
      intro h0
      have hdvdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ((legendreSym.eq_zero_iff q _).mp h0)
      rcases int_prime_dvd_mul hq hdvdZ with hqε | hqUT
      · have h1d : (q : ℤ) ∣ (1 : ℤ) := by
          rcases hεT with rfl | rfl
          · exact hqε
          · simpa using dvd_neg.mpr hqε
        exact hq.not_dvd_one (Int.ofNat_dvd.mp h1d)
      · exact hnot_dvd (Int.ofNat_dvd.mp hqUT)
    have : Fact q.Prime := ⟨hq⟩
    rw [jacobiSym.legendreSym.to_jacobiSym] at hnot_neg1 hnot_zero ⊢
    rcases jacobiSym.trichotomy (εT * (UT : ℤ)) q with h0 | h1 | hm1
    · exact absurd h0 hnot_zero
    · exact ⟨hnot_dvd, h1⟩
    · exact absurd hm1 hnot_neg1
  -- Decompose `GU = G1 * G2`, `UT = G1 * UTp`, `N1 = G2 * UTp`, `N2 = Urem`:
  let G1 : ℕ := Nat.gcd GU UT
  let G2 : ℕ := GU / G1
  let UTp : ℕ := UT / G1
  have hG1_dvd_GU : G1 ∣ GU := Nat.gcd_dvd_left GU UT
  have hG1_dvd_UT : G1 ∣ UT := Nat.gcd_dvd_right GU UT
  have hG1_G2 : G1 * G2 = GU := Nat.mul_div_cancel' hG1_dvd_GU
  have hG1_UTp : G1 * UTp = UT := Nat.mul_div_cancel' hG1_dvd_UT
  have hG1_pos : 0 < G1 := Nat.gcd_pos_of_pos_left UT hGU_pos
  have hG2_pos : 0 < G2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hG1_G2; omega
  have hUTp_pos : 0 < UTp := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hG1_UTp; omega
  have hG1_odd : Odd G1 := odd_of_dvd_odd hGU_odd ⟨G2, hG1_G2.symm⟩
  have hG2_odd : Odd G2 := odd_of_dvd_odd hGU_odd ⟨G1, by rw [mul_comm, hG1_G2]⟩
  have hUTp_odd : Odd UTp := odd_of_dvd_odd hUT_odd ⟨G1, by rw [mul_comm, hG1_UTp]⟩
  have hG1_sq : Squarefree G1 := hGU_sq.squarefree_of_dvd hG1_dvd_GU
  have hG2_sq : Squarefree G2 := hGU_sq.squarefree_of_dvd ⟨G1, by rw [mul_comm, hG1_G2]⟩
  have hUTp_sq : Squarefree UTp := hUT_sq.squarefree_of_dvd ⟨G1, by rw [mul_comm, hG1_UTp]⟩
  have hcop_G1_G2 : Nat.Coprime G1 G2 := (coprime_div_gcd_of_squarefree hGU_sq hG1_dvd_GU).symm
  have hcop_G1_UTp : Nat.Coprime G1 UTp := (coprime_div_gcd_of_squarefree hUT_sq hG1_dvd_UT).symm
  have hcop_G2_UTp : Nat.Coprime G2 UTp := Nat.coprime_div_gcd_div_gcd hG1_pos
  have hcop_UA_UTp : Nat.Coprime UA UTp := by
    apply Nat.coprime_of_dvd'
    intro q hq hqUA hqUTp
    rw [← hGU_Ur_eq] at hqUA
    rcases hq.dvd_mul.mp hqUA with hqGU | hqUr
    · have hqUT : q ∣ UT := dvd_trans hqUTp ⟨G1, by rw [mul_comm, hG1_UTp]⟩
      have hqG1 : q ∣ G1 := Nat.dvd_gcd hqGU hqUT
      exact hcop_G1_UTp.gcd_eq_one ▸ Nat.dvd_gcd hqG1 hqUTp
    · have hqUT : q ∣ UT := dvd_trans hqUTp ⟨G1, by rw [mul_comm, hG1_UTp]⟩
      exact absurd hqUT (hUr_prime_prop q hq hqUr).1
  let N1 : ℕ := G2 * UTp
  let N2 : ℕ := Urem
  have hN1_odd : Odd N1 := hG2_odd.mul hUTp_odd
  have hN1_sq : Squarefree N1 := (Nat.squarefree_mul hcop_G2_UTp).mpr ⟨hG2_sq, hUTp_sq⟩
  have hcop_N1_N2 : Nat.Coprime N1 N2 := by
    have hc1 : Nat.Coprime G2 Urem :=
      Nat.Coprime.coprime_dvd_left ⟨G1, by rw [mul_comm, hG1_G2]⟩ hcop_GU_Ur
    have hc2 : Nat.Coprime UTp Urem :=
      (Nat.Coprime.coprime_dvd_left ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩ hcop_UA_UTp).symm
    exact hc1.mul_left hc2
  have hcop_w_UA : Nat.Coprime w UA := hwp.coprime_iff_not_dvd.mpr hnot_w_UA
  have hcop_w_UT : Nat.Coprime w UT := hwp.coprime_iff_not_dvd.mpr hnot_w_UT
  have hcop_N1_w : Nat.Coprime N1 w := by
    have hc1 : Nat.Coprime G2 w :=
      (Nat.Coprime.coprime_dvd_right (dvd_trans ⟨G1, by rw [mul_comm, hG1_G2]⟩ ⟨Urem, hGU_Ur_eq.symm⟩)
        hcop_w_UA).symm
    have hc2 : Nat.Coprime UTp w :=
      (Nat.Coprime.coprime_dvd_right ⟨G1, by rw [mul_comm, hG1_UTp]⟩ hcop_w_UT).symm
    exact hc1.mul_left hc2
  have hcop_N2_w : Nat.Coprime N2 w :=
    (Nat.Coprime.coprime_dvd_right ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩ hcop_w_UA).symm
  -- Verify `(εT * N1 - N2) % 4 = 2`:
  have hmod4_N : (εT * (N1 : ℤ) + (-1 : ℤ) * (N2 : ℤ)) % 4 = 2 := by
    have hUT4 : (εT * (UT : ℤ)) % 4 = 3 := by
      have : ((εT * (UT : ℤ)) % 8) % 4 = ((uT2 * vT2) % 8) % 4 := by rw [hUT_mod8]
      omega
    have hUA4 : (UA : ℤ) % 4 = 1 := by omega
    have h1 : (G1 : ℤ) * (G2 : ℤ) * (Urem : ℤ) = (UA : ℤ) := by
      have : G1 * G2 * Urem = UA := by rw [hG1_G2, hGU_Ur_eq]
      exact_mod_cast this
    have h2 : (G1 : ℤ) * (εT * (UTp : ℤ)) = εT * (UT : ℤ) := by
      have hG1U : (G1 : ℤ) * (UTp : ℤ) = (UT : ℤ) := by exact_mod_cast hG1_UTp
      calc (G1 : ℤ) * (εT * (UTp : ℤ)) = εT * ((G1 : ℤ) * (UTp : ℤ)) := by ring
        _ = εT * (UT : ℤ) := by rw [hG1U]
    have hG1_4 : (G1 : ℤ) % 4 = 1 ∨ (G1 : ℤ) % 4 = 3 := by rcases hG1_odd with ⟨k, hk⟩; omega
    have hG2_4 : (G2 : ℤ) % 4 = 1 ∨ (G2 : ℤ) % 4 = 3 := by rcases hG2_odd with ⟨k, hk⟩; omega
    have hUr_4 : (Urem : ℤ) % 4 = 1 ∨ (Urem : ℤ) % 4 = 3 := by rcases hUr_odd with ⟨k, hk⟩; omega
    have hUTp_4 : (UTp : ℤ) % 4 = 1 ∨ (UTp : ℤ) % 4 = 3 := by rcases hUTp_odd with ⟨k, hk⟩; omega
    have hN1_eq : (N1 : ℤ) = (G2 : ℤ) * (UTp : ℤ) := Nat.cast_mul G2 UTp
    dsimp [N2]
    rw [hN1_eq]
    have hm1 : ((((G1 : ℤ) % 4) * ((G2 : ℤ) % 4) % 4) * ((Urem : ℤ) % 4)) % 4 = 1 := by
      rw [← Int.mul_emod ((G1 : ℤ)) ((G2 : ℤ)), ← Int.mul_emod, h1, hUA4]
    rcases hεT with rfl | rfl
    · have hm2 : (((G1 : ℤ) % 4) * ((UTp : ℤ) % 4)) % 4 = 3 := by
        have h2' : (G1 : ℤ) * (UTp : ℤ) = (UT : ℤ) := by simpa using h2
        rw [← Int.mul_emod, h2']
        simpa using hUT4
      have hgoal : ((1 : ℤ) * ((G2 : ℤ) * (UTp : ℤ)) + (-1 : ℤ) * (Urem : ℤ)) % 4 =
          ((((G2 : ℤ) % 4) * ((UTp : ℤ) % 4) % 4) - ((Urem : ℤ) % 4)) % 4 := by
        have hr : (1 : ℤ) * ((G2 : ℤ) * (UTp : ℤ)) + (-1 : ℤ) * (Urem : ℤ) =
            (G2 : ℤ) * (UTp : ℤ) - (Urem : ℤ) := by ring
        rw [hr, Int.sub_emod, Int.mul_emod]
      rw [hgoal]
      rcases hG1_4 with g1 | g1 <;> rcases hG2_4 with g2 | g2 <;>
        rcases hUr_4 with ur | ur <;> rcases hUTp_4 with ut | ut <;>
        (rw [g1, g2, ur] at hm1; rw [g1, ut] at hm2; rw [g2, ur, ut]; omega)
    · have hm2 : (((G1 : ℤ) % 4) * ((0 - ((UTp : ℤ) % 4)) % 4)) % 4 = 3 := by
        have hr2 : (G1 : ℤ) * ((-1 : ℤ) * (UTp : ℤ)) = (G1 : ℤ) * (0 - (UTp : ℤ)) := by ring
        have hm_raw : ((G1 : ℤ) * (0 - (UTp : ℤ))) % 4 = 3 := by
          rw [← hr2, h2]; exact hUT4
        rwa [Int.mul_emod, Int.sub_emod, show (0 : ℤ) % 4 = 0 by norm_num] at hm_raw
      have hgoal : ((-1 : ℤ) * ((G2 : ℤ) * (UTp : ℤ)) + (-1 : ℤ) * (Urem : ℤ)) % 4 =
          (((0 - (((G2 : ℤ) % 4) * ((UTp : ℤ) % 4) % 4)) % 4) - ((Urem : ℤ) % 4)) % 4 := by
        have hr : (-1 : ℤ) * ((G2 : ℤ) * (UTp : ℤ)) + (-1 : ℤ) * (Urem : ℤ) =
            (0 - (G2 : ℤ) * (UTp : ℤ)) - (Urem : ℤ) := by ring
        rw [hr, Int.sub_emod, Int.sub_emod 0, Int.mul_emod, show (0 : ℤ) % 4 = 0 by norm_num]
      rw [hgoal]
      rcases hG1_4 with g1 | g1 <;> rcases hG2_4 with g2 | g2 <;>
        rcases hUr_4 with ur | ur <;> rcases hUTp_4 with ut | ut <;>
        (rw [g1, g2, ur] at hm1; rw [g1, ut] at hm2; rw [g2, ur, ut]; omega)
  obtain ⟨r8, _, hr8_cop, hr8_prop⟩ := exists_mod_eight_glue_residue hw_odd hmod4_N
  -- Dirichlet residue on `Modd = UA * UTp`:
  let Modd : ℕ := UA * UTp
  have hModd_odd : Odd Modd := hUA_odd.mul hUTp_odd
  have hModd_sq : Squarefree Modd := (Nat.squarefree_mul hcop_UA_UTp).mpr ⟨hUA_sq, hUTp_sq⟩
  let fDir : ℕ → ℤ := fun q =>
    if q ∣ GU then εK * (Urem : ℤ) * (ℓ : ℤ)
    else if q ∣ Urem then -εK * (GU : ℤ) * (ℓ : ℤ)
    else 2 * (w : ℤ) * (Urem : ℤ)
  have hcop_UA_ℓ : Nat.Coprime UA ℓ :=
    (hℓp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hUA_pos hd; omega).symm
  have hfDir_ndvd : ∀ q : ℕ, q.Prime → q ∣ Modd → ¬ ((q : ℤ) ∣ fDir q) := by
    intro q hq hqd
    dsimp [fDir]
    by_cases hqGU : q ∣ GU
    · simp only [hqGU, ↓reduceIte]
      intro hdvd
      rcases int_prime_dvd_mul hq hdvd with h1 | hqℓ
      · rcases int_prime_dvd_mul hq h1 with hqε | hqUr
        · have h1d : (q : ℤ) ∣ (1 : ℤ) := by
            rcases hεK with rfl | rfl
            · exact hqε
            · simpa using dvd_neg.mpr hqε
          exact hq.not_dvd_one (Int.ofNat_dvd.mp h1d)
        · exact hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hqGU (Int.ofNat_dvd.mp hqUr))
      · have hqUA : q ∣ UA := dvd_trans hqGU ⟨Urem, hGU_Ur_eq.symm⟩
        exact hq.not_dvd_one (hcop_UA_ℓ.gcd_eq_one ▸ Nat.dvd_gcd hqUA (Int.ofNat_dvd.mp hqℓ))
    · simp only [hqGU, ↓reduceIte]
      by_cases hqUr : q ∣ Urem
      · simp only [hqUr, ↓reduceIte]
        intro hdvd
        rcases int_prime_dvd_mul hq hdvd with h1 | hqℓ
        · rcases int_prime_dvd_mul hq h1 with hqε | hqGUZ
          · have h1d : (q : ℤ) ∣ (1 : ℤ) := by
              rcases hεK with rfl | rfl
              · simpa using dvd_neg.mpr hqε
              · simpa using hqε
            exact hq.not_dvd_one (Int.ofNat_dvd.mp h1d)
          · exact hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp hqGUZ) hqUr)
        · have hqUA : q ∣ UA := dvd_trans hqUr ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩
          exact hq.not_dvd_one (hcop_UA_ℓ.gcd_eq_one ▸ Nat.dvd_gcd hqUA (Int.ofNat_dvd.mp hqℓ))
      · simp only [hqUr, ↓reduceIte]
        have hqUTp : q ∣ UTp := by
          rcases hq.dvd_mul.mp hqd with hqUA | hqUTp
          · rw [← hGU_Ur_eq] at hqUA
            exact (hq.dvd_mul.mp hqUA).elim (fun h => absurd h hqGU) (fun h => absurd h hqUr)
          · exact hqUTp
        intro hdvd
        rcases int_prime_dvd_mul hq hdvd with h2w | hUrZ
        · rcases int_prime_dvd_mul hq h2w with hq2 | hqw
          · have hq_odd : Odd q := odd_of_dvd_odd hUTp_odd hqUTp
            rcases hq_odd with ⟨k, hk⟩
            rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hq2) with rfl | rfl <;> omega
          · have hqUT : q ∣ UT := dvd_trans hqUTp ⟨G1, by rw [mul_comm, hG1_UTp]⟩
            exact hq.not_dvd_one (hcop_w_UT.symm.gcd_eq_one ▸ Nat.dvd_gcd hqUT (Int.ofNat_dvd.mp hqw))
        · have hqUA : q ∣ UA := dvd_trans (Int.ofNat_dvd.mp hUrZ) ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩
          exact hq.not_dvd_one (hcop_UA_UTp.gcd_eq_one ▸ Nat.dvd_gcd hqUA hqUTp)
  obtain ⟨rOdd, hrOdd_cop, hrOdd_prop⟩ :=
    exists_residue_legendre_one_at_primes hModd_odd hModd_sq fDir hfDir_ndvd
  have hcop_8_Modd : Nat.Coprime 8 Modd := by
    have hc2 : Nat.Coprime 2 Modd := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      rcases hModd_odd with ⟨k, hk⟩; omega
    simpa using hc2.pow_left 3
  let crtP := Nat.chineseRemainder hcop_8_Modd r8 rOdd
  have hcrtP_cop : Nat.Coprime crtP.val (8 * Modd) := by
    have hc1 : Nat.Coprime crtP.val 8 := by
      have hm : crtP.val % 8 = r8 % 8 := crtP.property.1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hr8_cop.symm
    have hc2 : Nat.Coprime crtP.val Modd := by
      have hm : crtP.val % Modd = rOdd % Modd := crtP.property.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrOdd_cop.symm
    exact hc1.mul_right hc2
  have hMdir_ne : 8 * Modd ≠ 0 := by
    have hpos : 0 < Modd := Odd.pos hModd_odd
    omega
  obtain ⟨P, hP_gt, hPp, hP_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (UA + N1 + w + ℓ + 8) hMdir_ne hcrtP_cop
  have hP_mod8 : P ≡ r8 [MOD 8] := (hP_mod.of_dvd ⟨Modd, rfl⟩).trans crtP.property.1
  have hP_modOdd : P ≡ rOdd [MOD Modd] :=
    (hP_mod.of_dvd ⟨8, by ring⟩).trans crtP.property.2
  have hP_odd : Odd P := by
    rcases hPp.eq_two_or_odd with rfl | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have hP_leg : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ Modd → @legendreSym q ⟨hq⟩ (fDir q * (P : ℤ)) = 1 :=
    hrOdd_prop P hP_modOdd
  have hℓ_ne_P : ℓ ≠ P := by omega
  have hcop_GU_P : Nat.Coprime GU P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have : GU ≤ UA := Nat.le_of_dvd hUA_pos ⟨Urem, hGU_Ur_eq.symm⟩
      have := Nat.le_of_dvd hGU_pos hd; omega).symm
  have hcop_Ur_P : Nat.Coprime Urem P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have : Urem ≤ UA := Nat.le_of_dvd hUA_pos ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩
      have := Nat.le_of_dvd hUr_pos hd; omega).symm
  have hcop_N1_P : Nat.Coprime N1 P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (Odd.pos hN1_odd) hd; omega).symm
  have hcop_w_P : Nat.Coprime w P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hwp.pos hd; omega).symm
  have hcop_GU_ℓ : Nat.Coprime GU ℓ :=
    Nat.Coprime.coprime_dvd_left ⟨Urem, hGU_Ur_eq.symm⟩ hcop_UA_ℓ
  have hcop_Ur_ℓ : Nat.Coprime Urem ℓ :=
    Nat.Coprime.coprime_dvd_left ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩ hcop_UA_ℓ
  -- Solve Left Ternary `(2 * εK * w * ℓ) * (rL^2 - UA * sL^2) = -2 * w * GU * P`:
  obtain ⟨rL, sL, hLeft_eq⟩ :
      ∃ rL sL : ℚ,
        (2 * (εK : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (rL ^ 2 - (UA : ℚ) * sL ^ 2) =
          -2 * (w : ℚ) * (GU : ℚ) * (P : ℚ) := by
    rcases hεK with rfl | rfl
    · -- `εK = 1`: `a = GU, d = Urem`
      have hmod4_ad : (GU * Urem) % 4 = 1 := by rw [hGU_Ur_eq]; omega
      have hleg_ℓ_ad : @legendreSym ℓ ⟨hℓp⟩ ((GU * Urem : ℕ) : ℤ) = 1 := by
        rw [hGU_Ur_eq]; exact hleg_ℓ_UA
      obtain ⟨XL, YL, ZL, hZL_ne, hL⟩ := left_ternary_isotropic_with_nonzero_glue
        hGU_odd hUr_odd hℓp hℓ_odd hPp hP_odd hℓ_ne_P hGU_sq hUr_sq
        hcop_GU_Ur hcop_GU_ℓ hcop_Ur_ℓ hcop_GU_P hcop_Ur_P hmod4_ad hleg_ℓ_ad
        (fun q hq hqd => by
          have hqM : q ∣ Modd := dvd_trans (dvd_trans hqd ⟨Urem, hGU_Ur_eq.symm⟩) ⟨UTp, rfl⟩
          have hf := hP_leg q hq hqM
          have hfeq : fDir q = (Urem : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hqd]
          rw [hfeq] at hf; simpa [mul_assoc] using hf)
        (fun q hq hqd => by
          have hqM : q ∣ Modd :=
            dvd_trans (dvd_trans hqd ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩) ⟨UTp, rfl⟩
          have hf := hP_leg q hq hqM
          have hnot_GU : ¬ (q ∣ GU) := fun hg =>
            hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hg hqd)
          have hfeq : fDir q = -(GU : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hnot_GU, hqd]
          rw [hfeq] at hf; simpa [mul_assoc] using hf)
      have hden_ne : ((ℓ : ℚ) * (ZL : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hℓp.ne_zero) (Int.cast_ne_zero.mpr hZL_ne)
      refine ⟨((GU : ℚ) * (XL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ)),
              (YL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ)), ?_⟩
      have hLQ : (GU : ℚ) * (XL : ℚ) ^ 2 - (Urem : ℚ) * (YL : ℚ) ^ 2 =
          -((ℓ : ℚ) * (P : ℚ)) * (ZL : ℚ) ^ 2 := by
        have hZ : (GU : ℤ) * XL ^ 2 - (Urem : ℤ) * YL ^ 2 = -((ℓ * P : ℕ) : ℤ) * ZL ^ 2 := by
          linarith
        have hQ : (GU : ℚ) * (XL : ℚ) ^ 2 - (Urem : ℚ) * (YL : ℚ) ^ 2 =
            -(((ℓ * P : ℕ) : ℤ) : ℚ) * (ZL : ℚ) ^ 2 := by exact_mod_cast hZ
        push_cast at hQ; exact hQ
      have hUAQ : (UA : ℚ) = (GU : ℚ) * (Urem : ℚ) := by exact_mod_cast hGU_Ur_eq.symm
      have hdiff :
          (((GU : ℚ) * (XL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 -
            (UA : ℚ) * ((YL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 =
          (((GU : ℚ) * (XL : ℚ)) ^ 2 - (UA : ℚ) * (YL : ℚ) ^ 2) /
            ((ℓ : ℚ) * (ZL : ℚ)) ^ 2 := by
        field_simp [hden_ne]
      rw [hdiff, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden_ne), hUAQ]
      push_cast
      linear_combination 2 * (w : ℚ) * (GU : ℚ) * (ℓ : ℚ) * hLQ
    · -- `εK = -1`: `a = Urem, d = GU`
      have hmod4_ad : (Urem * GU) % 4 = 1 := by rw [mul_comm, hGU_Ur_eq]; omega
      have hleg_ℓ_ad : @legendreSym ℓ ⟨hℓp⟩ ((Urem * GU : ℕ) : ℤ) = 1 := by
        rw [mul_comm, hGU_Ur_eq]; exact hleg_ℓ_UA
      obtain ⟨XL, YL, ZL, hZL_ne, hL⟩ := left_ternary_isotropic_with_nonzero_glue
        hUr_odd hGU_odd hℓp hℓ_odd hPp hP_odd hℓ_ne_P hUr_sq hGU_sq
        hcop_GU_Ur.symm hcop_Ur_ℓ hcop_GU_ℓ hcop_Ur_P hcop_GU_P hmod4_ad hleg_ℓ_ad
        (fun q hq hqd => by
          have hqM : q ∣ Modd :=
            dvd_trans (dvd_trans hqd ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩) ⟨UTp, rfl⟩
          have hf := hP_leg q hq hqM
          have hnot_GU : ¬ (q ∣ GU) := fun hg =>
            hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hg hqd)
          have hfeq : fDir q = (GU : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hnot_GU, hqd]
          rw [hfeq] at hf; simpa [mul_assoc] using hf)
        (fun q hq hqd => by
          have hqM : q ∣ Modd := dvd_trans (dvd_trans hqd ⟨Urem, hGU_Ur_eq.symm⟩) ⟨UTp, rfl⟩
          have hf := hP_leg q hq hqM
          have hfeq : fDir q = -(Urem : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hqd]
          rw [hfeq] at hf; simpa [mul_assoc] using hf)
      have hden_ne : ((ℓ : ℚ) * (ZL : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hℓp.ne_zero) (Int.cast_ne_zero.mpr hZL_ne)
      refine ⟨((GU : ℚ) * (YL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ)),
              (XL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ)), ?_⟩
      have hLQ : (GU : ℚ) * (YL : ℚ) ^ 2 - (Urem : ℚ) * (XL : ℚ) ^ 2 =
          ((ℓ : ℚ) * (P : ℚ)) * (ZL : ℚ) ^ 2 := by
        have hZ : (GU : ℤ) * YL ^ 2 - (Urem : ℤ) * XL ^ 2 = ((ℓ * P : ℕ) : ℤ) * ZL ^ 2 := by
          linarith
        have hQ : (GU : ℚ) * (YL : ℚ) ^ 2 - (Urem : ℚ) * (XL : ℚ) ^ 2 =
            (((ℓ * P : ℕ) : ℤ) : ℚ) * (ZL : ℚ) ^ 2 := by exact_mod_cast hZ
        push_cast at hQ; exact hQ
      have hUAQ : (UA : ℚ) = (GU : ℚ) * (Urem : ℚ) := by exact_mod_cast hGU_Ur_eq.symm
      have hdiff :
          (((GU : ℚ) * (YL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 -
            (UA : ℚ) * ((XL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 =
          (((GU : ℚ) * (YL : ℚ)) ^ 2 - (UA : ℚ) * (XL : ℚ) ^ 2) /
            ((ℓ : ℚ) * (ZL : ℚ)) ^ 2 := by
        field_simp [hden_ne]
      rw [hdiff, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden_ne), hUAQ]
      push_cast
      linear_combination -2 * (w : ℚ) * (GU : ℚ) * (ℓ : ℚ) * hLQ
  -- Solve Right Ternary `(εT * N1) * W^2 + (-1 * N2) * Y^2 + (2 * w * P) * Z^2 = 0`:
  obtain ⟨WR, YR, ZR, hWR_ne, hZR_ne, hR⟩ := signed_right_ternary_isotropic
    hN1_odd hUr_odd hw_odd hPp hP_odd hN1_sq hUr_sq (prime_squarefree hwp)
    hcop_N1_N2 hcop_N1_w hcop_N2_w hcop_N1_P hcop_Ur_P hcop_w_P
    hεT (Or.inr rfl) (by intro h; exact absurd h.2 (by norm_num)) (hr8_prop P hP_mod8)
    (fun q hq hqd => by
      have hqe : q = w := (Nat.dvd_prime hwp).mp hqd |>.resolve_left hq.ne_one
      subst q
      have : Fact w.Prime := ⟨hq⟩
      have hG1_ne : (G1 : ZMod w) ≠ 0 := fun hz =>
        hnot_w_UT (dvd_trans ((ZMod.natCast_eq_zero_iff G1 w).mp hz) hG1_dvd_UT)
      have hsq_G1 : @legendreSym w ⟨hq⟩ ((G1 : ℤ) ^ 2) = 1 :=
        (legendreSym.eq_one_iff w (by push_cast; exact pow_ne_zero 2 hG1_ne)).mpr
          ⟨(G1 : ZMod w), by push_cast; ring⟩
      have hprod :
          (-(εT * (N1 : ℤ)) * ((-1 : ℤ) * (N2 : ℤ))) * (G1 : ℤ) ^ 2 =
            (εT * (UT : ℤ)) * (UA : ℤ) := by
        dsimp [N1, N2]
        have h1 : (G1 : ℤ) * (UTp : ℤ) = (UT : ℤ) := by exact_mod_cast hG1_UTp
        have h2 : (G1 : ℤ) * (G2 : ℤ) * (Urem : ℤ) = (UA : ℤ) := by
          have : G1 * G2 * Urem = UA := by rw [hG1_G2, hGU_Ur_eq]
          exact_mod_cast this
        calc (-(εT * ((G2 * UTp : ℕ) : ℤ)) * ((-1 : ℤ) * (Urem : ℤ))) * (G1 : ℤ) ^ 2
            = (εT * ((G1 : ℤ) * (UTp : ℤ))) * ((G1 : ℤ) * (G2 : ℤ) * (Urem : ℤ)) := by
              push_cast; ring
          _ = (εT * (UT : ℤ)) * (UA : ℤ) := by rw [h1, h2]
      have hleg_prod : @legendreSym w ⟨hq⟩ ((εT * (UT : ℤ)) * (UA : ℤ)) = 1 := by
        rw [legendreSym.mul, hleg_w_εUT, hleg_w_UA]; norm_num
      rw [← hprod, legendreSym.mul, hsq_G1, mul_one] at hleg_prod
      exact hleg_prod)
    (fun q hq hqd => by
      -- `q ∣ N1 = G2 * UTp`: target is `legendreSym q (2 * w * Urem * P) = 1`!
      have hr : -2 * (w : ℤ) * ((-1 : ℤ) * (N2 : ℤ)) * (P : ℤ) =
          (2 * (w : ℤ) * (Urem : ℤ)) * (P : ℤ) := by dsimp [N2]; ring
      rw [hr]
      rcases hq.dvd_mul.mp hqd with hqG2 | hqUTp
      · -- `q ∣ G2 ∣ GU`: `fDir q = εK * Urem * ℓ`, and `(εK * Urem * ℓ) * (2 * w * Urem) = (2 * εK * w * ℓ) * Urem^2`!
        have hqGU : q ∣ GU := dvd_trans hqG2 ⟨G1, by rw [mul_comm, hG1_G2]⟩
        have hqUA : q ∣ UA := dvd_trans hqGU ⟨Urem, hGU_Ur_eq.symm⟩
        have hf := hP_leg q hq (dvd_trans hqUA ⟨UTp, rfl⟩)
        have hfeq : fDir q = εK * (Urem : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hqGU]
        rw [hfeq] at hf
        have : Fact q.Prime := ⟨hq⟩
        have hUr_ne : (Urem : ZMod q) ≠ 0 := fun hz =>
          hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸
            Nat.dvd_gcd hqGU ((ZMod.natCast_eq_zero_iff Urem q).mp hz))
        have hsq_Ur : @legendreSym q ⟨hq⟩ ((Urem : ℤ) ^ 2) = 1 :=
          (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 hUr_ne)).mpr
            ⟨(Urem : ZMod q), by push_cast; ring⟩
        have hratio :
            @legendreSym q ⟨hq⟩ ((εK * (Urem : ℤ) * (ℓ : ℤ)) * (2 * (w : ℤ) * (Urem : ℤ))) = 1 := by
          have hid : (εK * (Urem : ℤ) * (ℓ : ℤ)) * (2 * (w : ℤ) * (Urem : ℤ)) =
              (2 * εK * (w : ℤ) * (ℓ : ℤ)) * (Urem : ℤ) ^ 2 := by ring
          rw [hid, legendreSym.mul, hcong_UA q hq hqUA, hsq_Ur, mul_one]
        have hmul :
            @legendreSym q ⟨hq⟩ ((εK * (Urem : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
              @legendreSym q ⟨hq⟩ ((2 * (w : ℤ) * (Urem : ℤ)) * (P : ℤ)) = 1 := by
          rw [← legendreSym.mul]
          have hid : ((εK * (Urem : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
              ((2 * (w : ℤ) * (Urem : ℤ)) * (P : ℤ)) =
              ((εK * (Urem : ℤ) * (ℓ : ℤ)) * (2 * (w : ℤ) * (Urem : ℤ))) * (P : ℤ) ^ 2 := by
            ring
          have hP_ne : (P : ZMod q) ≠ 0 := fun hz =>
            hq.not_dvd_one (hcop_GU_P.gcd_eq_one ▸
              Nat.dvd_gcd hqGU ((ZMod.natCast_eq_zero_iff P q).mp hz))
          have hsq_P : @legendreSym q ⟨hq⟩ ((P : ℤ) ^ 2) = 1 :=
            (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 hP_ne)).mpr
              ⟨(P : ZMod q), by push_cast; ring⟩
          rw [hid, legendreSym.mul, hratio, hsq_P, mul_one]
        rw [hf, one_mul] at hmul
        exact hmul
      · -- `q ∣ UTp`: `fDir q = 2 * w * Urem` directly!
        have hnot_UA : ¬ (q ∣ UA) := fun hqUA =>
          hq.not_dvd_one (hcop_UA_UTp.gcd_eq_one ▸ Nat.dvd_gcd hqUA hqUTp)
        have hnot_GU : ¬ (q ∣ GU) := fun hg => hnot_UA (dvd_trans hg ⟨Urem, hGU_Ur_eq.symm⟩)
        have hnot_Ur : ¬ (q ∣ Urem) := fun hu =>
          hnot_UA (dvd_trans hu ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩)
        have hf := hP_leg q hq (dvd_trans hqUTp ⟨UA, by rw [mul_comm]⟩)
        have hfeq : fDir q = 2 * (w : ℤ) * (Urem : ℤ) := by
          dsimp [fDir]; simp [hnot_GU, hnot_Ur]
        rwa [hfeq] at hf)
    (fun q hq hqd => by
      -- `q ∣ N2 = Urem`: `fDir q = -εK * GU * ℓ`, and product with `-2 * w * εT * N1` is
      -- `(2 * εK * w * ℓ) * (εT * UT) * G2^2`!
      have hqUA : q ∣ UA := dvd_trans hqd ⟨GU, by rw [mul_comm, hGU_Ur_eq]⟩
      have hnot_GU : ¬ (q ∣ GU) := fun hg =>
        hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hg hqd)
      have hf := hP_leg q hq (dvd_trans hqUA ⟨UTp, rfl⟩)
      have hfeq : fDir q = -εK * (GU : ℤ) * (ℓ : ℤ) := by
        dsimp [fDir]; simp [hnot_GU, hqd]
      rw [hfeq] at hf
      have : Fact q.Prime := ⟨hq⟩
      have hG2_ne : (G2 : ZMod q) ≠ 0 := fun hz =>
        hnot_GU (dvd_trans ((ZMod.natCast_eq_zero_iff G2 q).mp hz)
          ⟨G1, by rw [mul_comm, hG1_G2]⟩)
      have hsq_G2 : @legendreSym q ⟨hq⟩ ((G2 : ℤ) ^ 2) = 1 :=
        (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 hG2_ne)).mpr
          ⟨(G2 : ZMod q), by push_cast; ring⟩
      have hP_ne : (P : ZMod q) ≠ 0 := fun hz =>
        hq.not_dvd_one (hcop_Ur_P.gcd_eq_one ▸
          Nat.dvd_gcd hqd ((ZMod.natCast_eq_zero_iff P q).mp hz))
      have hsq_P : @legendreSym q ⟨hq⟩ ((P : ℤ) ^ 2) = 1 :=
        (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 hP_ne)).mpr
          ⟨(P : ZMod q), by push_cast; ring⟩
      have hratio :
          @legendreSym q ⟨hq⟩ ((-εK * (GU : ℤ) * (ℓ : ℤ)) *
            (-2 * (w : ℤ) * (εT * (N1 : ℤ)))) = 1 := by
        have hid : (-εK * (GU : ℤ) * (ℓ : ℤ)) * (-2 * (w : ℤ) * (εT * (N1 : ℤ))) =
            (2 * εK * (w : ℤ) * (ℓ : ℤ)) * ((εT * (UT : ℤ)) * (G2 : ℤ) ^ 2) := by
          dsimp [N1]
          have h1 : (G1 : ℤ) * (G2 : ℤ) = (GU : ℤ) := by exact_mod_cast hG1_G2
          have h2 : (G1 : ℤ) * (UTp : ℤ) = (UT : ℤ) := by exact_mod_cast hG1_UTp
          push_cast
          calc (-εK * (GU : ℤ) * (ℓ : ℤ)) * (-2 * (w : ℤ) * (εT * ((G2 : ℤ) * (UTp : ℤ))))
              = (2 * εK * (w : ℤ) * (ℓ : ℤ)) * (εT * ((GU : ℤ) * (UTp : ℤ)) * (G2 : ℤ)) := by
                ring
            _ = (2 * εK * (w : ℤ) * (ℓ : ℤ)) *
                  ((εT * ((G1 : ℤ) * (UTp : ℤ))) * (G2 : ℤ) ^ 2) := by
                rw [← h1]; ring
            _ = (2 * εK * (w : ℤ) * (ℓ : ℤ)) * ((εT * (UT : ℤ)) * (G2 : ℤ) ^ 2) := by rw [h2]
        rw [hid, legendreSym.mul, hcong_UA q hq hqUA, one_mul, legendreSym.mul,
          (hUr_prime_prop q hq hqd).2, hsq_G2, mul_one]
      have hmul :
          @legendreSym q ⟨hq⟩ ((-εK * (GU : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
            @legendreSym q ⟨hq⟩ (-2 * (w : ℤ) * (εT * (N1 : ℤ)) * (P : ℤ)) = 1 := by
        rw [← legendreSym.mul]
        have hid : ((-εK * (GU : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
            (-2 * (w : ℤ) * (εT * (N1 : ℤ)) * (P : ℤ)) =
            ((-εK * (GU : ℤ) * (ℓ : ℤ)) * (-2 * (w : ℤ) * (εT * (N1 : ℤ)))) * (P : ℤ) ^ 2 := by
          ring
        rw [hid, legendreSym.mul, hratio, hsq_P, mul_one]
      rw [hf, one_mul] at hmul
      exact hmul)
  -- Rescale the common glue value `-2 * w * GU * P` by `(rT / w0)^2`!
  let w0 : ℚ := ((G2 : ℚ) * (WR : ℚ)) / (ZR : ℚ)
  let y0 : ℚ := (YR : ℚ) / (ZR : ℚ)
  have hZR_q : (ZR : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hZR_ne
  have hw0_ne : w0 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG2_pos))
      (Int.cast_ne_zero.mpr hWR_ne)) hZR_q
  have hRight_eq :
      (εT : ℚ) * (UT : ℚ) * w0 ^ 2 - (UA : ℚ) * y0 ^ 2 =
        -2 * (w : ℚ) * (GU : ℚ) * (P : ℚ) := by
    dsimp [w0, y0]
    have hRQ : ((εT : ℚ) * (N1 : ℚ)) * (WR : ℚ) ^ 2 - (Urem : ℚ) * (YR : ℚ) ^ 2 =
        -(2 * (w : ℚ) * (P : ℚ)) * (ZR : ℚ) ^ 2 := by
      have hZ : (εT * (N1 : ℤ)) * WR ^ 2 - (N2 : ℤ) * YR ^ 2 = -(2 * (w : ℤ) * (P : ℤ)) * ZR ^ 2 := by
        linarith
      dsimp [N2] at hZ
      exact_mod_cast hZ
    have hN1Q : (N1 : ℚ) = (G2 : ℚ) * (UTp : ℚ) := Nat.cast_mul G2 UTp
    have hUTQ : (UT : ℚ) = (G1 : ℚ) * (UTp : ℚ) := by exact_mod_cast hG1_UTp.symm
    have hGUQ : (GU : ℚ) = (G1 : ℚ) * (G2 : ℚ) := by exact_mod_cast hG1_G2.symm
    have hUAQ : (UA : ℚ) = (G1 : ℚ) * (G2 : ℚ) * (Urem : ℚ) := by
      have : G1 * G2 * Urem = UA := by rw [hG1_G2, hGU_Ur_eq]
      exact_mod_cast this.symm
    have hdiff :
        (εT : ℚ) * (UT : ℚ) * (((G2 : ℚ) * (WR : ℚ)) / (ZR : ℚ)) ^ 2 -
          (UA : ℚ) * ((YR : ℚ) / (ZR : ℚ)) ^ 2 =
        ((εT : ℚ) * (UT : ℚ) * ((G2 : ℚ) * (WR : ℚ)) ^ 2 - (UA : ℚ) * (YR : ℚ) ^ 2) /
          (ZR : ℚ) ^ 2 := by
      field_simp [hZR_q]
    rw [hN1Q] at hRQ
    rw [hdiff, div_eq_iff (pow_ne_zero 2 hZR_q), hUTQ, hUAQ, hGUQ]
    linear_combination (G1 : ℚ) * (G2 : ℚ) * hRQ
  let scale : ℚ := rT / w0
  refine ⟨rL * scale, sL * scale, y0 * scale, ?_⟩
  have hcomb :
      (2 * (εK : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (rL ^ 2 - (UA : ℚ) * sL ^ 2) =
        (εT : ℚ) * (UT : ℚ) * w0 ^ 2 - (UA : ℚ) * y0 ^ 2 :=
    hLeft_eq.trans hRight_eq.symm
  have hw0_scale : w0 * scale = rT := mul_div_cancel₀ rT hw0_ne
  calc (2 * (εK : ℚ) * (w : ℚ) * (ℓ : ℚ)) * ((rL * scale) ^ 2 - (UA : ℚ) * (sL * scale) ^ 2)
      = ((2 * (εK : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (rL ^ 2 - (UA : ℚ) * sL ^ 2)) * scale ^ 2 := by
        ring
    _ = ((εT : ℚ) * (UT : ℚ) * w0 ^ 2 - (UA : ℚ) * y0 ^ 2) * scale ^ 2 := by rw [hcomb]
    _ = (εT : ℚ) * (UT : ℚ) * (w0 * scale) ^ 2 - (UA : ℚ) * (y0 * scale) ^ 2 := by ring
    _ = T0 - (UA : ℚ) * (y0 * scale) ^ 2 := by rw [hw0_scale, hT0_eq]; ring

/-- Extracts the maximal power of `p > 1` dividing `n > 0`: `n = p^k * m` with `¬ (p ∣ m)` (and
`1 ≤ k` whenever `p ∣ n`). -/
lemma exists_pow_mul_not_dvd :
    ∀ {p n : ℕ}, 1 < p → 0 < n → p ∣ n →
      ∃ k m : ℕ, 1 ≤ k ∧ 0 < m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  intro p n hp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hpn
    let n1 : ℕ := n / p
    have hpn1 : p * n1 = n := Nat.mul_div_cancel' hpn
    have hn1_pos : 0 < n1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpn1; omega
    have hn1_lt : n1 < n := Nat.div_lt_self hn hp
    by_cases hpn1_dvd : p ∣ n1
    · obtain ⟨k1, m, hk1, hm_pos, hnot_pm, heq1⟩ := ih n1 hn1_lt hn1_pos hpn1_dvd
      refine ⟨k1 + 1, m, by omega, hm_pos, hnot_pm, ?_⟩
      rw [← hpn1, heq1, pow_succ', mul_assoc]
    · exact ⟨1, n1, le_refl 1, hn1_pos, hpn1_dvd, by rw [pow_one, hpn1]⟩

lemma rat_den_sq_mul_sq (r : ℚ) : (r.den : ℚ) ^ 2 * r ^ 2 = (r.num : ℚ) ^ 2 := by
  have h : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hm : r * (r.den : ℚ) = (r.num : ℚ) := ((div_eq_iff h).mp (Rat.num_div_den r)).symm
  calc (r.den : ℚ) ^ 2 * r ^ 2 = (r * (r.den : ℚ)) ^ 2 := by ring
    _ = (r.num : ℚ) ^ 2 := by rw [hm]

/-- Case II prime helper 1 (`q ∣ GU = gcd(UAp, UD0)`): from
`(16 * rA^2 * UA - 1) * Urem = rD0^2 * M2`, deduces `legendreSym q (-Urem * M2) = 1`. -/
lemma legendre_case_second_at_common_factor {q UA Urem M2 : ℕ} {rA rD0 : ℚ}
    (hq : q.Prime) (hqne2 : q ≠ 2)
    (hUA_sq : Squarefree UA) (hM2_sq : Squarefree M2)
    (hqUA : q ∣ UA) (hnot_q_Ur : ¬ (q ∣ Urem)) (hnot_q_M2 : ¬ (q ∣ M2))
    (hrA_ne : rA ≠ 0) (hrD0_ne : rD0 ≠ 0)
    (hrel : (16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ) = rD0 ^ 2 * (M2 : ℚ)) :
    @legendreSym q ⟨hq⟩ (-(Urem : ℤ) * (M2 : ℤ)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hnot_q_16 : ¬ ((q : ℤ) ∣ (16 : ℤ)) := by
    intro hdvd
    have hnat : q ∣ 2 ^ 4 := Int.ofNat_dvd.mp hdvd
    exact hqne2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hnat) |>.resolve_left hq.ne_one)
  let UAq : ℕ := UA / q
  have hq_UAq : q * UAq = UA := Nat.mul_div_cancel' hqUA
  have hnot_q_UAq : ¬ (q ∣ UAq) := by
    rintro ⟨t, ht⟩
    exact hq.ne_one (Nat.isUnit_iff.mp (hUA_sq q ⟨t, by rw [← hq_UAq, ht]; ring⟩))
  -- Step 1: `¬ (q ∣ rA.den)`!
  have hnot_q_rAden : ¬ (q ∣ rA.den) := by
    rintro ⟨kd, hkd⟩
    have hkd_pos : 0 < kd := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hkd; exact rA.den_nz hkd
    have hnot_q_num : ¬ ((q : ℤ) ∣ rA.num) := by
      intro hdvd
      have h1 : q ∣ rA.num.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have h2 : q ∣ rA.den := ⟨kd, hkd⟩
      have hg : q ∣ Nat.gcd rA.num.natAbs rA.den := Nat.dvd_gcd h1 h2
      rw [rA.reduced] at hg
      exact hq.not_dvd_one hg
    let numU : ℤ := (16 * rA.num ^ 2 * (UAq : ℤ) - (q : ℤ) * (kd : ℤ) ^ 2) * (Urem : ℤ)
    have hnot_q_numU : ¬ ((q : ℤ) ∣ numU) := by
      intro hdvd
      rcases int_prime_dvd_mul hq hdvd with h1 | h2
      · have hq_term : (q : ℤ) ∣ (16 * rA.num ^ 2 * (UAq : ℤ)) := by
          have hid : 16 * rA.num ^ 2 * (UAq : ℤ) =
              (16 * rA.num ^ 2 * (UAq : ℤ) - (q : ℤ) * (kd : ℤ) ^ 2) + (q : ℤ) * (kd : ℤ) ^ 2 := by
            ring
          rw [hid]; exact dvd_add h1 (dvd_mul_right (q : ℤ) _)
        rcases int_prime_dvd_mul hq hq_term with h16n | hUAqZ
        · rcases int_prime_dvd_mul hq h16n with h16 | hn2
          · exact hnot_q_16 h16
          · exact hnot_q_num ((int_prime_dvd_mul hq (by simpa [sq] using hn2)).elim id id)
        · exact hnot_q_UAq (Int.ofNat_dvd.mp hUAqZ)
      · exact hnot_q_Ur (Int.ofNat_dvd.mp h2)
    have hqM2_sq : Squarefree (q * M2) :=
      (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hnot_q_M2)).mpr ⟨(prime_squarefree hq), hM2_sq⟩
    have hr_new_ne : rD0 * (kd : ℚ) ≠ 0 :=
      mul_ne_zero hrD0_ne (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkd_pos))
    have hunit_eq :
        (rD0 * (kd : ℚ)) ^ 2 * ((q * M2 : ℕ) : ℚ) = (numU : ℚ) / ((1 : ℤ) : ℚ) := by
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hden_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
      have hrA_eq : rA = (rA.num : ℚ) / (rA.den : ℚ) := (Rat.num_div_den rA).symm
      apply mul_left_cancel₀ hq_ne
      have h1 : (q : ℚ) * ((rD0 * (kd : ℚ)) ^ 2 * ((q * M2 : ℕ) : ℚ)) =
          (rA.den : ℚ) ^ 2 * (rD0 ^ 2 * (M2 : ℚ)) := by
        push_cast [hkd]; ring
      have h2 : (q : ℚ) * ((numU : ℚ) / ((1 : ℤ) : ℚ)) =
          (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ)) := by
        dsimp [numU]
        have hUAQ : (UA : ℚ) = (q : ℚ) * (UAq : ℚ) := by exact_mod_cast hq_UAq.symm
        have hdenQ : (rA.den : ℚ) = (q : ℚ) * (kd : ℚ) := by exact_mod_cast hkd
        have hrhs : (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ)) =
            (16 * ((rA.den : ℚ) ^ 2 * rA ^ 2) * (UA : ℚ) - (rA.den : ℚ) ^ 2) * (Urem : ℚ) := by
          ring
        rw [hrhs, rat_den_sq_mul_sq rA, hUAQ, hdenQ]
        push_cast; ring
      rw [h1, h2, hrel]
    have hnot_dvd := not_prime_dvd_squarefree_of_unit_frac hq hqM2_sq hr_new_ne hunit_eq.symm rfl
      hnot_q_numU (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd))
    exact hnot_dvd (dvd_mul_right q M2)
  -- Step 2: reduce `(16 * rA.num^2 * UA - rA.den^2) * Urem / rA.den^2 = rD0^2 * M2` modulo `q`!
  let numM : ℤ := (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) * (Urem : ℤ)
  have hden_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
  have hM2_frac : rD0 ^ 2 * (M2 : ℚ) = (numM : ℚ) / ((rA.den : ℤ) : ℚ) ^ 2 := by
    rw [← hrel, eq_div_iff (by push_cast; exact pow_ne_zero 2 hden_ne)]
    dsimp [numM]
    push_cast
    have hlhs : ((16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ)) * (rA.den : ℚ) ^ 2 =
        (16 * ((rA.den : ℚ) ^ 2 * rA ^ 2) * (UA : ℚ) - (rA.den : ℚ) ^ 2) * (Urem : ℚ) := by
      ring
    rw [hlhs, rat_den_sq_mul_sq rA]
  have hnot_q_denZ : ¬ ((q : ℤ) ∣ (rA.den : ℤ)) := fun hd => hnot_q_rAden (Int.ofNat_dvd.mp hd)
  have hnot_q_numM : ¬ ((q : ℤ) ∣ numM) := by
    intro hdvd
    rcases int_prime_dvd_mul hq hdvd with h1 | h2
    · have hq_den2 : (q : ℤ) ∣ (rA.den : ℤ) ^ 2 := by
        have hid : (rA.den : ℤ) ^ 2 =
            16 * rA.num ^ 2 * (UA : ℤ) - (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) := by
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hqUA) _) h1
      exact hnot_q_denZ ((int_prime_dvd_mul hq (by simpa [sq] using hq_den2)).elim id id)
    · exact hnot_q_Ur (Int.ofNat_dvd.mp h2)
  have hleg_M2 := (legendre_squarefree_of_sq_den_frac hq hM2_sq hrD0_ne hM2_frac.symm rfl
    hnot_q_numM hnot_q_denZ).2
  rw [legendreSym.mul, hleg_M2, ← legendreSym.mul]
  have hUA_zmod : ((UA : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (Int.ofNat_dvd.mpr hqUA)
  have hUr_ne : ((Urem : ℤ) : ZMod q) ≠ 0 := fun hz =>
    hnot_q_Ur (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz))
  have hden_zmod_ne : ((rA.den : ℤ) : ZMod q) ≠ 0 := fun hz =>
    hnot_q_denZ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz)
  have hUA0 : (UA : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff UA q).mpr hqUA
  have hsq_eq_zmod :
      (((-(Urem : ℤ) * numM : ℤ)) : ZMod q) =
        (((rA.den : ℤ) : ZMod q) * (Urem : ZMod q)) ^ 2 := by
    dsimp [numM]
    push_cast
    rw [hUA0]
    ring
  apply (legendreSym.eq_one_iff q (by
    rw [hsq_eq_zmod]
    exact pow_ne_zero 2 (mul_ne_zero (by simpa using hden_zmod_ne) (by simpa using hUr_ne)))).mpr
  refine ⟨((rA.den : ℤ) : ZMod q) * (Urem : ZMod q), ?_⟩
  rw [hsq_eq_zmod, sq]

/-- Case II prime helper 2 (`q ∣ UA` and `¬ (q ∣ UD0)`): from
`(16 * rA^2 * UA - 1) * UA = rD0^2 * UD0`, deduces `legendreSym q UD0 = 1`. -/
lemma legendre_case_second_at_pole_factor {q UA UD0 : ℕ} {rA rD0 : ℚ}
    (hq : q.Prime) (hqne2 : q ≠ 2)
    (hUA_sq : Squarefree UA) (hUD0_sq : Squarefree UD0)
    (hqUA : q ∣ UA) (hnot_q_UD0 : ¬ (q ∣ UD0))
    (hrA_ne : rA ≠ 0) (hrD0_ne : rD0 ≠ 0)
    (hrel : (16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ) = rD0 ^ 2 * (UD0 : ℚ)) :
    @legendreSym q ⟨hq⟩ (UD0 : ℤ) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hnot_q_16 : ¬ ((q : ℤ) ∣ (16 : ℤ)) := by
    intro hdvd
    have hnat : q ∣ 2 ^ 4 := Int.ofNat_dvd.mp hdvd
    exact hqne2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hnat) |>.resolve_left hq.ne_one)
  let UAq : ℕ := UA / q
  have hq_UAq : q * UAq = UA := Nat.mul_div_cancel' hqUA
  have hnot_q_UAq : ¬ (q ∣ UAq) := by
    rintro ⟨t, ht⟩
    exact hq.ne_one (Nat.isUnit_iff.mp (hUA_sq q ⟨t, by rw [← hq_UAq, ht]; ring⟩))
  -- Step 1: `q ∣ rA.den`!
  have hq_rAden : q ∣ rA.den := by
    by_contra hnot_den
    have hnot_denZ : ¬ ((q : ℤ) ∣ (rA.den : ℤ)) := fun hd => hnot_den (Int.ofNat_dvd.mp hd)
    let numU : ℤ := (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) * (UAq : ℤ)
    have hnot_q_numU : ¬ ((q : ℤ) ∣ numU) := by
      intro hdvd
      rcases int_prime_dvd_mul hq hdvd with h1 | h2
      · have hq_den2 : (q : ℤ) ∣ (rA.den : ℤ) ^ 2 := by
          have hid : (rA.den : ℤ) ^ 2 =
              16 * rA.num ^ 2 * (UA : ℤ) - (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) := by
            ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hqUA) _) h1
        exact hnot_denZ ((int_prime_dvd_mul hq (by simpa [sq] using hq_den2)).elim id id)
      · exact hnot_q_UAq (Int.ofNat_dvd.mp h2)
    have hqUD_sq : Squarefree (q * UD0) :=
      (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hnot_q_UD0)).mpr ⟨(prime_squarefree hq), hUD0_sq⟩
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hden_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
    have hr_new_ne : (rD0 * (rA.den : ℚ)) / (q : ℚ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hrD0_ne hden_ne) hq_ne
    have hunit_eq :
        ((rD0 * (rA.den : ℚ)) / (q : ℚ)) ^ 2 * ((q * UD0 : ℕ) : ℚ) =
          (numU : ℚ) / ((1 : ℤ) : ℚ) := by
      apply mul_left_cancel₀ hq_ne
      have h1 : (q : ℚ) * (((rD0 * (rA.den : ℚ)) / (q : ℚ)) ^ 2 * ((q * UD0 : ℕ) : ℚ)) =
          (rA.den : ℚ) ^ 2 * (rD0 ^ 2 * (UD0 : ℚ)) := by
        push_cast; field_simp [hq_ne]
      have h2 : (q : ℚ) * ((numU : ℚ) / ((1 : ℤ) : ℚ)) =
          (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)) := by
        dsimp [numU]
        have hUAQ : (UA : ℚ) = (q : ℚ) * (UAq : ℚ) := by exact_mod_cast hq_UAq.symm
        have hrhs : (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)) =
            (16 * ((rA.den : ℚ) ^ 2 * rA ^ 2) * (UA : ℚ) - (rA.den : ℚ) ^ 2) *
              ((q : ℚ) * (UAq : ℚ)) := by
          rw [← hUAQ]; ring
        rw [hrhs, rat_den_sq_mul_sq rA]
        push_cast; ring
      rw [h1, h2, hrel]
    have hnot_dvd := not_prime_dvd_squarefree_of_unit_frac hq hqUD_sq hr_new_ne hunit_eq.symm rfl
      hnot_q_numU (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd))
    exact hnot_dvd (dvd_mul_right q UD0)
  -- Step 2: write `rA.den = q * kd` and apply `legendre_squarefree_of_sq_den_frac`!
  rcases hq_rAden with ⟨kd, hkd⟩
  have hkd_pos : 0 < kd := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hkd; exact rA.den_nz hkd
  have hnot_q_num : ¬ ((q : ℤ) ∣ rA.num) := by
    intro hdvd
    have h1 : q ∣ rA.num.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have h2 : q ∣ rA.den := ⟨kd, hkd⟩
    have hg : q ∣ Nat.gcd rA.num.natAbs rA.den := Nat.dvd_gcd h1 h2
    rw [rA.reduced] at hg
    exact hq.not_dvd_one hg
  let numM : ℤ := (16 * rA.num ^ 2 * (UAq : ℤ) - (q : ℤ) * (kd : ℤ) ^ 2) * (UAq : ℤ)
  have hnot_q_numM : ¬ ((q : ℤ) ∣ numM) := by
    intro hdvd
    rcases int_prime_dvd_mul hq hdvd with h1 | h2
    · have hq_term : (q : ℤ) ∣ (16 * rA.num ^ 2 * (UAq : ℤ)) := by
        have hid : 16 * rA.num ^ 2 * (UAq : ℤ) =
            (16 * rA.num ^ 2 * (UAq : ℤ) - (q : ℤ) * (kd : ℤ) ^ 2) + (q : ℤ) * (kd : ℤ) ^ 2 := by
          ring
        rw [hid]; exact dvd_add h1 (dvd_mul_right (q : ℤ) _)
      rcases int_prime_dvd_mul hq hq_term with h16n | hUAqZ
      · rcases int_prime_dvd_mul hq h16n with h16 | hn2
        · exact hnot_q_16 h16
        · exact hnot_q_num ((int_prime_dvd_mul hq (by simpa [sq] using hn2)).elim id id)
      · exact hnot_q_UAq (Int.ofNat_dvd.mp hUAqZ)
    · exact hnot_q_UAq (Int.ofNat_dvd.mp h2)
  have hr_new_ne : rD0 * (kd : ℚ) ≠ 0 :=
    mul_ne_zero hrD0_ne (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkd_pos))
  have hUD_frac : (rD0 * (kd : ℚ)) ^ 2 * (UD0 : ℚ) = (numM : ℚ) / ((1 : ℤ) : ℚ) ^ 2 := by
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    have hden_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
    apply mul_left_cancel₀ (pow_ne_zero 2 hq_ne)
    have h1 : (q : ℚ) ^ 2 * ((rD0 * (kd : ℚ)) ^ 2 * (UD0 : ℚ)) =
        (rA.den : ℚ) ^ 2 * (rD0 ^ 2 * (UD0 : ℚ)) := by
      push_cast [hkd]; ring
    have h2 : (q : ℚ) ^ 2 * ((numM : ℚ) / ((1 : ℤ) : ℚ) ^ 2) =
        (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)) := by
      dsimp [numM]
      have hUAQ : (UA : ℚ) = (q : ℚ) * (UAq : ℚ) := by exact_mod_cast hq_UAq.symm
      have hdenQ : (rA.den : ℚ) = (q : ℚ) * (kd : ℚ) := by exact_mod_cast hkd
      have hrhs : (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)) =
          (16 * ((rA.den : ℚ) ^ 2 * rA ^ 2) * (UA : ℚ) - (rA.den : ℚ) ^ 2) * (UA : ℚ) := by
        ring
      rw [hrhs, rat_den_sq_mul_sq rA, hUAQ, hdenQ]; push_cast; ring
    rw [h1, h2, hrel]
  have hleg := (legendre_squarefree_of_sq_den_frac hq hUD0_sq hr_new_ne hUD_frac.symm rfl
    hnot_q_numM (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd))).2
  rw [hleg]
  have hnum_ne : (numM : ZMod q) ≠ 0 := fun hz =>
    hnot_q_numM ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz)
  apply (legendreSym.eq_one_iff q hnum_ne).mpr
  refine ⟨4 * (rA.num : ZMod q) * (UAq : ZMod q), ?_⟩
  dsimp [numM]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, sub_zero]
  ring

/-- Case II prime helper 3 (`q ∣ g = gcd(UTp, M2)`, so `q ∣ UT`, `q ∣ UD0`, `¬ (q ∣ UA)`):
from `(16 * rA^2 * UA - 1) * UA = rD0^2 * UD0` and
`(UA : ℚ) * (rT^2 * UT - 1) = z^2 * UD0`, deduces `legendreSym q ((UT / q) * (UD0 / q)) = 1`. -/
lemma legendre_case_second_at_right_gcd {q UA UT UD0 : ℕ} {rA rT rD0 z : ℚ}
    (hq : q.Prime) (hqne2 : q ≠ 2)
    (hUT_sq : Squarefree UT) (hUD0_sq : Squarefree UD0)
    (hnot_q_UA : ¬ (q ∣ UA)) (hqUT : q ∣ UT) (hqUD0 : q ∣ UD0)
    (hrA_ne : rA ≠ 0) (hrT_ne : rT ≠ 0) (hrD0_ne : rD0 ≠ 0) (hz_ne : z ≠ 0)
    (hrelD : (16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ) = rD0 ^ 2 * (UD0 : ℚ))
    (hrelT : (UA : ℚ) * (rT ^ 2 * (UT : ℚ) - 1) = z ^ 2 * (UD0 : ℚ)) :
    @legendreSym q ⟨hq⟩ (((UT / q : ℕ) : ℤ) * ((UD0 / q : ℕ) : ℤ)) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hnot_q_16 : ¬ ((q : ℤ) ∣ (16 : ℤ)) := by
    intro hdvd
    have hnat : q ∣ 2 ^ 4 := Int.ofNat_dvd.mp hdvd
    exact hqne2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hnat) |>.resolve_left hq.ne_one)
  -- Step 1: `(q : ℤ) ∣ (16 * rA.num^2 * UA - rA.den^2)`, hence `IsSquare ((UA : ℤ) : ZMod q)`!
  have hq_cong_A : (q : ℤ) ∣ (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) := by
    by_contra hnot_dvd_diff
    let numD : ℤ := (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) * (UA : ℤ)
    have hnot_q_numD : ¬ ((q : ℤ) ∣ numD) := fun hd =>
      (int_prime_dvd_mul hq hd).elim hnot_dvd_diff (fun h => hnot_q_UA (Int.ofNat_dvd.mp h))
    have hdenA_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
    have hr_new_ne : rD0 * (rA.den : ℚ) ≠ 0 := mul_ne_zero hrD0_ne hdenA_ne
    have hunit_eq : (rD0 * (rA.den : ℚ)) ^ 2 * (UD0 : ℚ) = (numD : ℚ) / ((1 : ℤ) : ℚ) := by
      have h1 : (rD0 * (rA.den : ℚ)) ^ 2 * (UD0 : ℚ) =
          (rA.den : ℚ) ^ 2 * (rD0 ^ 2 * (UD0 : ℚ)) := by ring
      rw [h1, ← hrelD]
      have hrhs : (rA.den : ℚ) ^ 2 * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)) =
          (16 * ((rA.den : ℚ) ^ 2 * rA ^ 2) * (UA : ℚ) - (rA.den : ℚ) ^ 2) * (UA : ℚ) := by
        ring
      rw [hrhs, rat_den_sq_mul_sq rA]
      dsimp [numD]; push_cast; ring
    have hnot_UD := not_prime_dvd_squarefree_of_unit_frac hq hUD0_sq hr_new_ne hunit_eq.symm rfl
      hnot_q_numD (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd))
    exact hnot_UD hqUD0
  have hnot_q_rAden : ¬ ((q : ℤ) ∣ (rA.den : ℤ)) := by
    intro hdvd_den
    have hq_term : (q : ℤ) ∣ (16 * rA.num ^ 2 * (UA : ℤ)) := by
      have hid : 16 * rA.num ^ 2 * (UA : ℤ) =
          (16 * rA.num ^ 2 * (UA : ℤ) - (rA.den : ℤ) ^ 2) + (rA.den : ℤ) ^ 2 := by ring
      rw [hid]; exact dvd_add hq_cong_A (dvd_pow hdvd_den two_ne_zero)
    rcases int_prime_dvd_mul hq hq_term with h16n | hUAZ
    · rcases int_prime_dvd_mul hq h16n with h16 | hn2
      · exact hnot_q_16 h16
      · have hqn : (q : ℤ) ∣ rA.num :=
          (int_prime_dvd_mul hq (by simpa [sq] using hn2)).elim id id
        have hg : q ∣ Nat.gcd rA.num.natAbs rA.den :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hqn) (Int.ofNat_dvd.mp hdvd_den)
        rw [rA.reduced] at hg
        exact hq.not_dvd_one hg
    · exact hnot_q_UA (Int.ofNat_dvd.mp hUAZ)
  have hsq_UA : IsSquare (((UA : ℤ) : ZMod q)) := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_cong_A
    push_cast at hz
    have hUA_ne : ((UA : ℤ) : ZMod q) ≠ 0 := fun h0 =>
      hnot_q_UA (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h0))
    have h4num_ne : (4 * (rA.num : ZMod q)) ≠ 0 := by
      intro h0
      have h0sq : (4 * (rA.num : ZMod q)) ^ 2 * (UA : ZMod q) = 0 := by rw [h0]; ring
      have hden0 : ((rA.den : ℤ) : ZMod q) ^ 2 = 0 := by
        push_cast; linear_combination h0sq - hz
      exact hnot_q_rAden ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (sq_eq_zero_iff.mp hden0))
    refine ⟨((rA.den : ℤ) : ZMod q) / (4 * (rA.num : ZMod q)), ?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 2 h4num_ne)
    rw [div_mul_div_comm, ← sq, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 h4num_ne)]
    push_cast; linear_combination hz
  -- Step 2: `q ∣ rT.den`, write `rT.den = q^k * dT'` (`1 ≤ k`), and compare `UT / q` with `UD0 / q`!
  have hq_rTden : q ∣ rT.den := by
    by_contra hnot_Tden
    have hnot_TdenZ : ¬ ((q : ℤ) ∣ (rT.den : ℤ)) := fun hd => hnot_Tden (Int.ofNat_dvd.mp hd)
    let numT : ℤ := (UA : ℤ) * (rT.num ^ 2 * (UT : ℤ) - (rT.den : ℤ) ^ 2)
    have hnot_q_numT : ¬ ((q : ℤ) ∣ numT) := by
      intro hdvd
      rcases int_prime_dvd_mul hq hdvd with h1 | h2
      · exact hnot_q_UA (Int.ofNat_dvd.mp h1)
      · have hq_den2 : (q : ℤ) ∣ (rT.den : ℤ) ^ 2 := by
          have hid : (rT.den : ℤ) ^ 2 =
              rT.num ^ 2 * (UT : ℤ) - (rT.num ^ 2 * (UT : ℤ) - (rT.den : ℤ) ^ 2) := by ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hqUT) _) h2
        exact hnot_TdenZ ((int_prime_dvd_mul hq (by simpa [sq] using hq_den2)).elim id id)
    have hdenT_ne : (rT.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rT.den_nz
    have hunit_eq : z ^ 2 * (UD0 : ℚ) = (numT : ℚ) / (((rT.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      rw [← hrelT, eq_div_iff (by push_cast; exact pow_ne_zero 2 hdenT_ne)]
      dsimp [numT]; push_cast
      have hlhs : ((UA : ℚ) * (rT ^ 2 * (UT : ℚ) - 1)) * (rT.den : ℚ) ^ 2 =
          (UA : ℚ) * (((rT.den : ℚ) ^ 2 * rT ^ 2) * (UT : ℚ) - (rT.den : ℚ) ^ 2) := by ring
      rw [hlhs, rat_den_sq_mul_sq rT]
    have hnot_UD := not_prime_dvd_squarefree_of_unit_frac hq hUD0_sq hz_ne hunit_eq.symm rfl
      hnot_q_numT (fun hd => hnot_TdenZ ((int_prime_dvd_mul hq (by simpa [sq] using hd)).elim id id))
    exact hnot_UD hqUD0
  obtain ⟨k, dT', hk1, hdT_pos, hnot_q_dT, hrTden_eq⟩ :=
    exists_pow_mul_not_dvd hq.one_lt (Nat.pos_of_ne_zero rT.den_nz) hq_rTden
  have hnot_q_Tnum : ¬ ((q : ℤ) ∣ rT.num) := by
    intro hdvd
    have hg : q ∣ Nat.gcd rT.num.natAbs rT.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd) hq_rTden
    rw [rT.reduced] at hg
    exact hq.not_dvd_one hg
  let UTq : ℕ := UT / q
  let UD0q : ℕ := UD0 / q
  have hq_UTq : q * UTq = UT := Nat.mul_div_cancel' hqUT
  have hq_UD0q : q * UD0q = UD0 := Nat.mul_div_cancel' hqUD0
  have hnot_q_UTq : ¬ (q ∣ UTq) := by
    rintro ⟨t, ht⟩
    exact hq.ne_one (Nat.isUnit_iff.mp (hUT_sq q ⟨t, by rw [← hq_UTq, ht]; ring⟩))
  have hUD0q_sq : Squarefree UD0q := hUD0_sq.squarefree_of_dvd ⟨q, by rw [mul_comm, hq_UD0q]⟩
  let numQ : ℤ :=
    (UA : ℤ) * (rT.num ^ 2 * (UTq : ℤ) - (q : ℤ) ^ (2 * k - 1) * (dT' : ℤ) ^ 2)
  have hpow_dvd : (q : ℤ) ∣ (q : ℤ) ^ (2 * k - 1) := by
    have hge1 : 1 ≤ 2 * k - 1 := by omega
    exact dvd_pow_self (q : ℤ) (by omega)
  have hnot_q_numQ : ¬ ((q : ℤ) ∣ numQ) := by
    intro hdvd
    rcases int_prime_dvd_mul hq hdvd with h1 | h2
    · exact hnot_q_UA (Int.ofNat_dvd.mp h1)
    · have hq_main : (q : ℤ) ∣ (rT.num ^ 2 * (UTq : ℤ)) := by
        have hid : rT.num ^ 2 * (UTq : ℤ) =
            (rT.num ^ 2 * (UTq : ℤ) - (q : ℤ) ^ (2 * k - 1) * (dT' : ℤ) ^ 2) +
              (q : ℤ) ^ (2 * k - 1) * (dT' : ℤ) ^ 2 := by ring
        rw [hid]; exact dvd_add h2 (dvd_mul_of_dvd_left hpow_dvd _)
      rcases int_prime_dvd_mul hq hq_main with hn2 | hUTqZ
      · exact hnot_q_Tnum ((int_prime_dvd_mul hq (by simpa [sq] using hn2)).elim id id)
      · exact hnot_q_UTq (Int.ofNat_dvd.mp hUTqZ)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hr_new_ne : ((q : ℚ) ^ k * z) ≠ 0 := mul_ne_zero (pow_ne_zero k hq_ne) hz_ne
  have hUD0q_frac :
      ((q : ℚ) ^ k * z) ^ 2 * (UD0q : ℚ) = (numQ : ℚ) / ((dT' : ℤ) : ℚ) ^ 2 := by
    have hdenT_ne : (rT.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rT.den_nz
    have hdT_ne : (dT' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdT_pos)
    apply mul_left_cancel₀ hq_ne
    have h1 : (q : ℚ) * (((q : ℚ) ^ k * z) ^ 2 * (UD0q : ℚ)) =
        (q : ℚ) ^ (2 * k) * (z ^ 2 * (UD0 : ℚ)) := by
      have hUDQ : (UD0 : ℚ) = (q : ℚ) * (UD0q : ℚ) := by exact_mod_cast hq_UD0q.symm
      rw [hUDQ, mul_pow, ← pow_mul]; ring
    have h2 : (q : ℚ) * ((numQ : ℚ) / ((dT' : ℤ) : ℚ) ^ 2) =
        (q : ℚ) ^ (2 * k) * ((UA : ℚ) * (rT ^ 2 * (UT : ℚ) - 1)) := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hdT_ne)
      have hlhs : ((q : ℚ) * ((numQ : ℚ) / ((dT' : ℤ) : ℚ) ^ 2)) * (dT' : ℚ) ^ 2 =
          (q : ℚ) * (numQ : ℚ) := by
        push_cast; field_simp [hdT_ne]
      rw [hlhs]
      dsimp [numQ]
      have hUTQ : (UT : ℚ) = (q : ℚ) * (UTq : ℚ) := by exact_mod_cast hq_UTq.symm
      have hdenQ : (rT.den : ℚ) = (q : ℚ) ^ k * (dT' : ℚ) := by exact_mod_cast hrTden_eq
      have hpow_split : (q : ℚ) * (q : ℚ) ^ (2 * k - 1) = (q : ℚ) ^ (2 * k) := by
        rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
      have h2k : ((q : ℚ) ^ k) ^ 2 = (q : ℚ) ^ (2 * k) := by rw [← pow_mul]; ring_nf
      have hden_sq : (q : ℚ) ^ (2 * k) * (dT' : ℚ) ^ 2 = (rT.den : ℚ) ^ 2 := by
        rw [hdenQ, mul_pow, h2k]
      have hrhs : ((q : ℚ) ^ (2 * k) * ((UA : ℚ) * (rT ^ 2 * (UT : ℚ) - 1))) * (dT' : ℚ) ^ 2 =
          (UA : ℚ) * ((((q : ℚ) ^ (2 * k) * (dT' : ℚ) ^ 2) * rT ^ 2) * (UT : ℚ) -
            (q : ℚ) ^ (2 * k) * (dT' : ℚ) ^ 2) := by ring
      rw [hrhs, hden_sq, rat_den_sq_mul_sq rT, ← hden_sq, hUTQ]
      push_cast
      have hring :
          (q : ℚ) * ((UA : ℚ) *
              ((rT.num : ℚ) ^ 2 * (UTq : ℚ) - (q : ℚ) ^ (2 * k - 1) * (dT' : ℚ) ^ 2)) =
            (UA : ℚ) * ((rT.num : ℚ) ^ 2 * ((q : ℚ) * (UTq : ℚ)) -
              ((q : ℚ) * (q : ℚ) ^ (2 * k - 1)) * (dT' : ℚ) ^ 2) := by ring
      rw [hring, hpow_split]
    rw [h1, h2, hrelT]
  have hleg_UD0q := (legendre_squarefree_of_sq_den_frac hq hUD0q_sq hr_new_ne hUD0q_frac.symm rfl
    hnot_q_numQ (fun hd => hnot_q_dT (Int.ofNat_dvd.mp hd))).2
  change @legendreSym q ⟨hq⟩ ((UTq : ℤ) * (UD0q : ℤ)) = 1
  rw [legendreSym.mul, hleg_UD0q, ← legendreSym.mul]
  rcases hsq_UA with ⟨rUA, hrUA⟩
  have hUTq_ne : ((UTq : ℤ) : ZMod q) ≠ 0 := fun hz =>
    hnot_q_UTq (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz))
  have hnumQ_zmod : (numQ : ZMod q) =
      ((UA : ℤ) : ZMod q) * (rT.num : ZMod q) ^ 2 * ((UTq : ℤ) : ZMod q) := by
    dsimp [numQ]
    have hqpow0 : (((q : ℤ) ^ (2 * k - 1) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hpow_dvd
    have : (((UA : ℤ) * (rT.num ^ 2 * (UTq : ℤ) - (q : ℤ) ^ (2 * k - 1) * (dT' : ℤ) ^ 2) : ℤ) :
        ZMod q) =
        ((UA : ℤ) : ZMod q) *
          ((rT.num : ZMod q) ^ 2 * ((UTq : ℤ) : ZMod q) -
            (((q : ℤ) ^ (2 * k - 1) : ℤ) : ZMod q) * ((dT' : ℤ) : ZMod q) ^ 2) := by
      push_cast; ring
    rw [this, hqpow0, zero_mul, sub_zero]; ring
  have hprod_ne : (((UTq : ℤ) * numQ : ℤ) : ZMod q) ≠ 0 := by
    push_cast
    exact mul_ne_zero (by simpa using hUTq_ne)
      (fun hz => hnot_q_numQ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz))
  apply (legendreSym.eq_one_iff q hprod_ne).mpr
  refine ⟨rUA * (rT.num : ZMod q) * ((UTq : ℤ) : ZMod q), ?_⟩
  have hcast : (((UTq : ℤ) * numQ : ℤ) : ZMod q) = ((UTq : ℤ) : ZMod q) * (numQ : ZMod q) := by
    push_cast; rfl
  rw [hcast, hnumQ_zmod, hrUA]
  ring

/-- Serre two-ternary Dirichlet gluing solver for Case II (`τ = 4`, `w ∣ UA`, `v_w(A) = -1`):
given `B = (-2 * ℓ) * rB^2`, `IsLocalInt 2 (c / 16)`, and `IsLocalInt w (c / w^2)`, produces
`y, r, s' ∈ ℚ` solving `(1 - 16 * A) * (c^2 - A * y^2) - 16 * B * (r^2 - A * s'^2) = 16`. -/
theorem exists_quaternary_solution_tau_four {w ℓ UA : ℕ} {A rA B rB c : ℚ}
    {uA2 vA2 numA qDen : ℤ}
    (hwp : w.Prime) (hwne2 : w ≠ 2) (hℓp : ℓ.Prime) (hℓ_gt : UA + 5 + w < ℓ)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5) (hw_dvd_UA : w ∣ UA)
    (hcong_UAp : ((UA / w : ℕ) : ℤ) ∣ (-2 * (ℓ : ℤ) - 1))
    (hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1)
    (hrA_ne : rA ≠ 0) (hA_eq : A = rA ^ 2 * (UA : ℚ)) (hA_gt : (1 : ℚ) / 16 < A)
    (hrB_ne : rB ≠ 0) (hB_eq : B = (-2 * (ℓ : ℚ)) * rB ^ 2)
    (huA2 : ¬ ((2 : ℤ) ∣ uA2)) (hvA2 : ¬ ((2 : ℤ) ∣ vA2))
    (huA2_vA2 : (uA2 * vA2) % 8 = 5) (hA_two : A = (uA2 : ℚ) / (vA2 : ℚ))
    (hnot_w_numA : ¬ ((w : ℤ) ∣ numA)) (hnot_w_qDen : ¬ ((w : ℤ) ∣ qDen)) (hqDen_ne : qDen ≠ 0)
    (hA_pole : A = (numA : ℚ) / ((w : ℚ) * (qDen : ℚ)))
    (hc2 : IsLocalInt 2 (c / 16)) (hcw : IsLocalInt w (c / (w : ℚ) ^ 2)) :
    ∃ y r s' : ℚ,
      (1 - 16 * A) * (c ^ 2 - A * y ^ 2) - 16 * B * (r ^ 2 - A * s' ^ 2) = 16 := by
  have hw_odd : Odd w := by
    rcases hwp.eq_two_or_odd with hw2 | hwo
    · exact absurd hw2 hwne2
    · rw [Nat.odd_iff]; exact hwo
  have hℓ_odd : Odd ℓ := by
    rcases hℓp.eq_two_or_odd with h2 | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have hUA_odd : Odd UA := by rw [Nat.odd_iff]; omega
  let UAp : ℕ := UA / w
  have hw_UAp : w * UAp = UA := Nat.mul_div_cancel' hw_dvd_UA
  have hnot_w_UAp : ¬ (w ∣ UAp) := by
    rintro ⟨t, ht⟩
    exact hwp.ne_one (Nat.isUnit_iff.mp (hUA_sq w ⟨t, by rw [← hw_UAp, ht]; ring⟩))
  -- Define `T0 = 1 + (16 * A - 1) * (c / 4)^2 > 0` and `D0 = (16 * A - 1) * UA > 0`:
  let T0 : ℚ := 1 + (16 * A - 1) * (c / 4) ^ 2
  let D0 : ℚ := (16 * A - 1) * (UA : ℚ)
  have h16A_pos : 0 < 16 * A - 1 := by linarith
  have hT0_pos : 0 < T0 := by
    dsimp [T0]
    have hnonneg : 0 ≤ (16 * A - 1) * (c / 4) ^ 2 :=
      mul_nonneg (le_of_lt h16A_pos) (sq_nonneg _)
    linarith
  have hD0_pos : 0 < D0 := mul_pos h16A_pos (by exact_mod_cast hUA_pos)
  -- Dyadic unit representation of `T0` (`≡ 1 mod 8`) and `D0` (`≡ 3 mod 8`):
  rcases hc2 with ⟨uC2, vC2, hvC2_odd, _, hc16_two⟩
  have hvC2_ne : (vC2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvC2_odd (h0 ▸ dvd_zero 2)
  have hvA2_ne : (vA2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvA2 (h0 ▸ dvd_zero 2)
  have hc4_two : c / 4 = (4 * (uC2 : ℚ)) / (vC2 : ℚ) := by
    have : c / 4 = 4 * (c / 16) := by ring
    rw [this, hc16_two]; ring
  let uT2 : ℤ := vA2 * vC2 ^ 2 + 16 * (16 * uA2 - vA2) * uC2 ^ 2
  let vT2 : ℤ := vA2 * vC2 ^ 2
  have hvT2_odd : ¬ ((2 : ℤ) ∣ vT2) := fun hd =>
    (int_prime_dvd_mul Nat.prime_two hd).elim hvA2 fun h2 =>
      hvC2_odd ((int_prime_dvd_mul Nat.prime_two (by simpa [sq] using h2)).elim id id)
  have huT2_odd : ¬ ((2 : ℤ) ∣ uT2) := fun hd => by
    have h1 : (2 : ℤ) ∣ vT2 := by
      have hid : vT2 = uT2 - 2 * (8 * (16 * uA2 - vA2) * uC2 ^ 2) := by dsimp [uT2, vT2]; ring
      rw [hid]; exact dvd_sub hd (dvd_mul_right 2 _)
    exact hvT2_odd h1
  have hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ) := by
    dsimp [T0, uT2, vT2]
    rw [hA_two, hc4_two]
    field_simp [hvA2_ne, hvC2_ne]
    push_cast; ring
  have hT0_mod8_raw : (uT2 * vT2) % 8 = 1 := by
    have hv_sq8 := odd_sq_mod_eight_int hvT2_odd
    have hid : uT2 * vT2 = vT2 ^ 2 + 8 * (2 * (16 * uA2 - vA2) * uC2 ^ 2 * vT2) := by
      dsimp [uT2, vT2]; ring
    rw [hid, Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod, hv_sq8]
  obtain ⟨rT, εT, UT, hrT_ne, _, hεT_pos, hUT_pos, hUT_odd, hUT_sq, hUT_mod8_z, hT0_eq_raw⟩ :=
    exists_signed_squarefree_odd_of_dyadic_unit huT2_odd hvT2_odd hT0_two
  have hεT1 : εT = 1 := hεT_pos hT0_pos
  subst hεT1
  have hT0_eq : T0 = rT ^ 2 * (UT : ℚ) := by simpa using hT0_eq_raw
  have hUT8 : UT % 8 = 1 := by
    have : (UT : ℤ) % 8 = 1 := by simpa [hT0_mod8_raw] using hUT_mod8_z
    omega
  let uD2 : ℤ := (16 * uA2 - vA2) * (UA : ℤ)
  let vD2 : ℤ := vA2
  have huD2_odd : ¬ ((2 : ℤ) ∣ uD2) := fun hd => by
    rcases int_prime_dvd_mul Nat.prime_two hd with h1 | h2
    · have : (2 : ℤ) ∣ vA2 := by
        have hid : vA2 = 2 * (8 * uA2) - (16 * uA2 - vA2) := by ring
        rw [hid]; exact dvd_sub (dvd_mul_right 2 _) h1
      exact hvA2 this
    · have : 2 ∣ UA := Int.ofNat_dvd.mp h2
      omega
  have hD0_two : D0 = (uD2 : ℚ) / (vD2 : ℚ) := by
    dsimp [D0, uD2, vD2]; rw [hA_two]; field_simp [hvA2_ne]; push_cast; ring
  have hD0_mod8_raw : (uD2 * vD2) % 8 = 3 := by
    have hvA_sq8 := odd_sq_mod_eight_int hvA2
    have hUAZ8 : (UA : ℤ) % 8 = 5 := by exact_mod_cast hUA8
    have hid : uD2 * vD2 = 8 * (2 * uA2 * vA2 * (UA : ℤ)) - vA2 ^ 2 * (UA : ℤ) := by
      dsimp [uD2, vD2]; ring
    rw [hid]
    have hsub : (8 * (2 * uA2 * vA2 * (UA : ℤ)) - vA2 ^ 2 * (UA : ℤ)) % 8 =
        (-(vA2 ^ 2 * (UA : ℤ))) % 8 := by
      have : 8 * (2 * uA2 * vA2 * (UA : ℤ)) - vA2 ^ 2 * (UA : ℤ) =
          -(vA2 ^ 2 * (UA : ℤ)) + 8 * (2 * uA2 * vA2 * (UA : ℤ)) := by ring
      rw [this, Int.add_mul_emod_self_left]
    rw [hsub]
    have hprod8 : (vA2 ^ 2 * (UA : ℤ)) % 8 = 5 := by
      rw [Int.mul_emod, hvA_sq8, hUAZ8]; norm_num
    omega
  obtain ⟨rD0, εD0, UD0, hrD0_ne, _, hεD0_pos, hUD0_pos, hUD0_odd, hUD0_sq, hUD0_mod8_z,
    hD0_eq_raw⟩ :=
    exists_signed_squarefree_odd_of_dyadic_unit huD2_odd hvA2 hD0_two
  have hεD0_1 : εD0 = 1 := hεD0_pos hD0_pos
  subst hεD0_1
  have hD0_eq : D0 = rD0 ^ 2 * (UD0 : ℚ) := by simpa using hD0_eq_raw
  have hUD0_8 : UD0 % 8 = 3 := by
    dsimp [vD2] at hD0_mod8_raw
    have : (UD0 : ℤ) % 8 = 3 := by simpa [hD0_mod8_raw] using hUD0_mod8_z
    omega
  -- Verify `¬ (w ∣ UT)` and `¬ (w ∣ UD0)`:
  rcases hcw with ⟨uCW, vCW, hvCW_nw, _, hcw_eq⟩
  have hvCW_ne : (vCW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvCW_nw (h0 ▸ dvd_zero _)
  have hqDen_q : (qDen : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hqDen_ne
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  have hnot_w_16 : ¬ ((w : ℤ) ∣ (16 : ℤ)) := by
    intro hdvd
    have hnat : w ∣ 2 ^ 4 := Int.ofNat_dvd.mp hdvd
    exact hwne2 ((Nat.dvd_prime Nat.prime_two).mp (hwp.dvd_of_dvd_pow hnat) |>.resolve_left hwp.ne_one)
  have hnot_w_UT : ¬ (w ∣ UT) := by
    have hc_eq : c = (w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ)) := by
      have : c = (w : ℚ) ^ 2 * (c / (w : ℚ) ^ 2) := by field_simp [hw_q]
      rw [this, hcw_eq]
    let numTW : ℤ := 16 * qDen * vCW ^ 2 + (w : ℤ) ^ 3 * (16 * numA - (w : ℤ) * qDen) * uCW ^ 2
    let denTW : ℤ := 16 * qDen * vCW ^ 2
    have hnot_denTW : ¬ ((w : ℤ) ∣ denTW) := fun hd =>
      (int_prime_dvd_mul hwp hd).elim
        (fun h1 => (int_prime_dvd_mul hwp h1).elim hnot_w_16 hnot_w_qDen)
        (fun h2 => hvCW_nw ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id))
    have hnot_numTW : ¬ ((w : ℤ) ∣ numTW) := fun hd => by
      have hid : denTW = numTW - (w : ℤ) * ((w : ℤ) ^ 2 * (16 * numA - (w : ℤ) * qDen) * uCW ^ 2) := by
        dsimp [numTW, denTW]; ring
      exact hnot_denTW (hid ▸ dvd_sub hd (dvd_mul_right (w : ℤ) _))
    have hT0_w : T0 = (numTW : ℚ) / (denTW : ℚ) := by
      dsimp [T0, numTW, denTW]
      rw [hA_pole, hc_eq]
      field_simp [hw_q, hqDen_q, hvCW_ne]
      push_cast; ring
    exact not_prime_dvd_squarefree_of_unit_frac hwp hUT_sq hrT_ne hT0_eq hT0_w hnot_numTW hnot_denTW
  have hnot_w_UD0 : ¬ (w ∣ UD0) := by
    let numDW : ℤ := (16 * numA - (w : ℤ) * qDen) * (UAp : ℤ)
    let denDW : ℤ := qDen
    have hnot_numDW : ¬ ((w : ℤ) ∣ numDW) := fun hd => by
      rcases int_prime_dvd_mul hwp hd with h1 | h2
      · have h16n : (w : ℤ) ∣ (16 * numA) := by
          have hid : 16 * numA = (16 * numA - (w : ℤ) * qDen) + (w : ℤ) * qDen := by ring
          rw [hid]; exact dvd_add h1 (dvd_mul_right (w : ℤ) _)
        exact (int_prime_dvd_mul hwp h16n).elim hnot_w_16 hnot_w_numA
      · exact hnot_w_UAp (Int.ofNat_dvd.mp h2)
    have hD0_w : D0 = (numDW : ℚ) / (denDW : ℚ) := by
      dsimp [D0, numDW, denDW]
      have hUAQ : (UA : ℚ) = (w : ℚ) * (UAp : ℚ) := by exact_mod_cast hw_UAp.symm
      rw [hA_pole, hUAQ]
      field_simp [hw_q, hqDen_q]
      push_cast; ring
    exact not_prime_dvd_squarefree_of_unit_frac hwp hUD0_sq hrD0_ne hD0_eq hD0_w hnot_numDW
      hnot_w_qDen
  -- Decompose `GU := gcd UAp UD0`, `UA = GU * Urem`, `UD0 = GU * M2`:
  let GU : ℕ := Nat.gcd UAp UD0
  have hGU_dvd_UAp : GU ∣ UAp := Nat.gcd_dvd_left UAp UD0
  have hGU_dvd_UA : GU ∣ UA := dvd_trans hGU_dvd_UAp ⟨w, by rw [mul_comm, hw_UAp]⟩
  have hGU_dvd_UD0 : GU ∣ UD0 := Nat.gcd_dvd_right UAp UD0
  let Urem : ℕ := UA / GU
  let M2 : ℕ := UD0 / GU
  have hGU_Ur : GU * Urem = UA := Nat.mul_div_cancel' hGU_dvd_UA
  have hGU_M2 : GU * M2 = UD0 := Nat.mul_div_cancel' hGU_dvd_UD0
  have hGU_pos : 0 < GU := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hGU_Ur; omega
  have hUr_pos : 0 < Urem := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hGU_Ur; omega
  have hM2_pos : 0 < M2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hGU_M2; omega
  have hGU_odd : Odd GU := odd_of_dvd_odd hUA_odd hGU_dvd_UA
  have hUr_odd : Odd Urem := odd_of_dvd_odd hUA_odd ⟨GU, by rw [mul_comm, hGU_Ur]⟩
  have hM2_odd : Odd M2 := odd_of_dvd_odd hUD0_odd ⟨GU, by rw [mul_comm, hGU_M2]⟩
  have hGU_sq : Squarefree GU := hUA_sq.squarefree_of_dvd hGU_dvd_UA
  have hUr_sq : Squarefree Urem := hUA_sq.squarefree_of_dvd ⟨GU, by rw [mul_comm, hGU_Ur]⟩
  have hM2_sq : Squarefree M2 := hUD0_sq.squarefree_of_dvd ⟨GU, by rw [mul_comm, hGU_M2]⟩
  have hcop_GU_Ur : Nat.Coprime GU Urem := (coprime_div_gcd_of_squarefree hUA_sq hGU_dvd_UA).symm
  have hcop_GU_M2 : Nat.Coprime GU M2 := (coprime_div_gcd_of_squarefree hUD0_sq hGU_dvd_UD0).symm
  have hcop_UA_M2 : Nat.Coprime UA M2 := by
    rw [← hw_UAp]
    have hcw : Nat.Coprime w M2 := hwp.coprime_iff_not_dvd.mpr fun hd =>
      hnot_w_UD0 (dvd_trans hd ⟨GU, by rw [mul_comm, hGU_M2]⟩)
    have hcu : Nat.Coprime UAp M2 := by
      apply Nat.coprime_of_dvd'
      intro q hq hqUAp hqM2
      have hqGU : q ∣ GU := Nat.dvd_gcd hqUAp (dvd_trans hqM2 ⟨GU, by rw [mul_comm, hGU_M2]⟩)
      exact hcop_GU_M2.gcd_eq_one ▸ Nat.dvd_gcd hqGU hqM2
    exact hcw.mul_left hcu
  -- Further decompose `GU = G1 * G2`, `UT = G1 * UTp`, `g = gcd UTp M2`, `N1 = G2 * (UTp / g)`, `N2 = M2 / g`:
  let G1 : ℕ := Nat.gcd GU UT
  let G2 : ℕ := GU / G1
  let UTp : ℕ := UT / G1
  have hG1_GU : G1 ∣ GU := Nat.gcd_dvd_left GU UT
  have hG1_UT : G1 ∣ UT := Nat.gcd_dvd_right GU UT
  have hG1_G2 : G1 * G2 = GU := Nat.mul_div_cancel' hG1_GU
  have hG1_UTp : G1 * UTp = UT := Nat.mul_div_cancel' hG1_UT
  have hG1_pos : 0 < G1 := Nat.gcd_pos_of_pos_left UT hGU_pos
  have hG2_pos : 0 < G2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hG1_G2; omega
  have hUTp_pos : 0 < UTp := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hG1_UTp; omega
  have hG1_odd : Odd G1 := odd_of_dvd_odd hGU_odd hG1_GU
  have hG2_odd : Odd G2 := odd_of_dvd_odd hGU_odd ⟨G1, by rw [mul_comm, hG1_G2]⟩
  have hUTp_odd : Odd UTp := odd_of_dvd_odd hUT_odd ⟨G1, by rw [mul_comm, hG1_UTp]⟩
  have hG2_sq : Squarefree G2 := hGU_sq.squarefree_of_dvd ⟨G1, by rw [mul_comm, hG1_G2]⟩
  have hUTp_sq : Squarefree UTp := hUT_sq.squarefree_of_dvd ⟨G1, by rw [mul_comm, hG1_UTp]⟩
  have hcop_G1_UTp : Nat.Coprime G1 UTp := (coprime_div_gcd_of_squarefree hUT_sq hG1_UT).symm
  have hcop_G2_UTp : Nat.Coprime G2 UTp := Nat.coprime_div_gcd_div_gcd hG1_pos
  let g : ℕ := Nat.gcd UTp M2
  let N1rem : ℕ := UTp / g
  let N2 : ℕ := M2 / g
  have hg_UTp : g ∣ UTp := Nat.gcd_dvd_left UTp M2
  have hg_M2 : g ∣ M2 := Nat.gcd_dvd_right UTp M2
  have hg_N1rem : g * N1rem = UTp := Nat.mul_div_cancel' hg_UTp
  have hg_N2 : g * N2 = M2 := Nat.mul_div_cancel' hg_M2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M2 hUTp_pos
  have hN1rem_pos : 0 < N1rem := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg_N1rem; omega
  have hN2_pos : 0 < N2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hg_N2; omega
  have hg_odd : Odd g := odd_of_dvd_odd hM2_odd hg_M2
  have hN1rem_odd : Odd N1rem := odd_of_dvd_odd hUTp_odd ⟨g, by rw [mul_comm, hg_N1rem]⟩
  have hN2_odd : Odd N2 := odd_of_dvd_odd hM2_odd ⟨g, by rw [mul_comm, hg_N2]⟩
  have hg_sq : Squarefree g := hM2_sq.squarefree_of_dvd hg_M2
  have hN1rem_sq : Squarefree N1rem := hUTp_sq.squarefree_of_dvd ⟨g, by rw [mul_comm, hg_N1rem]⟩
  have hN2_sq : Squarefree N2 := hM2_sq.squarefree_of_dvd ⟨g, by rw [mul_comm, hg_N2]⟩
  have hcop_g_N1rem : Nat.Coprime g N1rem := (coprime_div_gcd_of_squarefree hUTp_sq hg_UTp).symm
  have hcop_g_N2 : Nat.Coprime g N2 := (coprime_div_gcd_of_squarefree hM2_sq hg_M2).symm
  have hcop_N1rem_N2 : Nat.Coprime N1rem N2 := Nat.coprime_div_gcd_div_gcd hg_pos
  let N1 : ℕ := G2 * N1rem
  have hcop_G2_N1rem : Nat.Coprime G2 N1rem :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hg_N1rem]⟩ hcop_G2_UTp
  have hN1_odd : Odd N1 := hG2_odd.mul hN1rem_odd
  have hN1_sq : Squarefree N1 := (Nat.squarefree_mul hcop_G2_N1rem).mpr ⟨hG2_sq, hN1rem_sq⟩
  have hcop_UA_g : Nat.Coprime UA g := Nat.Coprime.coprime_dvd_right hg_M2 hcop_UA_M2
  have hcop_UA_N2 : Nat.Coprime UA N2 :=
    Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hg_N2]⟩ hcop_UA_M2
  have hcop_G2_M2 : Nat.Coprime G2 M2 :=
    Nat.Coprime.coprime_dvd_left ⟨G1, by rw [mul_comm, hG1_G2]⟩ hcop_GU_M2
  have hcop_N1_N2 : Nat.Coprime N1 N2 :=
    (Nat.Coprime.coprime_dvd_right ⟨g, by rw [mul_comm, hg_N2]⟩ hcop_G2_M2).mul_left hcop_N1rem_N2
  have hcop_N1_g : Nat.Coprime N1 g :=
    (Nat.Coprime.coprime_dvd_right hg_M2 hcop_G2_M2).mul_left hcop_g_N1rem.symm
  -- Verify `(N1 - N2) % 4 = 2` from `UT % 8 = 1` and `UD0 % 8 = 3`:
  have hmod4_N : ((1 : ℤ) * (N1 : ℤ) + (-1 : ℤ) * (N2 : ℤ)) % 4 = 2 := by
    have hUT4 : (UT : ℤ) % 4 = 1 := by omega
    have hUD4 : (UD0 : ℤ) % 4 = 3 := by omega
    have heq_UT : (G1 : ℤ) * (g : ℤ) * (N1rem : ℤ) = (UT : ℤ) := by
      have : G1 * g * N1rem = UT := by rw [mul_assoc, hg_N1rem, hG1_UTp]
      exact_mod_cast this
    have heq_UD : (G1 : ℤ) * (G2 : ℤ) * (g : ℤ) * (N2 : ℤ) = (UD0 : ℤ) := by
      have : G1 * G2 * g * N2 = UD0 := by rw [hG1_G2, mul_assoc, hg_N2, hGU_M2]
      exact_mod_cast this
    have hG1_4 : (G1 : ℤ) % 4 = 1 ∨ (G1 : ℤ) % 4 = 3 := by rcases hG1_odd with ⟨k, hk⟩; omega
    have hG2_4 : (G2 : ℤ) % 4 = 1 ∨ (G2 : ℤ) % 4 = 3 := by rcases hG2_odd with ⟨k, hk⟩; omega
    have hg_4 : (g : ℤ) % 4 = 1 ∨ (g : ℤ) % 4 = 3 := by rcases hg_odd with ⟨k, hk⟩; omega
    have hN1r_4 : (N1rem : ℤ) % 4 = 1 ∨ (N1rem : ℤ) % 4 = 3 := by
      rcases hN1rem_odd with ⟨k, hk⟩; omega
    have hN2_4 : (N2 : ℤ) % 4 = 1 ∨ (N2 : ℤ) % 4 = 3 := by rcases hN2_odd with ⟨k, hk⟩; omega
    have hm1 : ((((G1 : ℤ) % 4) * ((g : ℤ) % 4) % 4) * ((N1rem : ℤ) % 4)) % 4 = 1 := by
      rw [← Int.mul_emod ((G1 : ℤ)) ((g : ℤ)), ← Int.mul_emod, heq_UT, hUT4]
    have hm2 : ((((((G1 : ℤ) % 4) * ((G2 : ℤ) % 4) % 4) * ((g : ℤ) % 4) % 4) *
        ((N2 : ℤ) % 4))) % 4 = 3 := by
      rw [← Int.mul_emod ((G1 : ℤ)) ((G2 : ℤ)), ← Int.mul_emod _ ((g : ℤ)), ← Int.mul_emod,
        heq_UD, hUD4]
    have hgoal : ((1 : ℤ) * (N1 : ℤ) + (-1 : ℤ) * (N2 : ℤ)) % 4 =
        ((((G2 : ℤ) % 4) * ((N1rem : ℤ) % 4) % 4) - ((N2 : ℤ) % 4)) % 4 := by
      have hN1Z : (N1 : ℤ) = (G2 : ℤ) * (N1rem : ℤ) := Nat.cast_mul G2 N1rem
      have hr : (1 : ℤ) * (N1 : ℤ) + (-1 : ℤ) * (N2 : ℤ) = (G2 : ℤ) * (N1rem : ℤ) - (N2 : ℤ) := by
        rw [hN1Z]; ring
      rw [hr, Int.sub_emod, Int.mul_emod]
    rw [hgoal]
    rcases hG1_4 with g1 | g1 <;> rcases hG2_4 with g2 | g2 <;> rcases hg_4 with gg | gg <;>
      rcases hN1r_4 with n1 | n1 <;> rcases hN2_4 with n2 | n2 <;>
      (rw [g1, gg, n1] at hm1; rw [g1, g2, gg, n2] at hm2; rw [g2, n1, n2]; omega)
  obtain ⟨r8, _, hr8_cop, hr8_prop⟩ := exists_mod_eight_glue_residue hg_odd hmod4_N
  -- Build odd squarefree Dirichlet modulus `Modd = UA * N1out * N2`:
  let gUrN : ℕ := Nat.gcd Urem N1rem
  let N1out : ℕ := N1rem / gUrN
  have hgUrN_dvd : gUrN ∣ N1rem := Nat.gcd_dvd_right Urem N1rem
  have hgUrN_eq : gUrN * N1out = N1rem := Nat.mul_div_cancel' hgUrN_dvd
  have hN1out_odd : Odd N1out := odd_of_dvd_odd hN1rem_odd ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩
  have hN1out_sq : Squarefree N1out :=
    hN1rem_sq.squarefree_of_dvd ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩
  have hcop_gUrN_N1out : Nat.Coprime gUrN N1out :=
    (coprime_div_gcd_of_squarefree hN1rem_sq hgUrN_dvd).symm
  have hcop_GU_UTp : Nat.Coprime GU UTp := by
    rw [← hG1_G2]
    exact hcop_G1_UTp.mul_left hcop_G2_UTp
  have hcop_UA_N1out : Nat.Coprime UA N1out := by
    rw [← hGU_Ur]
    have hc1 : Nat.Coprime GU N1out :=
      Nat.Coprime.coprime_dvd_right
        (dvd_trans ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩ ⟨g, by rw [mul_comm, hg_N1rem]⟩)
        hcop_GU_UTp
    have hc2 : Nat.Coprime Urem N1out := by
      apply Nat.coprime_of_dvd'
      intro q hq hqUr hqN1out
      have hqg : q ∣ gUrN :=
        Nat.dvd_gcd hqUr (dvd_trans hqN1out ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩)
      exact hcop_gUrN_N1out.gcd_eq_one ▸ Nat.dvd_gcd hqg hqN1out
    exact hc1.mul_left hc2
  have hcop_N1out_N2 : Nat.Coprime N1out N2 :=
    Nat.Coprime.coprime_dvd_left ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩ hcop_N1rem_N2
  let Modd : ℕ := UA * N1out * N2
  have hModd_odd : Odd Modd := (hUA_odd.mul hN1out_odd).mul hN2_odd
  have hModd_sq : Squarefree Modd := by
    have hs1 : Squarefree (UA * N1out) :=
      (Nat.squarefree_mul hcop_UA_N1out).mpr ⟨hUA_sq, hN1out_sq⟩
    exact (Nat.squarefree_mul (hcop_UA_N2.mul_left hcop_N1out_N2)).mpr ⟨hs1, hN2_sq⟩
  let fDir : ℕ → ℤ := fun q =>
    if q ∣ GU then (Urem : ℤ) * (ℓ : ℤ)
    else if q ∣ Urem then -(GU : ℤ) * (ℓ : ℤ)
    else if q ∣ N1out then 2 * (M2 : ℤ)
    else -2 * (g : ℤ) * (N1 : ℤ)
  have hcop_UA_ℓ : Nat.Coprime UA ℓ :=
    (hℓp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hUA_pos hd; omega).symm
  have hfDir_ndvd : ∀ q : ℕ, q.Prime → q ∣ Modd → ¬ ((q : ℤ) ∣ fDir q) := by
    intro q hq hqd
    have hq_odd : Odd q := odd_of_dvd_odd hModd_odd hqd
    have hq_not_2 : ¬ ((q : ℤ) ∣ (2 : ℤ)) := fun hd => by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) with h1 | h2
      · exact hq.ne_one h1
      · rw [h2] at hq_odd
        exact absurd hq_odd (by decide)
    dsimp [fDir]
    by_cases hqGU : q ∣ GU
    · simp only [hqGU, ↓reduceIte]
      intro hdvd
      rcases int_prime_dvd_mul hq hdvd with h1 | h2
      · exact hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hqGU (Int.ofNat_dvd.mp h1))
      · have hqUA : q ∣ UA := dvd_trans hqGU ⟨Urem, hGU_Ur.symm⟩
        exact hq.not_dvd_one (hcop_UA_ℓ.gcd_eq_one ▸ Nat.dvd_gcd hqUA (Int.ofNat_dvd.mp h2))
    · simp only [hqGU, ↓reduceIte]
      by_cases hqUr : q ∣ Urem
      · simp only [hqUr, ↓reduceIte]
        intro hdvd
        rcases int_prime_dvd_mul hq (by simpa [neg_mul] using dvd_neg.mpr hdvd) with h1 | h2
        · exact hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h1) hqUr)
        · have hqUA : q ∣ UA := dvd_trans hqUr ⟨GU, by rw [mul_comm, hGU_Ur]⟩
          exact hq.not_dvd_one (hcop_UA_ℓ.gcd_eq_one ▸ Nat.dvd_gcd hqUA (Int.ofNat_dvd.mp h2))
      · simp only [hqUr, ↓reduceIte]
        by_cases hqN1o : q ∣ N1out
        · simp only [hqN1o, ↓reduceIte]
          intro hdvd
          rcases int_prime_dvd_mul hq hdvd with h1 | h2
          · exact hq_not_2 h1
          · have hqN1r : q ∣ N1rem := dvd_trans hqN1o ⟨gUrN, by rw [mul_comm, hgUrN_eq]⟩
            rw [← hg_N2] at h2
            rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp h2) with hqg | hqN2
            · exact hq.not_dvd_one (hcop_g_N1rem.gcd_eq_one ▸ Nat.dvd_gcd hqg hqN1r)
            · exact hq.not_dvd_one (hcop_N1rem_N2.gcd_eq_one ▸ Nat.dvd_gcd hqN1r hqN2)
        · simp only [hqN1o, ↓reduceIte]
          have hqN2 : q ∣ N2 := by
            rcases hq.dvd_mul.mp hqd with hq1 | hqN2
            · rcases hq.dvd_mul.mp hq1 with hqUA | hqN1o'
              · rw [← hGU_Ur] at hqUA
                exact (hq.dvd_mul.mp hqUA).elim (fun h => absurd h hqGU) (fun h => absurd h hqUr)
              · exact absurd hqN1o' hqN1o
            · exact hqN2
          intro hdvd
          rcases int_prime_dvd_mul hq (by simpa [neg_mul] using dvd_neg.mpr hdvd) with h2g | hN1Z
          · rcases int_prime_dvd_mul hq h2g with h1 | h2
            · exact hq_not_2 h1
            · exact hq.not_dvd_one (hcop_g_N2.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp h2) hqN2)
          · exact hq.not_dvd_one (hcop_N1_N2.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd.mp hN1Z) hqN2)
  obtain ⟨rOdd, hrOdd_cop, hrOdd_prop⟩ :=
    exists_residue_legendre_one_at_primes hModd_odd hModd_sq fDir hfDir_ndvd
  have hcop_8_Modd : Nat.Coprime 8 Modd := by
    have hc2 : Nat.Coprime 2 Modd := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      rcases hModd_odd with ⟨k, hk⟩; omega
    simpa using hc2.pow_left 3
  let crtP := Nat.chineseRemainder hcop_8_Modd r8 rOdd
  have hcrtP_cop : Nat.Coprime crtP.val (8 * Modd) := by
    have hc1 : Nat.Coprime crtP.val 8 := by
      have hm : crtP.val % 8 = r8 % 8 := crtP.property.1
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hr8_cop.symm
    have hc2 : Nat.Coprime crtP.val Modd := by
      have hm : crtP.val % Modd = rOdd % Modd := crtP.property.2
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm, ← Nat.gcd_rec]; exact hrOdd_cop.symm
    exact hc1.mul_right hc2
  have hMdir_ne : 8 * Modd ≠ 0 := by
    have hpos : 0 < Modd := Odd.pos hModd_odd
    omega
  obtain ⟨P, hP_gt, hPp, hP_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (UA + N1 + N2 + g + ℓ + 8) hMdir_ne hcrtP_cop
  have hP_mod8 : P ≡ r8 [MOD 8] := (hP_mod.of_dvd ⟨Modd, rfl⟩).trans crtP.property.1
  have hP_modOdd : P ≡ rOdd [MOD Modd] :=
    (hP_mod.of_dvd ⟨8, by ring⟩).trans crtP.property.2
  have hP_odd : Odd P := by
    rcases hPp.eq_two_or_odd with rfl | ho
    · omega
    · rw [Nat.odd_iff]; exact ho
  have hP_leg : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ Modd → @legendreSym q ⟨hq⟩ (fDir q * (P : ℤ)) = 1 :=
    hrOdd_prop P hP_modOdd
  have hℓ_ne_P : ℓ ≠ P := by omega
  have hcop_GU_P : Nat.Coprime GU P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have : GU ≤ UA := Nat.le_of_dvd hUA_pos hGU_dvd_UA
      have := Nat.le_of_dvd hGU_pos hd; omega).symm
  have hcop_Ur_P : Nat.Coprime Urem P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have : Urem ≤ UA := Nat.le_of_dvd hUA_pos ⟨GU, by rw [mul_comm, hGU_Ur]⟩
      have := Nat.le_of_dvd hUr_pos hd; omega).symm
  have hcop_N1_P : Nat.Coprime N1 P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (Odd.pos hN1_odd) hd; omega).symm
  have hcop_N2_P : Nat.Coprime N2 P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hN2_pos hd; omega).symm
  have hcop_g_P : Nat.Coprime g P :=
    (hPp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hg_pos hd; omega).symm
  have hcop_GU_ℓ : Nat.Coprime GU ℓ := Nat.Coprime.coprime_dvd_left hGU_dvd_UA hcop_UA_ℓ
  have hcop_Ur_ℓ : Nat.Coprime Urem ℓ :=
    Nat.Coprime.coprime_dvd_left ⟨GU, by rw [mul_comm, hGU_Ur]⟩ hcop_UA_ℓ
  -- Solve Left Ternary `(2 * ℓ) * (rL^2 - UA * sL^2) = -2 * GU * P`:
  have hmod4_ad : (GU * Urem) % 4 = 1 := by rw [hGU_Ur]; omega
  have hleg_ℓ_ad : @legendreSym ℓ ⟨hℓp⟩ ((GU * Urem : ℕ) : ℤ) = 1 := by
    rw [hGU_Ur]; exact hleg_ℓ_UA
  obtain ⟨XL, YL, ZL, hZL_ne, hL⟩ := left_ternary_isotropic_with_nonzero_glue
    hGU_odd hUr_odd hℓp hℓ_odd hPp hP_odd hℓ_ne_P hGU_sq hUr_sq
    hcop_GU_Ur hcop_GU_ℓ hcop_Ur_ℓ hcop_GU_P hcop_Ur_P hmod4_ad hleg_ℓ_ad
    (fun q hq hqd => by
      have hqM : q ∣ Modd := dvd_trans (dvd_trans hqd hGU_dvd_UA) ⟨N1out * N2, by ring⟩
      have hf := hP_leg q hq hqM
      have hfeq : fDir q = (Urem : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hqd]
      rw [hfeq] at hf; simpa [mul_assoc] using hf)
    (fun q hq hqd => by
      have hqUA : q ∣ UA := dvd_trans hqd ⟨GU, by rw [mul_comm, hGU_Ur]⟩
      have hqM : q ∣ Modd := dvd_trans hqUA ⟨N1out * N2, by ring⟩
      have hf := hP_leg q hq hqM
      have hnot_GU : ¬ (q ∣ GU) := fun hg =>
        hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hg hqd)
      have hfeq : fDir q = -(GU : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hnot_GU, hqd]
      rw [hfeq] at hf; simpa [mul_assoc] using hf)
  let rL : ℚ := ((GU : ℚ) * (XL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ))
  let sL : ℚ := (YL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ))
  have hLeft_eq : (2 * (ℓ : ℚ)) * (rL ^ 2 - (UA : ℚ) * sL ^ 2) = -2 * (GU : ℚ) * (P : ℚ) := by
    dsimp [rL, sL]
    have hden_ne : ((ℓ : ℚ) * (ZL : ℚ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hℓp.ne_zero) (Int.cast_ne_zero.mpr hZL_ne)
    have hLQ : (GU : ℚ) * (XL : ℚ) ^ 2 - (Urem : ℚ) * (YL : ℚ) ^ 2 =
        -((ℓ : ℚ) * (P : ℚ)) * (ZL : ℚ) ^ 2 := by
      have hZ : (GU : ℤ) * XL ^ 2 - (Urem : ℤ) * YL ^ 2 = -((ℓ * P : ℕ) : ℤ) * ZL ^ 2 := by
        linarith
      have hQ : (GU : ℚ) * (XL : ℚ) ^ 2 - (Urem : ℚ) * (YL : ℚ) ^ 2 =
          -(((ℓ * P : ℕ) : ℤ) : ℚ) * (ZL : ℚ) ^ 2 := by exact_mod_cast hZ
      push_cast at hQ; exact hQ
    have hUAQ : (UA : ℚ) = (GU : ℚ) * (Urem : ℚ) := by exact_mod_cast hGU_Ur.symm
    have hdiff :
        (((GU : ℚ) * (XL : ℚ)) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 -
          (UA : ℚ) * ((YL : ℚ) / ((ℓ : ℚ) * (ZL : ℚ))) ^ 2 =
        (((GU : ℚ) * (XL : ℚ)) ^ 2 - (UA : ℚ) * (YL : ℚ) ^ 2) /
          ((ℓ : ℚ) * (ZL : ℚ)) ^ 2 := by
      field_simp [hden_ne]
    rw [hdiff, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hden_ne), hUAQ]
    push_cast
    linear_combination 2 * (GU : ℚ) * (ℓ : ℚ) * hLQ
  -- Key algebraic relations for the three Case II prime helpers:
  have hrelD_full : (16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ) = rD0 ^ 2 * (UD0 : ℚ) := by
    calc (16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ)
        = D0 := by dsimp [D0]; rw [hA_eq]; ring
      _ = rD0 ^ 2 * (UD0 : ℚ) := hD0_eq
  have hrelD_red : (16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ) = rD0 ^ 2 * (M2 : ℚ) := by
    have hGU_q : (GU : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hGU_pos)
    apply mul_left_cancel₀ hGU_q
    have h1 : (GU : ℚ) * ((16 * rA ^ 2 * (UA : ℚ) - 1) * (Urem : ℚ)) =
        (16 * rA ^ 2 * (UA : ℚ) - 1) * (UA : ℚ) := by
      have hUAQ : (UA : ℚ) = (GU : ℚ) * (Urem : ℚ) := by exact_mod_cast hGU_Ur.symm
      rw [hUAQ]; ring
    have h2 : (GU : ℚ) * (rD0 ^ 2 * (M2 : ℚ)) = rD0 ^ 2 * (UD0 : ℚ) := by
      have hUDQ : (UD0 : ℚ) = (GU : ℚ) * (M2 : ℚ) := by exact_mod_cast hGU_M2.symm
      rw [hUDQ]; ring
    rw [h1, h2, hrelD_full]
  have hleg_neg2ℓ_UAp : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ UAp →
      @legendreSym q ⟨hq⟩ (-2 * (ℓ : ℤ)) = 1 := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hdvd : (q : ℤ) ∣ (-2 * (ℓ : ℤ) - 1) :=
      dvd_trans (Int.ofNat_dvd.mpr hqd) hcong_UAp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    push_cast at hz
    have heq1 : (((-2 * (ℓ : ℤ) : ℤ) : ZMod q)) = 1 := by push_cast; linear_combination hz
    apply (legendreSym.eq_one_iff q (by rw [heq1]; exact one_ne_zero)).mpr
    exact ⟨1, by rw [heq1, mul_one]⟩
  -- Solve Right Ternary `N1 * W^2 + (-1 * N2) * Y^2 + (2 * g * P) * Z^2 = 0`:
  obtain ⟨WR, YR, ZR, hWR_ne, hZR_ne, hR⟩ := signed_right_ternary_isotropic
    hN1_odd hN2_odd hg_odd hPp hP_odd hN1_sq hN2_sq hg_sq
    hcop_N1_N2 hcop_N1_g hcop_g_N2.symm hcop_N1_P hcop_N2_P hcop_g_P
    (Or.inl rfl) (Or.inr rfl) (by intro h; exact absurd h.2 (by norm_num)) (hr8_prop P hP_mod8)
    (fun q hq hqd => by
      -- `q ∣ g`: `q ∣ UT`, `q ∣ UD0`, `¬ (q ∣ UA)`, and `c ≠ 0`!
      have hqne2 : q ≠ 2 := fun h2 => by subst h2; rcases hg_odd with ⟨k, hk⟩; omega
      have hqUT : q ∣ UT :=
        dvd_trans (dvd_trans hqd hg_UTp) ⟨G1, by rw [mul_comm, hG1_UTp]⟩
      have hqUD0 : q ∣ UD0 :=
        dvd_trans (dvd_trans hqd hg_M2) ⟨GU, by rw [mul_comm, hGU_M2]⟩
      have hnot_q_UA : ¬ (q ∣ UA) := fun hd =>
        hq.not_dvd_one (hcop_UA_g.gcd_eq_one ▸ Nat.dvd_gcd hd hqd)
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hT0_1 : rT ^ 2 * (UT : ℚ) = ((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ) := by
          rw [← hT0_eq]; dsimp [T0]; rw [hc0]; norm_num
        exact not_prime_dvd_squarefree_of_unit_frac hq hUT_sq hrT_ne hT0_1.symm rfl
          (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd))
          (fun hd => hq.not_dvd_one (Int.ofNat_dvd.mp hd)) hqUT
      let z : ℚ := rD0 * c / 4
      have hz_ne : z ≠ 0 := div_ne_zero (mul_ne_zero hrD0_ne hc_ne) (by norm_num)
      have hrelT : (UA : ℚ) * (rT ^ 2 * (UT : ℚ) - 1) = z ^ 2 * (UD0 : ℚ) := by
        rw [← hT0_eq]
        dsimp [T0, z]
        have hD : (UA : ℚ) * (16 * A - 1) = rD0 ^ 2 * (UD0 : ℚ) := by
          rw [← hD0_eq]; dsimp [D0]; ring
        calc (UA : ℚ) * (1 + (16 * A - 1) * (c / 4) ^ 2 - 1)
            = ((UA : ℚ) * (16 * A - 1)) * (c / 4) ^ 2 := by ring
          _ = (rD0 ^ 2 * (UD0 : ℚ)) * (c / 4) ^ 2 := by rw [hD]
          _ = (rD0 * c / 4) ^ 2 * (UD0 : ℚ) := by ring
      have hleg_quot := legendre_case_second_at_right_gcd hq hqne2 hUT_sq hUD0_sq
        hnot_q_UA hqUT hqUD0 hrA_ne hrT_ne hrD0_ne hz_ne hrelD_full hrelT
      -- Relate `(UT / q) * (UD0 / q)` to `(-(1 * N1) * (-1 * N2)) * G1^2 * (g / q)^2`!
      let gq : ℕ := g / q
      have hq_gq : q * gq = g := Nat.mul_div_cancel' hqd
      have hUTq_eq : UT / q = G1 * gq * N1rem := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [Nat.mul_div_cancel' hqUT]
        exact (calc q * (G1 * gq * N1rem) = G1 * ((q * gq) * N1rem) := by ring
          _ = G1 * (g * N1rem) := by rw [hq_gq]
          _ = UT := by rw [hg_N1rem, hG1_UTp]).symm
      have hUD0q_eq : UD0 / q = G1 * G2 * gq * N2 := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [Nat.mul_div_cancel' hqUD0]
        exact (calc q * (G1 * G2 * gq * N2) = (G1 * G2) * ((q * gq) * N2) := by ring
          _ = GU * (g * N2) := by rw [hG1_G2, hq_gq]
          _ = UD0 := by rw [hg_N2, hGU_M2]).symm
      have hid : (((UT / q : ℕ) : ℤ) * ((UD0 / q : ℕ) : ℤ)) =
          (-((1 : ℤ) * (N1 : ℤ)) * ((-1 : ℤ) * (N2 : ℤ))) * ((G1 : ℤ) * (gq : ℤ)) ^ 2 := by
        rw [hUTq_eq, hUD0q_eq]
        dsimp [N1]; push_cast; ring
      have : Fact q.Prime := ⟨hq⟩
      have hnot_q_gq : ¬ (q ∣ gq) := by
        rintro ⟨t, ht⟩
        exact hq.ne_one (Nat.isUnit_iff.mp (hg_sq q ⟨t, by rw [← hq_gq, ht]; ring⟩))
      have hG1gq_ne : (((G1 : ℤ) * (gq : ℤ) : ℤ) : ZMod q) ≠ 0 := by
        push_cast
        exact mul_ne_zero
          (fun hz => hnot_q_UA (dvd_trans
            (dvd_trans ((ZMod.natCast_eq_zero_iff G1 q).mp hz) hG1_GU)
            hGU_dvd_UA))
          (fun hz => hnot_q_gq ((ZMod.natCast_eq_zero_iff gq q).mp hz))
      have hsq_G1gq : @legendreSym q ⟨hq⟩ (((G1 : ℤ) * (gq : ℤ)) ^ 2) = 1 :=
        (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 (by simpa using hG1gq_ne))).mpr
          ⟨((G1 : ZMod q) * (gq : ZMod q)), by push_cast; ring⟩
      rw [hid, legendreSym.mul, hsq_G1gq, mul_one] at hleg_quot
      exact hleg_quot)
    (fun q hq hqd => by
      -- `q ∣ N1 = G2 * N1rem`: target is `legendreSym q (2 * M2 * P) = 1`!
      have hqne2 : q ≠ 2 := fun h2 => by subst h2; rcases hN1_odd with ⟨k, hk⟩; omega
      have hr : -2 * (g : ℤ) * ((-1 : ℤ) * (N2 : ℤ)) * (P : ℤ) = (2 * (M2 : ℤ)) * (P : ℤ) := by
        have hM2Z : (g : ℤ) * (N2 : ℤ) = (M2 : ℤ) := by exact_mod_cast hg_N2
        calc -2 * (g : ℤ) * ((-1 : ℤ) * (N2 : ℤ)) * (P : ℤ)
            = (2 * ((g : ℤ) * (N2 : ℤ))) * (P : ℤ) := by ring
          _ = (2 * (M2 : ℤ)) * (P : ℤ) := by rw [hM2Z]
      rw [hr]
      have : Fact q.Prime := ⟨hq⟩
      have hP_ne : (P : ZMod q) ≠ 0 := fun hz =>
        hq.not_dvd_one (hcop_N1_P.gcd_eq_one ▸
          Nat.dvd_gcd hqd ((ZMod.natCast_eq_zero_iff P q).mp hz))
      have hsq_P : @legendreSym q ⟨hq⟩ ((P : ℤ) ^ 2) = 1 :=
        (legendreSym.eq_one_iff q (by push_cast; exact pow_ne_zero 2 hP_ne)).mpr
          ⟨(P : ZMod q), by push_cast; ring⟩
      rcases hq.dvd_mul.mp hqd with hqG2 | hqN1r
      · -- `q ∣ G2 ∣ GU`: `fDir q = Urem * ℓ`, and `(Urem * ℓ) * (2 * M2) = (-2 * ℓ) * (-Urem * M2)`!
        have hqGU : q ∣ GU := dvd_trans hqG2 ⟨G1, by rw [mul_comm, hG1_G2]⟩
        have hqUA : q ∣ UA := dvd_trans hqGU hGU_dvd_UA
        have hqUAp : q ∣ UAp := dvd_trans hqGU hGU_dvd_UAp
        have hf := hP_leg q hq (dvd_trans hqUA ⟨N1out * N2, by ring⟩)
        have hfeq : fDir q = (Urem : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hqGU]
        rw [hfeq] at hf
        have hnot_Ur : ¬ (q ∣ Urem) := fun hu =>
          hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hqGU hu)
        have hnot_M2 : ¬ (q ∣ M2) := fun hm =>
          hq.not_dvd_one (hcop_GU_M2.gcd_eq_one ▸ Nat.dvd_gcd hqGU hm)
        have hleg1 := hleg_neg2ℓ_UAp q hq hqUAp
        have hleg2 := legendre_case_second_at_common_factor hq hqne2 hUA_sq hM2_sq
          hqUA hnot_Ur hnot_M2 hrA_ne hrD0_ne hrelD_red
        have hmul :
            @legendreSym q ⟨hq⟩ (((Urem : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
              @legendreSym q ⟨hq⟩ ((2 * (M2 : ℤ)) * (P : ℤ)) = 1 := by
          rw [← legendreSym.mul]
          have hid : (((Urem : ℤ) * (ℓ : ℤ)) * (P : ℤ)) * ((2 * (M2 : ℤ)) * (P : ℤ)) =
              ((-2 * (ℓ : ℤ)) * (-(Urem : ℤ) * (M2 : ℤ))) * (P : ℤ) ^ 2 := by ring
          rw [hid, legendreSym.mul, legendreSym.mul, hleg1, hleg2, hsq_P]; norm_num
        rw [hf, one_mul] at hmul; exact hmul
      · -- `q ∣ N1rem = gUrN * N1out`:
        rw [← hgUrN_eq] at hqN1r
        rcases hq.dvd_mul.mp hqN1r with hqgUr | hqN1o
        · -- `q ∣ gUrN = gcd Urem N1rem`: `q ∣ Urem`, `q ∤ GU`, `q ≠ w` (since `q ∣ UT`), so `q ∣ UAp` and `q ∤ UD0`!
          have hqUr : q ∣ Urem := dvd_trans hqgUr (Nat.gcd_dvd_left Urem N1rem)
          have hqUA : q ∣ UA := dvd_trans hqUr ⟨GU, by rw [mul_comm, hGU_Ur]⟩
          have hnot_GU : ¬ (q ∣ GU) := fun hg =>
            hq.not_dvd_one (hcop_GU_Ur.gcd_eq_one ▸ Nat.dvd_gcd hg hqUr)
          have hqUT : q ∣ UT :=
            dvd_trans (dvd_trans (dvd_trans hqgUr hgUrN_dvd) ⟨g, by rw [mul_comm, hg_N1rem]⟩)
              ⟨G1, by rw [mul_comm, hG1_UTp]⟩
          have hq_ne_w : q ≠ w := fun he => by subst he; exact hnot_w_UT hqUT
          have hqUAp : q ∣ UAp := by
            rw [← hw_UAp] at hqUA
            rcases hq.dvd_mul.mp hqUA with hqw | hqu
            · exact absurd ((Nat.dvd_prime hwp).mp hqw |>.resolve_left hq.ne_one) hq_ne_w
            · exact hqu
          have hnot_UD0 : ¬ (q ∣ UD0) := fun hud => hnot_GU (Nat.dvd_gcd hqUAp hud)
          have hf := hP_leg q hq (dvd_trans hqUA ⟨N1out * N2, by ring⟩)
          have hfeq : fDir q = -(GU : ℤ) * (ℓ : ℤ) := by dsimp [fDir]; simp [hnot_GU, hqUr]
          rw [hfeq] at hf
          have hleg1 := hleg_neg2ℓ_UAp q hq hqUAp
          have hleg2 := legendre_case_second_at_pole_factor hq hqne2 hUA_sq hUD0_sq
            hqUA hnot_UD0 hrA_ne hrD0_ne hrelD_full
          have hmul :
              @legendreSym q ⟨hq⟩ ((-(GU : ℤ) * (ℓ : ℤ)) * (P : ℤ)) *
                @legendreSym q ⟨hq⟩ ((2 * (M2 : ℤ)) * (P : ℤ)) = 1 := by
            rw [← legendreSym.mul]
            have hUDZ : (GU : ℤ) * (M2 : ℤ) = (UD0 : ℤ) := by exact_mod_cast hGU_M2
            have hid : ((-(GU : ℤ) * (ℓ : ℤ)) * (P : ℤ)) * ((2 * (M2 : ℤ)) * (P : ℤ)) =
                ((-2 * (ℓ : ℤ)) * (UD0 : ℤ)) * (P : ℤ) ^ 2 := by
              calc ((-(GU : ℤ) * (ℓ : ℤ)) * (P : ℤ)) * ((2 * (M2 : ℤ)) * (P : ℤ))
                  = ((-2 * (ℓ : ℤ)) * ((GU : ℤ) * (M2 : ℤ))) * (P : ℤ) ^ 2 := by ring
                _ = ((-2 * (ℓ : ℤ)) * (UD0 : ℤ)) * (P : ℤ) ^ 2 := by rw [hUDZ]
            rw [hid, legendreSym.mul, legendreSym.mul, hleg1, hleg2, hsq_P]; norm_num
          rw [hf, one_mul] at hmul; exact hmul
        · -- `q ∣ N1out`: `fDir q = 2 * M2` directly!
          have hnot_UA : ¬ (q ∣ UA) := fun hua =>
            hq.not_dvd_one (hcop_UA_N1out.gcd_eq_one ▸ Nat.dvd_gcd hua hqN1o)
          have hnot_GU : ¬ (q ∣ GU) := fun hg => hnot_UA (dvd_trans hg hGU_dvd_UA)
          have hnot_Ur : ¬ (q ∣ Urem) := fun hu =>
            hnot_UA (dvd_trans hu ⟨GU, by rw [mul_comm, hGU_Ur]⟩)
          have hqM : q ∣ Modd := dvd_trans hqN1o ⟨UA * N2, by ring⟩
          have hf := hP_leg q hq hqM
          have hfeq : fDir q = 2 * (M2 : ℤ) := by dsimp [fDir]; simp [hnot_GU, hnot_Ur, hqN1o]
          rwa [hfeq] at hf)
    (fun q hq hqd => by
      -- `q ∣ N2`: `fDir q = -2 * g * N1` directly!
      have hnot_UA : ¬ (q ∣ UA) := fun hua =>
        hq.not_dvd_one (hcop_UA_N2.gcd_eq_one ▸ Nat.dvd_gcd hua hqd)
      have hnot_GU : ¬ (q ∣ GU) := fun hg => hnot_UA (dvd_trans hg hGU_dvd_UA)
      have hnot_Ur : ¬ (q ∣ Urem) := fun hu =>
        hnot_UA (dvd_trans hu ⟨GU, by rw [mul_comm, hGU_Ur]⟩)
      have hnot_N1o : ¬ (q ∣ N1out) := fun hno =>
        hq.not_dvd_one (hcop_N1out_N2.gcd_eq_one ▸ Nat.dvd_gcd hno hqd)
      have hqM : q ∣ Modd := dvd_trans hqd ⟨UA * N1out, by ring⟩
      have hf := hP_leg q hq hqM
      have hfeq : fDir q = -2 * (g : ℤ) * (N1 : ℤ) := by
        dsimp [fDir]; simp [hnot_GU, hnot_Ur, hnot_N1o]
      rw [hfeq] at hf; simpa [mul_assoc] using hf)
  -- Rescale the common glue value `-2 * GU * P` to obtain `(R, S, Y)` and `(y, r, s')`!
  let w0 : ℚ := ((G2 : ℚ) * (WR : ℚ)) / ((g : ℚ) * (ZR : ℚ))
  let y0 : ℚ := (YR : ℚ) / ((g : ℚ) * (ZR : ℚ))
  have hgZR_q : ((g : ℚ) * (ZR : ℚ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg_pos))
      (Int.cast_ne_zero.mpr hZR_ne)
  have hw0_ne : w0 ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hG2_pos))
      (Int.cast_ne_zero.mpr hWR_ne)) hgZR_q
  have hRight_eq :
      (UT : ℚ) * w0 ^ 2 - (UD0 : ℚ) * y0 ^ 2 = -2 * (GU : ℚ) * (P : ℚ) := by
    dsimp [w0, y0]
    have hRQ : (N1 : ℚ) * (WR : ℚ) ^ 2 - (N2 : ℚ) * (YR : ℚ) ^ 2 =
        -(2 * (g : ℚ) * (P : ℚ)) * (ZR : ℚ) ^ 2 := by
      have hZ : (N1 : ℤ) * WR ^ 2 - (N2 : ℤ) * YR ^ 2 = -(2 * (g : ℤ) * (P : ℤ)) * ZR ^ 2 := by
        linarith
      exact_mod_cast hZ
    have hN1Q : (N1 : ℚ) = (G2 : ℚ) * (N1rem : ℚ) := Nat.cast_mul G2 N1rem
    have hUTQ : (UT : ℚ) = (G1 : ℚ) * (g : ℚ) * (N1rem : ℚ) := by
      have : G1 * g * N1rem = UT := by rw [mul_assoc, hg_N1rem, hG1_UTp]
      exact_mod_cast this.symm
    have hUDQ : (UD0 : ℚ) = (G1 : ℚ) * (G2 : ℚ) * (g : ℚ) * (N2 : ℚ) := by
      have : G1 * G2 * g * N2 = UD0 := by rw [hG1_G2, mul_assoc, hg_N2, hGU_M2]
      exact_mod_cast this.symm
    have hGUQ : (GU : ℚ) = (G1 : ℚ) * (G2 : ℚ) := by exact_mod_cast hG1_G2.symm
    have hdiff :
        (UT : ℚ) * (((G2 : ℚ) * (WR : ℚ)) / ((g : ℚ) * (ZR : ℚ))) ^ 2 -
          (UD0 : ℚ) * ((YR : ℚ) / ((g : ℚ) * (ZR : ℚ))) ^ 2 =
        ((UT : ℚ) * ((G2 : ℚ) * (WR : ℚ)) ^ 2 - (UD0 : ℚ) * (YR : ℚ) ^ 2) /
          ((g : ℚ) * (ZR : ℚ)) ^ 2 := by
      field_simp [hgZR_q]
    rw [hN1Q] at hRQ
    rw [hdiff, div_eq_iff (pow_ne_zero 2 hgZR_q), hUTQ, hUDQ, hGUQ]
    linear_combination (G1 : ℚ) * (G2 : ℚ) * (g : ℚ) * hRQ
  let scale : ℚ := rT / w0
  have hw0_scale : w0 * scale = rT := mul_div_cancel₀ rT hw0_ne
  let R : ℚ := rL * scale
  let S : ℚ := sL * scale
  let Y_D : ℚ := y0 * scale / rD0
  have hQuat : (2 * (ℓ : ℚ)) * (R ^ 2 - (UA : ℚ) * S ^ 2) = T0 - D0 * Y_D ^ 2 := by
    have hcomb := hLeft_eq.trans hRight_eq.symm
    dsimp [R, S, Y_D]
    have hrD0_cancel : (UD0 : ℚ) * (y0 * scale) ^ 2 = D0 * (y0 * scale / rD0) ^ 2 := by
      rw [hD0_eq, div_pow, mul_comm (rD0 ^ 2) (UD0 : ℚ), mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero 2 hrD0_ne)]
    calc (2 * (ℓ : ℚ)) * ((rL * scale) ^ 2 - (UA : ℚ) * (sL * scale) ^ 2)
        = ((2 * (ℓ : ℚ)) * (rL ^ 2 - (UA : ℚ) * sL ^ 2)) * scale ^ 2 := by ring
      _ = ((UT : ℚ) * w0 ^ 2 - (UD0 : ℚ) * y0 ^ 2) * scale ^ 2 := by rw [hcomb]
      _ = (UT : ℚ) * (w0 * scale) ^ 2 - (UD0 : ℚ) * (y0 * scale) ^ 2 := by ring
      _ = T0 - D0 * (y0 * scale / rD0) ^ 2 := by rw [hw0_scale, hrD0_cancel, hT0_eq]; ring
  -- Convert `(R, S, Y_D)` to `(y, r, s')`:
  -- `y := 4 * Y_D / rA`, `r := R / rB`, `s' := S / (rB * rA)`!
  refine ⟨4 * Y_D / rA, R / rB, S / (rB * rA), ?_⟩
  have hy_sq : A * (4 * Y_D / rA) ^ 2 = 16 * (UA : ℚ) * Y_D ^ 2 := by
    rw [hA_eq]; field_simp [hrA_ne]; ring
  have hrs_sq : 16 * B * ((R / rB) ^ 2 - A * (S / (rB * rA)) ^ 2) =
      -16 * ((2 * (ℓ : ℚ)) * (R ^ 2 - (UA : ℚ) * S ^ 2)) := by
    rw [hB_eq, hA_eq]; field_simp [hrA_ne, hrB_ne]
  rw [hy_sq, hrs_sq, hQuat]
  dsimp [T0, D0]
  rw [hA_eq]
  ring

/-- Helper: `@legendreSym w ⟨hwp⟩ (-1) = -1` when `w % 4 = 3` and `@legendreSym w ⟨hwp⟩ (-1) = 1`
when `w % 4 = 1`. -/
lemma legendre_neg_one_of_mod_four {w : ℕ} (hwp : w.Prime) (hwne2 : w ≠ 2) :
    (w % 4 = 3 → @legendreSym w ⟨hwp⟩ (-1) = -1) ∧
    (w % 4 = 1 → @legendreSym w ⟨hwp⟩ (-1) = 1) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hwo : Odd w := by
    rcases hwp.eq_two_or_odd with h2 | ho
    · exact absurd h2 hwne2
    · rw [Nat.odd_iff]; exact ho
  refine ⟨fun h3 => ?_, fun h1 => ?_⟩
  · rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_one hwo, ZMod.χ₄_nat_mod_four w, h3]
    rfl
  · rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_one hwo, ZMod.χ₄_nat_mod_four w, h1]
    rfl

/-- Case I (`τ = 0`, `w % 4 = 3`) quaternary solver: solves
`c^2 - A * y^2 - 16 * B * (r^2 - A * s'^2) = 16` from `B = (-2 * w * ℓ) * rB^2` and
`(UA : ℤ) ∣ (-2 * w * ℓ - 1)`. -/
theorem exists_quaternary_solution_case_first_zero {w ℓ UA : ℕ} {A rA B rB c : ℚ}
    (hwp : w.Prime) (hw3 : w % 4 = 3) (hℓp : ℓ.Prime) (hℓ_gt : UA + w < ℓ)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5)
    (hnot_w_UA : ¬ (w ∣ UA)) (hleg_w_UA : @legendreSym w ⟨hwp⟩ (UA : ℤ) = -1)
    (hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1)
    (hcong_UA : (UA : ℤ) ∣ (2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ) - 1))
    (hrA_ne : rA ≠ 0) (hA_eq : A = rA ^ 2 * (UA : ℚ))
    (hrB_ne : rB ≠ 0) (hB_eq : B = (-2 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2)
    (hc2 : IsLocalInt 2 (c / 16)) (hcw : IsLocalInt w (c / (w : ℚ) ^ 2)) :
    ∃ y r s' : ℚ, c ^ 2 - A * y ^ 2 - 16 * B * (r ^ 2 - A * s' ^ 2) = 16 := by
  have hwne2 : w ≠ 2 := by omega
  rcases hc2 with ⟨uC2, vC2, hvC2_odd, _, hc16_two⟩
  rcases hcw with ⟨uCW, vCW, hvCW_nw, _, hcw_eq⟩
  have hvC2_ne : (vC2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvC2_odd (h0 ▸ dvd_zero 2)
  have hvCW_ne : (vCW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvCW_nw (h0 ▸ dvd_zero _)
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  let T0 : ℚ := (c / 4) ^ 2 - 1
  let uT2 : ℤ := 16 * uC2 ^ 2 - vC2 ^ 2
  let vT2 : ℤ := vC2 ^ 2
  have hvT2_odd : ¬ ((2 : ℤ) ∣ vT2) := fun hd =>
    hvC2_odd ((int_prime_dvd_mul Nat.prime_two (by simpa [vT2, sq] using hd)).elim id id)
  have huT2_odd : ¬ ((2 : ℤ) ∣ uT2) := fun hd =>
    hvT2_odd (by
      have : vT2 = 2 * (8 * uC2 ^ 2) - uT2 := by dsimp [uT2, vT2]; ring
      rw [this]; exact dvd_sub (dvd_mul_right 2 _) hd)
  have hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ) := by
    have hc4 : c / 4 = (4 * (uC2 : ℚ)) / (vC2 : ℚ) := by
      have : c / 4 = 4 * (c / 16) := by ring
      rw [this, hc16_two]; ring
    dsimp [T0, uT2, vT2]; rw [hc4]; field_simp [hvC2_ne]; push_cast; ring
  have hT0_mod4 : (uT2 * vT2) % 4 = 3 := by
    have hv8 := odd_sq_mod_eight_int hvT2_odd
    have hid : uT2 * vT2 = 4 * (4 * uC2 ^ 2 * vT2) - vT2 ^ 2 := by dsimp [uT2]; ring
    rw [hid]; omega
  let uTW : ℤ := (w : ℤ) ^ 4 * uCW ^ 2 - 16 * vCW ^ 2
  let vTW : ℤ := 16 * vCW ^ 2
  have hnot_w_16 : ¬ ((w : ℤ) ∣ (16 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp
      (hwp.dvd_of_dvd_pow (show w ∣ 2 ^ 4 from Int.ofNat_dvd.mp hd))
      |>.resolve_left hwp.ne_one)
  have hvTW_nw : ¬ ((w : ℤ) ∣ vTW) := fun hd =>
    (int_prime_dvd_mul hwp hd).elim hnot_w_16 fun h2 =>
      hvCW_nw ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have huTW_nw : ¬ ((w : ℤ) ∣ uTW) := fun hd =>
    hvTW_nw (by
      have : vTW = (w : ℤ) * ((w : ℤ) ^ 3 * uCW ^ 2) - uTW := by dsimp [uTW, vTW]; ring
      rw [this]; exact dvd_sub (dvd_mul_right (w : ℤ) _) hd)
  have hT0_w : T0 = (uTW : ℚ) / (vTW : ℚ) := by
    have hc_eq : c = (w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ)) := by
      have : c = (w : ℚ) ^ 2 * (c / (w : ℚ) ^ 2) := by field_simp [hw_q]
      rw [this, hcw_eq]
    dsimp [T0, uTW, vTW]; rw [hc_eq]; field_simp [hvCW_ne]; push_cast; ring
  have hleg_w_T0 : @legendreSym w ⟨hwp⟩ (uTW * vTW) = -1 := by
    have : Fact w.Prime := ⟨hwp⟩
    have hmod : @legendreSym w ⟨hwp⟩ (uTW * vTW) = @legendreSym w ⟨hwp⟩ (-1 * vTW ^ 2) := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.mod_left'
      change _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      refine ⟨-((w : ℤ) ^ 3 * uCW ^ 2 * vTW), ?_⟩
      dsimp [uTW]; ring
    have hv_ne : (vTW : ZMod w) ≠ 0 := fun hz =>
      hvTW_nw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    have hsq : @legendreSym w ⟨hwp⟩ (vTW ^ 2) = 1 :=
      (legendreSym.eq_one_iff w (by push_cast; exact pow_ne_zero 2 hv_ne)).mpr
        ⟨(vTW : ZMod w), by push_cast; ring⟩
    rw [hmod, legendreSym.mul, (legendre_neg_one_of_mod_four hwp hwne2).1 hw3, hsq, mul_one]
  have hcong_prime : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ UA →
      @legendreSym q ⟨hq⟩ (2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ)) = 1 := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hdvd : (q : ℤ) ∣ (2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ) - 1) :=
      dvd_trans (Int.ofNat_dvd.mpr hqd) hcong_UA
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    have heq1 : (((2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ) : ℤ) : ZMod q)) = 1 := by
      push_cast at hz ⊢; linear_combination hz
    apply (legendreSym.eq_one_iff q (by rw [heq1]; exact one_ne_zero)).mpr
    exact ⟨1, by rw [heq1, mul_one]⟩
  obtain ⟨R, S, Y, hQ⟩ := exists_canonical_quaternary_gluing
    hwp hwne2 hℓp hℓ_gt (Or.inr rfl) hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA
    hcong_prime huT2_odd hvT2_odd hT0_two hT0_mod4 huTW_nw hvTW_nw hT0_w hleg_w_T0
  refine ⟨4 * Y / rA, R / rB, S / (rB * rA), ?_⟩
  have hy_sq : A * (4 * Y / rA) ^ 2 = 16 * (UA : ℚ) * Y ^ 2 := by
    rw [hA_eq]; field_simp [hrA_ne]; ring
  have hrs_sq : 16 * B * ((R / rB) ^ 2 - A * (S / (rB * rA)) ^ 2) =
      16 * ((2 * (-1 : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (R ^ 2 - (UA : ℚ) * S ^ 2)) := by
    rw [hB_eq, hA_eq]; field_simp [hrA_ne, hrB_ne]
  push_cast at hQ
  rw [hy_sq, hrs_sq, hQ]
  dsimp [T0]
  ring

/-- Case I (`τ = 2 a / (1 + 4 a^2)`, `w % 4 = 1`) quaternary solver: solves
`c^2 - A * y^2 - 16 * A * B * (r^2 - A * s'^2) = 16 * A` from `B = (-2 * w * ℓ) * rB^2`,
`(UA : ℤ) ∣ (2 * w * ℓ - 1)`, and `w`-adic unit representation of `A`. -/
theorem exists_quaternary_solution_case_first_param {w ℓ UA : ℕ} {A rA B rB c : ℚ}
    {uAW vAW : ℤ}
    (hwp : w.Prime) (hw1 : w % 4 = 1) (hℓp : ℓ.Prime) (hℓ_gt : UA + w < ℓ)
    (hUA_pos : 0 < UA) (hUA_sq : Squarefree UA) (hUA8 : UA % 8 = 5)
    (hnot_w_UA : ¬ (w ∣ UA)) (hleg_w_UA : @legendreSym w ⟨hwp⟩ (UA : ℤ) = -1)
    (hleg_ℓ_UA : @legendreSym ℓ ⟨hℓp⟩ (UA : ℤ) = 1)
    (hcong_UA : (UA : ℤ) ∣ (2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ) - 1))
    (hrA_ne : rA ≠ 0) (hA_eq : A = rA ^ 2 * (UA : ℚ))
    (hA_dyadic : IsDyadicFiveModEight A)
    (huAW : ¬ ((w : ℤ) ∣ uAW)) (hvAW : ¬ ((w : ℤ) ∣ vAW)) (hvAW_ne : vAW ≠ 0)
    (hA_w : A = (uAW : ℚ) / (vAW : ℚ))
    (hrB_ne : rB ≠ 0) (hB_eq : B = (-2 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2)
    (hc2 : IsLocalInt 2 (c / 16)) (hcw : IsLocalInt w (c / (w : ℚ) ^ 2)) :
    ∃ y r s' : ℚ,
      c ^ 2 - A * y ^ 2 - 16 * A * B * (r ^ 2 - A * s' ^ 2) = 16 * A := by
  have hwne2 : w ≠ 2 := by omega
  rcases hA_dyadic with ⟨_, u2_raw, vA2, hvA2_odd, hvA2_ne_z, hA_two⟩
  let uA2 : ℤ := 5 * vA2 + 8 * u2_raw
  have huA2_odd : ¬ ((2 : ℤ) ∣ uA2) := by
    intro hdvd; apply hvA2_odd
    have hm := Int.emod_eq_zero_of_dvd hdvd; dsimp [uA2] at hm; omega
  have hnot_2_UA : ¬ (2 ∣ UA) := by omega
  obtain ⟨hrA_num2, hrA_den2⟩ := unit_at_prime_of_sq_mul_unit_frac Nat.prime_two
    hnot_2_UA huA2_odd hvA2_odd hvA2_ne_z (hA_eq.symm.trans hA_two)
  obtain ⟨hrA_numW, hrA_denW⟩ := unit_at_prime_of_sq_mul_unit_frac hwp
    hnot_w_UA huAW hvAW hvAW_ne (hA_eq.symm.trans hA_w)
  rcases hc2 with ⟨uC2, vC2, hvC2_odd, _, hc16_two⟩
  rcases hcw with ⟨uCW, vCW, hvCW_nw, _, hcw_eq⟩
  have hvC2_ne : (vC2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvC2_odd (h0 ▸ dvd_zero 2)
  have hvCW_ne : (vCW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvCW_nw (h0 ▸ dvd_zero _)
  have hrA_num_ne : (rA.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hrA_num2 (h0 ▸ dvd_zero 2)
  have hrA_den_ne : (rA.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rA.den_nz
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  let T0 : ℚ := (c / (4 * rA)) ^ 2 - (UA : ℚ)
  let uT2 : ℤ := 16 * (uC2 * (rA.den : ℤ)) ^ 2 - (UA : ℤ) * (vC2 * rA.num) ^ 2
  let vT2 : ℤ := (vC2 * rA.num) ^ 2
  have hvT2_odd : ¬ ((2 : ℤ) ∣ vT2) := fun hd =>
    (int_prime_dvd_mul Nat.prime_two
      ((int_prime_dvd_mul Nat.prime_two (by simpa [vT2, sq] using hd)).elim id id)).elim
      hvC2_odd hrA_num2
  have huT2_odd : ¬ ((2 : ℤ) ∣ uT2) := fun hd => by
    have hUA_vT2 : (2 : ℤ) ∣ ((UA : ℤ) * vT2) := by
      have hid : (UA : ℤ) * vT2 = 2 * (8 * (uC2 * (rA.den : ℤ)) ^ 2) - uT2 := by
        dsimp [uT2, vT2]; ring
      rw [hid]; exact dvd_sub (dvd_mul_right 2 _) hd
    rcases int_prime_dvd_mul Nat.prime_two hUA_vT2 with h1 | h2
    · exact hnot_2_UA (Int.ofNat_dvd.mp h1)
    · exact hvT2_odd h2
  have hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ) := by
    have hc4 : c / 4 = (4 * (uC2 : ℚ)) / (vC2 : ℚ) := by
      have : c / 4 = 4 * (c / 16) := by ring
      rw [this, hc16_two]; ring
    have hvT2_q : (vT2 : ℚ) ≠ 0 := by
      dsimp [vT2]; push_cast; exact pow_ne_zero 2 (mul_ne_zero hvC2_ne hrA_num_ne)
    rw [eq_div_iff hvT2_q]
    have hc4rA : (c / (4 * rA)) ^ 2 * ((vC2 : ℚ) * (rA.num : ℚ)) ^ 2 =
        16 * ((uC2 : ℚ) * (rA.den : ℚ)) ^ 2 := by
      have h1 : (c / (4 * rA)) = (c / 4) / rA := by ring
      have hrA_ne_loc : rA ≠ 0 := hrA_ne
      rw [h1, hc4]
      have h2 : (((4 * (uC2 : ℚ)) / (vC2 : ℚ)) / rA) ^ 2 *
          ((vC2 : ℚ) ^ 2 * ((rA.den : ℚ) ^ 2 * rA ^ 2)) =
          16 * ((uC2 : ℚ) * (rA.den : ℚ)) ^ 2 := by
        field_simp [hvC2_ne, hrA_ne_loc]; ring
      rw [rat_den_sq_mul_sq rA] at h2
      calc (((4 * (uC2 : ℚ)) / (vC2 : ℚ)) / rA) ^ 2 * ((vC2 : ℚ) * (rA.num : ℚ)) ^ 2
          = (((4 * (uC2 : ℚ)) / (vC2 : ℚ)) / rA) ^ 2 *
              ((vC2 : ℚ) ^ 2 * (rA.num : ℚ) ^ 2) := by ring
        _ = 16 * ((uC2 : ℚ) * (rA.den : ℚ)) ^ 2 := h2
    dsimp [T0, uT2, vT2]
    push_cast
    rw [sub_mul, hc4rA]
  have hT0_mod4 : (uT2 * vT2) % 4 = 3 := by
    have hv8 := odd_sq_mod_eight_int hvT2_odd
    have hUA4 : (UA : ℤ) % 4 = 1 := by omega
    have hid : uT2 * vT2 = 4 * (4 * (uC2 * (rA.den : ℤ)) ^ 2 * vT2) - (UA : ℤ) * vT2 ^ 2 := by
      dsimp [uT2]; ring
    have hv4 : vT2 ^ 2 % 4 = 1 := by omega
    have hprod4 : ((UA : ℤ) * vT2 ^ 2) % 4 = 1 := by rw [Int.mul_emod, hUA4, hv4]; norm_num
    rw [hid]; omega
  let uTW : ℤ := (w : ℤ) ^ 4 * (uCW * (rA.den : ℤ)) ^ 2 - (UA : ℤ) * (4 * vCW * rA.num) ^ 2
  let vTW : ℤ := (4 * vCW * rA.num) ^ 2
  have hnot_w_4 : ¬ ((w : ℤ) ∣ (4 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp (hwp.dvd_of_dvd_pow (show w ∣ 2 ^ 2 from Int.ofNat_dvd.mp hd))
      |>.resolve_left hwp.ne_one)
  have hvTW_nw : ¬ ((w : ℤ) ∣ vTW) := fun hd => by
    have h1 := (int_prime_dvd_mul hwp (by simpa [vTW, sq] using hd)).elim id id
    rcases int_prime_dvd_mul hwp h1 with h4v | hn
    · exact (int_prime_dvd_mul hwp h4v).elim hnot_w_4 hvCW_nw
    · exact hrA_numW hn
  have huTW_nw : ¬ ((w : ℤ) ∣ uTW) := fun hd => by
    have hUA_v : (w : ℤ) ∣ ((UA : ℤ) * vTW) := by
      have hid : (UA : ℤ) * vTW = (w : ℤ) * ((w : ℤ) ^ 3 * (uCW * (rA.den : ℤ)) ^ 2) - uTW := by
        dsimp [uTW, vTW]; ring
      rw [hid]; exact dvd_sub (dvd_mul_right (w : ℤ) _) hd
    exact (int_prime_dvd_mul hwp hUA_v).elim (fun h => hnot_w_UA (Int.ofNat_dvd.mp h)) hvTW_nw
  have hT0_w : T0 = (uTW : ℚ) / (vTW : ℚ) := by
    have hc_eq : c = (w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ)) := by
      have : c = (w : ℚ) ^ 2 * (c / (w : ℚ) ^ 2) := by field_simp [hw_q]
      rw [this, hcw_eq]
    have hvTW_q : (vTW : ℚ) ≠ 0 := by
      dsimp [vTW]; push_cast
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hvCW_ne) hrA_num_ne)
    rw [eq_div_iff hvTW_q]
    have hc4rA : (c / (4 * rA)) ^ 2 * (4 * (vCW : ℚ) * (rA.num : ℚ)) ^ 2 =
        (w : ℚ) ^ 4 * ((uCW : ℚ) * (rA.den : ℚ)) ^ 2 := by
      rw [hc_eq]
      have h2 : (((w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ))) / (4 * rA)) ^ 2 *
          (16 * (vCW : ℚ) ^ 2 * ((rA.den : ℚ) ^ 2 * rA ^ 2)) =
          (w : ℚ) ^ 4 * ((uCW : ℚ) * (rA.den : ℚ)) ^ 2 := by
        field_simp [hvCW_ne, hrA_ne]; ring
      rw [rat_den_sq_mul_sq rA] at h2
      calc (((w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ))) / (4 * rA)) ^ 2 *
              (4 * (vCW : ℚ) * (rA.num : ℚ)) ^ 2
          = (((w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ))) / (4 * rA)) ^ 2 *
              (16 * (vCW : ℚ) ^ 2 * (rA.num : ℚ) ^ 2) := by ring
        _ = (w : ℚ) ^ 4 * ((uCW : ℚ) * (rA.den : ℚ)) ^ 2 := h2
    dsimp [T0, uTW, vTW]
    push_cast
    rw [sub_mul, hc4rA]
  have hleg_w_T0 : @legendreSym w ⟨hwp⟩ (uTW * vTW) = -1 := by
    have : Fact w.Prime := ⟨hwp⟩
    have hmod : @legendreSym w ⟨hwp⟩ (uTW * vTW) =
        @legendreSym w ⟨hwp⟩ ((-1 : ℤ) * (UA : ℤ) * vTW ^ 2) := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.mod_left'
      change _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      refine ⟨-((w : ℤ) ^ 3 * (uCW * (rA.den : ℤ)) ^ 2 * vTW), ?_⟩
      dsimp [uTW]; ring
    have hv_ne : (vTW : ZMod w) ≠ 0 := fun hz =>
      hvTW_nw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    have hsq : @legendreSym w ⟨hwp⟩ (vTW ^ 2) = 1 :=
      (legendreSym.eq_one_iff w (by push_cast; exact pow_ne_zero 2 hv_ne)).mpr
        ⟨(vTW : ZMod w), by push_cast; ring⟩
    rw [hmod, legendreSym.mul, legendreSym.mul,
      (legendre_neg_one_of_mod_four hwp hwne2).2 hw1, hleg_w_UA, hsq]
    norm_num
  have hcong_prime : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ UA →
      @legendreSym q ⟨hq⟩ (2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ)) = 1 := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hdvd : (q : ℤ) ∣ (2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ) - 1) :=
      dvd_trans (Int.ofNat_dvd.mpr hqd) hcong_UA
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    have heq1 : (((2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ) : ℤ) : ZMod q)) = 1 := by
      push_cast at hz ⊢; linear_combination hz
    apply (legendreSym.eq_one_iff q (by rw [heq1]; exact one_ne_zero)).mpr
    exact ⟨1, by rw [heq1, mul_one]⟩
  obtain ⟨R, S, Y, hQ⟩ := exists_canonical_quaternary_gluing
    hwp hwne2 hℓp hℓ_gt (Or.inl rfl) hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA
    hcong_prime huT2_odd hvT2_odd hT0_two hT0_mod4 huTW_nw hvTW_nw hT0_w hleg_w_T0
  have hUA_ne_q : (UA : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hUA_pos)
  refine ⟨4 * Y, S / rB, R / (rB * rA * (UA : ℚ)), ?_⟩
  have hy_sq : A * (4 * Y) ^ 2 = 16 * rA ^ 2 * (UA : ℚ) * Y ^ 2 := by
    rw [hA_eq]; ring
  have hrs_sq : 16 * A * B * ((S / rB) ^ 2 - A * (R / (rB * rA * (UA : ℚ))) ^ 2) =
      16 * rA ^ 2 * ((2 * (1 : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (R ^ 2 - (UA : ℚ) * S ^ 2)) := by
    rw [hB_eq, hA_eq]; field_simp [hrA_ne, hrB_ne, hUA_ne_q]; ring
  have hc_sq : 16 * rA ^ 2 * (c / (4 * rA)) ^ 2 = c ^ 2 := by
    field_simp [hrA_ne]; ring
  push_cast at hQ
  rw [hy_sq, hrs_sq, hQ]
  dsimp [T0]
  rw [hA_eq]
  linear_combination -hc_sq

/-- Case IV (`τ = 0`, `w % 4 = 3`, `A = 5`) quaternary solver: solves
`c^2 - 5 * y^2 - 16 * B * (r^2 - 5 * s'^2) = 16` from `B = (-10 * w * ℓ) * rB^2` and
`(5 : ℤ) ∣ (2 * w * ℓ - 1)`. -/
theorem exists_quaternary_solution_case_fourth_zero {w ℓ : ℕ} {B rB c : ℚ}
    (hwp : w.Prime) (hwgt5 : 5 < w) (hw3 : w % 4 = 3) (hℓp : ℓ.Prime) (hℓ_gt : 5 + w < ℓ)
    (hleg_w_5 : @legendreSym w ⟨hwp⟩ 5 = -1)
    (hleg_ℓ_5 : @legendreSym ℓ ⟨hℓp⟩ 5 = 1)
    (hcong_5 : (5 : ℤ) ∣ (2 * (w : ℤ) * (ℓ : ℤ) - 1))
    (hrB_ne : rB ≠ 0) (hB_eq : B = (-10 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2)
    (hc2 : IsLocalInt 2 (c / 16)) (hcw : IsLocalInt w (c / (w : ℚ) ^ 2)) :
    ∃ y r s' : ℚ, c ^ 2 - 5 * y ^ 2 - 16 * B * (r ^ 2 - 5 * s' ^ 2) = 16 := by
  have hwne2 : w ≠ 2 := by omega
  have hnot_w_5 : ¬ (w ∣ 5) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have h5_sq : Squarefree 5 := (prime_squarefree (by decide))
  rcases hc2 with ⟨uC2, vC2, hvC2_odd, _, hc16_two⟩
  rcases hcw with ⟨uCW, vCW, hvCW_nw, _, hcw_eq⟩
  have hvC2_ne : (vC2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvC2_odd (h0 ▸ dvd_zero 2)
  have hvCW_ne : (vCW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvCW_nw (h0 ▸ dvd_zero _)
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  let T0 : ℚ := (c / 4) ^ 2 - 1
  let uT2 : ℤ := 16 * uC2 ^ 2 - vC2 ^ 2
  let vT2 : ℤ := vC2 ^ 2
  have hvT2_odd : ¬ ((2 : ℤ) ∣ vT2) := fun hd =>
    hvC2_odd ((int_prime_dvd_mul Nat.prime_two (by simpa [vT2, sq] using hd)).elim id id)
  have huT2_odd : ¬ ((2 : ℤ) ∣ uT2) := fun hd =>
    hvT2_odd (by
      have : vT2 = 2 * (8 * uC2 ^ 2) - uT2 := by dsimp [uT2, vT2]; ring
      rw [this]; exact dvd_sub (dvd_mul_right 2 _) hd)
  have hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ) := by
    have hc4 : c / 4 = (4 * (uC2 : ℚ)) / (vC2 : ℚ) := by
      have : c / 4 = 4 * (c / 16) := by ring
      rw [this, hc16_two]; ring
    dsimp [T0, uT2, vT2]; rw [hc4]; field_simp [hvC2_ne]; push_cast; ring
  have hT0_mod4 : (uT2 * vT2) % 4 = 3 := by
    have hv8 := odd_sq_mod_eight_int hvT2_odd
    have hid : uT2 * vT2 = 4 * (4 * uC2 ^ 2 * vT2) - vT2 ^ 2 := by dsimp [uT2]; ring
    rw [hid]; omega
  let uTW : ℤ := (w : ℤ) ^ 4 * uCW ^ 2 - 16 * vCW ^ 2
  let vTW : ℤ := 16 * vCW ^ 2
  have hnot_w_16 : ¬ ((w : ℤ) ∣ (16 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp
      (hwp.dvd_of_dvd_pow (show w ∣ 2 ^ 4 from Int.ofNat_dvd.mp hd))
      |>.resolve_left hwp.ne_one)
  have hvTW_nw : ¬ ((w : ℤ) ∣ vTW) := fun hd =>
    (int_prime_dvd_mul hwp hd).elim hnot_w_16 fun h2 =>
      hvCW_nw ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have huTW_nw : ¬ ((w : ℤ) ∣ uTW) := fun hd =>
    hvTW_nw (by
      have : vTW = (w : ℤ) * ((w : ℤ) ^ 3 * uCW ^ 2) - uTW := by dsimp [uTW, vTW]; ring
      rw [this]; exact dvd_sub (dvd_mul_right (w : ℤ) _) hd)
  have hT0_w : T0 = (uTW : ℚ) / (vTW : ℚ) := by
    have hc_eq : c = (w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ)) := by
      have : c = (w : ℚ) ^ 2 * (c / (w : ℚ) ^ 2) := by field_simp [hw_q]
      rw [this, hcw_eq]
    dsimp [T0, uTW, vTW]; rw [hc_eq]; field_simp [hvCW_ne]; push_cast; ring
  have hleg_w_T0 : @legendreSym w ⟨hwp⟩ (uTW * vTW) = -1 := by
    have : Fact w.Prime := ⟨hwp⟩
    have hmod : @legendreSym w ⟨hwp⟩ (uTW * vTW) = @legendreSym w ⟨hwp⟩ (-1 * vTW ^ 2) := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.mod_left'
      change _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      refine ⟨-((w : ℤ) ^ 3 * uCW ^ 2 * vTW), ?_⟩
      dsimp [uTW]; ring
    have hv_ne : (vTW : ZMod w) ≠ 0 := fun hz =>
      hvTW_nw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    have hsq : @legendreSym w ⟨hwp⟩ (vTW ^ 2) = 1 :=
      (legendreSym.eq_one_iff w (by push_cast; exact pow_ne_zero 2 hv_ne)).mpr
        ⟨(vTW : ZMod w), by push_cast; ring⟩
    rw [hmod, legendreSym.mul, (legendre_neg_one_of_mod_four hwp hwne2).1 hw3, hsq, mul_one]
  have hcong_prime : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ 5 →
      @legendreSym q ⟨hq⟩ (2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ)) = 1 := by
    intro q hq hqd
    have : Fact q.Prime := ⟨hq⟩
    have hdvd : (q : ℤ) ∣ (2 * (w : ℤ) * (ℓ : ℤ) - 1) :=
      dvd_trans (Int.ofNat_dvd.mpr hqd) hcong_5
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
    have heq1 : (((2 * (1 : ℤ) * (w : ℤ) * (ℓ : ℤ) : ℤ) : ZMod q)) = 1 := by
      push_cast at hz ⊢; linear_combination hz
    apply (legendreSym.eq_one_iff q (by rw [heq1]; exact one_ne_zero)).mpr
    exact ⟨1, by rw [heq1, mul_one]⟩
  obtain ⟨R, S, Y, hQ⟩ := exists_canonical_quaternary_gluing
    hwp hwne2 hℓp hℓ_gt (Or.inl rfl) (by omega) h5_sq (by norm_num)
    hnot_w_5 hleg_w_5 hleg_ℓ_5 hcong_prime huT2_odd hvT2_odd hT0_two hT0_mod4
    huTW_nw hvTW_nw hT0_w hleg_w_T0
  refine ⟨4 * Y, S / rB, R / (5 * rB), ?_⟩
  have hrs_sq : 16 * B * ((S / rB) ^ 2 - 5 * (R / (5 * rB)) ^ 2) =
      16 * ((2 * (1 : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (R ^ 2 - 5 * S ^ 2)) := by
    rw [hB_eq]; field_simp [hrB_ne]; ring
  push_cast at hQ
  rw [hrs_sq, hQ]
  dsimp [T0]
  ring

/-- Case IV (`τ = 2 / 5`, `a = 1`, `w % 4 = 1`, `A = 5 = 1 + 4 * 1^2`) quaternary solver: solves
`c^2 - (1 + 4 * 1^2) * y^2 - 16 * (1 + 4 * 1^2) * B * (r^2 - (1 + 4 * 1^2) * s'^2) = 16 * (1 + 4 * 1^2)`
from `B = (-10 * w * ℓ) * rB^2` and `(5 : ℤ) ∣ (2 * w * ℓ - 1)`. -/
theorem exists_quaternary_solution_case_fourth_param {w ℓ : ℕ} {B rB c : ℚ}
    (hwp : w.Prime) (hwgt5 : 5 < w) (hw1 : w % 4 = 1) (hℓp : ℓ.Prime) (hℓ_gt : 5 + w < ℓ)
    (hleg_w_5 : @legendreSym w ⟨hwp⟩ 5 = -1)
    (hleg_ℓ_5 : @legendreSym ℓ ⟨hℓp⟩ 5 = 1)
    (hcong_5 : (5 : ℤ) ∣ (2 * (w : ℤ) * (ℓ : ℤ) - 1))
    (hrB_ne : rB ≠ 0) (hB_eq : B = (-10 * (w : ℚ) * (ℓ : ℚ)) * rB ^ 2)
    (hc2 : IsLocalInt 2 (c / 16)) (hcw : IsLocalInt w (c / (w : ℚ) ^ 2)) :
    ∃ y r s' : ℚ,
      c ^ 2 - (1 + 4 * (1 : ℚ) ^ 2) * y ^ 2 -
        16 * (1 + 4 * (1 : ℚ) ^ 2) * B * (r ^ 2 - (1 + 4 * (1 : ℚ) ^ 2) * s' ^ 2) =
          16 * (1 + 4 * (1 : ℚ) ^ 2) := by
  have hwne2 : w ≠ 2 := by omega
  have hnot_w_5 : ¬ (w ∣ 5) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
  have h5_sq : Squarefree 5 := (prime_squarefree (by decide))
  rcases hc2 with ⟨uC2, vC2, hvC2_odd, _, hc16_two⟩
  rcases hcw with ⟨uCW, vCW, hvCW_nw, _, hcw_eq⟩
  have hvC2_ne : (vC2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvC2_odd (h0 ▸ dvd_zero 2)
  have hvCW_ne : (vCW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hvCW_nw (h0 ▸ dvd_zero _)
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  let T0 : ℚ := (c / 4) ^ 2 - 5
  let uT2 : ℤ := 16 * uC2 ^ 2 - 5 * vC2 ^ 2
  let vT2 : ℤ := vC2 ^ 2
  have hvT2_odd : ¬ ((2 : ℤ) ∣ vT2) := fun hd =>
    hvC2_odd ((int_prime_dvd_mul Nat.prime_two (by simpa [vT2, sq] using hd)).elim id id)
  have huT2_odd : ¬ ((2 : ℤ) ∣ uT2) := fun hd => by
    have h5v : (2 : ℤ) ∣ (5 * vT2) := by
      have hid : 5 * vT2 = 2 * (8 * uC2 ^ 2) - uT2 := by dsimp [uT2, vT2]; ring
      rw [hid]; exact dvd_sub (dvd_mul_right 2 _) hd
    exact (int_prime_dvd_mul Nat.prime_two h5v).elim (by norm_num) hvT2_odd
  have hT0_two : T0 = (uT2 : ℚ) / (vT2 : ℚ) := by
    have hc4 : c / 4 = (4 * (uC2 : ℚ)) / (vC2 : ℚ) := by
      have : c / 4 = 4 * (c / 16) := by ring
      rw [this, hc16_two]; ring
    dsimp [T0, uT2, vT2]; rw [hc4]; field_simp [hvC2_ne]; push_cast; ring
  have hT0_mod4 : (uT2 * vT2) % 4 = 3 := by
    have hv8 := odd_sq_mod_eight_int hvT2_odd
    have hid : uT2 * vT2 = 4 * (4 * uC2 ^ 2 * vT2 - vT2 ^ 2) - vT2 ^ 2 := by dsimp [uT2]; ring
    rw [hid]; omega
  let uTW : ℤ := (w : ℤ) ^ 4 * uCW ^ 2 - 80 * vCW ^ 2
  let vTW : ℤ := 16 * vCW ^ 2
  have hnot_w_16 : ¬ ((w : ℤ) ∣ (16 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp
      (hwp.dvd_of_dvd_pow (show w ∣ 2 ^ 4 from Int.ofNat_dvd.mp hd))
      |>.resolve_left hwp.ne_one)
  have hnot_w_5Z : ¬ ((w : ℤ) ∣ (5 : ℤ)) := fun hd => hnot_w_5 (Int.ofNat_dvd.mp hd)
  have hvTW_nw : ¬ ((w : ℤ) ∣ vTW) := fun hd =>
    (int_prime_dvd_mul hwp hd).elim hnot_w_16 fun h2 =>
      hvCW_nw ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
  have huTW_nw : ¬ ((w : ℤ) ∣ uTW) := fun hd => by
    have h5v : (w : ℤ) ∣ (5 * vTW) := by
      have hid : 5 * vTW = (w : ℤ) * ((w : ℤ) ^ 3 * uCW ^ 2) - uTW := by dsimp [uTW, vTW]; ring
      rw [hid]; exact dvd_sub (dvd_mul_right (w : ℤ) _) hd
    exact (int_prime_dvd_mul hwp h5v).elim hnot_w_5Z hvTW_nw
  have hT0_w : T0 = (uTW : ℚ) / (vTW : ℚ) := by
    have hc_eq : c = (w : ℚ) ^ 2 * ((uCW : ℚ) / (vCW : ℚ)) := by
      have : c = (w : ℚ) ^ 2 * (c / (w : ℚ) ^ 2) := by field_simp [hw_q]
      rw [this, hcw_eq]
    dsimp [T0, uTW, vTW]; rw [hc_eq]; field_simp [hvCW_ne]; push_cast; ring
  have hleg_w_T0 : @legendreSym w ⟨hwp⟩ (uTW * vTW) = -1 := by
    have : Fact w.Prime := ⟨hwp⟩
    have hmod : @legendreSym w ⟨hwp⟩ (uTW * vTW) =
        @legendreSym w ⟨hwp⟩ ((-1 : ℤ) * (5 : ℤ) * vTW ^ 2) := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.mod_left'
      change _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      refine ⟨-((w : ℤ) ^ 3 * uCW ^ 2 * vTW), ?_⟩
      dsimp [uTW, vTW]; ring
    have hv_ne : (vTW : ZMod w) ≠ 0 := fun hz =>
      hvTW_nw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp hz)
    have hsq : @legendreSym w ⟨hwp⟩ (vTW ^ 2) = 1 :=
      (legendreSym.eq_one_iff w (by push_cast; exact pow_ne_zero 2 hv_ne)).mpr
        ⟨(vTW : ZMod w), by push_cast; ring⟩
    rw [hmod, legendreSym.mul, legendreSym.mul,
      (legendre_neg_one_of_mod_four hwp hwne2).2 hw1, hleg_w_5, hsq]
    norm_num
  have hcong_prime : ∀ q : ℕ, ∀ (hq : q.Prime), q ∣ 5 →
      @legendreSym q ⟨hq⟩ (2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ)) = 1 := by
    intro q hq hqd
    have hqe : q = 5 := (Nat.dvd_prime (by decide)).mp hqd |>.resolve_left hq.ne_one
    subst q
    have hmod5 : @legendreSym 5 ⟨hq⟩ (2 * (-1 : ℤ) * (w : ℤ) * (ℓ : ℤ)) =
        @legendreSym 5 ⟨hq⟩ (-1) := by
      rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.legendreSym.to_jacobiSym]
      apply jacobiSym.mod_left'
      change _ ≡ _ [ZMOD _]
      rw [Int.modEq_iff_dvd]
      rcases hcong_5 with ⟨k5, hk5⟩
      refine ⟨k5, ?_⟩
      push_cast; linarith
    rw [hmod5]
    exact (legendre_neg_one_of_mod_four hq (by decide)).2 (by decide)
  obtain ⟨R, S, Y, hQ⟩ := exists_canonical_quaternary_gluing
    hwp hwne2 hℓp hℓ_gt (Or.inr rfl) (by omega) h5_sq (by norm_num)
    hnot_w_5 hleg_w_5 hleg_ℓ_5 hcong_prime huT2_odd hvT2_odd hT0_two hT0_mod4
    huTW_nw hvTW_nw hT0_w hleg_w_T0
  refine ⟨4 * Y, R / (5 * rB), S / (5 * rB), ?_⟩
  have hrs_sq : 16 * (1 + 4 * (1 : ℚ) ^ 2) * B *
      ((R / (5 * rB)) ^ 2 - (1 + 4 * (1 : ℚ) ^ 2) * (S / (5 * rB)) ^ 2) =
      16 * ((2 * (-1 : ℚ) * (w : ℚ) * (ℓ : ℚ)) * (R ^ 2 - 5 * S ^ 2)) := by
    rw [hB_eq]; field_simp [hrB_ne]; ring
  push_cast at hQ
  rw [hrs_sq, hQ]
  dsimp [T0]
  ring

end TruthMines.UniversalDiophantineRationals
