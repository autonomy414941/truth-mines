import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TruthMines.ErdosStrausEgyptianFractions.PrimeReductionAndMordellClasses

/-!
# Quadratic-Residue Reciprocity Obstructions and Finite Covering-System Impossibility for Erdős–Straus

Why do all `6` surviving residue classes modulo `840` (`{1, 121, 169, 289, 361, 529}`) consist
exclusively of perfect squares (`1^2, 11^2, 13^2, 17^2, 19^2, 23^2`), and why has every attempt to
solve the Erdős–Straus conjecture via a finite covering system of parametric modular identities
failed (Mordell 1967; A. Schinzel, 1970s; C. Elsholtz and T. Tao, *Forum of Mathematics, Pi* 1
(2013), e3, Proposition 1.6 / Section 2)?

This module gives a unified pure-kernel proof via Jacobi-symbol quadratic reciprocity:

1. **Master Jacobi Reciprocity Obstruction (`jacobiSym_neg_eq_neg_one_of_mul_sq_add_one`)**:
   Whenever `D * s^2 + 1 = 4 * M * K` in positive integers `M, K ≥ 1`, necessarily `D % 4 = 3` and
   `jacobiSym (-K) D = -1`.
2. **Universal Type-I Square Obstruction (`not_typeOne_dvd_of_sq`)**:
   For **every** `A, B ≥ 1` and **every** `s : ℕ` (with no coprimality assumption),
   `¬ (4 * A * B ∣ s^2 + A + B)`. No Type-I identity ever covers any perfect square.
3. **Universal Type-II Coprime-Square Obstruction (`not_typeTwo_dvd_of_coprime_sq`)**:
   For **every** `A, B, C ≥ 1` and **every** `s : ℕ` with `Nat.Coprime s A`,
   `¬ (4 * A * B * C ∣ (B + C) * s^2 + A)`. In particular (`s = 1`), no Type-II identity ever
   covers `1` or any square `(k * M + 1)^2` when `A ∣ M`.
4. **Finite Covering-System Impossibility Across Every Mordell Mod-`840` Class
   (`no_finite_typeOne_typeTwo_covering_system`,
   `infinite_uncovered_squares_in_each_mordell_class`)**:
   For **any** finite family `L₁` of Type-I parameters `(A, B)` and **any** finite family `L₂` of
   Type-II parameters `(A, B, C)` of arbitrarily large moduli, and for **each** of Mordell's six
   roots `u ∈ {1, 11, 13, 17, 19, 23}` (`u^2 ∈ {1, 121, 169, 289, 361, 529} mod 840`), there are
   infinitely many integers `n ≥ 2` with `n % 840 = u^2` on which **every** Type-I identity in `L₁`
   and **every** Type-II identity in `L₂` simultaneously fails.
-/

set_option autoImplicit false

namespace TruthMines.ErdosStrausEgyptianFractions

/-! ## Section 1: Master Jacobi Reciprocity Lemma on `D · s^2 + 1 = 4 M K` -/

/-- **Master Jacobi Reciprocity Obstruction**:
Whenever `D * s^2 + 1 = 4 * M * K` with `M ≥ 1` and `K ≥ 1`, `D ≡ 3 (mod 4)` and the Jacobi symbol
`jacobiSym (-K) D` equals `-1`. -/
theorem jacobiSym_neg_eq_neg_one_of_mul_sq_add_one {D s M K : ℕ}
    (hK : 1 ≤ K) (heq : D * s ^ 2 + 1 = 4 * M * K) :
    jacobiSym (-(K : ℤ)) D = -1 := by
  have hrhs4 : (D * s ^ 2 + 1) % 4 = 0 := by
    rw [heq]
    have : 4 * M * K = 4 * (M * K) := by ring
    rw [this]; omega
  have hs_odd : s % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with hs0 | hs1
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero hs0 with ⟨t, rfl⟩
      have hrew : D * (2 * t) ^ 2 + 1 = 1 + 4 * (D * t ^ 2) := by ring
      rw [hrew] at hrhs4
      omega
    · exact hs1
  have hs_sq8 : (s ^ 2) % 8 = 1 := by
    set r := s % 8
    have hr : r < 8 := Nat.mod_lt _ (by decide)
    have hr_odd : r % 2 = 1 := by omega
    have hpow : (s ^ 2) % 8 = (r ^ 2) % 8 := Nat.pow_mod s 2 8
    rw [hpow]
    interval_cases r <;> first | decide | omega
  have hs_sq4 : (s ^ 2) % 4 = 1 := by omega
  have hD_mod4 : D % 4 = 3 := by
    have h2 : (D * s ^ 2) % 4 = ((D % 4) * ((s ^ 2) % 4)) % 4 := Nat.mul_mod D (s ^ 2) 4
    rw [hs_sq4, Nat.mul_one, Nat.mod_mod] at h2
    omega
  have hD_odd_mod : D % 2 = 1 := by omega
  have hD_odd : Odd D := Nat.odd_iff.mpr hD_odd_mod
  rcases Nat.exists_eq_pow_mul_and_not_dvd (by omega : K ≠ 0) 2 (by decide) with
    ⟨e, K', hK'_not2, hK_eq⟩
  have hK'_odd_mod : K' % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one K' with h0 | h1
    · exact False.elim (hK'_not2 (Nat.dvd_of_mod_eq_zero h0))
    · exact h1
  have hJ_two_pow : jacobiSym (2 : ℤ) D ^ e = 1 := by
    rcases e with _ | e'
    · simp
    · have hD_mod8 : D % 8 = 7 := by
        have hK_even : 2 ∣ K := ⟨2 ^ e' * K', by rw [hK_eq, pow_succ']; ring⟩
        rcases hK_even with ⟨u, hu⟩
        have h8 : (D * s ^ 2 + 1) % 8 = 0 := by
          rw [heq, hu]
          have : 4 * M * (2 * u) = 8 * (M * u) := by ring
          rw [this]; omega
        have hmul8 : (D * s ^ 2) % 8 = ((D % 8) * ((s ^ 2) % 8)) % 8 := Nat.mul_mod D (s ^ 2) 8
        rw [hs_sq8, Nat.mul_one, Nat.mod_mod] at hmul8
        omega
      have hJ2 : jacobiSym (2 : ℤ) D = 1 := by
        rw [jacobiSym.at_two hD_odd, ZMod.χ₈_nat_mod_eight, hD_mod8]
        decide
      rw [hJ2, one_pow]
  have hJ_K' : jacobiSym (K' : ℤ) D = 1 := by
    have hqr := (jacobiSym.quadratic_reciprocity_if hK'_odd_mod hD_odd_mod).symm
    rw [hqr]
    have hcop_sK' : Int.gcd (s : ℤ) K' = 1 := by
      rw [Int.gcd_natCast_natCast]
      have hdvd_one : Nat.gcd s K' ∣ 1 := by
        have hd1 : Nat.gcd s K' ∣ D * s ^ 2 :=
          dvd_mul_of_dvd_right (dvd_trans (Nat.gcd_dvd_left s K') ⟨s, by ring⟩) D
        have hd2 : Nat.gcd s K' ∣ 4 * M * K := by
          refine dvd_mul_of_dvd_right ?_ (4 * M)
          exact dvd_trans (Nat.gcd_dvd_right s K') ⟨2 ^ e, by rw [hK_eq, Nat.mul_comm]⟩
        have hd_add : Nat.gcd s K' ∣ (D * s ^ 2 + 1) - D * s ^ 2 := by
          rw [heq]
          exact Nat.dvd_sub hd2 hd1
        simpa using hd_add
      exact Nat.eq_one_of_dvd_one hdvd_one
    have hJ_sq : jacobiSym ((s : ℤ) ^ 2) K' = 1 := jacobiSym.sq_one' hcop_sK'
    have hJ_DK' : jacobiSym (D : ℤ) K' = jacobiSym (-1 : ℤ) K' := by
      have hmul : jacobiSym ((D : ℤ) * (s : ℤ) ^ 2) K' = jacobiSym (D : ℤ) K' := by
        rw [jacobiSym.mul_left, hJ_sq, mul_one]
      rw [← hmul]
      refine jacobiSym.mod_left' ?_
      have hint : (D : ℤ) * (s : ℤ) ^ 2 = (-1 : ℤ) + (K' : ℤ) * ((4 * M * 2 ^ e : ℕ) : ℤ) := by
        have hcast : ((D * s ^ 2 + 1 : ℕ) : ℤ) = ((4 * M * K : ℕ) : ℤ) :=
          congrArg (fun n : ℕ => (n : ℤ)) heq
        rw [hK_eq] at hcast
        push_cast at hcast ⊢
        linarith
      rw [hint, Int.add_mul_emod_self_left]
    rw [hJ_DK', jacobiSym.at_neg_one (Nat.odd_iff.mpr hK'_odd_mod), ZMod.χ₄_nat_mod_four]
    have hK'_mod4 : K' % 4 = 1 ∨ K' % 4 = 3 := by omega
    rcases hK'_mod4 with h1 | h3
    · simp [h1, hD_mod4]
    · simp [h3, hD_mod4]
  have hJ_K : jacobiSym (K : ℤ) D = 1 := by
    rw [hK_eq]
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.pow_left, hJ_two_pow, hJ_K', mul_one]
  rw [jacobiSym.neg (K : ℤ) hD_odd, hJ_K, mul_one, ZMod.χ₄_nat_mod_four, hD_mod4]
  decide

/-! ## Section 2: Universal Type-I Square and Type-II Coprime-Square Obstructions -/

/-- **Universal Type-I Square Obstruction**:
For every `A, B ≥ 1` and every `s : ℕ` (with no coprimality assumption),
`¬ (4 * A * B ∣ s^2 + A + B)`. -/
theorem not_typeOne_dvd_of_sq {A B : ℕ} (s : ℕ) (hA : 1 ≤ A) (_hB : 1 ≤ B) :
    ¬ (4 * A * B ∣ s ^ 2 + A + B) := by
  rintro ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  set U := 4 * q * A - 1
  have hU_eq : U * 1 ^ 2 + 1 = 4 * q * A := by
    have : 4 * q * A ≥ 4 := by nlinarith
    dsimp [U]; omega
  have hJ_neg : jacobiSym (-(A : ℤ)) U = -1 :=
    jacobiSym_neg_eq_neg_one_of_mul_sq_add_one hA hU_eq
  have hU_odd : Odd U := by
    refine Nat.odd_iff.mpr ?_
    have hU2 : U + 1 = 2 * (2 * q * A) := by
      have h1 : U + 1 = 4 * q * A := by simpa using hU_eq
      linarith
    omega
  have hU_dvd : (U : ℤ) ∣ ((2 * s : ℕ) : ℤ) ^ 2 - (-4 * (A : ℤ)) := by
    refine ⟨(4 * A * (4 * q * B - 1) - 4 * s ^ 2 : ℤ), ?_⟩
    have hq_int : (s : ℤ) ^ 2 + A + B = 4 * A * B * q := by exact_mod_cast hq
    have hU_int : (U : ℤ) = 4 * (q : ℤ) * A - 1 := by
      have h1 : (U : ℤ) + 1 = 4 * (q : ℤ) * A := by
        have : U + 1 = 4 * q * A := by simpa using hU_eq
        exact_mod_cast this
      linarith
    push_cast
    rw [hU_int]
    linear_combination 16 * (A : ℤ) * q * hq_int
  have hcop_2s : Int.gcd ((2 * s : ℕ) : ℤ) U = 1 := by
    rw [Int.gcd_natCast_natCast]
    set g := Nat.gcd (2 * s) U
    have hg_odd : Nat.Coprime g 2 := by
      have hgU : g ∣ U := Nat.gcd_dvd_right (2 * s) U
      have hU2 : U % 2 = 1 := Nat.odd_iff.mp hU_odd
      refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
      intro h2g
      rcases dvd_trans h2g hgU with ⟨t, ht⟩
      omega
    have hgs : g ∣ s := hg_odd.dvd_of_dvd_mul_left (Nat.gcd_dvd_left (2 * s) U)
    have hgU_int : (g : ℤ) ∣ (U : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (2 * s) U)
    have hg4 : (g : ℤ) ∣ ((2 * s : ℕ) : ℤ) ^ 2 + 4 * (A : ℤ) := by
      simpa [sub_neg_eq_add] using dvd_trans hgU_int hU_dvd
    have hg4s : (g : ℤ) ∣ ((2 * s : ℕ) : ℤ) ^ 2 := by
      rcases hgs with ⟨t, hst⟩
      exact ⟨4 * (g : ℤ) * (t : ℤ) ^ 2, by rw [hst]; push_cast; ring⟩
    have hg4A : g ∣ 4 * A := by
      have : (g : ℤ) ∣ 4 * (A : ℤ) := (dvd_add_right hg4s).mp hg4
      exact_mod_cast this
    have hgA : g ∣ A := by
      have hcop4 : Nat.Coprime g 4 := by simpa using hg_odd.mul_right hg_odd
      exact hcop4.dvd_of_dvd_mul_left hg4A
    have hg1 : g ∣ 1 := by
      have hg_4qA : g ∣ 4 * q * A := dvd_mul_of_dvd_right hgA (4 * q)
      have hg_U : g ∣ U := Nat.gcd_dvd_right (2 * s) U
      have : g ∣ (U + 1) - U := by
        have hU1 : U + 1 = 4 * q * A := by simpa using hU_eq
        rw [hU1]
        exact Nat.dvd_sub hg_4qA hg_U
      simpa using this
    exact Nat.eq_one_of_dvd_one hg1
  have hJ_pos : jacobiSym (((2 * s : ℕ) : ℤ) ^ 2) U = 1 := jacobiSym.sq_one' hcop_2s
  have hJ_eq : jacobiSym (((2 * s : ℕ) : ℤ) ^ 2) U = jacobiSym (-4 * (A : ℤ)) U := by
    refine jacobiSym.mod_left' ?_
    rcases hU_dvd with ⟨t, ht⟩
    have : (((2 * s : ℕ) : ℤ) ^ 2) = (-4 * (A : ℤ)) + (U : ℤ) * t := by linarith
    rw [this, Int.add_mul_emod_self_left]
  have hJ_rhs : jacobiSym (-4 * (A : ℤ)) U = -1 := by
    have hrew : (-4 * (A : ℤ)) = (4 : ℤ) * (-(A : ℤ)) := by ring
    rw [hrew, jacobiSym.mul_left, jacobiSym.at_four hU_odd, one_mul, hJ_neg]
  linarith

/-- **Universal Type-II Coprime-Square Obstruction**:
For every `A, B, C ≥ 1` and every `s : ℕ` with `Nat.Coprime s A`,
`¬ (4 * A * B * C ∣ (B + C) * s^2 + A)`. -/
theorem not_typeTwo_dvd_of_coprime_sq {A B C : ℕ} (s : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (_hC : 1 ≤ C) (hcop : Nat.Coprime s A) :
    ¬ (4 * A * B * C ∣ (B + C) * s ^ 2 + A) := by
  rintro ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  have hA_dvd_BC : A ∣ B + C := by
    have hA_sum : A ∣ (B + C) * s ^ 2 + A := ⟨4 * B * C * q, by linarith⟩
    have hA_mul : A ∣ s ^ 2 * (B + C) := by
      have : A ∣ (B + C) * s ^ 2 := (Nat.dvd_add_iff_left (dvd_refl A)).mpr hA_sum
      simpa [Nat.mul_comm] using this
    have hcop_sq : Nat.Coprime A (s ^ 2) := (hcop.pow_left 2).symm
    exact hcop_sq.dvd_of_dvd_mul_left hA_mul
  rcases hA_dvd_BC with ⟨D, hBC_eq⟩
  have hD_pos : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with rfl | hpos
    · simp at hBC_eq; omega
    · exact hpos
  have hD_eq : D * s ^ 2 + 1 = 4 * (B * C) * q := by
    apply Nat.eq_of_mul_eq_mul_left hA
    calc
      A * (D * s ^ 2 + 1) = (A * D) * s ^ 2 + A := by ring
      _ = (B + C) * s ^ 2 + A := by rw [← hBC_eq]
      _ = 4 * A * B * C * q := hq
      _ = A * (4 * (B * C) * q) := by ring
  have hJ_neg : jacobiSym (-(q : ℤ)) D = -1 :=
    jacobiSym_neg_eq_neg_one_of_mul_sq_add_one hq_pos hD_eq
  have hcop_2B : Int.gcd ((2 * B : ℕ) : ℤ) D = 1 := by
    rw [Int.gcd_natCast_natCast]
    set g := Nat.gcd (2 * B) D
    have hg1 : g ∣ 1 := by
      have hg_lhs : g ∣ D * s ^ 2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (2 * B) D) (s ^ 2)
      have hg_rhs : g ∣ 4 * (B * C) * q := by
        have hrew : 4 * (B * C) * q = (2 * B) * (2 * C * q) := by ring
        rw [hrew]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left (2 * B) D) (2 * C * q)
      have : g ∣ (D * s ^ 2 + 1) - D * s ^ 2 := by
        rw [hD_eq]
        exact Nat.dvd_sub hg_rhs hg_lhs
      simpa using this
    exact Nat.eq_one_of_dvd_one hg1
  have hJ_sq : jacobiSym (((2 * B : ℕ) : ℤ) ^ 2) D = 1 := jacobiSym.sq_one' hcop_2B
  have hJ_prod_neg : jacobiSym ((((2 * B : ℕ) : ℤ) ^ 2) * (-(q : ℤ))) D = -1 := by
    rw [jacobiSym.mul_left, hJ_sq, hJ_neg, one_mul]
  have hJ_prod_pos : jacobiSym ((((2 * B : ℕ) : ℤ) ^ 2) * (-(q : ℤ))) D = 1 := by
    have hmod1 : ((((2 * B : ℕ) : ℤ) ^ 2) * (-(q : ℤ))) % (D : ℤ) = (1 : ℤ) % (D : ℤ) := by
      have hBC_int : (B : ℤ) + C = (A : ℤ) * D := by exact_mod_cast hBC_eq
      have hD_int : (D : ℤ) * (s : ℤ) ^ 2 + 1 = 4 * ((B : ℤ) * C) * q := by
        exact_mod_cast hD_eq
      have hrew : (((2 * B : ℕ) : ℤ) ^ 2) * (-(q : ℤ)) =
          (1 : ℤ) + (D : ℤ) * ((s : ℤ) ^ 2 - 4 * (A : ℤ) * B * q) := by
        push_cast
        linear_combination (-4 * (B : ℤ) * q) * hBC_int - hD_int
      rw [hrew, Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hmod1, jacobiSym.one_left]
  linarith

/-! ## Section 3: Finite Covering-System Impossibility Across Mordell's Six Mod-`840` Classes -/

/-- A Type-I parameter pair `(A, B)` is valid (`1 ≤ A, 1 ≤ B`) and covers `n`. -/
def CoversByTypeOne (p : ℕ × ℕ) (n : ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2 ∧ 4 * p.1 * p.2 ∣ n + p.1 + p.2

/-- A Type-II parameter triple `(A, B, C)` is valid (`1 ≤ A, 1 ≤ B, 1 ≤ C`) and covers `n`. -/
def CoversByTypeTwo (p : ℕ × ℕ × ℕ) (n : ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2 ∧ 4 * p.1 * p.2.1 * p.2.2 ∣ (p.2.1 + p.2.2) * n + p.1

/-- Product of all positive first parameters `A` in a Type-II list (defaulting `0 ↦ 1`). -/
def typeTwoModulusProd : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | p :: ps => (if 1 ≤ p.1 then p.1 else 1) * typeTwoModulusProd ps

theorem typeTwoModulusProd_pos : ∀ L : List (ℕ × ℕ × ℕ), 1 ≤ typeTwoModulusProd L
  | [] => le_rfl
  | p :: ps => by
      dsimp [typeTwoModulusProd]
      split_ifs with h
      · exact Nat.mul_pos h (typeTwoModulusProd_pos ps)
      · simpa using typeTwoModulusProd_pos ps

theorem dvd_typeTwoModulusProd_of_mem {p : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (hmem : p ∈ L) (hA : 1 ≤ p.1) :
    p.1 ∣ typeTwoModulusProd L := by
  induction L with
  | nil => simp at hmem
  | cons q qs ih =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · dsimp [typeTwoModulusProd]
        simp only [hA, ↓reduceIte]
        exact dvd_mul_right p.1 _
      · dsimp [typeTwoModulusProd]
        exact dvd_mul_of_dvd_right (ih htail) _

/-- **Finite Type-I / Type-II Covering-System Impossibility Theorem**:
For **any** finite list `L₁` of Type-I identities and **any** finite list `L₂` of Type-II identities,
there are infinitely many integers `n ≡ 1 (mod 840)` (`n = (840 * (k + 1) * M + 1)^2` for every
`k : ℕ`, where `M = typeTwoModulusProd L₂`) on which **every** identity in `L₁` and **every**
identity in `L₂` fails simultaneously. -/
theorem no_finite_typeOne_typeTwo_covering_system
    (L₁ : List (ℕ × ℕ)) (L₂ : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ n > k ∧ n % 840 = 1 ∧
      (∀ p ∈ L₁, ¬ CoversByTypeOne p n) ∧
      (∀ q ∈ L₂, ¬ CoversByTypeTwo q n) := by
  set M := typeTwoModulusProd L₂
  have hM : 1 ≤ M := typeTwoModulusProd_pos L₂
  set s := 840 * (k + 1) * M + 1
  have hs_def : s = 840 * (k + 1) * M + 1 := rfl
  refine ⟨s ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 ≤ s := by nlinarith
    nlinarith
  · have : k + 1 ≤ s := by nlinarith
    nlinarith
  · have hrew : s ^ 2 = 1 + 840 * ((k + 1) * M * (840 * (k + 1) * M + 2)) := by
      dsimp [s]; ring
    rw [hrew, Nat.add_mul_mod_self_left]
  · rintro ⟨A, B⟩ _ ⟨hA, hB, hdvd⟩
    exact not_typeOne_dvd_of_sq s hA hB hdvd
  · rintro ⟨A, B, C⟩ hmem ⟨hA, hB, hC, hdvd⟩
    have hA_dvd_M : A ∣ M := dvd_typeTwoModulusProd_of_mem hmem hA
    have hcop_sA : Nat.Coprime s A := by
      rcases hA_dvd_M with ⟨u, hu⟩
      have hs_eq : s = 1 + A * (840 * (k + 1) * u) := by
        dsimp [s]; rw [hu]; ring
      have hg1 : Nat.gcd s A ∣ 1 := by
        have h1 : Nat.gcd s A ∣ s := Nat.gcd_dvd_left s A
        have h2 : Nat.gcd s A ∣ A * (840 * (k + 1) * u) :=
          dvd_mul_of_dvd_left (Nat.gcd_dvd_right s A) _
        have : Nat.gcd s A ∣ s - A * (840 * (k + 1) * u) := Nat.dvd_sub h1 h2
        have hsub : s - A * (840 * (k + 1) * u) = 1 := by omega
        rwa [hsub] at this
      exact Nat.eq_one_of_dvd_one hg1
    exact not_typeTwo_dvd_of_coprime_sq s hA hB hC hcop_sA hdvd

private def stripFactorsInEightHundredForty : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m =>
      if m % 2 == 0 then stripFactorsInEightHundredForty fuel (m / 2)
      else if m % 3 == 0 then stripFactorsInEightHundredForty fuel (m / 3)
      else if m % 5 == 0 then stripFactorsInEightHundredForty fuel (m / 5)
      else if m % 7 == 0 then stripFactorsInEightHundredForty fuel (m / 7)
      else m

private theorem stripFactorsInEightHundredForty_spec :
    ∀ (fuel m : ℕ), 1 ≤ m →
      1 ≤ stripFactorsInEightHundredForty fuel m ∧
        stripFactorsInEightHundredForty fuel m ∣ m ∧
        (m ≤ fuel → Nat.Coprime 840 (stripFactorsInEightHundredForty fuel m))
  | 0, m, hm => ⟨hm, dvd_refl m, fun hle => by omega⟩
  | fuel + 1, m, hm => by
      unfold stripFactorsInEightHundredForty
      by_cases h2 : (m % 2 == 0) = true
      · simp only [h2, ↓reduceIte]
        have hd2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        have hm2_pos : 1 ≤ m / 2 := Nat.div_pos (Nat.le_of_dvd hm hd2) (by decide)
        rcases stripFactorsInEightHundredForty_spec fuel (m / 2) hm2_pos with ⟨hp, hdvd, hcop⟩
        refine ⟨hp, dvd_trans hdvd (Nat.div_dvd_of_dvd hd2), fun hle => hcop (by omega)⟩
      · simp only [h2]
        by_cases h3 : (m % 3 == 0) = true
        · simp only [h3, ↓reduceIte]
          have hd3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
          have hm3_pos : 1 ≤ m / 3 := Nat.div_pos (Nat.le_of_dvd hm hd3) (by decide)
          rcases stripFactorsInEightHundredForty_spec fuel (m / 3) hm3_pos with ⟨hp, hdvd, hcop⟩
          refine ⟨hp, dvd_trans hdvd (Nat.div_dvd_of_dvd hd3), fun hle => hcop (by omega)⟩
        · simp only [h3]
          by_cases h5 : (m % 5 == 0) = true
          · simp only [h5, ↓reduceIte]
            have hd5 : 5 ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5)
            have hm5_pos : 1 ≤ m / 5 := Nat.div_pos (Nat.le_of_dvd hm hd5) (by decide)
            rcases stripFactorsInEightHundredForty_spec fuel (m / 5) hm5_pos with ⟨hp, hdvd, hcop⟩
            refine ⟨hp, dvd_trans hdvd (Nat.div_dvd_of_dvd hd5), fun hle => hcop (by omega)⟩
          · simp only [h5]
            by_cases h7 : (m % 7 == 0) = true
            · simp only [h7, ↓reduceIte]
              have hd7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7)
              have hm7_pos : 1 ≤ m / 7 := Nat.div_pos (Nat.le_of_dvd hm hd7) (by decide)
              rcases stripFactorsInEightHundredForty_spec fuel (m / 7) hm7_pos with ⟨hp, hdvd, hcop⟩
              refine ⟨hp, dvd_trans hdvd (Nat.div_dvd_of_dvd hd7), fun hle => hcop (by omega)⟩
            · simp only [h7]
              refine ⟨hm, dvd_refl m, fun _ => ?_⟩
              have hc2 : Nat.Coprime 2 m :=
                (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd =>
                  h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
              have hc3 : Nat.Coprime 3 m :=
                (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd =>
                  h3 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
              have hc5 : Nat.Coprime 5 m :=
                (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr fun hd =>
                  h5 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
              have hc7 : Nat.Coprime 7 m :=
                (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr fun hd =>
                  h7 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
              have hc8 : Nat.Coprime 8 m := by simpa using (hc2.mul_left hc2).mul_left hc2
              have hc24 : Nat.Coprime 24 m := by simpa using hc8.mul_left hc3
              have hc120 : Nat.Coprime 120 m := by simpa using hc24.mul_left hc5
              simpa using hc120.mul_left hc7

private theorem prime_dvd_eightHundredForty_of_dvd_quot {p m m' : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hdiv : m' = stripFactorsInEightHundredForty m m)
    (hdvd_m : p ∣ m) (hnot_m' : ¬ p ∣ m') :
    p ∣ 840 := by
  have haux :
      ∀ (fuel x : ℕ), 1 ≤ x → p ∣ x → ¬ p ∣ stripFactorsInEightHundredForty fuel x → p ∣ 840 := by
    intro fuel
    induction fuel with
    | zero =>
        intro x _ hpx hnot
        exact False.elim (hnot hpx)
    | succ f ih =>
        intro x hx hpx hnot
        unfold stripFactorsInEightHundredForty at hnot
        by_cases h2 : (x % 2 == 0) = true
        · simp only [h2, ↓reduceIte] at hnot
          have hd2 : 2 ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
          have heq2 : x = 2 * (x / 2) := (Nat.mul_div_cancel' hd2).symm
          rw [heq2] at hpx
          rcases hp.dvd_mul.mp hpx with hp2 | hpx2
          · exact dvd_trans hp2 (by decide : 2 ∣ 840)
          · exact ih (x / 2) (Nat.div_pos (Nat.le_of_dvd hx hd2) (by decide)) hpx2 hnot
        · simp only [h2] at hnot
          by_cases h3 : (x % 3 == 0) = true
          · simp only [h3, ↓reduceIte] at hnot
            have hd3 : 3 ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
            have heq3 : x = 3 * (x / 3) := (Nat.mul_div_cancel' hd3).symm
            rw [heq3] at hpx
            rcases hp.dvd_mul.mp hpx with hp3 | hpx3
            · exact dvd_trans hp3 (by decide : 3 ∣ 840)
            · exact ih (x / 3) (Nat.div_pos (Nat.le_of_dvd hx hd3) (by decide)) hpx3 hnot
          · simp only [h3] at hnot
            by_cases h5 : (x % 5 == 0) = true
            · simp only [h5, ↓reduceIte] at hnot
              have hd5 : 5 ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5)
              have heq5 : x = 5 * (x / 5) := (Nat.mul_div_cancel' hd5).symm
              rw [heq5] at hpx
              rcases hp.dvd_mul.mp hpx with hp5 | hpx5
              · exact dvd_trans hp5 (by decide : 5 ∣ 840)
              · exact ih (x / 5) (Nat.div_pos (Nat.le_of_dvd hx hd5) (by decide)) hpx5 hnot
            · simp only [h5] at hnot
              by_cases h7 : (x % 7 == 0) = true
              · simp only [h7, ↓reduceIte] at hnot
                have hd7 : 7 ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7)
                have heq7 : x = 7 * (x / 7) := (Nat.mul_div_cancel' hd7).symm
                rw [heq7] at hpx
                rcases hp.dvd_mul.mp hpx with hp7 | hpx7
                · exact dvd_trans hp7 (by decide : 7 ∣ 840)
                · exact ih (x / 7) (Nat.div_pos (Nat.le_of_dvd hx hd7) (by decide)) hpx7 hnot
              · simp only [h7] at hnot
                exact False.elim (hnot hpx)
  rw [hdiv] at hnot_m'
  exact haux m m hm hdvd_m hnot_m'

/-- **Infinite Uncovered Squares Inside Every Single Mordell Mod-`840` Class**:
For **every** one of Mordell's six residue classes `r ∈ {1, 121, 169, 289, 361, 529}` modulo `840`,
**every** finite list `L₁` of Type-I identities, **every** finite list `L₂` of Type-II identities
(of arbitrarily large moduli), and **every** lower bound `k : ℕ`, there exists `n > k` (`n ≥ 2`)
with `n % 840 = r` on which **every** identity in `L₁` and **every** identity in `L₂` fails. -/
theorem infinite_uncovered_squares_in_each_mordell_class
    {r : ℕ} (hr : r ∈ mordellSixResidues)
    (L₁ : List (ℕ × ℕ)) (L₂ : List (ℕ × ℕ × ℕ)) (k : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ n > k ∧ n % 840 = r ∧
      (∀ p ∈ L₁, ¬ CoversByTypeOne p n) ∧
      (∀ q ∈ L₂, ¬ CoversByTypeTwo q n) := by
  have hu_root : ∃ u : ℕ, u < 29 ∧ Nat.Coprime u 840 ∧ u ^ 2 = r := by
    simp only [mordellSixResidues, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide⟩
    · exact ⟨13, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩
    · exact ⟨19, by decide, by decide, by decide⟩
    · exact ⟨23, by decide, by decide, by decide⟩
  rcases hu_root with ⟨u, hu_lt, hu_cop, rfl⟩
  set M := typeTwoModulusProd L₂
  have hM : 1 ≤ M := typeTwoModulusProd_pos L₂
  set M' := stripFactorsInEightHundredForty M M
  rcases stripFactorsInEightHundredForty_spec M M hM with ⟨hM'_pos, hM'_dvd, hM'_cop_fn⟩
  have hM'_cop : Nat.Coprime 840 M' := hM'_cop_fn le_rfl
  let crt := Nat.chineseRemainder hM'_cop u 1
  set s := crt.val + 840 * M' * (k + 1)
  have hs_def : s = crt.val + 840 * M' * (k + 1) := rfl
  have hs_ge : 2 ≤ s := by nlinarith
  have hs_gt : k + 1 ≤ s := by nlinarith
  refine ⟨s ^ 2, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · have hs_mod840 : s % 840 = u := by
      have hc1 : crt.val % 840 = u % 840 := crt.property.1
      have hu_mod : u % 840 = u := Nat.mod_eq_of_lt (by omega)
      have hrew : s = crt.val + 840 * (M' * (k + 1)) := by dsimp [s]; ring
      rw [hrew, Nat.add_mul_mod_self_left, hc1, hu_mod]
    have hpow : (s ^ 2) % 840 = ((s % 840) ^ 2) % 840 := Nat.pow_mod s 2 840
    rw [hpow, hs_mod840]
    exact Nat.mod_eq_of_lt (by nlinarith)
  · rintro ⟨A, B⟩ _ ⟨hA, hB, hdvd⟩
    exact not_typeOne_dvd_of_sq s hA hB hdvd
  · rintro ⟨A, B, C⟩ hmem ⟨hA, hB, hC, hdvd⟩
    have hA_dvd_M : A ∣ M := dvd_typeTwoModulusProd_of_mem hmem hA
    have hcop_sM : Nat.Coprime s M := by
      by_contra hnot_cop
      set g := Nat.gcd s M
      have hg_ne1 : g ≠ 1 := hnot_cop
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right s hM
      set p := g.minFac
      have hp : p.Prime := Nat.minFac_prime hg_ne1
      have hpg : p ∣ g := Nat.minFac_dvd g
      have hps : p ∣ s := dvd_trans hpg (Nat.gcd_dvd_left s M)
      have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right s M)
      by_cases hpM' : p ∣ M'
      · have hs_modM' : s % M' = 1 % M' := by
          have hc2 : crt.val % M' = 1 % M' := crt.property.2
          have hrew : s = crt.val + M' * (840 * (k + 1)) := by dsimp [s]; ring
          rw [hrew, Nat.add_mul_mod_self_left, hc2]
        have hp_s_mod : (s % M') % p = 0 := by
          rcases hpM' with ⟨t, ht⟩
          rw [ht, Nat.mod_mul_right_mod, Nat.mod_eq_zero_of_dvd hps]
        rw [hs_modM'] at hp_s_mod
        rcases hpM' with ⟨t, ht⟩
        rw [ht, Nat.mod_mul_right_mod] at hp_s_mod
        have hp1 : p ∣ 1 := Nat.dvd_of_mod_eq_zero hp_s_mod
        exact absurd (Nat.le_of_dvd (by decide) hp1) (by linarith [hp.two_le])
      · have hp840 : p ∣ 840 := prime_dvd_eightHundredForty_of_dvd_quot hp hM rfl hpM hpM'
        have hs_mod840 : s % 840 = u := by
          have hc1 : crt.val % 840 = u % 840 := crt.property.1
          have hu_mod : u % 840 = u := Nat.mod_eq_of_lt (by omega)
          have hrew : s = crt.val + 840 * (M' * (k + 1)) := by dsimp [s]; ring
          rw [hrew, Nat.add_mul_mod_self_left, hc1, hu_mod]
        have hpu : p ∣ u := by
          have hd_div := (Nat.div_add_mod s 840).symm
          rw [hs_mod840] at hd_div
          have hp_prod : p ∣ 840 * (s / 840) := dvd_mul_of_dvd_left hp840 _
          exact (Nat.dvd_add_iff_right hp_prod).mpr (hd_div ▸ hps)
        have hpg_u : p ∣ Nat.gcd u 840 := Nat.dvd_gcd hpu hp840
        rw [hu_cop] at hpg_u
        exact absurd (Nat.le_of_dvd (by decide) hpg_u) (by linarith [hp.two_le])
    exact not_typeTwo_dvd_of_coprime_sq s hA hB hC (hcop_sM.coprime_dvd_right hA_dvd_M) hdvd

/-- **Arbitrarily Large Coprime Squares in Every Mordell Mod-`840` Class**:
For every `r ∈ {1, 121, 169, 289, 361, 529}`, every modulus `M ≥ 1`, and every bound `k : ℕ`,
there exists `s : ℕ` with `2 ≤ s ^ 2`, `s ^ 2 > k`, `(s ^ 2) % 840 = r`, and `Nat.Coprime s M`. -/
theorem exists_coprime_square_in_each_mordell_class
    {r : ℕ} (hr : r ∈ mordellSixResidues) {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∃ s : ℕ, 2 ≤ s ^ 2 ∧ s ^ 2 > k ∧ (s ^ 2) % 840 = r ∧ Nat.Coprime s M := by
  have hu_root : ∃ u : ℕ, u < 29 ∧ Nat.Coprime u 840 ∧ u ^ 2 = r := by
    simp only [mordellSixResidues, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, by decide, by decide⟩
    · exact ⟨11, by decide, by decide, by decide⟩
    · exact ⟨13, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩
    · exact ⟨19, by decide, by decide, by decide⟩
    · exact ⟨23, by decide, by decide, by decide⟩
  rcases hu_root with ⟨u, hu_lt, hu_cop, rfl⟩
  set M' := stripFactorsInEightHundredForty M M
  rcases stripFactorsInEightHundredForty_spec M M hM with ⟨hM'_pos_raw, _, hM'_cop_fn⟩
  have hM'_pos : 1 ≤ M' := hM'_pos_raw
  have hM'_cop : Nat.Coprime 840 M' := hM'_cop_fn le_rfl
  let crt := Nat.chineseRemainder hM'_cop u 1
  set s := crt.val + 840 * M' * (k + 1)
  have hs_def : s = crt.val + 840 * M' * (k + 1) := rfl
  have hs_ge : 2 ≤ s := by nlinarith
  have hs_gt : k + 1 ≤ s := by nlinarith
  have hs_mod840 : s % 840 = u := by
    have hc1 : crt.val % 840 = u % 840 := crt.property.1
    have hu_mod : u % 840 = u := Nat.mod_eq_of_lt (by omega)
    have hrew : s = crt.val + 840 * (M' * (k + 1)) := by dsimp [s]; ring
    rw [hrew, Nat.add_mul_mod_self_left, hc1, hu_mod]
  refine ⟨s, by nlinarith, by nlinarith, ?_, ?_⟩
  · have hpow : (s ^ 2) % 840 = ((s % 840) ^ 2) % 840 := Nat.pow_mod s 2 840
    rw [hpow, hs_mod840]
    exact Nat.mod_eq_of_lt (by nlinarith)
  · by_contra hnot_cop
    set g := Nat.gcd s M
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hnot_cop
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hps : p ∣ s := dvd_trans hpg (Nat.gcd_dvd_left s M)
    have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_right s M)
    by_cases hpM' : p ∣ M'
    · have hs_modM' : s % M' = 1 % M' := by
        have hc2 : crt.val % M' = 1 % M' := crt.property.2
        have hrew : s = crt.val + M' * (840 * (k + 1)) := by dsimp [s]; ring
        rw [hrew, Nat.add_mul_mod_self_left, hc2]
      have hp_s_mod : (s % M') % p = 0 := by
        rcases hpM' with ⟨t, ht⟩
        rw [ht, Nat.mod_mul_right_mod, Nat.mod_eq_zero_of_dvd hps]
      rw [hs_modM'] at hp_s_mod
      rcases hpM' with ⟨t, ht⟩
      rw [ht, Nat.mod_mul_right_mod] at hp_s_mod
      have hp1 : p ∣ 1 := Nat.dvd_of_mod_eq_zero hp_s_mod
      exact absurd (Nat.le_of_dvd (by decide) hp1) (by linarith [hp.two_le])
    · have hp840 : p ∣ 840 := prime_dvd_eightHundredForty_of_dvd_quot hp hM rfl hpM hpM'
      have hpu : p ∣ u := by
        have hd_div := (Nat.div_add_mod s 840).symm
        rw [hs_mod840] at hd_div
        have hp_prod : p ∣ 840 * (s / 840) := dvd_mul_of_dvd_left hp840 _
        exact (Nat.dvd_add_iff_right hp_prod).mpr (hd_div ▸ hps)
      have hpg_u : p ∣ Nat.gcd u 840 := Nat.dvd_gcd hpu hp840
      rw [hu_cop] at hpg_u
      exact absurd (Nat.le_of_dvd (by decide) hpg_u) (by linarith [hp.two_le])

end TruthMines.ErdosStrausEgyptianFractions
