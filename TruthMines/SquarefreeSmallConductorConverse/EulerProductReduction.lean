/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import TruthMines.SquarefreeSmallConductorConverse.CharacterOrthogonality

/-!
# Euler-Product Reduction from Primitive to Induced Dirichlet Characters

For a degree-2 Euler-product sequence `A : ℕ → ℂ` at squarefree level `N ≥ 1` and even weight
`k = 2 * m_k ≥ 2` with Atkin–Lehner prime signs `η : ℕ → ℂ`, this module proves that functional
equations assumed **only for primitive Dirichlet characters** `χ*` of conductor `1 ≤ q* ≤ Q` at
reduced conductor `M_{q*} = (N / gcd(N, q*)) * (q*)²` automatically imply the corresponding
character-sum functional equations for **all** (including imprimitive / induced) Dirichlet
characters `χ` of modulus `1 ≤ q ≤ Q` at reduced conductor `M_q = (N / gcd(N, q)) * q²`.

The reduction proceeds by strong induction on `q / χ.conductor` in two algebraic steps:
1. **Same-radical scaling** (`q* ↦ d * q*` where every prime factor of `d` divides `q*`):
   `charTwistWeight (d * q*) χ₁` is supported on multiples `n = d * m` where `A_{d * m} = A_d * A_m`
   on the support of `(χ*)⁻¹`, yielding `Λ_{q₁}(s) = (d * A_d) * Λ_{q*}(s)` with identical root
   number.
2. **Coprime prime-power induction** (`q₀ ↦ p^α * q₀` with `p` prime, `α ≥ 1`, `p ∤ q₀`):
   CRT factorization of `charTwistWeight` into `charTwistWeight q₀` times the Ramanujan sum
   `p^α 1_{p^α ∣ n} - p^{α-1} 1_{p^{α-1} ∣ n}`, combined with the pointwise Hecke-Euler identities
   for `A_{p^j * m}`, multiplies `Λ_{q₀}(s)` by an explicit entire bounded-in-strips exponential
   polynomial `P(s)` whose functional equation under `s ↦ 2 * m_k - s` matches the exact root-number
   shift between `q₀` and `p^α * q₀` in both the ramified (`p ∣ N`) and unramified (`p ∤ N`) cases.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Real Finset UpperHalfPlane ModularForm
open scoped ModularForm

namespace TruthMines.SquarefreeSmallConductorConverse

/-- Standard normalized Hecke multiplicative recurrence at level `N` and even weight `k = 2 * m_k`
(`m_k ≥ 1`), **without** prescribing the value of the ramified Fourier coefficients `A p` (`p ∣ N`):
- `A 0 = 0`, `A 1 = 1`, and `A (a * b) = A a * A b` for `gcd(a, b) = 1`;
- at ramified primes `p ∣ N`: `A (p^(r+1)) = A p * A (p^r)` (pure `U_p`-eigenform multiplicativity);
- at unramified primes `p ∤ N`: `A (p^(r+2)) = A p * A (p^(r+1)) - p^(2 * m_k - 1) * A (p^r)`. -/
structure IsHeckeMultiplicative (N m_k : ℕ) (A : ℕ → ℂ) : Prop where
  zero : A 0 = 0
  one : A 1 = 1
  mul_coprime : ∀ {a b : ℕ}, Nat.Coprime a b → A (a * b) = A a * A b
  ramified_prime_pow : ∀ {p : ℕ}, p.Prime → p ∣ N →
    ∀ r : ℕ, A (p ^ (r + 1)) = A p * A (p ^ r)
  unramified_prime : ∀ {p : ℕ}, p.Prime → ¬(p ∣ N) →
    ∀ r : ℕ, A (p ^ (r + 2)) = A p * A (p ^ (r + 1)) - (p : ℂ) ^ (2 * m_k - 1) * A (p ^ r)

/-- Hecke-normalized degree-2 Euler-product recurrence at level `N` and even weight `k = 2 * m_k`
(`m_k ≥ 1`) with Atkin–Lehner prime signs `η` ([Atkin–Lehner 1970, Theorem 3(ii)]):
- `A 0 = 0`, `A 1 = 1`, and `A (a * b) = A a * A b` for `gcd(a, b) = 1`;
- at ramified primes `p ∣ N`: `A p = -η p * p^(m_k - 1)` and `A (p^(r+1)) = A p * A (p^r)`;
- at unramified primes `p ∤ N`: `A (p^(r+2)) = A p * A (p^(r+1)) - p^(2 * m_k - 1) * A (p^r)`. -/
structure IsDegreeTwoEulerProduct (N m_k : ℕ) (A : ℕ → ℂ) (η : ℕ → ℂ) : Prop where
  zero : A 0 = 0
  one : A 1 = 1
  mul_coprime : ∀ {a b : ℕ}, Nat.Coprime a b → A (a * b) = A a * A b
  ramified_prime : ∀ {p : ℕ}, p.Prime → p ∣ N →
    A p = -η p * (p : ℂ) ^ (m_k - 1) ∧ ∀ r : ℕ, A (p ^ (r + 1)) = A p * A (p ^ r)
  unramified_prime : ∀ {p : ℕ}, p.Prime → ¬(p ∣ N) →
    ∀ r : ℕ, A (p ^ (r + 2)) = A p * A (p ^ (r + 1)) - (p : ℂ) ^ (2 * m_k - 1) * A (p ^ r)

lemma IsDegreeTwoEulerProduct.toIsHeckeMultiplicative {N m_k : ℕ} {A η : ℕ → ℂ}
    (hEP : IsDegreeTwoEulerProduct N m_k A η) : IsHeckeMultiplicative N m_k A where
  zero := hEP.zero
  one := hEP.one
  mul_coprime := hEP.mul_coprime
  ramified_prime_pow hp hpN := (hEP.ramified_prime hp hpN).2
  unramified_prime := hEP.unramified_prime

lemma IsHeckeMultiplicative.toIsDegreeTwoEulerProduct {N m_k : ℕ} {A η : ℕ → ℂ}
    (hHM : IsHeckeMultiplicative N m_k A)
    (hram : ∀ p : ℕ, p.Prime → p ∣ N → A p = -η p * (p : ℂ) ^ (m_k - 1)) :
    IsDegreeTwoEulerProduct N m_k A η where
  zero := hHM.zero
  one := hHM.one
  mul_coprime := hHM.mul_coprime
  ramified_prime hp hpN := ⟨hram _ hp hpN, hHM.ramified_prime_pow hp hpN⟩
  unramified_prime := hHM.unramified_prime

lemma IsHeckeMultiplicative.ramified_mul {N m_k : ℕ} {A : ℕ → ℂ}
    (hHM : IsHeckeMultiplicative N m_k A) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (n : ℕ) :
    A (p * n) = A p * A n := by
  have hpow : ∀ j : ℕ, A (p ^ j) = (A p) ^ j := by
    intro j
    induction j with
    | zero => simp [hHM.one]
    | succ j ih => rw [hHM.ramified_prime_pow hp hpN j, ih, pow_succ']
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hHM.zero]
  · set r := n.factorization p
    set m := n / p ^ r
    have hsplit : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬(p ∣ m) := Nat.not_dvd_ordCompl hp hn
    have hcop1 : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
    have hcop2 : Nat.Coprime (p ^ (r + 1)) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left (r + 1)
    have hmul : p * n = p ^ (r + 1) * m := by
      rw [← hsplit, pow_succ', mul_assoc]
    rw [hmul, hHM.mul_coprime hcop2, hpow (r + 1), ← hsplit, hHM.mul_coprime hcop1,
      hpow r, pow_succ', mul_assoc]

section EulerRecurrenceIdentities

lemma IsDegreeTwoEulerProduct.ramified_pow {N m_k : ℕ} {A η : ℕ → ℂ}
    (hEP : IsDegreeTwoEulerProduct N m_k A η) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) (j : ℕ) :
    A (p ^ j) = (A p) ^ j := by
  induction j with
  | zero => simp [hEP.one]
  | succ j ih =>
      rw [(hEP.ramified_prime hp hpN).2 j, ih, pow_succ']

/-- For a ramified prime `p ∣ N`, `A (p^j * n) = (A p)^j * A n` holds for **every** `n : ℕ`. -/
lemma IsDegreeTwoEulerProduct.ramified_pow_mul {N m_k : ℕ} {A η : ℕ → ℂ}
    (hEP : IsDegreeTwoEulerProduct N m_k A η) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (j n : ℕ) :
    A (p ^ j * n) = (A p) ^ j * A n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hEP.zero]
  · set r := n.factorization p
    set m := n / p ^ r
    have hsplit : p ^ r * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬(p ∣ m) := Nat.not_dvd_ordCompl hp hn
    have hcop1 : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left r
    have hcop2 : Nat.Coprime (p ^ (j + r)) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left (j + r)
    have hmul : p ^ j * n = p ^ (j + r) * m := by
      rw [← hsplit, pow_add, mul_assoc]
    rw [hmul, hEP.mul_coprime hcop2, hEP.ramified_pow hp hpN (j + r),
      ← hsplit, hEP.mul_coprime hcop1, hEP.ramified_pow hp hpN r, pow_add, mul_assoc]

/-- Two-step prime-power identity at unramified primes `p ∤ N`:
for all `j ≥ 1` and `r ≥ 0`, `A (p^(j + r + 1)) = A (p^j) * A (p^(r + 1)) - p^(2*m_k - 1) * A (p^(j - 1)) * A (p^r)`. -/
lemma IsDegreeTwoEulerProduct.unramified_pow_add {N m_k : ℕ} {A η : ℕ → ℂ}
    (hEP : IsDegreeTwoEulerProduct N m_k A η) {p : ℕ} (hp : p.Prime) (hpN : ¬(p ∣ N)) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ r : ℕ,
      A (p ^ (j + r + 1)) =
        A (p ^ j) * A (p ^ (r + 1)) - (p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * A (p ^ r) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · intro r
        have h := hEP.unramified_prime hp hpN r
        have hidx : 1 + r + 1 = r + 2 := by omega
        rw [hidx, h]
        simp [hEP.one]
      · intro r
        have ih_step := ih hj_pos (r + 1)
        have hidx1 : j + (r + 1) + 1 = j + 1 + r + 1 := by omega
        rw [hidx1] at ih_step
        rw [ih_step, hEP.unramified_prime hp hpN r]
        have hj_sub : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
        have hj_rec : A (p ^ (j + 1)) =
            A p * A (p ^ j) - (p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) := by
          have h := hEP.unramified_prime hp hpN (j - 1)
          have h1 : j - 1 + 2 = j + 1 := by omega
          rw [h1, hj_sub] at h
          exact h
        simp only [Nat.add_sub_cancel]
        rw [hj_rec]
        ring

/-- Pointwise Hecke-Euler identity at an unramified prime `p ∤ N`: for every `j ≥ 1` and **every**
`m : ℕ`, `A (p^j * m) = A (p^j) * A m - 1_{p ∣ m} * p^(2*m_k - 1) * A (p^(j - 1)) * A (m / p)`. -/
lemma IsDegreeTwoEulerProduct.unramified_pow_mul {N m_k : ℕ} {A η : ℕ → ℂ}
    (hEP : IsDegreeTwoEulerProduct N m_k A η) {p : ℕ} (hp : p.Prime) (hpN : ¬(p ∣ N))
    {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    A (p ^ j * m) = A (p ^ j) * A m -
      (if p ∣ m then (p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * A (m / p) else 0) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hEP.zero]
  · by_cases hpm : p ∣ m
    · simp only [hpm, ↓reduceIte]
      set v := m.factorization p
      have hv_pos : 1 ≤ v := Nat.Prime.factorization_pos_of_dvd hp hm hpm
      set r := v - 1
      have hv_eq : v = r + 1 := (Nat.sub_add_cancel hv_pos).symm
      set m₀ := m / p ^ v
      have hsplit : p ^ v * m₀ = m := Nat.ordProj_mul_ordCompl_eq_self m p
      have hpm₀ : ¬(p ∣ m₀) := Nat.not_dvd_ordCompl hp hm
      have hm_eq : m = p ^ (r + 1) * m₀ := by rw [← hv_eq, hsplit]
      have hm_div : m / p = p ^ r * m₀ := by
        have : m = p * (p ^ r * m₀) := by rw [hm_eq, pow_succ']; ring
        rw [this, Nat.mul_div_right _ hp.pos]
      have hmul_j : p ^ j * m = p ^ (j + r + 1) * m₀ := by
        have hidx : j + (r + 1) = j + r + 1 := by omega
        rw [hm_eq, ← mul_assoc, ← pow_add, hidx]
      have hcop_a : Nat.Coprime (p ^ (j + r + 1)) m₀ :=
        (hp.coprime_iff_not_dvd.mpr hpm₀).pow_left _
      have hcop_b : Nat.Coprime (p ^ (r + 1)) m₀ :=
        (hp.coprime_iff_not_dvd.mpr hpm₀).pow_left _
      have hcop_c : Nat.Coprime (p ^ r) m₀ :=
        (hp.coprime_iff_not_dvd.mpr hpm₀).pow_left _
      rw [hmul_j, hEP.mul_coprime hcop_a, hEP.unramified_pow_add hp hpN hj r,
        hm_div, hEP.mul_coprime hcop_c]
      conv_rhs => rw [hm_eq, hEP.mul_coprime hcop_b]
      ring
    · simp only [hpm, ↓reduceIte, sub_zero]
      exact hEP.mul_coprime ((hp.coprime_iff_not_dvd.mpr hpm).pow_left j)

end EulerRecurrenceIdentities

section CharacterWeightIdentities

/-- Finite root-of-unity orthogonality sum `∑_{j=0}^{d-1} e^{2π i n j / d} = d · 1_{d ∣ n}`. -/
lemma geom_sum_exp_div {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ j ∈ Finset.range d,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((j : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
      if d ∣ n then (d : ℂ) else 0 := by
  have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte]
    rcases hdn with ⟨m, rfl⟩
    have hterm : ∀ j ∈ Finset.range d,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℕ) : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ)) = 1 := by
      intro j _
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℕ) : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) =
          ((m * j : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        push_cast
        field_simp [hdC_ne]
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I (m * j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · simp only [hdn, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ))
    have hpow : ∀ j : ℕ,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j : ℝ) / (d : ℝ) : ℝ) : ℂ)) = ζ ^ j := by
      intro j
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hpow]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hratC : (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc (2 * (Real.pi : ℂ) * Complex.I) * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ)
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hratR : (n : ℝ) / (d : ℝ) = (k : ℝ) := by exact_mod_cast hratC
      have hmulR : (n : ℝ) = (d : ℝ) * (k : ℝ) := by
        rw [← hratR, mul_div_cancel₀ _ hdR_ne]
      have hmulZ : (n : ℤ) = (d : ℤ) * k := by exact_mod_cast hmulR
      have hdvdZ : (d : ℤ) ∣ (n : ℤ) := ⟨k, hmulZ⟩
      exact hdn (Int.ofNat_dvd.mp hdvdZ)
    have hζ_pow : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have h1 : (d : ℝ) * ((n : ℝ) / (d : ℝ)) = (n : ℝ) := mul_div_cancel₀ _ hdR_ne
      have harg : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have h1C : (d : ℂ) * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) = (n : ℂ) := by exact_mod_cast h1
        calc (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ))
          _ = 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (((n : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by ring
          _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by rw [h1C]
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [harg]
      exact Complex.exp_nat_mul_two_pi_mul_I n
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- General natural-cast evaluation of `ZMod.stdAddChar.mulShift`. -/
lemma stdAddChar_mulShift_natCast_eq_exp (q : ℕ) [NeZero q] (m n : ℕ) :
    (ZMod.stdAddChar.mulShift (n : ZMod q)) (m : ZMod q) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((m : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hm0 : (m : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [AddChar.mulShift_apply, hm0, mul_zero, AddChar.map_zero_eq_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((m : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) =
        ((n * m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  · have hlt : 1 < q := by
      have hpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      omega
    have : Fact (1 < q) := ⟨hlt⟩
    rw [AddChar.mulShift_apply]
    have hcast : (n : ZMod q) * (m : ZMod q) = ((n * m : ℕ) : ZMod q) := by push_cast; rfl
    have hnsmul : ((n * m : ℕ) : ZMod q) = (n * m) • (1 : ZMod q) := by simp
    rw [hcast, hnsmul, AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
      ← Complex.exp_nat_mul, ZMod.val_one]
    push_cast
    congr 1
    ring

/-- Integer coprimality is preserved under replacing `q₀` by `d * q₀` when `rad(d) ⊆ rad(q₀)`. -/
lemma isCoprime_int_mul_same_radical {q₀ d : ℕ} (_hq₀ : 0 < q₀) (_hd : 0 < d)
    (hrad : ∀ p, p.Prime → p ∣ d → p ∣ q₀) (x : ℤ) :
    IsCoprime x ((d * q₀ : ℕ) : ℤ) ↔ IsCoprime x (q₀ : ℤ) := by
  have hint_iff : ∀ k : ℕ, IsCoprime x (k : ℤ) ↔ Nat.Coprime x.natAbs k := by
    intro k
    rcases Int.natAbs_eq x with hx | hx
    · conv_lhs => rw [hx]
      exact Nat.isCoprime_iff_coprime
    · conv_lhs => rw [hx]
      have hneg : IsCoprime (-(x.natAbs : ℤ)) (k : ℤ) ↔ IsCoprime (x.natAbs : ℤ) (k : ℤ) :=
        ⟨fun ⟨u, v, h⟩ => ⟨-u, v, by linear_combination h⟩,
          fun ⟨u, v, h⟩ => ⟨-u, v, by linear_combination h⟩⟩
      rw [hneg]
      exact Nat.isCoprime_iff_coprime
  rw [hint_iff, hint_iff]
  constructor
  · intro h
    exact h.coprime_mul_left_right
  · intro h
    refine Nat.Coprime.mul_right ?_ h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp_prime, hp_g⟩ := Nat.exists_prime_and_dvd hne1
    have hp_x : p ∣ x.natAbs := dvd_trans hp_g (Nat.gcd_dvd_left _ _)
    have hp_d : p ∣ d := dvd_trans hp_g (Nat.gcd_dvd_right _ _)
    have hp_q₀ : p ∣ q₀ := hrad p hp_prime hp_d
    exact hp_prime.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hp_x hp_q₀)

/-- When `rad(d) ⊆ rad(q₀)`, `changeLevel` preserves integer-cast evaluations unconditionally. -/
lemma changeLevel_apply_of_same_radical {q₀ d : ℕ} (hq₀ : 0 < q₀) (hd : 0 < d)
    (hrad : ∀ p, p.Prime → p ∣ d → p ∣ q₀) (hdvd : q₀ ∣ d * q₀)
    (ψ : DirichletCharacter ℂ q₀) (x : ℤ) :
    (DirichletCharacter.changeLevel hdvd ψ) (x : ZMod (d * q₀)) = ψ (x : ZMod q₀) := by
  by_cases hcop : IsCoprime x ((d * q₀ : ℕ) : ℤ)
  · exact DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdvd hcop
  · have hcop₀ : ¬ IsCoprime x (q₀ : ℤ) :=
      fun h => hcop ((isCoprime_int_mul_same_radical hq₀ hd hrad x).mpr h)
    rw [(DirichletCharacter.apply_eq_zero_iff _ x).mpr hcop,
      (DirichletCharacter.apply_eq_zero_iff _ x).mpr hcop₀]

/-- For squarefree `N`, `gcd(N, d * q₀) = gcd(N, q₀)` whenever every prime dividing `d` divides `q₀`. -/
lemma gcd_mul_eq_gcd_of_same_radical_squarefree {N q₀ d : ℕ} (hsf : Squarefree N)
    (hrad : ∀ p, p.Prime → p ∣ d → p ∣ q₀) :
    Nat.gcd N (d * q₀) = Nat.gcd N q₀ := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left N (d * q₀)) ?_
    set g := Nat.gcd N (d * q₀)
    have hsf_g : Squarefree g := hsf.squarefree_of_dvd (Nat.gcd_dvd_left N (d * q₀))
    have hg_ne0 : g ≠ 0 := by
      rintro h0
      have hN0 : N = 0 := Nat.eq_zero_of_zero_dvd (h0 ▸ Nat.gcd_dvd_left N (d * q₀))
      exact hsf.ne_zero hN0
    rw [← Nat.prod_primeFactors_of_squarefree hsf_g]
    -- Show pairwise coprime prime factors of `g` each divide `q₀`
    have hprime_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ q₀) → (∏ p ∈ s, p) ∣ q₀ := by
      intro s
      refine Finset.induction_on s (by simp) (fun p t hpt ih hs => ?_)
      rw [Finset.prod_insert hpt]
      have hp := hs p (Finset.mem_insert_self p t)
      have ht := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
      have hcop_pt : Nat.Coprime p (∏ r ∈ t, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_p := (hs r (Finset.mem_insert_of_mem hr)).1
        exact (hp.1.coprime_iff_not_dvd).mpr fun hdvd =>
          hpt ((Nat.prime_dvd_prime_iff_eq hp.1 hr_p).mp hdvd ▸ hr)
      exact hcop_pt.mul_dvd_of_dvd_of_dvd hp.2 ht
    refine hprime_dvd g.primeFactors (fun p hp => ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_g : p ∣ g := Nat.dvd_of_mem_primeFactors hp
    have hp_dq : p ∣ d * q₀ := dvd_trans hp_g (Nat.gcd_dvd_right N (d * q₀))
    refine ⟨hp_prime, ?_⟩
    rcases hp_prime.dvd_mul.mp hp_dq with hpd | hpq
    · exact hrad p hp_prime hpd
    · exact hpq
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left N q₀)
      (dvd_trans (Nat.gcd_dvd_right N q₀) (dvd_mul_left q₀ d))

/-- **Same-radical scaling of `charTwistWeight`**: when every prime factor of `d` divides `q₀`,
`charTwistWeight (d * q₀) (changeLevel hdvd ψ) n = if d ∣ n then d * charTwistWeight q₀ ψ (n / d) else 0`. -/
lemma charTwistWeight_same_radical {q₀ d : ℕ} (hq₀ : 0 < q₀) (hd : 0 < d)
    [NeZero q₀] [NeZero (d * q₀)]
    (hrad : ∀ p, p.Prime → p ∣ d → p ∣ q₀) (hdvd : q₀ ∣ d * q₀)
    (ψ : DirichletCharacter ℂ q₀) (n : ℕ) :
    charTwistWeight (d * q₀) (DirichletCharacter.changeLevel hdvd ψ) n =
      if d ∣ n then (d : ℂ) * charTwistWeight q₀ ψ (n / d) else 0 := by
  -- Bijection `(r, j) ∈ Fin q₀ × Fin d ↦ ((r.val + q₀ * j.val : ℕ) : ZMod (d * q₀))`
  let Φ : Fin q₀ × Fin d → ZMod (d * q₀) :=
    fun p => ((p.1.val + q₀ * p.2.val : ℕ) : ZMod (d * q₀))
  have hbound : ∀ p : Fin q₀ × Fin d, p.1.val + q₀ * p.2.val < d * q₀ := by
    rintro ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
    have hj1 : j + 1 ≤ d := hj
    calc r + q₀ * j < q₀ + q₀ * j := Nat.add_lt_add_right hr _
      _ = q₀ * (j + 1) := by ring
      _ ≤ q₀ * d := Nat.mul_le_mul_left q₀ hj1
      _ = d * q₀ := mul_comm q₀ d
  have hΦ_val : ∀ p : Fin q₀ × Fin d, (Φ p).val = p.1.val + q₀ * p.2.val :=
    fun p => ZMod.val_natCast_of_lt (hbound p)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨j₂, hj₂⟩⟩ h
    have hv := congr_arg ZMod.val h
    rw [hΦ_val, hΦ_val] at hv
    have hr_eq : r₁ = r₂ := by
      have hmod := congr_arg (· % q₀) hv
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod
      exact hmod
    subst hr_eq
    have hj_eq : j₁ = j₂ :=
      Nat.eq_of_mul_eq_mul_left hq₀ (Nat.add_left_cancel hv)
    subst hj_eq
    rfl
  let eΦ : Fin q₀ × Fin d ≃ ZMod (d * q₀) :=
    Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hΦ_inj, by simp [ZMod.card, mul_comm]⟩)
  unfold charTwistWeight gaussSum
  rw [← Equiv.sum_comp eΦ, Fintype.sum_prod_type]
  have hterm : ∀ (r : Fin q₀) (j : Fin d),
      (DirichletCharacter.changeLevel hdvd ψ) (eΦ (r, j)) *
        (ZMod.stdAddChar.mulShift (n : ZMod (d * q₀))) (eΦ (r, j)) =
      ψ (r.val : ZMod q₀) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((r.val : ℝ) / ((d * q₀ : ℕ) : ℝ) : ℝ) : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j.val : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
    intro r j
    change (DirichletCharacter.changeLevel hdvd ψ) (((r.val + q₀ * j.val : ℕ) : ZMod (d * q₀))) *
      (ZMod.stdAddChar.mulShift (n : ZMod (d * q₀))) (((r.val + q₀ * j.val : ℕ) : ZMod (d * q₀))) = _
    have hchar :
        (DirichletCharacter.changeLevel hdvd ψ) (((r.val + q₀ * j.val : ℕ) : ZMod (d * q₀))) =
          ψ (r.val : ZMod q₀) := by
      have h1 := changeLevel_apply_of_same_radical hq₀ hd hrad hdvd ψ ((r.val + q₀ * j.val : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h1
      rw [h1]
      congr 1
      push_cast
      simp
    rw [hchar, stdAddChar_mulShift_natCast_eq_exp]
    have hq₀R_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
    have hdR_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hdiv : (((r.val + q₀ * j.val : ℕ) : ℝ) / ((d * q₀ : ℕ) : ℝ)) =
        (r.val : ℝ) / ((d * q₀ : ℕ) : ℝ) + (j.val : ℝ) / (d : ℝ) := by
      push_cast
      rw [add_div]
      congr 1
      field_simp [hq₀R_ne, hdR_ne]
    have hexp_arg :
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          ((((r.val + q₀ * j.val : ℕ) : ℝ) / ((d * q₀ : ℕ) : ℝ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((r.val : ℝ) / ((d * q₀ : ℕ) : ℝ) : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j.val : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
      rw [hdiv]; push_cast; ring
    rw [hexp_arg, Complex.exp_add]
    ring
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun j _ => hterm r j))]
  simp_rw [← Finset.mul_sum]
  have hsum_j :
      (∑ j : Fin d, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((j.val : ℝ) / (d : ℝ) : ℝ) : ℂ))) =
      if d ∣ n then (d : ℂ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
        (((j : ℝ) / (d : ℝ) : ℝ) : ℂ))) d]
    exact geom_sum_exp_div hd n
  simp_rw [hsum_j]
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte]
    rcases hdn with ⟨m, rfl⟩
    rw [Nat.mul_div_right m hd, ← Finset.sum_mul, mul_comm _ (d : ℂ)]
    congr 1
    -- Reindex `r : Fin q₀` to `u : ZMod q₀`
    have heqv : (∑ r : Fin q₀,
        ψ (r.val : ZMod q₀) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d * m : ℕ) : ℂ) *
            (((r.val : ℝ) / ((d * q₀ : ℕ) : ℝ) : ℝ) : ℂ))) =
      ∑ u : ZMod q₀,
        ψ u * (ZMod.stdAddChar.mulShift (m : ZMod q₀)) u := by
      let eZ : Fin q₀ ≃ ZMod q₀ :=
        { toFun := fun r => (r.val : ZMod q₀)
          invFun := fun u => ⟨u.val, u.val_lt⟩
          left_inv := fun r => by ext; exact ZMod.val_natCast_of_lt r.isLt
          right_inv := fun u => ZMod.natCast_zmod_val u }
      rw [← Equiv.sum_comp eZ]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      dsimp [eZ]
      congr 1
      rw [← AddChar.mulShift_apply, stdAddChar_mulShift_natCast_eq_exp]
      have hdC_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hq₀C_ne : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq₀.ne'
      congr 1
      push_cast
      field_simp [hdC_ne, hq₀C_ne]
    exact heqv
  · simp only [hdn, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Coprime-prime shift of `charTwistWeight`: for `p ∤ q₀`,
`charTwistWeight q₀ ψ (p * n) = ψ⁻¹ (p : ZMod q₀) * charTwistWeight q₀ ψ n`. -/
lemma charTwistWeight_mul_coprime_prime {q₀ p : ℕ} [NeZero q₀]
    (hp : p.Prime) (hpq : ¬(p ∣ q₀)) (ψ : DirichletCharacter ℂ q₀) (n : ℕ) :
    charTwistWeight q₀ ψ (p * n) = ψ⁻¹ (p : ZMod q₀) * charTwistWeight q₀ ψ n := by
  have hcop : Nat.Coprime p q₀ := hp.coprime_iff_not_dvd.mpr hpq
  let u_p : (ZMod q₀)ˣ := ZMod.unitOfCoprime p hcop
  have hu_p_val : (u_p : ZMod q₀) = (p : ZMod q₀) := ZMod.coe_unitOfCoprime p hcop
  let e_mul : ZMod q₀ ≃ ZMod q₀ :=
    { toFun := fun x => ((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀) * x
      invFun := fun x => (u_p : ZMod q₀) * x
      left_inv := fun x => by
        dsimp only
        rw [← mul_assoc, Units.mul_inv, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, Units.inv_mul, one_mul] }
  dsimp [charTwistWeight, gaussSum]
  rw [← Equiv.sum_comp e_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  dsimp [e_mul]
  have hψ_inv : ψ (((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀)) = ψ⁻¹ (p : ZMod q₀) := by
    have h1 : ψ (((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀)) * ψ (u_p : ZMod q₀) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : ψ⁻¹ (u_p : ZMod q₀) * ψ (u_p : ZMod q₀) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (Units.isUnit u_p)]
    have hne : ψ (u_p : ZMod q₀) ≠ 0 := fun h0 => by simp [h0] at h1
    rw [← hu_p_val]
    exact mul_right_cancel₀ hne (h1.trans h2.symm)
  simp only [map_mul, hψ_inv]
  have harg : ((p * n : ℕ) : ZMod q₀) * (((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀) * v) =
      (n : ZMod q₀) * v := by
    push_cast
    rw [← hu_p_val]
    calc (u_p : ZMod q₀) * (n : ZMod q₀) * (((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀) * v)
      _ = ((u_p : ZMod q₀) * ((u_p⁻¹ : (ZMod q₀)ˣ) : ZMod q₀)) * ((n : ZMod q₀) * v) := by ring
      _ = (n : ZMod q₀) * v := by rw [Units.mul_inv, one_mul]
  rw [harg, mul_assoc]

lemma charTwistWeight_mul_coprime_prime_pow {q₀ p : ℕ} [NeZero q₀]
    (hp : p.Prime) (hpq : ¬(p ∣ q₀)) (ψ : DirichletCharacter ℂ q₀) (j n : ℕ) :
    charTwistWeight q₀ ψ (p ^ j * n) = (ψ⁻¹ (p : ZMod q₀)) ^ j * charTwistWeight q₀ ψ n := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hmul : p ^ (j + 1) * n = p * (p ^ j * n) := by rw [pow_succ']; ring
      rw [hmul, charTwistWeight_mul_coprime_prime hp hpq ψ (p ^ j * n), ih, pow_succ']
      ring

/-- Prime-power Ramanujan sum `∑_{v ∈ (ZMod p^α)ˣ} e^{2π i n v / p^α} = p^α 1_{p^α ∣ n} - p^{α-1} 1_{p^{α-1} ∣ n}`. -/
lemma prime_pow_ramanujan_sum {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) [NeZero (p ^ α)] (n : ℕ) :
    (∑ v : ZMod (p ^ α),
      (if IsUnit v then (1 : ℂ) else 0) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((v.val : ℝ) / ((p ^ α : ℕ) : ℝ) : ℝ) : ℂ))) =
    (if p ^ α ∣ n then ((p ^ α : ℕ) : ℂ) else 0) -
      (if p ^ (α - 1) ∣ n then ((p ^ (α - 1) : ℕ) : ℂ) else 0) := by
  let f : ℕ → ℂ := fun k =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
      (((k : ℝ) / ((p ^ α : ℕ) : ℝ) : ℝ) : ℂ))
  -- Reindex `v : ZMod (p^α)` to `k ∈ Finset.range (p^α)`
  have hreidx :
      (∑ v : ZMod (p ^ α), (if IsUnit v then (1 : ℂ) else 0) * f v.val) =
      ∑ k ∈ Finset.range (p ^ α), (if ¬(p ∣ k) then f k else 0) := by
    let eZ : Fin (p ^ α) ≃ ZMod (p ^ α) :=
      { toFun := fun r => (r.val : ZMod (p ^ α))
        invFun := fun v => ⟨v.val, v.val_lt⟩
        left_inv := fun r => by ext; exact ZMod.val_natCast_of_lt r.isLt
        right_inv := fun v => ZMod.natCast_zmod_val v }
    rw [← Equiv.sum_comp eZ]
    change (∑ i : Fin (p ^ α),
      (if IsUnit (i.val : ZMod (p ^ α)) then (1 : ℂ) else 0) *
        f ((i.val : ZMod (p ^ α)).val)) = _
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (if IsUnit (k : ZMod (p ^ α)) then (1 : ℂ) else 0) *
          f ((k : ZMod (p ^ α)).val)) (p ^ α)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hlt : k < p ^ α := Finset.mem_range.mp hk
    rw [ZMod.val_natCast_of_lt hlt]
    have hunit_iff : IsUnit (k : ZMod (p ^ α)) ↔ ¬(p ∣ k) := by
      rw [ZMod.isUnit_iff_coprime]
      constructor
      · intro hcop hpk
        have hp_pow : p ∣ p ^ α := dvd_pow_self p (by omega)
        have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk hp_pow
        exact hp.not_dvd_one hp1
      · intro hpk
        exact ((hp.coprime_iff_not_dvd).mpr hpk).symm.pow_right α
    by_cases hpk : p ∣ k
    · have hnu : ¬ IsUnit (k : ZMod (p ^ α)) := fun hu => (hunit_iff.mp hu) hpk
      simp [hpk, hnu]
    · have hu : IsUnit (k : ZMod (p ^ α)) := hunit_iff.mpr hpk
      simp [hpk, hu]
  rw [hreidx]
  have hpow_split : p * p ^ (α - 1) = p ^ α := by
    rw [← pow_succ', Nat.sub_add_cancel hα]
  have hsplit_sum :
      (∑ k ∈ Finset.range (p ^ α), f k) =
      (∑ k ∈ Finset.range (p ^ α), if ¬(p ∣ k) then f k else 0) +
        (∑ k ∈ (Finset.range (p ^ α)).filter (p ∣ ·), f k) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hpk : p ∣ k <;> simp [hpk]
  have hfilter_eq :
      (Finset.range (p ^ α)).filter (p ∣ ·) =
        (Finset.range (p ^ (α - 1))).image (fun j => p * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk_lt, j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [← hpow_split] at hk_lt
      exact Nat.lt_of_mul_lt_mul_left hk_lt
    · rintro ⟨j, hj_lt, rfl⟩
      refine ⟨?_, dvd_mul_right p j⟩
      rw [← hpow_split]
      exact Nat.mul_lt_mul_of_pos_left hj_lt hp.pos
  have hmult_sum :
      (∑ k ∈ (Finset.range (p ^ α)).filter (p ∣ ·), f k) =
      if p ^ (α - 1) ∣ n then ((p ^ (α - 1) : ℕ) : ℂ) else 0 := by
    rw [hfilter_eq, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hpR_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpowR_ne : ((p ^ (α - 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast pow_ne_zero (α - 1) hp.ne_zero
    have hf_pj : ∀ j : ℕ, f (p * j) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
          (((j : ℝ) / ((p ^ (α - 1) : ℕ) : ℝ) : ℝ) : ℂ)) := by
      intro j
      dsimp [f]
      congr 1
      have hdiv : (((p * j : ℕ) : ℝ) / ((p ^ α : ℕ) : ℝ)) =
          (j : ℝ) / ((p ^ (α - 1) : ℕ) : ℝ) := by
        rw [← hpow_split]
        push_cast
        field_simp [hpR_ne, hpowR_ne]
      rw [hdiv]
    simp_rw [hf_pj]
    exact geom_sum_exp_div (pow_pos hp.pos (α - 1)) n
  have hfull_sum :
      (∑ k ∈ Finset.range (p ^ α), f k) =
      if p ^ α ∣ n then ((p ^ α : ℕ) : ℂ) else 0 :=
    geom_sum_exp_div (pow_pos hp.pos α) n
  rw [hfull_sum, hmult_sum] at hsplit_sum
  linear_combination -hsplit_sum

/-- **Coprime prime-power factorization of `charTwistWeight`**: for `p` prime, `α ≥ 1`, `p ∤ q₀`,
and `hdvd : q₀ ∣ p^α * q₀`, `charTwistWeight (p^α * q₀) (changeLevel hdvd ψ) n` factors into
`ψ(p^α) * charTwistWeight q₀ ψ n` times the Ramanujan sum `p^α 1_{p^α ∣ n} - p^{α-1} 1_{p^{α-1} ∣ n}`. -/
lemma charTwistWeight_coprime_prime_pow {q₀ p α : ℕ} (hq₀ : 0 < q₀)
    (hp : p.Prime) (hα : 1 ≤ α) (hpq : ¬(p ∣ q₀))
    [NeZero q₀] [NeZero (p ^ α)] [NeZero (p ^ α * q₀)]
    (hdvd : q₀ ∣ p ^ α * q₀) (ψ : DirichletCharacter ℂ q₀) (n : ℕ) :
    charTwistWeight (p ^ α * q₀) (DirichletCharacter.changeLevel hdvd ψ) n =
      ψ ((p ^ α : ℕ) : ZMod q₀) * charTwistWeight q₀ ψ n *
        ((if p ^ α ∣ n then ((p ^ α : ℕ) : ℂ) else 0) -
          (if p ^ (α - 1) ∣ n then ((p ^ (α - 1) : ℕ) : ℂ) else 0)) := by
  have hcop : Nat.Coprime (p ^ α) q₀ := (hp.coprime_iff_not_dvd.mpr hpq).pow_left α
  have hu_pα : IsUnit ((p ^ α : ℕ) : ZMod q₀) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hu_q₀ : IsUnit ((q₀ : ℕ) : ZMod (p ^ α)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
  -- CRT bijection `Φ : ZMod q₀ × ZMod (p^α) → ZMod (p^α * q₀)`
  let Φ : ZMod q₀ × ZMod (p ^ α) → ZMod (p ^ α * q₀) :=
    fun x => ((p ^ α * x.1.val + q₀ * x.2.val : ℕ) : ZMod (p ^ α * q₀))
  have hcast_q₀ : ∀ x : ZMod q₀ × ZMod (p ^ α),
      ((p ^ α * x.1.val + q₀ * x.2.val : ℕ) : ZMod q₀) = ((p ^ α : ℕ) : ZMod q₀) * x.1 := by
    intro x
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  have hcast_pα : ∀ x : ZMod q₀ × ZMod (p ^ α),
      ((p ^ α * x.1.val + q₀ * x.2.val : ℕ) : ZMod (p ^ α)) = ((q₀ : ℕ) : ZMod (p ^ α)) * x.2 := by
    intro x
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      ZMod.natCast_zmod_val]
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    have h1 := congr_arg (ZMod.castHom (dvd_mul_left q₀ (p ^ α)) (ZMod q₀)) h
    simp only [Φ, map_natCast] at h1
    rw [hcast_q₀ (u₁, v₁), hcast_q₀ (u₂, v₂)] at h1
    have hu_eq : u₁ = u₂ := hu_pα.mul_left_cancel h1
    have h2 := congr_arg (ZMod.castHom (dvd_mul_right (p ^ α) q₀) (ZMod (p ^ α))) h
    simp only [Φ, map_natCast] at h2
    rw [hcast_pα (u₁, v₁), hcast_pα (u₂, v₂)] at h2
    have hv_eq : v₁ = v₂ := hu_q₀.mul_left_cancel h2
    exact Prod.ext hu_eq hv_eq
  let eΦ : ZMod q₀ × ZMod (p ^ α) ≃ ZMod (p ^ α * q₀) :=
    Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr
      ⟨hΦ_inj, by simp [ZMod.card, mul_comm]⟩)
  unfold charTwistWeight gaussSum
  rw [← Equiv.sum_comp eΦ, Fintype.sum_prod_type]
  have hterm : ∀ (u : ZMod q₀) (v : ZMod (p ^ α)),
      (DirichletCharacter.changeLevel hdvd ψ) (eΦ (u, v)) *
        (ZMod.stdAddChar.mulShift (n : ZMod (p ^ α * q₀))) (eΦ (u, v)) =
      (ψ ((p ^ α : ℕ) : ZMod q₀) *
        (ψ u * (ZMod.stdAddChar.mulShift (n : ZMod q₀)) u)) *
        ((if IsUnit v then (1 : ℂ) else 0) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((v.val : ℝ) / ((p ^ α : ℕ) : ℝ) : ℝ) : ℂ))) := by
    intro u v
    set m : ℕ := p ^ α * u.val + q₀ * v.val
    have hchar :
        (DirichletCharacter.changeLevel hdvd ψ) (m : ZMod (p ^ α * q₀)) =
          ψ ((p ^ α : ℕ) : ZMod q₀) * ψ u * (if IsUnit v then (1 : ℂ) else 0) := by
      have hm_unit_iff : Nat.Coprime m (p ^ α * q₀) ↔ IsUnit u ∧ IsUnit v := by
        rw [Nat.coprime_mul_iff_right]
        have hm_pα : Nat.Coprime m (p ^ α) ↔ IsUnit v := by
          rw [← ZMod.isUnit_iff_coprime, hcast_pα (u, v)]
          exact ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => hu_q₀.mul h⟩
        have hm_q₀ : Nat.Coprime m q₀ ↔ IsUnit u := by
          rw [← ZMod.isUnit_iff_coprime, hcast_q₀ (u, v)]
          exact ⟨fun h => (IsUnit.mul_iff.mp h).2, fun h => hu_pα.mul h⟩
        rw [hm_pα, hm_q₀, and_comm]
      by_cases huv : IsUnit u ∧ IsUnit v
      · have hcop_m : IsCoprime (m : ℤ) ((p ^ α * q₀ : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (hm_unit_iff.mpr huv)
        have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdvd hcop_m
        simp only [Int.cast_natCast] at hcl
        rw [hcl, hcast_q₀ (u, v), map_mul]
        simp only [huv.2, ↓reduceIte, mul_one]
      · have hncop_m : ¬ IsCoprime (m : ℤ) ((p ^ α * q₀ : ℕ) : ℤ) :=
          fun hc => huv (hm_unit_iff.mp (Nat.isCoprime_iff_coprime.mp hc))
        have hzero := (DirichletCharacter.apply_eq_zero_iff
          (DirichletCharacter.changeLevel hdvd ψ) (m : ℤ)).mpr hncop_m
        simp only [Int.cast_natCast] at hzero
        rw [hzero]
        by_cases hv_u : IsUnit v
        · have hnu : ¬ IsUnit u := fun hu_u => huv ⟨hu_u, hv_u⟩
          simp [MulChar.map_nonunit ψ hnu]
        · simp [hv_u]
    have hadd :
        (ZMod.stdAddChar.mulShift (n : ZMod (p ^ α * q₀))) (m : ZMod (p ^ α * q₀)) =
          (ZMod.stdAddChar.mulShift (n : ZMod q₀)) u *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
              (((v.val : ℝ) / ((p ^ α : ℕ) : ℝ) : ℝ) : ℂ)) := by
      rw [stdAddChar_mulShift_natCast_eq_exp, stdAddChar_mulShift_nat_eq_exp]
      have hpαR_ne : ((p ^ α : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero α hp.ne_zero
      have hq₀R_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
      have hdiv : ((m : ℝ) / ((p ^ α * q₀ : ℕ) : ℝ)) =
          (u.val : ℝ) / (q₀ : ℝ) + (v.val : ℝ) / ((p ^ α : ℕ) : ℝ) := by
        dsimp [m]
        push_cast
        rw [add_div]
        have h1 : (p : ℝ) ^ α * (u.val : ℝ) / ((p : ℝ) ^ α * (q₀ : ℝ)) =
            (u.val : ℝ) / (q₀ : ℝ) := by
          have hp_ne : (p : ℝ) ^ α ≠ 0 := by exact_mod_cast hpαR_ne
          field_simp [hp_ne, hq₀R_ne]
        have h2 : (q₀ : ℝ) * (v.val : ℝ) / ((p : ℝ) ^ α * (q₀ : ℝ)) =
            (v.val : ℝ) / (p : ℝ) ^ α := by
          have hp_ne : (p : ℝ) ^ α ≠ 0 := by exact_mod_cast hpαR_ne
          field_simp [hp_ne, hq₀R_ne]
        rw [h1, h2]
      have hexp :
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((m : ℝ) / ((p ^ α * q₀ : ℕ) : ℝ) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((u.val : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            (((v.val : ℝ) / ((p ^ α : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [hdiv]; push_cast; ring
      rw [hexp, Complex.exp_add]
    change (DirichletCharacter.changeLevel hdvd ψ) (m : ZMod (p ^ α * q₀)) *
      (ZMod.stdAddChar.mulShift (n : ZMod (p ^ α * q₀))) (m : ZMod (p ^ α * q₀)) = _
    rw [hchar, hadd]
    ring
  rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hterm u v))]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum, prime_pow_ramanujan_sum hp hα n]

end CharacterWeightIdentities


section CompletedLSeriesMultipliers

/-- Individual completed Dirichlet series summand at level scale `M`. -/
def dirichletTerm (M : ℕ) (B : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  ((Real.sqrt (M : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * B n / (n : ℂ) ^ s

/-- Entire functions that are uniformly bounded on every closed vertical strip `a ≤ Re(s) ≤ b`. -/
def IsEntireStripBounded (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ ∧
    ∀ a b : ℝ, a ≤ b → ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Φ s‖ ≤ K

lemma IsEntireStripBounded.const (c : ℂ) : IsEntireStripBounded (fun _ => c) :=
  ⟨differentiable_const c, fun _ _ _ => ⟨‖c‖ + 1, by positivity, fun _ _ _ => by linarith⟩⟩

lemma IsEntireStripBounded.add {Φ Ψ : ℂ → ℂ}
    (hΦ : IsEntireStripBounded Φ) (hΨ : IsEntireStripBounded Ψ) :
    IsEntireStripBounded (fun s => Φ s + Ψ s) := by
  refine ⟨hΦ.1.add hΨ.1, fun a b hab => ?_⟩
  obtain ⟨K₁, hK₁, hbd₁⟩ := hΦ.2 a b hab
  obtain ⟨K₂, hK₂, hbd₂⟩ := hΨ.2 a b hab
  exact ⟨K₁ + K₂, add_pos hK₁ hK₂, fun s ha hb =>
    (norm_add_le _ _).trans (add_le_add (hbd₁ s ha hb) (hbd₂ s ha hb))⟩

lemma IsEntireStripBounded.sub {Φ Ψ : ℂ → ℂ}
    (hΦ : IsEntireStripBounded Φ) (hΨ : IsEntireStripBounded Ψ) :
    IsEntireStripBounded (fun s => Φ s - Ψ s) := by
  refine ⟨hΦ.1.sub hΨ.1, fun a b hab => ?_⟩
  obtain ⟨K₁, hK₁, hbd₁⟩ := hΦ.2 a b hab
  obtain ⟨K₂, hK₂, hbd₂⟩ := hΨ.2 a b hab
  exact ⟨K₁ + K₂, add_pos hK₁ hK₂, fun s ha hb =>
    (norm_sub_le _ _).trans (add_le_add (hbd₁ s ha hb) (hbd₂ s ha hb))⟩

lemma IsEntireStripBounded.mul {Φ Ψ : ℂ → ℂ}
    (hΦ : IsEntireStripBounded Φ) (hΨ : IsEntireStripBounded Ψ) :
    IsEntireStripBounded (fun s => Φ s * Ψ s) := by
  refine ⟨hΦ.1.mul hΨ.1, fun a b hab => ?_⟩
  obtain ⟨K₁, hK₁, hbd₁⟩ := hΦ.2 a b hab
  obtain ⟨K₂, hK₂, hbd₂⟩ := hΨ.2 a b hab
  exact ⟨K₁ * K₂, mul_pos hK₁ hK₂, fun s ha hb => by
    rw [norm_mul]
    exact mul_le_mul (hbd₁ s ha hb) (hbd₂ s ha hb) (norm_nonneg _) hK₁.le⟩

lemma IsEntireStripBounded.ofReal_cpow_affine {base : ℝ} (hbase : 1 ≤ base) (a_r b_r : ℝ) :
    IsEntireStripBounded (fun s => ((base : ℝ) : ℂ) ^ ((a_r : ℂ) * s + (b_r : ℂ))) := by
  have hbase_pos : 0 < base := zero_lt_one.trans_le hbase
  have hbaseC_ne : ((base : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbase_pos.ne'
  refine ⟨?_, fun a b _hab => ?_⟩
  · have h_eq : (fun s : ℂ => ((base : ℝ) : ℂ) ^ ((a_r : ℂ) * s + (b_r : ℂ))) =
        fun s : ℂ => Complex.exp (Complex.log ((base : ℝ) : ℂ) * ((a_r : ℂ) * s + (b_r : ℂ))) := by
      ext s
      exact Complex.cpow_def_of_ne_zero hbaseC_ne _
    rw [h_eq]
    exact (((differentiable_id.const_mul (a_r : ℂ)).add_const (b_r : ℂ)).const_mul _).cexp
  · set R : ℝ := |a_r| * max |a| |b| + |b_r|
    refine ⟨base ^ R + 1, by positivity, fun s ha hb => ?_⟩
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hbase_pos]
    have hre : ((a_r : ℂ) * s + (b_r : ℂ)).re = a_r * s.re + b_r := by
      simp [Complex.mul_re]
    rw [hre]
    have hs_abs : |s.re| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
        by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have hexp_le : a_r * s.re + b_r ≤ R := by
      calc a_r * s.re + b_r
        _ ≤ |a_r * s.re| + |b_r| := add_le_add (le_abs_self _) (le_abs_self _)
        _ = |a_r| * |s.re| + |b_r| := by rw [abs_mul]
        _ ≤ |a_r| * max |a| |b| + |b_r| := by gcongr
    have hrpow : base ^ (a_r * s.re + b_r) ≤ base ^ R :=
      Real.rpow_le_rpow_of_exponent_le hbase hexp_le
    linarith

/-- Multiplying a `CompletedLSeries` by an entire strip-bounded function `Φ` preserves entireness
and finite order in vertical strips. -/
lemma CompletedLSeries.of_entireStripBounded_mul {M₀ M₁ : ℕ} {B₀ B₁ : ℕ → ℂ}
    {Λ₀ Φ : ℂ → ℂ} (hΛ₀ : CompletedLSeries M₀ B₀ Λ₀) (hΦ : IsEntireStripBounded Φ)
    (hsum : ∃ σ₁ : ℝ, ∀ s : ℂ, σ₁ < s.re →
      HasSum (dirichletTerm M₁ B₁ s) (Φ s * Λ₀ s)) :
    CompletedLSeries M₁ B₁ (fun s => Φ s * Λ₀ s) where
  entire := hΦ.1.mul hΛ₀.entire
  finite_order := fun a b hab => by
    obtain ⟨N_ord, C, B_ord, hC, hB, hbd⟩ := hΛ₀.finite_order a b hab
    obtain ⟨K, hK, hKbd⟩ := hΦ.2 a b hab
    refine ⟨N_ord, K * C, B_ord, mul_pos hK hC, hB, fun s ha hb => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hKbd s ha hb) (hbd s ha hb) (norm_nonneg _) hK.le
  hasSum_right := hsum

lemma prime_cpow_eq_exp_log {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (p : ℂ) ^ z = Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) * z) := by
  have hpR_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpC : (p : ℂ) = ((p : ℝ) : ℂ) := by push_cast; rfl
  rw [hpC, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpR_pos.ne'),
    ← Complex.ofReal_log hpR_pos.le]

lemma prime_pow_cpow_eq_exp_log {p : ℕ} (hp : p.Prime) (j : ℕ) (z : ℂ) :
    ((p ^ j : ℕ) : ℂ) ^ z = Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) * ((j : ℂ) * z)) := by
  have hpj_pos : 0 < ((p ^ j : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos j
  have hpjC : ((p ^ j : ℕ) : ℂ) = (((p ^ j : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hpjC, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpj_pos.ne'),
    ← Complex.ofReal_log hpj_pos.le]
  have hlog : Real.log ((p ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log (p : ℝ) := by
    push_cast
    exact Real.log_pow (p : ℝ) j
  rw [hlog]
  push_cast
  congr 1
  ring

lemma prime_natPow_eq_exp_log {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p : ℂ) ^ m = Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) * (m : ℂ)) := by
  rw [← Complex.cpow_natCast (p : ℂ) m, prime_cpow_eq_exp_log hp]

/-- Divisibility-reindexed `HasSum` for `dirichletTerm`: if `B₁` vanishes off multiples of `d > 0`,
`B₁ (d * m) = C * B₀ m` (`B₀ 0 = 0`), and `√M₁ = r * √M₀` (`r > 0`), then summing `B₁` at level `M₁`
multiplies the level-`M₀` sum of `B₀` by `(r^s / d^s) * C`. -/
lemma hasSum_dirichletTerm_dvd {M₀ M₁ d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) (hsqrt : Real.sqrt (M₁ : ℝ) = r * Real.sqrt (M₀ : ℝ))
    {B₀ B₁ : ℕ → ℂ} (hB₀0 : B₀ 0 = 0) {C : ℂ}
    (hB₁_zero : ∀ n : ℕ, ¬(d ∣ n) → B₁ n = 0)
    (hB₁_mul : ∀ m : ℕ, B₁ (d * m) = C * B₀ m)
    {s V : ℂ} (hsum₀ : HasSum (dirichletTerm M₀ B₀ s) V) :
    HasSum (dirichletTerm M₁ B₁ s) ((((r : ℝ) : ℂ) ^ s / (d : ℂ) ^ s * C) * V) := by
  have hd_inj : Function.Injective (fun m : ℕ => d * m) := mul_right_injective₀ hd.ne'
  have hoff : ∀ n ∉ Set.range (fun m : ℕ => d * m), dirichletTerm M₁ B₁ s n = 0 := by
    intro n hn
    have hnd : ¬(d ∣ n) := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [dirichletTerm, hB₁_zero n hnd]
  rw [← Function.Injective.hasSum_iff hd_inj hoff]
  refine (hsum₀.mul_left (((r : ℝ) : ℂ) ^ s / (d : ℂ) ^ s * C)).congr_fun (fun m => ?_)
  rcases eq_or_ne m 0 with rfl | hm
  · have hB₁0 : B₁ 0 = 0 := by simpa [hB₀0] using hB₁_mul 0
    simp [dirichletTerm, hB₁0, hB₀0]
  · dsimp [dirichletTerm]
    rw [hB₁_mul m, hsqrt]
    have hM_split : (r * Real.sqrt (M₀ : ℝ) / (2 * Real.pi)) =
        r * (Real.sqrt (M₀ : ℝ) / (2 * Real.pi)) := by ring
    rw [hM_split, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hr.le (by positivity) s]
    have hdm_cpow : (((d * m : ℕ) : ℂ) ^ s) = (d : ℂ) ^ s * (m : ℂ) ^ s := by
      have hcast : ((d * m : ℕ) : ℂ) = ((d : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg m) s]
      push_cast; rfl
    rw [hdm_cpow]
    have hd_cpow_ne : (d : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (Nat.cast_ne_zero.mpr hd.ne')
    have hm_cpow_ne : (m : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (Nat.cast_ne_zero.mpr hm)
    field_simp [hd_cpow_ne, hm_cpow_ne]

end CompletedLSeriesMultipliers

section TwistReduction

/-- Classical Gauss-sum product identity `τ(ψ⁻¹) * τ(ψ) = ψ(-1) * q` for a primitive Dirichlet
character `ψ` modulo `q ≥ 1`. -/
lemma gaussSum_inv_mul_gaussSum_eq {q : ℕ} (hq : 0 < q) [NeZero q]
    {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive) :
    gaussSum ψ⁻¹ ZMod.stdAddChar * gaussSum ψ ZMod.stdAddChar =
      ψ (-1 : ZMod q) * (q : ℂ) := by
  have hshift : ∀ u : ZMod q,
      ψ⁻¹ u * gaussSum ψ ZMod.stdAddChar =
        ∑ v : ZMod q, ψ v * ZMod.stdAddChar (v * u) := by
    intro u
    rw [← gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hψ u]
    dsimp [gaussSum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_comm u v]
  calc gaussSum ψ⁻¹ ZMod.stdAddChar * gaussSum ψ ZMod.stdAddChar
    _ = ∑ u : ZMod q, (ψ⁻¹ u * gaussSum ψ ZMod.stdAddChar) * ZMod.stdAddChar u := by
        dsimp [gaussSum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun u _ => by ring)
    _ = ∑ u : ZMod q, ∑ v : ZMod q, ψ v * (ZMod.stdAddChar (v * u) * ZMod.stdAddChar u) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [hshift u, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun v _ => by ring)
    _ = ∑ v : ZMod q, ψ v * (∑ u : ZMod q, ZMod.stdAddChar ((v + 1) * u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [← AddChar.map_add_eq_mul]
        have hring : v * u + u = (v + 1) * u := by ring
        rw [hring]
    _ = ψ (-1 : ZMod q) * (q : ℂ) := by
        have hinner : ∀ v : ZMod q,
            (∑ u : ZMod q, ZMod.stdAddChar ((v + 1) * u)) =
              if v = -1 then (q : ℂ) else 0 := by
          intro v
          let eZ : Fin q ≃ ZMod q :=
            { toFun := fun r => (r.val : ZMod q)
              invFun := fun u => ⟨u.val, u.val_lt⟩
              left_inv := fun r => by ext; exact ZMod.val_natCast_of_lt r.isLt
              right_inv := fun u => ZMod.natCast_zmod_val u }
          have hval_cast : ((v + 1).val : ZMod q) = v + 1 := ZMod.natCast_zmod_val (v + 1)
          have hsum_eq :
              (∑ u : ZMod q, ZMod.stdAddChar ((v + 1) * u)) =
                ∑ j ∈ Finset.range q,
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((v + 1).val : ℕ) : ℂ) *
                    (((j : ℝ) / (q : ℝ) : ℝ) : ℂ)) := by
            rw [← Equiv.sum_comp eZ]
            change (∑ r : Fin q, ZMod.stdAddChar ((v + 1) * (r.val : ZMod q))) = _
            rw [Fin.sum_univ_eq_sum_range
              (fun j : ℕ => ZMod.stdAddChar ((v + 1) * (j : ZMod q))) q]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            conv_lhs => rw [← hval_cast]
            simpa only [AddChar.mulShift_apply] using
              stdAddChar_mulShift_natCast_eq_exp q j ((v + 1).val)
          rw [hsum_eq, geom_sum_exp_div hq ((v + 1).val)]
          have hdvd_iff : q ∣ (v + 1).val ↔ v = -1 := by
            constructor
            · intro hq_dvd
              have h0 : (v + 1).val = 0 :=
                Nat.eq_zero_of_dvd_of_lt hq_dvd (v + 1).val_lt
              have hv1 : v + 1 = 0 := by
                rw [← hval_cast, h0, Nat.cast_zero]
              linear_combination hv1
            · rintro rfl
              simp
          by_cases hv : v = -1
          · simp [hv]
          · have hnd : ¬(q ∣ (v + 1).val) := fun hd => hv (hdvd_iff.mp hd)
            simp [hv, hnd]
        simp_rw [hinner, mul_ite, mul_zero]
        simp

/-- Paired character-sum completed Dirichlet series and functional equation at level `N`, even
weight `k = 2 * m_k`, and twist modulus `q`. -/
def HasTwistFEPair (N m_k : ℕ) (A : ℕ → ℂ) (η : ℕ → ℂ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  let N₁ := N / Nat.gcd N q
  let M_q := N₁ * (q * q)
  ∃ Λ Λ_inv : ℂ → ℂ,
    CompletedLSeries M_q (fun n => charTwistWeight q χ n * A n) Λ ∧
    CompletedLSeries M_q (fun n => charTwistWeight q χ⁻¹ n * A n) Λ_inv ∧
    ∀ s : ℂ, Λ (((2 * m_k : ℕ) : ℂ) - s) =
      (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * χ⁻¹ (-(N₁ : ZMod q))) *
        Λ_inv s

/-- Conversion from the standard Weil–Atkin–Lehner–Li primitive character twist functional equation
`Λ(2m_k - s, A × ψ) = (i^{2m_k} η(N₁) ψ(N₁) τ(ψ)² / q) Λ(s, A × ψ⁻¹)` (at `ψ = χ⁻¹`) to
`HasTwistFEPair N m_k A η q χ`. -/
lemma hasTwistFEPair_of_primitive_std {N m_k : ℕ} {A η : ℕ → ℂ}
    {q : ℕ} (hq : 0 < q) [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hprim :
      let ψ := χ⁻¹
      let N₁ := N / Nat.gcd N q
      let M_q := N₁ * (q * q)
      ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
        CompletedLSeries M_q (fun n => ψ (n : ZMod q) * A n) Λ_ψ ∧
        CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q) * A n) Λ_ψinv ∧
        ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
          (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (N₁ : ZMod q) *
            (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q : ℂ)) * Λ_ψinv s) :
    HasTwistFEPair N m_k A η q χ := by
  set ψ : DirichletCharacter ℂ q := χ⁻¹
  have hψ_prim : ψ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive] at hχ ⊢
    exact χ.conductor_inv.trans hχ
  have hψ_inv : ψ⁻¹ = χ := inv_inv χ
  set N₁ : ℕ := N / Nat.gcd N q
  set M_q : ℕ := N₁ * (q * q)
  obtain ⟨Λ_ψ, Λ_ψinv, hΛ_ψ, hΛ_ψinv, hfe⟩ := hprim
  set τ_χ : ℂ := gaussSum χ ZMod.stdAddChar
  set τ_ψ : ℂ := gaussSum ψ ZMod.stdAddChar
  refine ⟨fun s => τ_χ * Λ_ψ s, fun s => τ_ψ * Λ_ψinv s, ?_, ?_, ?_⟩
  · refine CompletedLSeries.of_entireStripBounded_mul hΛ_ψ (IsEntireStripBounded.const τ_χ) ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ_ψ.hasSum_right
    refine ⟨σ₀, fun s hs => ?_⟩
    refine ((hsum₀ s hs).mul_left τ_χ).congr_fun (fun n => ?_)
    dsimp [dirichletTerm, τ_χ, ψ]
    rw [charTwistWeight_primitive hχ n]
    ring
  · refine CompletedLSeries.of_entireStripBounded_mul hΛ_ψinv (IsEntireStripBounded.const τ_ψ) ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ_ψinv.hasSum_right
    refine ⟨σ₀, fun s hs => ?_⟩
    refine ((hsum₀ s hs).mul_left τ_ψ).congr_fun (fun n => ?_)
    dsimp [dirichletTerm, τ_ψ, ψ]
    rw [charTwistWeight_primitive hψ_prim n]
    ring
  · intro s
    dsimp only
    rw [hfe s]
    have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hgauss : τ_χ * τ_ψ = ψ (-1 : ZMod q) * (q : ℂ) := by
      have h := gaussSum_inv_mul_gaussSum_eq hq hψ_prim
      rwa [hψ_inv] at h
    have hψ_neg : ψ (-(N₁ : ZMod q)) = ψ (-1 : ZMod q) * ψ (N₁ : ZMod q) := by
      have : (-(N₁ : ZMod q)) = (-1 : ZMod q) * (N₁ : ZMod q) := by ring
      rw [this, map_mul]
    calc τ_χ *
          ((Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (N₁ : ZMod q) *
            τ_ψ ^ 2 / (q : ℂ)) * Λ_ψinv s)
      _ = Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (N₁ : ZMod q) *
            (((τ_χ * τ_ψ) * τ_ψ) / (q : ℂ)) * Λ_ψinv s := by ring
      _ = Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (N₁ : ZMod q) *
            ((ψ (-1 : ZMod q) * (q : ℂ) * τ_ψ) / (q : ℂ)) * Λ_ψinv s := by rw [hgauss]
      _ = (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ *
            (ψ (-1 : ZMod q) * ψ (N₁ : ZMod q))) * (τ_ψ * Λ_ψinv s) := by
            field_simp [hqC_ne]
      _ = (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (-(N₁ : ZMod q))) *
            (τ_ψ * Λ_ψinv s) := by rw [hψ_neg]

/-- Necessity conversion from `HasTwistFEPair N m_k A η q ψ⁻¹` back to the standard
Atkin–Li primitive character twist functional equation ([Atkin–Li 1978, Theorem 2.2 &
Corollary 2.3])
`Λ(2m_k - s, A × ψ) = (i^{2m_k} η(N₁) ψ(N₁) τ(ψ)² / q) Λ(s, A × ψ⁻¹)`
for any primitive Dirichlet character `ψ` modulo `q ≥ 1` (including non-coprime `gcd(q, N) > 1`). -/
lemma primitive_std_of_hasTwistFEPair {N m_k : ℕ} {A η : ℕ → ℂ}
    {q : ℕ} (hq : 0 < q) [NeZero q] {ψ : DirichletCharacter ℂ q} (hψ : ψ.IsPrimitive)
    (hpair : HasTwistFEPair N m_k A η q ψ⁻¹) :
    let N₁ := N / Nat.gcd N q
    let M_q := N₁ * (q * q)
    ∃ Λ_ψ Λ_ψinv : ℂ → ℂ,
      CompletedLSeries M_q (fun n => ψ (n : ZMod q) * A n) Λ_ψ ∧
      CompletedLSeries M_q (fun n => ψ⁻¹ (n : ZMod q) * A n) Λ_ψinv ∧
      ∀ s : ℂ, Λ_ψ (((2 * m_k : ℕ) : ℂ) - s) =
        (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁ * ψ (N₁ : ZMod q) *
          (gaussSum ψ ZMod.stdAddChar) ^ 2 / (q : ℂ)) * Λ_ψinv s := by
  set χ : DirichletCharacter ℂ q := ψ⁻¹
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive] at hψ ⊢
    exact ψ.conductor_inv.trans hψ
  have hχ_inv : χ⁻¹ = ψ := inv_inv ψ
  set N₁ : ℕ := N / Nat.gcd N q
  set M_q : ℕ := N₁ * (q * q)
  obtain ⟨Λ, Λ_inv, hΛ, hΛ_inv, hfe⟩ := hpair
  set τ_χ : ℂ := gaussSum χ ZMod.stdAddChar
  set τ_ψ : ℂ := gaussSum ψ ZMod.stdAddChar
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hψ_neg1_sq : ψ (-1 : ZMod q) * ψ (-1 : ZMod q) = 1 := by
    rw [← map_mul]
    have h1 : (-1 : ZMod q) * (-1 : ZMod q) = 1 := by ring
    rw [h1, map_one]
  have hψ_neg1_ne : ψ (-1 : ZMod q) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hψ_neg1_sq
    exact zero_ne_one hψ_neg1_sq
  have hgauss : τ_χ * τ_ψ = ψ (-1 : ZMod q) * (q : ℂ) :=
    gaussSum_inv_mul_gaussSum_eq hq hψ
  have hτ_χ_ne : τ_χ ≠ 0 := left_ne_zero_of_mul (hgauss.symm ▸ mul_ne_zero hψ_neg1_ne hqC_ne)
  have hτ_ψ_ne : τ_ψ ≠ 0 := right_ne_zero_of_mul (hgauss.symm ▸ mul_ne_zero hψ_neg1_ne hqC_ne)
  refine ⟨fun s => τ_χ⁻¹ * Λ s, fun s => τ_ψ⁻¹ * Λ_inv s, ?_, ?_, ?_⟩
  · refine CompletedLSeries.of_entireStripBounded_mul hΛ (IsEntireStripBounded.const τ_χ⁻¹) ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ.hasSum_right
    refine ⟨σ₀, fun s hs => ?_⟩
    refine ((hsum₀ s hs).mul_left τ_χ⁻¹).congr_fun (fun n => ?_)
    dsimp [dirichletTerm, N₁, M_q]
    rw [charTwistWeight_primitive hχ_prim n, hχ_inv]
    change _ = τ_χ⁻¹ * (_ * (τ_χ * ψ ↑n * A n) / ↑n ^ s)
    symm
    calc τ_χ⁻¹ * (↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (τ_χ * ψ ↑n * A n) / ↑n ^ s)
      _ = (τ_χ⁻¹ * τ_χ) * (↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (ψ ↑n * A n)) / ↑n ^ s := by ring
      _ = ↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (ψ ↑n * A n) / ↑n ^ s := by
          rw [inv_mul_cancel₀ hτ_χ_ne, one_mul]
  · refine CompletedLSeries.of_entireStripBounded_mul hΛ_inv (IsEntireStripBounded.const τ_ψ⁻¹) ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ_inv.hasSum_right
    refine ⟨σ₀, fun s hs => ?_⟩
    refine ((hsum₀ s hs).mul_left τ_ψ⁻¹).congr_fun (fun n => ?_)
    dsimp [dirichletTerm, N₁, M_q]
    rw [hχ_inv, charTwistWeight_primitive hψ n]
    change _ = τ_ψ⁻¹ * (_ * (τ_ψ * ψ⁻¹ ↑n * A n) / ↑n ^ s)
    symm
    calc τ_ψ⁻¹ * (↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (τ_ψ * ψ⁻¹ ↑n * A n) / ↑n ^ s)
      _ = (τ_ψ⁻¹ * τ_ψ) * (↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (ψ⁻¹ ↑n * A n)) / ↑n ^ s := by ring
      _ = ↑(√↑(N / N.gcd q * (q * q)) / (2 * π)) ^ s * Complex.Gamma s * (ψ⁻¹ ↑n * A n) / ↑n ^ s := by
          rw [inv_mul_cancel₀ hτ_ψ_ne, one_mul]
  · intro s
    dsimp only
    rw [hfe s, hχ_inv]
    have hψ_neg : ψ (-(N₁ : ZMod q)) = ψ (-1 : ZMod q) * ψ (N₁ : ZMod q) := by
      have : (-(N₁ : ZMod q)) = (-1 : ZMod q) * (N₁ : ZMod q) := by ring
      rw [this, map_mul]
    dsimp [N₁] at hψ_neg ⊢
    rw [hψ_neg]
    have hτ_χ_inv : τ_χ⁻¹ = τ_ψ / (ψ (-1 : ZMod q) * (q : ℂ)) := by
      rw [eq_div_iff (mul_ne_zero hψ_neg1_ne hqC_ne), ← hgauss, ← mul_assoc,
        inv_mul_cancel₀ hτ_χ_ne, one_mul]
    rw [hτ_χ_inv]
    field_simp [hqC_ne, hψ_neg1_ne, hτ_ψ_ne]

/-- **Step 1 (Same-Radical Scaling)**: for squarefree `N` and primitive `χ₀` mod `q₀`, if every
prime dividing `d > 0` divides `q₀`, then `HasTwistFEPair` lifts in one step from `χ₀` to
`changeLevel hdvd χ₀` mod `d * q₀`. -/
lemma sameRadical_hasTwistFEPair {N m_k : ℕ} (hsf : Squarefree N)
    {A η : ℕ → ℂ} (hEP : IsDegreeTwoEulerProduct N m_k A η)
    {q₀ d : ℕ} (hq₀ : 0 < q₀) (hd : 0 < d) [NeZero q₀] [NeZero (d * q₀)]
    (hrad : ∀ p, p.Prime → p ∣ d → p ∣ q₀) (hdvd : q₀ ∣ d * q₀)
    {χ₀ : DirichletCharacter ℂ q₀} (hχ₀_prim : χ₀.IsPrimitive)
    (hFE₀ : HasTwistFEPair N m_k A η q₀ χ₀) :
    HasTwistFEPair N m_k A η (d * q₀) (DirichletCharacter.changeLevel hdvd χ₀) := by
  have hgcd : Nat.gcd N (d * q₀) = Nat.gcd N q₀ :=
    gcd_mul_eq_gcd_of_same_radical_squarefree hsf hrad
  set N₁ : ℕ := N / Nat.gcd N q₀
  set M₀ : ℕ := N₁ * (q₀ * q₀)
  set M₁ : ℕ := (N / Nat.gcd N (d * q₀)) * ((d * q₀) * (d * q₀))
  have hM₁_eq : M₁ = d ^ 2 * M₀ := by
    dsimp [M₁, M₀, N₁]; rw [hgcd]; ring
  have hsqrt : Real.sqrt (M₁ : ℝ) = (d : ℝ) * Real.sqrt (M₀ : ℝ) := by
    rw [hM₁_eq]
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg d)]
  have hscale_L : ∀ {ψ : DirichletCharacter ℂ q₀} (hψ_prim : ψ.IsPrimitive) {Λ₀ : ℂ → ℂ},
      CompletedLSeries M₀ (fun n => charTwistWeight q₀ ψ n * A n) Λ₀ →
      CompletedLSeries M₁
        (fun n => charTwistWeight (d * q₀) (DirichletCharacter.changeLevel hdvd ψ) n * A n)
        (fun s => ((d : ℂ) * A d) * Λ₀ s) := by
    intro ψ hψ_prim Λ₀ hΛ₀
    refine CompletedLSeries.of_entireStripBounded_mul hΛ₀
      (IsEntireStripBounded.const ((d : ℂ) * A d)) ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ₀.hasSum_right
    refine ⟨max σ₀ 1, fun s hs => ?_⟩
    have hsum := hasSum_dirichletTerm_dvd hd (by exact_mod_cast hd : 0 < (d : ℝ)) hsqrt
      (B₀ := fun n => charTwistWeight q₀ ψ n * A n)
      (B₁ := fun n => charTwistWeight (d * q₀) (DirichletCharacter.changeLevel hdvd ψ) n * A n)
      (by simp [hEP.zero])
      (C := (d : ℂ) * A d)
      (fun n hnd => by
        rw [charTwistWeight_same_radical hq₀ hd hrad hdvd ψ n]
        simp [hnd])
      (fun m => by
        rw [charTwistWeight_same_radical hq₀ hd hrad hdvd ψ (d * m)]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right m hd]
        rw [charTwistWeight_primitive hψ_prim m]
        by_cases hcop : Nat.Coprime d m
        · rw [hEP.mul_coprime hcop]; ring
        · have hnot_unit : ¬ IsUnit (m : ZMod q₀) := by
            rw [ZMod.isUnit_iff_coprime]
            intro hcop_mq
            apply hcop
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne1
            obtain ⟨p, hp_p, hp_g⟩ := Nat.exists_prime_and_dvd hne1
            have hp_d : p ∣ d := dvd_trans hp_g (Nat.gcd_dvd_left d m)
            have hp_m : p ∣ m := dvd_trans hp_g (Nat.gcd_dvd_right d m)
            have hp_q₀ : p ∣ q₀ := hrad p hp_p hp_d
            exact hp_p.not_dvd_one (hcop_mq.gcd_eq_one ▸ Nat.dvd_gcd hp_m hp_q₀)
          simp [MulChar.map_nonunit ψ⁻¹ hnot_unit])
      (hsum₀ s ((le_max_left σ₀ 1).trans_lt hs))
    have hd_cpow_ne : (d : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      exact Or.inl (Nat.cast_ne_zero.mpr hd.ne')
    have hcoeff : (((d : ℝ) : ℂ) ^ s / (d : ℂ) ^ s * ((d : ℂ) * A d)) = (d : ℂ) * A d := by
      have hcast : ((d : ℝ) : ℂ) = (d : ℂ) := by push_cast; rfl
      rw [hcast, div_self hd_cpow_ne, one_mul]
    rwa [hcoeff] at hsum
  obtain ⟨Λ₀, Λ₀_inv, hΛ₀, hΛ₀_inv, hfe₀⟩ := hFE₀
  have hχ₀_inv_prim : (χ₀⁻¹).IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive] at hχ₀_prim ⊢
    exact χ₀.conductor_inv.trans hχ₀_prim
  have hcl_inv : (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ =
      DirichletCharacter.changeLevel hdvd (χ₀⁻¹) :=
    (map_inv (DirichletCharacter.changeLevel hdvd) χ₀).symm
  refine ⟨fun s => ((d : ℂ) * A d) * Λ₀ s, fun s => ((d : ℂ) * A d) * Λ₀_inv s,
    hscale_L hχ₀_prim hΛ₀, ?_, ?_⟩
  · rw [hcl_inv]
    exact hscale_L hχ₀_inv_prim hΛ₀_inv
  · intro s
    dsimp only
    rw [hgcd, hcl_inv]
    have hcast_neg : (-(N₁ : ZMod (d * q₀))) = ((-(N₁ : ℤ) : ℤ) : ZMod (d * q₀)) := by
      push_cast; rfl
    have hcast_neg₀ : (-(N₁ : ZMod q₀)) = ((-(N₁ : ℤ) : ℤ) : ZMod q₀) := by
      push_cast; rfl
    rw [hcast_neg, changeLevel_apply_of_same_radical hq₀ hd hrad hdvd (χ₀⁻¹), ← hcast_neg₀]
    rw [hfe₀ s]
    ring

/-- For squarefree `N`, if `p` is prime with `p ∣ N`, `1 ≤ α`, and `¬(p ∣ q₀)`, then
`gcd(N, p^α * q₀) = p * gcd(N, q₀)`. -/
lemma gcd_mul_prime_pow_of_dvd_squarefree {N q₀ p α : ℕ} (hsf : Squarefree N)
    (hp : p.Prime) (hpN : p ∣ N) (hα : 1 ≤ α) (hpq : ¬(p ∣ q₀)) :
    Nat.gcd N (p ^ α * q₀) = p * Nat.gcd N q₀ := by
  set g₀ := Nat.gcd N q₀
  have hpg₀ : ¬(p ∣ g₀) := fun h => hpq (dvd_trans h (Nat.gcd_dvd_right N q₀))
  have hcop_pg₀ : Nat.Coprime p g₀ := hp.coprime_iff_not_dvd.mpr hpg₀
  apply Nat.dvd_antisymm
  · set g₁ := Nat.gcd N (p ^ α * q₀)
    have hsf_g₁ : Squarefree g₁ := hsf.squarefree_of_dvd (Nat.gcd_dvd_left N _)
    rw [← Nat.prod_primeFactors_of_squarefree hsf_g₁]
    have hprime_dvd : ∀ s : Finset ℕ, (∀ r ∈ s, r.Prime ∧ r ∣ p * g₀) → (∏ r ∈ s, r) ∣ p * g₀ := by
      intro s
      refine Finset.induction_on s (by simp) (fun r t hrt ih hs => ?_)
      rw [Finset.prod_insert hrt]
      have hr := hs r (Finset.mem_insert_self r t)
      have ht := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
      have hcop_rt : Nat.Coprime r (∏ u ∈ t, u) := by
        refine Nat.Coprime.prod_right fun u hu => ?_
        have hu_p := (hs u (Finset.mem_insert_of_mem hu)).1
        exact (hr.1.coprime_iff_not_dvd).mpr fun hdvd =>
          hrt ((Nat.prime_dvd_prime_iff_eq hr.1 hu_p).mp hdvd ▸ hu)
      exact hcop_rt.mul_dvd_of_dvd_of_dvd hr.2 ht
    refine hprime_dvd g₁.primeFactors (fun r hr => ?_)
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_g₁ : r ∣ g₁ := Nat.dvd_of_mem_primeFactors hr
    have hr_N : r ∣ N := dvd_trans hr_g₁ (Nat.gcd_dvd_left N _)
    have hr_pq : r ∣ p ^ α * q₀ := dvd_trans hr_g₁ (Nat.gcd_dvd_right N _)
    refine ⟨hr_prime, ?_⟩
    rcases hr_prime.dvd_mul.mp hr_pq with hr_pα | hr_q₀
    · have hr_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_pα
      have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp hr_p
      rw [hreq]; exact dvd_mul_right p g₀
    · exact dvd_mul_of_dvd_right (Nat.dvd_gcd hr_N hr_q₀) p
  · refine Nat.dvd_gcd ?_ ?_
    · exact hcop_pg₀.mul_dvd_of_dvd_of_dvd hpN (Nat.gcd_dvd_left N q₀)
    · exact mul_dvd_mul (dvd_pow_self p (by omega)) (Nat.gcd_dvd_right N q₀)

/-- If `p` is prime with `¬(p ∣ N)`, then `gcd(N, p^α * q₀) = gcd(N, q₀)`. -/
lemma gcd_mul_prime_pow_of_not_dvd {N q₀ p α : ℕ} (hp : p.Prime) (hpN : ¬(p ∣ N)) :
    Nat.gcd N (p ^ α * q₀) = Nat.gcd N q₀ := by
  have hcop : Nat.Coprime N (p ^ α) := ((hp.coprime_iff_not_dvd).mpr hpN).symm.pow_right α
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left N _) ?_
    have hcop_g : Nat.Coprime (Nat.gcd N (p ^ α * q₀)) (p ^ α) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_left N _)
    exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_right N (p ^ α * q₀))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left N q₀)
      (dvd_trans (Nat.gcd_dvd_right N q₀) (dvd_mul_left q₀ (p ^ α)))

/-- **Step 2A (Coprime Prime-Power Step, Ramified Prime `p ∣ N`)**: lifts `HasTwistFEPair` from
`q₀` to `p^α * q₀` when `p ∣ N`, `1 ≤ α`, and `¬(p ∣ q₀)`. -/
lemma coprimePrimePow_hasTwistFEPair_ramified
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η : ℕ → ℂ} (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hEP : IsDegreeTwoEulerProduct N m_k A η)
    {q₀ p α : ℕ} (hq₀ : 0 < q₀) (hp : p.Prime) (hpN : p ∣ N) (hα : 1 ≤ α) (hpq : ¬(p ∣ q₀))
    [NeZero q₀] [NeZero (p ^ α)] [NeZero (p ^ α * q₀)]
    (hdvd : q₀ ∣ p ^ α * q₀) {χ₀ : DirichletCharacter ℂ q₀}
    (hFE₀ : HasTwistFEPair N m_k A η q₀ χ₀) :
    HasTwistFEPair N m_k A η (p ^ α * q₀) (DirichletCharacter.changeLevel hdvd χ₀) := by
  have hgcd : Nat.gcd N (p ^ α * q₀) = p * Nat.gcd N q₀ :=
    gcd_mul_prime_pow_of_dvd_squarefree hsf hp hpN hα hpq
  set g₀ := Nat.gcd N q₀
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left q₀ hN
  set N₁' := N / Nat.gcd N (p ^ α * q₀)
  set N₁ := N / g₀
  have hN₁'_pos : 0 < N₁' :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N _)) (Nat.gcd_pos_of_pos_left _ hN)
  have hN₁_eq : N₁ = p * N₁' := by
    have hmul : (p * g₀) * N₁' = N := by
      dsimp [N₁']; rw [← hgcd]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left N _)
    have hmul' : g₀ * (p * N₁') = N := by linear_combination hmul
    dsimp [N₁]; rw [← hmul', Nat.mul_div_right _ hg₀_pos]
  have hp_not_N₁' : ¬(p ∣ N₁') := by
    intro hdiv
    have hsq : p * p ∣ N := by
      have h1 : p * p ∣ N₁ := by rw [hN₁_eq]; exact mul_dvd_mul_left p hdiv
      exact dvd_trans h1 (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left N q₀))
    exact hp.not_isUnit (hsf p hsq)
  have hext_sign : extendSign η N₁ = η p * extendSign η N₁' := by
    rw [hN₁_eq]
    unfold extendSign
    have hcop_pN₁' : Nat.Coprime p N₁' := hp.coprime_iff_not_dvd.mpr hp_not_N₁'
    rw [hcop_pN₁'.primeFactors_mul, hp.primeFactors]
    have hp_not_mem : p ∉ N₁'.primeFactors := fun hm => hp_not_N₁' (Nat.dvd_of_mem_primeFactors hm)
    rw [Finset.singleton_union, Finset.prod_insert hp_not_mem]
  set M₀ : ℕ := N₁ * (q₀ * q₀)
  set M₁ : ℕ := N₁' * ((p ^ α * q₀) * (p ^ α * q₀))
  set r : ℝ := ((p ^ α : ℕ) : ℝ) / Real.sqrt (p : ℝ)
  have hs_p_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast pow_pos hp.pos α) hs_p_pos
  have hsqrt : Real.sqrt (M₁ : ℝ) = r * Real.sqrt (M₀ : ℝ) := by
    have hM_rel : (p : ℝ) * (M₁ : ℝ) = (((p ^ α : ℕ) : ℝ) ^ 2) * (M₀ : ℝ) := by
      have hNat : p * M₁ = (p ^ α) ^ 2 * M₀ := by
        dsimp [M₁, M₀]; rw [hN₁_eq]; ring
      exact_mod_cast hNat
    have h1 : Real.sqrt (p : ℝ) * Real.sqrt (M₁ : ℝ) =
        ((p ^ α : ℕ) : ℝ) * Real.sqrt (M₀ : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg p), hM_rel,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)]
    dsimp [r]
    rw [div_mul_eq_mul_div, eq_div_iff hs_p_pos.ne']
    linarith
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  set L : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ)
  -- Exponential polynomial `P_ram ψ s`
  let P_ram : DirichletCharacter ℂ q₀ → ℂ → ℂ := fun ψ s =>
    ((p ^ α : ℕ) : ℂ) * (A p) ^ α * ((p : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) -
      ψ (p : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ) * (A p) ^ (α - 1) *
        ((p : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))
  have hr_cpow : ∀ s : ℂ, ((r : ℝ) : ℂ) ^ s =
      Complex.exp (L * (((α : ℂ) - (1 / 2 : ℂ)) * s)) := by
    intro s
    have hpα_pos : 0 < ((p ^ α : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos α
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.ofReal_log hr_pos.le]
    have hlog_r : Real.log r = (α : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ) / 2 := by
      dsimp [r]
      rw [Real.log_div hpα_pos.ne' hs_p_pos.ne', Real.log_sqrt (Nat.cast_nonneg p)]
      have hlp : Real.log ((p ^ α : ℕ) : ℝ) = (α : ℝ) * Real.log (p : ℝ) := by
        push_cast; exact Real.log_pow (p : ℝ) α
      rw [hlp]
    rw [hlog_r]
    dsimp [L]
    push_cast
    congr 1; ring
  have hunit_p : IsUnit (p : ZMod q₀) :=
    (ZMod.isUnit_iff_coprime p q₀).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  have hscale_L : ∀ (ψ : DirichletCharacter ℂ q₀) {Λ₀ : ℂ → ℂ},
      CompletedLSeries M₀ (fun n => charTwistWeight q₀ ψ n * A n) Λ₀ →
      CompletedLSeries M₁
        (fun n => charTwistWeight (p ^ α * q₀) (DirichletCharacter.changeLevel hdvd ψ) n * A n)
        (fun s => P_ram ψ s * Λ₀ s) := by
    intro ψ Λ₀ hΛ₀
    have hP_bdd : IsEntireStripBounded (P_ram ψ) :=
      ((IsEntireStripBounded.const _).mul (IsEntireStripBounded.ofReal_cpow_affine hp_ge1 (-1 / 2) 0)).sub
        ((IsEntireStripBounded.const _).mul (IsEntireStripBounded.ofReal_cpow_affine hp_ge1 (1 / 2) 0))
    refine CompletedLSeries.of_entireStripBounded_mul hΛ₀ hP_bdd ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ₀.hasSum_right
    refine ⟨max σ₀ 1, fun s hs => ?_⟩
    set B₀ : ℕ → ℂ := fun n => charTwistWeight q₀ ψ n * A n
    have hB₀0 : B₀ 0 = 0 := by simp [B₀, hEP.zero]
    have hterm_j : ∀ j : ℕ,
        HasSum (dirichletTerm M₁ (fun n => if p ^ j ∣ n then B₀ n else 0) s)
          ((((r : ℝ) : ℂ) ^ s / ((p ^ j : ℕ) : ℂ) ^ s *
            ((ψ⁻¹ (p : ZMod q₀)) ^ j * (A p) ^ j)) * Λ₀ s) := by
      intro j
      refine hasSum_dirichletTerm_dvd (pow_pos hp.pos j) hr_pos hsqrt hB₀0
        (fun n hnd => by simp [hnd])
        (fun m => by
          simp only [dvd_mul_right, ↓reduceIte, B₀,
            charTwistWeight_mul_coprime_prime_pow hp hpq ψ j m,
            hEP.ramified_pow_mul hp hpN j m]
          ring)
        (hsum₀ s ((le_max_left σ₀ 1).trans_lt hs))
    have hc₁ : ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ α = 1 := by
      have hp_pow : ((p ^ α : ℕ) : ZMod q₀) = (p : ZMod q₀) ^ α := by push_cast; rfl
      have hmul1 : ψ (p : ZMod q₀) * ψ⁻¹ (p : ZMod q₀) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit_p]
      rw [hp_pow, map_pow, ← mul_pow, hmul1, one_pow]
    have hc₂ : ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1) = ψ (p : ZMod q₀) := by
      have hα_eq : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
      have hp_pow : ((p ^ α : ℕ) : ZMod q₀) = (p : ZMod q₀) ^ (α - 1) * (p : ZMod q₀) := by
        conv_lhs => rw [hα_eq]
        push_cast; rw [pow_succ]
      have hmul1 : ψ (p : ZMod q₀) * ψ⁻¹ (p : ZMod q₀) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit_p]
      rw [hp_pow, map_mul, map_pow]
      calc (ψ (p : ZMod q₀) ^ (α - 1) * ψ (p : ZMod q₀)) * ψ⁻¹ (p : ZMod q₀) ^ (α - 1)
        _ = (ψ (p : ZMod q₀) * ψ⁻¹ (p : ZMod q₀)) ^ (α - 1) * ψ (p : ZMod q₀) := by
            rw [mul_pow]; ring
        _ = ψ (p : ZMod q₀) := by rw [hmul1, one_pow, one_mul]
    have hcomb := ((hterm_j α).mul_left (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ))).sub
      ((hterm_j (α - 1)).mul_left (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)))
    have hval_eq :
        (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
          ((((r : ℝ) : ℂ) ^ s / ((p ^ α : ℕ) : ℂ) ^ s *
            ((ψ⁻¹ (p : ZMod q₀)) ^ α * (A p) ^ α)) * Λ₀ s) -
        (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
          ((((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s *
            ((ψ⁻¹ (p : ZMod q₀)) ^ (α - 1) * (A p) ^ (α - 1))) * Λ₀ s) =
        P_ram ψ s * Λ₀ s := by
      have hpC : ((p : ℝ) : ℂ) = (p : ℂ) := by push_cast; rfl
      have hexp1 : ((r : ℝ) : ℂ) ^ s / ((p ^ α : ℕ) : ℂ) ^ s =
          ((p : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) := by
        rw [hr_cpow s, prime_pow_cpow_eq_exp_log hp α s, hpC, prime_cpow_eq_exp_log hp,
          ← Complex.exp_sub]
        dsimp [L]; congr 1; push_cast; ring
      have hexp2 : ((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s =
          ((p : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) := by
        have hαC : ((α - 1 : ℕ) : ℂ) = (α : ℂ) - 1 := by
          have h1 : (α - 1) + 1 = α := Nat.sub_add_cancel hα
          have h1C : ((α - 1 : ℕ) : ℂ) + 1 = (α : ℂ) := by exact_mod_cast h1
          linear_combination h1C
        rw [hr_cpow s, prime_pow_cpow_eq_exp_log hp (α - 1) s, hαC, hpC,
          prime_cpow_eq_exp_log hp, ← Complex.exp_sub]
        dsimp [L]; congr 1; push_cast; ring
      dsimp [P_ram]
      rw [hexp1, hexp2]
      calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
              ((((p : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) *
                (ψ⁻¹ (p : ZMod q₀) ^ α * A p ^ α)) * Λ₀ s) -
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
              ((((p : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) *
                (ψ⁻¹ (p : ZMod q₀) ^ (α - 1) * A p ^ (α - 1))) * Λ₀ s)
        _ = ((ψ ((p ^ α : ℕ) : ZMod q₀) * ψ⁻¹ (p : ZMod q₀) ^ α) *
              ((p ^ α : ℕ) : ℂ) * A p ^ α *
                ((p : ℝ) : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) -
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ψ⁻¹ (p : ZMod q₀) ^ (α - 1)) *
              ((p ^ (α - 1) : ℕ) : ℂ) * A p ^ (α - 1) *
                ((p : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))) * Λ₀ s := by ring
        _ = _ := by rw [hc₁, hc₂, one_mul]; push_cast; rfl
    rw [hval_eq] at hcomb
    refine hcomb.congr_fun (fun n => ?_)
    dsimp [dirichletTerm, B₀]
    rw [charTwistWeight_coprime_prime_pow hq₀ hp hα hpq hdvd ψ n]
    by_cases h1 : p ^ α ∣ n <;> by_cases h2 : p ^ (α - 1) ∣ n <;>
      simp [h1, h2] <;> ring
  obtain ⟨Λ₀, Λ₀_inv, hΛ₀, hΛ₀_inv, hfe₀⟩ := hFE₀
  have hcl_inv : (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ =
      DirichletCharacter.changeLevel hdvd (χ₀⁻¹) :=
    (map_inv (DirichletCharacter.changeLevel hdvd) χ₀).symm
  refine ⟨fun s => P_ram χ₀ s * Λ₀ s, fun s => P_ram (χ₀⁻¹) s * Λ₀_inv s,
    hscale_L χ₀ hΛ₀, ?_, ?_⟩
  · rw [hcl_inv]
    exact hscale_L (χ₀⁻¹) hΛ₀_inv
  · intro s
    dsimp only
    -- Check `P_ram χ₀ (2*m_k - s) = η p * χ₀ p * P_ram χ₀⁻¹ s`
    have hAp : A p = -η p * (p : ℂ) ^ (m_k - 1) := (hEP.ramified_prime hp hpN).1
    have hpAp : (p : ℂ) * A p = (-η p) * (p : ℂ) ^ m_k := by
      rw [hAp]
      have hmk : (m_k - 1) + 1 = m_k := Nat.sub_add_cancel hm_k
      calc (p : ℂ) * (-η p * (p : ℂ) ^ (m_k - 1))
        _ = (-η p) * ((p : ℂ) ^ (m_k - 1) * (p : ℂ)) := by ring
        _ = (-η p) * (p : ℂ) ^ m_k := by rw [← pow_succ, hmk]
    have hη_sq : η p * η p = 1 := by
      rcases hη p hp hpN with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hχ_mul : χ₀ (p : ZMod q₀) * χ₀⁻¹ (p : ZMod q₀) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit_p]
    have hpC : ((p : ℝ) : ℂ) = (p : ℂ) := by push_cast; rfl
    have hP_fe : P_ram χ₀ (((2 * m_k : ℕ) : ℂ) - s) =
        η p * χ₀ (p : ZMod q₀) * P_ram (χ₀⁻¹) s := by
      unfold P_ram
      have hpow1 : ((p ^ α : ℕ) : ℂ) * A p ^ α = ((-η p) ^ α) * ((p : ℂ) ^ m_k) ^ α := by
        push_cast; rw [← mul_pow, hpAp, mul_pow]
      have hpow2 : ((p ^ (α - 1) : ℕ) : ℂ) * A p ^ (α - 1) =
          ((-η p) ^ (α - 1)) * ((p : ℂ) ^ m_k) ^ (α - 1) := by
        push_cast; rw [← mul_pow, hpAp, mul_pow]
      rw [mul_assoc (χ₀ (p : ZMod q₀)) ((p ^ (α - 1) : ℕ) : ℂ) (A p ^ (α - 1)),
        mul_assoc (χ₀⁻¹ (p : ZMod q₀)) ((p ^ (α - 1) : ℕ) : ℂ) (A p ^ (α - 1)),
        hpow1, hpow2, hpC]
      simp only [← mul_assoc]
      have hpm_α : ((p : ℂ) ^ m_k) ^ α = Complex.exp (L * ((α : ℂ) * (m_k : ℂ))) := by
        rw [← pow_mul, prime_natPow_eq_exp_log hp (m_k * α)]
        dsimp [L]; push_cast; congr 1; ring
      have hpm_α1 : ((p : ℂ) ^ m_k) ^ (α - 1) =
          Complex.exp (L * (((α : ℂ) - 1) * (m_k : ℂ))) := by
        have hαC : ((α - 1 : ℕ) : ℂ) = (α : ℂ) - 1 := by
          have h1 : (α - 1) + 1 = α := Nat.sub_add_cancel hα
          have h1C : ((α - 1 : ℕ) : ℂ) + 1 = (α : ℂ) := by exact_mod_cast h1
          linear_combination h1C
        rw [← pow_mul, prime_natPow_eq_exp_log hp (m_k * (α - 1))]
        dsimp [L]; push_cast; rw [hαC]; congr 1; ring
      rw [hpm_α, hpm_α1,
        prime_cpow_eq_exp_log hp (((-1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ)),
        prime_cpow_eq_exp_log hp (((1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ)),
        prime_cpow_eq_exp_log hp (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)),
        prime_cpow_eq_exp_log hp (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))]
      have he1 : Complex.exp (L * ((α : ℂ) * (m_k : ℂ))) *
          Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
            (((-1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ))) =
          Complex.exp (L * (((α : ℂ) - 1) * (m_k : ℂ))) *
            Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
              (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        dsimp [L]; congr 1; push_cast; ring
      have he2 : Complex.exp (L * (((α : ℂ) - 1) * (m_k : ℂ))) *
          Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
            (((1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ))) =
          Complex.exp (L * ((α : ℂ) * (m_k : ℂ))) *
            Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
              (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        dsimp [L]; congr 1; push_cast; ring
      have hα_succ : (-η p) ^ α = (-η p) * (-η p) ^ (α - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ']
      have hη_mul1 : η p * ((-η p) * (-η p) ^ (α - 1)) = -((-η p) ^ (α - 1)) := by
        calc η p * ((-η p) * (-η p) ^ (α - 1))
          _ = -(η p * η p) * (-η p) ^ (α - 1) := by ring
          _ = -((-η p) ^ (α - 1)) := by rw [hη_sq, neg_one_mul]
      have hη_mul2 : η p * ((-η p) ^ (α - 1)) = -((-η p) ^ α) := by
        rw [hα_succ]; ring
      set E₁ := Complex.exp (L * (((α : ℂ) - 1) * (m_k : ℂ))) *
        Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)))
      set E₂ := Complex.exp (L * ((α : ℂ) * (m_k : ℂ))) *
        Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) * (((-1 / 2 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)))
      calc (-η p) ^ α * Complex.exp (L * ((α : ℂ) * (m_k : ℂ))) *
              Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
                (((-1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ))) -
            χ₀ (p : ZMod q₀) * (-η p) ^ (α - 1) *
              Complex.exp (L * (((α : ℂ) - 1) * (m_k : ℂ))) *
              Complex.exp (((Real.log (p : ℝ) : ℝ) : ℂ) *
                (((1 / 2 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ)))
        _ = (-η p) ^ α * E₁ - χ₀ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₂ := by
            rw [mul_assoc ((-η p) ^ α), he1,
              mul_assoc (χ₀ (p : ZMod q₀) * (-η p) ^ (α - 1)), he2]
        _ = η p * χ₀ (p : ZMod q₀) *
              ((-η p) ^ α * E₂ - χ₀⁻¹ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₁) := by
            have ht1 : η p * χ₀ (p : ZMod q₀) * ((-η p) ^ α * E₂) =
                -(χ₀ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₂) := by
              rw [hα_succ]
              calc η p * χ₀ (p : ZMod q₀) * ((-η p * (-η p) ^ (α - 1)) * E₂)
                _ = χ₀ (p : ZMod q₀) * (η p * ((-η p) * (-η p) ^ (α - 1))) * E₂ := by ring
                _ = -(χ₀ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₂) := by rw [hη_mul1]; ring
            have ht2 : η p * χ₀ (p : ZMod q₀) * (χ₀⁻¹ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₁) =
                -((-η p) ^ α * E₁) := by
              calc η p * χ₀ (p : ZMod q₀) * (χ₀⁻¹ (p : ZMod q₀) * (-η p) ^ (α - 1) * E₁)
                _ = (χ₀ (p : ZMod q₀) * χ₀⁻¹ (p : ZMod q₀)) * (η p * (-η p) ^ (α - 1)) * E₁ := by ring
                _ = -((-η p) ^ α * E₁) := by rw [hχ_mul, one_mul, hη_mul2]; ring
            rw [mul_sub, ht1, ht2]
            ring
        _ = _ := by
            dsimp [E₁, E₂]
            ring
    -- Evaluate root number at `p^α * q₀` vs `q₀`
    have hcop_N₁' : IsCoprime (-(N₁' : ℤ)) ((p ^ α * q₀ : ℕ) : ℤ) := by
      have hc : Nat.Coprime N₁' (p ^ α * q₀) :=
        coprime_div_gcd_of_squarefree hsf (p ^ α * q₀)
      have hcZ : IsCoprime (N₁' : ℤ) ((p ^ α * q₀ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      exact ⟨-hcZ.choose, hcZ.choose_spec.choose, by linear_combination hcZ.choose_spec.choose_spec⟩
    have hcl_eval :
        (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ (-(N₁' : ZMod (p ^ α * q₀))) =
          χ₀⁻¹ (-(N₁' : ZMod q₀)) := by
      rw [hcl_inv]
      have hcast1 : (-(N₁' : ZMod (p ^ α * q₀))) = ((-(N₁' : ℤ) : ℤ) : ZMod (p ^ α * q₀)) := by
        push_cast; rfl
      have hcast0 : (-(N₁' : ZMod q₀)) = ((-(N₁' : ℤ) : ℤ) : ZMod q₀) := by push_cast; rfl
      rw [hcast1, DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ₀⁻¹) hdvd hcop_N₁', ← hcast0]
    have hχ₀_N₁ : χ₀⁻¹ (-(N₁ : ZMod q₀)) =
        χ₀⁻¹ (p : ZMod q₀) * χ₀⁻¹ (-(N₁' : ZMod q₀)) := by
      have : (-(N₁ : ZMod q₀)) = (p : ZMod q₀) * (-(N₁' : ZMod q₀)) := by
        rw [hN₁_eq]; push_cast; ring
      rw [this, map_mul]
    change P_ram χ₀ (((2 * m_k : ℕ) : ℂ) - s) * Λ₀ (((2 * m_k : ℕ) : ℂ) - s) =
      (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁' *
        (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ (-(N₁' : ZMod (p ^ α * q₀)))) *
      (P_ram (χ₀⁻¹) s * Λ₀_inv s)
    rw [hP_fe, hfe₀ s, hext_sign, hχ₀_N₁, hcl_eval]
    calc (η p * χ₀ (p : ZMod q₀) * P_ram (χ₀⁻¹) s) *
          ((Complex.I ^ ((2 * m_k : ℕ) : ℤ) * (η p * extendSign η N₁') *
            (χ₀⁻¹ (p : ZMod q₀) * χ₀⁻¹ (-(N₁' : ZMod q₀)))) * Λ₀_inv s)
      _ = (η p * η p) * (χ₀ (p : ZMod q₀) * χ₀⁻¹ (p : ZMod q₀)) *
            (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁' * χ₀⁻¹ (-(N₁' : ZMod q₀))) *
            (P_ram (χ₀⁻¹) s * Λ₀_inv s) := by ring
      _ = (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η N₁' * χ₀⁻¹ (-(N₁' : ZMod q₀))) *
            (P_ram (χ₀⁻¹) s * Λ₀_inv s) := by rw [hη_sq, hχ_mul, one_mul, one_mul]

/-- **Step 2B (Coprime Prime-Power Step, Unramified Prime `p ∤ N`)**: lifts `HasTwistFEPair` from
`q₀` to `p^α * q₀` when `¬(p ∣ N)`, `1 ≤ α`, and `¬(p ∣ q₀)`. -/
lemma coprimePrimePow_hasTwistFEPair_unramified
    {N m_k : ℕ} (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η : ℕ → ℂ} (hEP : IsDegreeTwoEulerProduct N m_k A η)
    {q₀ p α : ℕ} (hq₀ : 0 < q₀) (hp : p.Prime) (hpN : ¬(p ∣ N)) (hα : 1 ≤ α) (hpq : ¬(p ∣ q₀))
    [NeZero q₀] [NeZero (p ^ α)] [NeZero (p ^ α * q₀)]
    (hdvd : q₀ ∣ p ^ α * q₀) {χ₀ : DirichletCharacter ℂ q₀}
    (hFE₀ : HasTwistFEPair N m_k A η q₀ χ₀) :
    HasTwistFEPair N m_k A η (p ^ α * q₀) (DirichletCharacter.changeLevel hdvd χ₀) := by
  have hgcd : Nat.gcd N (p ^ α * q₀) = Nat.gcd N q₀ :=
    gcd_mul_prime_pow_of_not_dvd hp hpN
  set N₁ : ℕ := N / Nat.gcd N q₀
  set M₀ : ℕ := N₁ * (q₀ * q₀)
  set M₁ : ℕ := (N / Nat.gcd N (p ^ α * q₀)) * ((p ^ α * q₀) * (p ^ α * q₀))
  set r : ℝ := ((p ^ α : ℕ) : ℝ)
  have hr_pos : 0 < r := by dsimp [r]; exact_mod_cast pow_pos hp.pos α
  have hsqrt : Real.sqrt (M₁ : ℝ) = r * Real.sqrt (M₀ : ℝ) := by
    have hM₁_eq : M₁ = (p ^ α) ^ 2 * M₀ := by
      dsimp [M₁, M₀, N₁]; rw [hgcd]; ring
    rw [hM₁_eq]
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp [r]; push_cast; rfl
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  set L : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ)
  have hunit_p : IsUnit (p : ZMod q₀) :=
    (ZMod.isUnit_iff_coprime p q₀).mpr (hp.coprime_iff_not_dvd.mpr hpq)
  -- Unified unramified exponential polynomial `P_unram ψ s` for `α = 1` and `α ≥ 2`
  let C_mid : ℂ :=
    if α = 1 then (p : ℂ) * A p
    else ((p ^ α : ℕ) : ℂ) * (A (p ^ α) + (p : ℂ) ^ (2 * m_k - 2) * A (p ^ (α - 2)))
  let C_side : ℂ := ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1))
  let P_unram : DirichletCharacter ℂ q₀ → ℂ → ℂ := fun ψ s =>
    C_mid - C_side *
      (ψ (p : ZMod q₀) * ((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) +
        ψ⁻¹ (p : ZMod q₀) * ((p : ℝ) : ℂ) ^ (((-1 : ℝ) : ℂ) * s + (((2 * m_k : ℕ) : ℝ) : ℂ)))
  have hscale_L : ∀ (ψ : DirichletCharacter ℂ q₀) {Λ₀ : ℂ → ℂ},
      CompletedLSeries M₀ (fun n => charTwistWeight q₀ ψ n * A n) Λ₀ →
      CompletedLSeries M₁
        (fun n => charTwistWeight (p ^ α * q₀) (DirichletCharacter.changeLevel hdvd ψ) n * A n)
        (fun s => P_unram ψ s * Λ₀ s) := by
    intro ψ Λ₀ hΛ₀
    have hP_bdd : IsEntireStripBounded (P_unram ψ) :=
      (IsEntireStripBounded.const C_mid).sub
        ((IsEntireStripBounded.const C_side).mul
          (((IsEntireStripBounded.const _).mul
            (IsEntireStripBounded.ofReal_cpow_affine hp_ge1 1 0)).add
          ((IsEntireStripBounded.const _).mul
            (IsEntireStripBounded.ofReal_cpow_affine hp_ge1 (-1) ((2 * m_k : ℕ) : ℝ)))))
    refine CompletedLSeries.of_entireStripBounded_mul hΛ₀ hP_bdd ?_
    obtain ⟨σ₀, hsum₀⟩ := hΛ₀.hasSum_right
    refine ⟨max σ₀ 1, fun s hs => ?_⟩
    set B₀ : ℕ → ℂ := fun n => charTwistWeight q₀ ψ n * A n
    have hB₀0 : B₀ 0 = 0 := by simp [B₀, hEP.zero]
    -- Helper: `HasSum` for `n ↦ if p^j ∣ n then B₀ n else 0` for any `j ≥ 1`
    have hterm_ge1 : ∀ {j : ℕ} (hj : 1 ≤ j),
        HasSum (dirichletTerm M₁ (fun n => if p ^ j ∣ n then B₀ n else 0) s)
          (((((r : ℝ) : ℂ) ^ s / ((p ^ j : ℕ) : ℂ) ^ s *
              (A (p ^ j) * (ψ⁻¹ (p : ZMod q₀)) ^ j)) -
            (((r : ℝ) : ℂ) ^ s / ((p ^ (j + 1) : ℕ) : ℂ) ^ s *
              ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (j + 1)))) *
            Λ₀ s) := by
      intro j hj
      let G₁ : ℕ → ℂ := fun n =>
        if p ^ j ∣ n then charTwistWeight q₀ ψ n * (A (p ^ j) * A (n / p ^ j)) else 0
      let G₂ : ℕ → ℂ := fun n =>
        if p ^ (j + 1) ∣ n then
          charTwistWeight q₀ ψ n * ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * A (n / p ^ (j + 1)))
        else 0
      have hG₁ : HasSum (dirichletTerm M₁ G₁ s)
          ((((r : ℝ) : ℂ) ^ s / ((p ^ j : ℕ) : ℂ) ^ s *
            (A (p ^ j) * (ψ⁻¹ (p : ZMod q₀)) ^ j)) * Λ₀ s) :=
        hasSum_dirichletTerm_dvd (pow_pos hp.pos j) hr_pos hsqrt hB₀0
          (fun n hnd => by simp [G₁, hnd])
          (fun m => by
            simp only [G₁, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m (pow_pos hp.pos j),
              charTwistWeight_mul_coprime_prime_pow hp hpq ψ j m, B₀]
            ring)
          (hsum₀ s ((le_max_left σ₀ 1).trans_lt hs))
      have hG₂ : HasSum (dirichletTerm M₁ G₂ s)
          ((((r : ℝ) : ℂ) ^ s / ((p ^ (j + 1) : ℕ) : ℂ) ^ s *
            ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (j + 1))) *
            Λ₀ s) :=
        hasSum_dirichletTerm_dvd (pow_pos hp.pos (j + 1)) hr_pos hsqrt hB₀0
          (fun n hnd => by simp [G₂, hnd])
          (fun m => by
            simp only [G₂, dvd_mul_right, ↓reduceIte, Nat.mul_div_right m (pow_pos hp.pos (j + 1)),
              charTwistWeight_mul_coprime_prime_pow hp hpq ψ (j + 1) m, B₀]
            ring)
          (hsum₀ s ((le_max_left σ₀ 1).trans_lt hs))
      have hdiff := hG₁.sub hG₂
      have hsub_val :
          (((r : ℝ) : ℂ) ^ s / ((p ^ j : ℕ) : ℂ) ^ s *
            (A (p ^ j) * (ψ⁻¹ (p : ZMod q₀)) ^ j)) * Λ₀ s -
          (((r : ℝ) : ℂ) ^ s / ((p ^ (j + 1) : ℕ) : ℂ) ^ s *
            ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (j + 1))) *
            Λ₀ s =
          (((((r : ℝ) : ℂ) ^ s / ((p ^ j : ℕ) : ℂ) ^ s *
              (A (p ^ j) * (ψ⁻¹ (p : ZMod q₀)) ^ j)) -
            (((r : ℝ) : ℂ) ^ s / ((p ^ (j + 1) : ℕ) : ℂ) ^ s *
              ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (j - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (j + 1)))) *
            Λ₀ s) := by ring
      rw [hsub_val] at hdiff
      refine hdiff.congr_fun (fun n => ?_)
      have hFG : (if p ^ j ∣ n then B₀ n else 0) = G₁ n - G₂ n := by
        by_cases hjn : p ^ j ∣ n
        · rcases hjn with ⟨m, rfl⟩
          have hdvd_j1 : p ^ (j + 1) ∣ p ^ j * m ↔ p ∣ m := by
            rw [pow_succ]
            exact mul_dvd_mul_iff_left (pow_ne_zero j hp.ne_zero)
          have hdiv_j1 : (p ^ j * m) / p ^ (j + 1) = m / p := by
            rw [pow_succ, Nat.mul_div_mul_left m p (pow_pos hp.pos j)]
          dsimp [G₁, G₂, B₀]
          simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right m (pow_pos hp.pos j),
            hdvd_j1, hdiv_j1]
          rw [hEP.unramified_pow_mul hp hpN hj m]
          by_cases hpm : p ∣ m
          · simp [hpm]; ring
          · simp [hpm]
        · have hjn1 : ¬(p ^ (j + 1) ∣ n) :=
            fun h => hjn (dvd_trans (pow_dvd_pow p (Nat.le_succ j)) h)
          simp [G₁, G₂, hjn, hjn1]
      dsimp [dirichletTerm]
      rw [hFG]
      ring
    have hmul_p : ψ (p : ZMod q₀) * ψ⁻¹ (p : ZMod q₀) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hunit_p]
    have hc_α : ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ α = 1 := by
      have hp_pow : ((p ^ α : ℕ) : ZMod q₀) = (p : ZMod q₀) ^ α := by push_cast; rfl
      rw [hp_pow, map_pow, ← mul_pow, hmul_p, one_pow]
    have hc_α1 : ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1) = ψ (p : ZMod q₀) := by
      have hα_eq : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
      have hp_pow : ((p ^ α : ℕ) : ZMod q₀) = (p : ZMod q₀) ^ (α - 1) * (p : ZMod q₀) := by
        conv_lhs => rw [hα_eq]
        push_cast; rw [pow_succ]
      rw [hp_pow, map_mul, map_pow]
      calc (ψ (p : ZMod q₀) ^ (α - 1) * ψ (p : ZMod q₀)) * ψ⁻¹ (p : ZMod q₀) ^ (α - 1)
        _ = (ψ (p : ZMod q₀) ^ (α - 1) * ψ⁻¹ (p : ZMod q₀) ^ (α - 1)) * ψ (p : ZMod q₀) := by ring
        _ = (ψ (p : ZMod q₀) * ψ⁻¹ (p : ZMod q₀)) ^ (α - 1) * ψ (p : ZMod q₀) := by rw [mul_pow]
        _ = ψ (p : ZMod q₀) := by rw [hmul_p, one_pow, one_mul]
    have hc_αp1 : ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1) =
        ψ⁻¹ (p : ZMod q₀) := by
      rw [pow_succ, ← mul_assoc, hc_α, one_mul]
    have hr_cast : ((r : ℝ) : ℂ) = ((p ^ α : ℕ) : ℂ) := Complex.ofReal_natCast (p ^ α)
    have hpC : ((p : ℝ) : ℂ) = (p : ℂ) := Complex.ofReal_natCast p
    have hquo_0 : ((r : ℝ) : ℂ) ^ s / ((p ^ α : ℕ) : ℂ) ^ s = 1 := by
      rw [hr_cast]
      have hne : ((p ^ α : ℕ) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
        exact Or.inl (Nat.cast_ne_zero.mpr (pow_ne_zero α hp.ne_zero))
      exact div_self hne
    have hquo_p1 : ((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s =
        ((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) := by
      have hαC : ((α - 1 : ℕ) : ℂ) = (α : ℂ) - 1 := by
        have h1 : (α - 1) + 1 = α := Nat.sub_add_cancel hα
        have h1C : ((α - 1 : ℕ) : ℂ) + 1 = (α : ℂ) := by exact_mod_cast h1
        linear_combination h1C
      rw [hr_cast, prime_pow_cpow_eq_exp_log hp α s,
        prime_pow_cpow_eq_exp_log hp (α - 1) s, hαC, hpC, prime_cpow_eq_exp_log hp,
        ← Complex.exp_sub]
      congr 1; push_cast; ring
    have hquo_m1 : ((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s * (p : ℂ) ^ (2 * m_k) =
        ((p : ℝ) : ℂ) ^ (((-1 : ℝ) : ℂ) * s + (((2 * m_k : ℕ) : ℝ) : ℂ)) := by
      rw [hr_cast, prime_pow_cpow_eq_exp_log hp α s,
        prime_pow_cpow_eq_exp_log hp (α + 1) s, prime_natPow_eq_exp_log hp (2 * m_k),
        hpC, prime_cpow_eq_exp_log hp, ← Complex.exp_sub, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hp_2mk : ((p ^ α : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 1) =
        ((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k) := by
      have hα_eq : α = (α - 1) + 1 := (Nat.sub_add_cancel hα).symm
      have hmk_eq : (2 * m_k - 1) + 1 = 2 * m_k := Nat.sub_add_cancel (by omega)
      conv_lhs => rw [hα_eq]
      push_cast
      rw [pow_succ]
      calc ((p : ℂ) ^ (α - 1) * (p : ℂ)) * (p : ℂ) ^ (2 * m_k - 1)
        _ = (p : ℂ) ^ (α - 1) * ((p : ℂ) ^ (2 * m_k - 1) * (p : ℂ)) := by ring
        _ = (p : ℂ) ^ (α - 1) * (p : ℂ) ^ (2 * m_k) := by rw [← pow_succ, hmk_eq]
    by_cases hα1 : α = 1
    · -- Case `α = 1`: `α - 1 = 0`, second indicator is `1 ∣ n` (always true)
      have hterm0 : HasSum (dirichletTerm M₁ (fun n => if p ^ 0 ∣ n then B₀ n else 0) s)
          ((((r : ℝ) : ℂ) ^ s / ((p ^ 0 : ℕ) : ℂ) ^ s * (1 : ℂ)) * Λ₀ s) :=
        hasSum_dirichletTerm_dvd (by norm_num : 0 < p ^ 0) hr_pos hsqrt hB₀0
          (fun n hnd => absurd (by simp : p ^ 0 ∣ n) hnd)
          (fun m => by simp)
          (hsum₀ s ((le_max_left σ₀ 1).trans_lt hs))
      have hcomb := ((hterm_ge1 hα).mul_left (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ))).sub
        ((by simpa [hα1] using hterm0 :
          HasSum (dirichletTerm M₁ (fun n => if p ^ (α - 1) ∣ n then B₀ n else 0) s)
            ((((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s * (1 : ℂ)) * Λ₀ s)).mul_left
          (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)))
      have hval :
          (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
            (((((r : ℝ) : ℂ) ^ s / ((p ^ α : ℕ) : ℂ) ^ s *
                (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α)) -
              (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)))) *
              Λ₀ s) -
          (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
            ((((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s * (1 : ℂ)) * Λ₀ s) =
          P_unram ψ s * Λ₀ s := by
        unfold P_unram
        dsimp only [C_mid, C_side]
        rw [hquo_0, hquo_p1]
        have hmid_sub :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
              (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1))) =
            ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) * ψ⁻¹ (p : ZMod q₀) *
              ((p : ℝ) : ℂ) ^ (((-1 : ℝ) : ℂ) * s + (((2 * m_k : ℕ) : ℝ) : ℂ)) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
                (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                  ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)) *
                  (((p ^ α : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 1)) * A (p ^ (α - 1)) *
                  (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s) := by ring
            _ = ψ⁻¹ (p : ZMod q₀) * (((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k)) *
                  A (p ^ (α - 1)) * (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s) := by
                  rw [hc_αp1, hp_2mk]
            _ = ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) * ψ⁻¹ (p : ZMod q₀) *
                  (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s * (p : ℂ) ^ (2 * m_k)) := by ring
            _ = _ := by rw [hquo_m1]
        have hfirst :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
              (1 * (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α)) =
            ((p ^ α : ℕ) : ℂ) * A (p ^ α) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
                (1 * (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ α) *
                  (((p ^ α : ℕ) : ℂ) * A (p ^ α)) := by ring
            _ = ((p ^ α : ℕ) : ℂ) * A (p ^ α) := by rw [hc_α, one_mul]
        have hpull : ∀ (c x y d z L_val : ℂ),
            c * ((x - y) * L_val) - d * ((z * 1) * L_val) =
              (c * x - c * y - d * z) * L_val := fun _ _ _ _ _ _ => by ring
        rw [hpull, hfirst, hmid_sub]
        subst hα1
        simp only [↓reduceIte, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, hEP.one, one_mul]
        ring
      rw [hval] at hcomb
      refine hcomb.congr_fun (fun n => ?_)
      dsimp [dirichletTerm, B₀]
      rw [charTwistWeight_coprime_prime_pow hq₀ hp hα hpq hdvd ψ n]
      by_cases h1 : p ^ α ∣ n <;> by_cases h2 : p ^ (α - 1) ∣ n <;>
        simp [h1, h2] <;> ring
    · -- Case `α ≥ 2`: `1 ≤ α - 1`, both terms use `hterm_ge1`
      have hα2 : 2 ≤ α := by omega
      have hα1_ge1 : 1 ≤ α - 1 := by omega
      have hcomb := ((hterm_ge1 hα).mul_left (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ))).sub
        ((hterm_ge1 hα1_ge1).mul_left (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)))
      have hsub1_eq : (α - 1) + 1 = α := Nat.sub_add_cancel hα
      have hsub2_eq : (α - 1) - 1 = α - 2 := by omega
      have hmk2 : ((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 1) =
          ((p ^ α : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 2) := by
        have hmk_s : (2 * m_k - 2) + 1 = 2 * m_k - 1 := by omega
        conv_lhs => rw [← hmk_s, pow_succ]
        calc ((p ^ (α - 1) : ℕ) : ℂ) * ((p : ℂ) ^ (2 * m_k - 2) * (p : ℂ))
          _ = (((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ)) * (p : ℂ) ^ (2 * m_k - 2) := by ring
          _ = ((p ^ α : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 2) := by
              congr 1; push_cast; rw [← pow_succ, hsub1_eq]
      have hval :
          (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
            (((((r : ℝ) : ℂ) ^ s / ((p ^ α : ℕ) : ℂ) ^ s *
                (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α)) -
              (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)))) *
              Λ₀ s) -
          (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
            (((((r : ℝ) : ℂ) ^ s / ((p ^ (α - 1) : ℕ) : ℂ) ^ s *
                (A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1))) -
              (((r : ℝ) : ℂ) ^ s / ((p ^ ((α - 1) + 1) : ℕ) : ℂ) ^ s *
                ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ ((α - 1) - 1)) *
                  (ψ⁻¹ (p : ZMod q₀)) ^ ((α - 1) + 1)))) *
              Λ₀ s) =
          P_unram ψ s * Λ₀ s := by
        unfold P_unram
        dsimp only [C_mid, C_side]
        simp only [hα1, ↓reduceIte, hsub1_eq, hsub2_eq]
        rw [hquo_0, hquo_p1]
        have ht1 :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
              (1 * (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α)) =
            ((p ^ α : ℕ) : ℂ) * A (p ^ α) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
                (1 * (A (p ^ α) * (ψ⁻¹ (p : ZMod q₀)) ^ α))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ α) *
                  (((p ^ α : ℕ) : ℂ) * A (p ^ α)) := by ring
            _ = ((p ^ α : ℕ) : ℂ) * A (p ^ α) := by rw [hc_α, one_mul]
        have ht2 :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
              (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1))) =
            ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) * ψ⁻¹ (p : ZMod q₀) *
              ((p : ℝ) : ℂ) ^ (((-1 : ℝ) : ℂ) * s + (((2 * m_k : ℕ) : ℝ) : ℂ)) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ α : ℕ) : ℂ)) *
                (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s *
                  ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α + 1)) *
                  (((p ^ α : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 1)) * A (p ^ (α - 1)) *
                  (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s) := by ring
            _ = ψ⁻¹ (p : ZMod q₀) * (((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k)) *
                  A (p ^ (α - 1)) * (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s) := by
                  rw [hc_αp1, hp_2mk]
            _ = ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) * ψ⁻¹ (p : ZMod q₀) *
                  (((r : ℝ) : ℂ) ^ s / ((p ^ (α + 1) : ℕ) : ℂ) ^ s * (p : ℂ) ^ (2 * m_k)) := by ring
            _ = _ := by rw [hquo_m1]
        have ht3 :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
              (((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) *
                (A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1))) =
            ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) * ψ (p : ZMod q₀) *
              ((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
                (((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) *
                  (A (p ^ (α - 1)) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1)))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ (α - 1)) *
                  ((p ^ (α - 1) : ℕ) : ℂ) * A (p ^ (α - 1)) *
                  ((p : ℝ) : ℂ) ^ (((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ)) := by ring
            _ = _ := by rw [hc_α1]; ring
        have ht4 :
            (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
              (1 * ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 2)) * (ψ⁻¹ (p : ZMod q₀)) ^ α)) =
            ((p ^ α : ℕ) : ℂ) * ((p : ℂ) ^ (2 * m_k - 2) * A (p ^ (α - 2))) := by
          calc (ψ ((p ^ α : ℕ) : ZMod q₀) * ((p ^ (α - 1) : ℕ) : ℂ)) *
                (1 * ((p : ℂ) ^ (2 * m_k - 1) * A (p ^ (α - 2)) * (ψ⁻¹ (p : ZMod q₀)) ^ α))
            _ = (ψ ((p ^ α : ℕ) : ZMod q₀) * (ψ⁻¹ (p : ZMod q₀)) ^ α) *
                  (((p ^ (α - 1) : ℕ) : ℂ) * (p : ℂ) ^ (2 * m_k - 1)) * A (p ^ (α - 2)) := by ring
            _ = ((p ^ α : ℕ) : ℂ) * ((p : ℂ) ^ (2 * m_k - 2) * A (p ^ (α - 2))) := by
                  rw [hc_α, one_mul, hmk2]; ring
        have hpull2 : ∀ (c x y d u v L_val : ℂ),
            c * ((x - y) * L_val) - d * ((u - v) * L_val) =
              ((c * x - c * y) - (d * u - d * v)) * L_val := fun _ _ _ _ _ _ _ => by ring
        rw [hpull2, ht1, ht2, ht3, ht4]
        ring
      rw [hval] at hcomb
      refine hcomb.congr_fun (fun n => ?_)
      dsimp [dirichletTerm, B₀]
      rw [charTwistWeight_coprime_prime_pow hq₀ hp hα hpq hdvd ψ n]
      by_cases h1 : p ^ α ∣ n <;> by_cases h2 : p ^ (α - 1) ∣ n <;>
        simp [h1, h2] <;> ring
  obtain ⟨Λ₀, Λ₀_inv, hΛ₀, hΛ₀_inv, hfe₀⟩ := hFE₀
  have hcl_inv : (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ =
      DirichletCharacter.changeLevel hdvd (χ₀⁻¹) :=
    (map_inv (DirichletCharacter.changeLevel hdvd) χ₀).symm
  refine ⟨fun s => P_unram χ₀ s * Λ₀ s, fun s => P_unram (χ₀⁻¹) s * Λ₀_inv s,
    hscale_L χ₀ hΛ₀, ?_, ?_⟩
  · rw [hcl_inv]
    exact hscale_L (χ₀⁻¹) hΛ₀_inv
  · intro s
    dsimp only
    have hP_symm : P_unram χ₀ (((2 * m_k : ℕ) : ℂ) - s) = P_unram (χ₀⁻¹) s := by
      unfold P_unram
      rw [inv_inv χ₀]
      have ha1 : ((1 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + ((0 : ℝ) : ℂ) =
          ((-1 : ℝ) : ℂ) * s + (((2 * m_k : ℕ) : ℝ) : ℂ) := by push_cast; ring
      have ha2 : ((-1 : ℝ) : ℂ) * (((2 * m_k : ℕ) : ℂ) - s) + (((2 * m_k : ℕ) : ℝ) : ℂ) =
          ((1 : ℝ) : ℂ) * s + ((0 : ℝ) : ℂ) := by push_cast; ring
      rw [ha1, ha2]
      ring
    have hcop_N₁ : IsCoprime (-(N₁ : ℤ)) ((p ^ α * q₀ : ℕ) : ℤ) := by
      have hc : Nat.Coprime N₁ (p ^ α * q₀) := by
        dsimp [N₁]; rw [← hgcd]; exact coprime_div_gcd_of_squarefree hsf (p ^ α * q₀)
      have hcZ : IsCoprime (N₁ : ℤ) ((p ^ α * q₀ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
      exact ⟨-hcZ.choose, hcZ.choose_spec.choose, by linear_combination hcZ.choose_spec.choose_spec⟩
    have hcl_eval :
        (DirichletCharacter.changeLevel hdvd χ₀)⁻¹ (-(N₁ : ZMod (p ^ α * q₀))) =
          χ₀⁻¹ (-(N₁ : ZMod q₀)) := by
      rw [hcl_inv]
      have hcast1 : (-(N₁ : ZMod (p ^ α * q₀))) = ((-(N₁ : ℤ) : ℤ) : ZMod (p ^ α * q₀)) := by
        push_cast; rfl
      have hcast0 : (-(N₁ : ZMod q₀)) = ((-(N₁ : ℤ) : ℤ) : ZMod q₀) := by push_cast; rfl
      rw [hcast1, DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ₀⁻¹) hdvd hcop_N₁, ← hcast0]
    change P_unram χ₀ (((2 * m_k : ℕ) : ℂ) - s) * Λ₀ (((2 * m_k : ℕ) : ℂ) - s) =
      (Complex.I ^ ((2 * m_k : ℕ) : ℤ) * extendSign η (N / Nat.gcd N (p ^ α * q₀)) *
        (DirichletCharacter.changeLevel hdvd χ₀)⁻¹
          (-((N / Nat.gcd N (p ^ α * q₀) : ℕ) : ZMod (p ^ α * q₀)))) *
      (P_unram (χ₀⁻¹) s * Λ₀_inv s)
    rw [hgcd, hP_symm, hfe₀ s]
    dsimp [N₁] at hcl_eval ⊢
    rw [hcl_eval]
    ring

lemma hasTwistFEPair_congr_level {N m_k : ℕ} {A η : ℕ → ℂ}
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (heq : q₁ = q₂)
    {q₀ : ℕ} {χ₀ : DirichletCharacter ℂ q₀} (hd₁ : q₀ ∣ q₁) (hd₂ : q₀ ∣ q₂)
    (h : HasTwistFEPair N m_k A η q₁ (DirichletCharacter.changeLevel hd₁ χ₀)) :
    HasTwistFEPair N m_k A η q₂ (DirichletCharacter.changeLevel hd₂ χ₀) := by
  subst heq
  exact h

/-- **Main Euler-Product Twist Reduction Theorem**: for any squarefree level `N ≥ 1`, even weight
`k = 2 * m_k ≥ 2`, Atkin–Lehner prime signs `η`, and degree-2 Euler-product sequence `A`, if
`HasTwistFEPair N m_k A η q* χ*` holds for every **primitive** Dirichlet character `χ*` of
conductor `1 ≤ q* ≤ Q`, then `HasTwistFEPair N m_k A η q χ` holds for **every** Dirichlet character
`χ` of modulus `1 ≤ q ≤ Q`. -/
theorem eulerProduct_hasTwistFEPair_all
    {N m_k : ℕ} (hN : 0 < N) (hsf : Squarefree N) (hm_k : 1 ≤ m_k)
    {A η : ℕ → ℂ} (hη : ∀ p, p.Prime → p ∣ N → η p = 1 ∨ η p = -1)
    (hEP : IsDegreeTwoEulerProduct N m_k A η) (Q : ℕ)
    (hprim_all : ∀ (q_star : ℕ) (hq1 : 1 ≤ q_star), q_star ≤ Q →
      letI : NeZero q_star := ⟨(Nat.one_le_iff_ne_zero.mp hq1)⟩
      ∀ χ_star : DirichletCharacter ℂ q_star, χ_star.IsPrimitive →
        HasTwistFEPair N m_k A η q_star χ_star)
    (q : ℕ) (hq1 : 1 ≤ q) (hqQ : q ≤ Q) [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    HasTwistFEPair N m_k A η q χ := by
  set q_star := χ.conductor
  have hq_star_dvd : q_star ∣ q := χ.conductor_dvd_level
  have hq_star_pos : 0 < q_star := Nat.pos_of_dvd_of_pos hq_star_dvd hq1
  have hq_star_le_q : q_star ≤ q := Nat.le_of_dvd hq1 hq_star_dvd
  have hq_star_le_Q : q_star ≤ Q := hq_star_le_q.trans hqQ
  have : NeZero q_star := ⟨hq_star_pos.ne'⟩
  set χ_star : DirichletCharacter ℂ q_star := χ.primitiveCharacter
  have hχ_star_prim : χ_star.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hbase : HasTwistFEPair N m_k A η q_star χ_star :=
    hprim_all q_star hq_star_pos hq_star_le_Q χ_star hχ_star_prim
  -- Strong induction on `m` for all multiples `m * q_star` (`m ≥ 1`)
  have hind : ∀ (m : ℕ) (hm_pos : 0 < m),
      let _ : NeZero (m * q_star) := ⟨(Nat.mul_pos hm_pos hq_star_pos).ne'⟩
      HasTwistFEPair N m_k A η (m * q_star)
        (DirichletCharacter.changeLevel (dvd_mul_left q_star m) χ_star) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm_pos
      have : NeZero (m * q_star) := ⟨(Nat.mul_pos hm_pos hq_star_pos).ne'⟩
      by_cases hrad : ∀ p, p.Prime → p ∣ m → p ∣ q_star
      · exact sameRadical_hasTwistFEPair hsf hEP hq_star_pos hm_pos hrad
          (dvd_mul_left q_star m) hχ_star_prim hbase
      · push Not at hrad
        rcases hrad with ⟨p, hp_prime, hp_dvd_m, hp_not_q_star⟩
        set M_cur := m * q_star
        have hM_ne : M_cur ≠ 0 := (Nat.mul_pos hm_pos hq_star_pos).ne'
        set α := M_cur.factorization p
        have hp_dvd_M : p ∣ M_cur := dvd_mul_of_dvd_left hp_dvd_m q_star
        have hα_pos : 1 ≤ α := Nat.Prime.factorization_pos_of_dvd hp_prime hM_ne hp_dvd_M
        have : NeZero (p ^ α) := ⟨pow_ne_zero α hp_prime.ne_zero⟩
        have hpα_dvd_M : p ^ α ∣ M_cur := Nat.ordProj_dvd M_cur p
        have hcop_pq_star : Nat.Coprime (p ^ α) q_star :=
          (hp_prime.coprime_iff_not_dvd.mpr hp_not_q_star).pow_left α
        have hpα_dvd_m : p ^ α ∣ m := hcop_pq_star.dvd_of_dvd_mul_right hpα_dvd_M
        set m₀ := m / p ^ α
        have hm_split : p ^ α * m₀ = m := Nat.mul_div_cancel' hpα_dvd_m
        have hm₀_pos : 0 < m₀ :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm_split; exact hm_pos.ne' hm_split.symm)
        have hm₀_lt : m₀ < m := by
          have hpα_gt1 : 1 < p ^ α := one_lt_pow₀ hp_prime.one_lt (by omega)
          rw [← hm_split]
          exact lt_mul_of_one_lt_left hm₀_pos hpα_gt1
        set q₀ := m₀ * q_star
        have hq₀_pos : 0 < q₀ := Nat.mul_pos hm₀_pos hq_star_pos
        have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
        have hM_eq : p ^ α * q₀ = M_cur := by
          dsimp [q₀, M_cur]; rw [← mul_assoc, hm_split]
        have hp_not_q₀ : ¬(p ∣ q₀) := by
          have hq₀_eq : q₀ = M_cur / p ^ α := by
            rw [← hM_eq, Nat.mul_div_right _ (pow_pos hp_prime.pos α)]
          rw [hq₀_eq]
          exact Nat.not_dvd_ordCompl hp_prime hM_ne
        have hFE₀ := ih m₀ hm₀_lt hm₀_pos
        have : NeZero (p ^ α * q₀) := ⟨(Nat.mul_pos (pow_pos hp_prime.pos α) hq₀_pos).ne'⟩
        have hstep : HasTwistFEPair N m_k A η (p ^ α * q₀)
            (DirichletCharacter.changeLevel (dvd_mul_left q₀ (p ^ α))
              (DirichletCharacter.changeLevel (dvd_mul_left q_star m₀) χ_star)) := by
          by_cases hpN : p ∣ N
          · exact coprimePrimePow_hasTwistFEPair_ramified hN hsf hm_k hη hEP
              hq₀_pos hp_prime hpN hα_pos hp_not_q₀ (dvd_mul_left q₀ (p ^ α)) hFE₀
          · exact coprimePrimePow_hasTwistFEPair_unramified hsf hm_k hEP
              hq₀_pos hp_prime hpN hα_pos hp_not_q₀ (dvd_mul_left q₀ (p ^ α)) hFE₀
        have hcl_comp :
            DirichletCharacter.changeLevel (dvd_mul_left q₀ (p ^ α))
              (DirichletCharacter.changeLevel (dvd_mul_left q_star m₀) χ_star) =
            DirichletCharacter.changeLevel
              (dvd_trans (dvd_mul_left q_star m₀) (dvd_mul_left q₀ (p ^ α))) χ_star :=
          (DirichletCharacter.changeLevel_trans χ_star
            (dvd_mul_left q_star m₀) (dvd_mul_left q₀ (p ^ α))).symm
        rw [hcl_comp] at hstep
        exact hasTwistFEPair_congr_level hM_eq _ (dvd_mul_left q_star m) hstep
  set m := q / q_star
  have hm_mul : m * q_star = q := Nat.div_mul_cancel hq_star_dvd
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hm_mul; exact (Nat.one_le_iff_ne_zero.mp hq1) hm_mul.symm)
  have : NeZero (m * q_star) := ⟨(Nat.mul_pos hm_pos hq_star_pos).ne'⟩
  have hres := hind m hm_pos
  have hχ_eq : χ = DirichletCharacter.changeLevel hq_star_dvd χ_star :=
    χ.changeLevel_primitiveCharacter.symm
  rw [hχ_eq]
  exact hasTwistFEPair_congr_level hm_mul (dvd_mul_left q_star m) hq_star_dvd hres

end TwistReduction

end TruthMines.SquarefreeSmallConductorConverse
