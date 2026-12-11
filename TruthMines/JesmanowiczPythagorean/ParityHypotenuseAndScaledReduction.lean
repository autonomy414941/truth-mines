import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jeśmanowicz's Conjecture on Pythagorean Triples (1956): Scaled Equivalence, Universal `c ≡ 1 (mod 4)` & `4 ∣ b` Laws, Leg-Parity Forcing, and Diagonal Exponent Settlement

In 1955/56 Zenon Jeśmanowicz (*Wiadom. Mat.* **1**, 196–202) conjectured that for every primitive
Pythagorean triple `(a, b, c)` (`a^2 + b^2 = c^2`, `gcd(a, b) = 1`, `2 ∣ b`) and every scale
factor `n ≥ 1`, the exponential Diophantine equation

$$(a n)^x + (b n)^y = (c n)^z \qquad (x, y, z \in \mathbb{N},\; x, y, z \ge 1)$$

has `(x, y, z) = (2, 2, 2)` as its **unique** solution.

This foundational module establishes in pure-kernel Lean 4:

1. **Opposite-Parity & Exact Scaled-to-General Equivalence (`jesmanowicz_general_iff_scaled`)**:
   - Proves that every coprime Pythagorean pair `(a, b)` has opposite parity (`a` odd, `b` even or
     vice versa), since two odd squares sum to `2 (mod 4)` while no square is `2 (mod 4)`.
   - Proves the exact non-weakening equivalence between the general Pythagorean conjecture
     (`∀ A^2 + B^2 = C^2, A^x + B^y = C^z ⟹ (x, y, z) = (2, 2, 2)`) and Jeśmanowicz's scaled
     primitive conjecture (`(a n)^x + (b n)^y = (c n)^z ⟹ (x, y, z) = (2, 2, 2)` with `Even b`).

2. **Universal `4 ∣ b`, `c ≡ 1 (mod 4)`, and `a ≡ 3 (mod 4) ⟹ Even x` Law
   (`primitive_pythagorean_mod_four_and_leg_parity`)**:
   - Proves for **every** primitive Pythagorean triple `(a, b, c)` (`Even b`) that `Odd a`,
     `4 ∣ b`, `Odd c`, `Nat.Coprime a c`, `Nat.Coprime b c`, and **`c % 4 = 1`** (via Fermat's
     little theorem ruling out any prime divisor `p ≡ 3 (mod 4)` of `c`).
   - Deduces that in every primitive solution `a^x + b^y = c^z` (`1 ≤ y`), `a^x % 4 = 1`, so
     `a % 4 = 3` unconditionally forces `Even x`.

3. **Unconditional Diagonal & Equal-Leg Settlements (`pythagorean_diagonal_exp_iff`,
   `pythagorean_equal_legs_z_lt_x`)**:
   - Proves `A^x + B^x = C^x ↔ x = 2` for every Pythagorean triple `(A, B, C)`.
   - Proves that any equal-leg solution `A^x + B^x = C^z` with `(x, z) ≠ (2, 2)` satisfies
     `3 ≤ x` and `2 ≤ z < x`.
-/

set_option autoImplicit false

namespace TruthMines.JesmanowiczPythagorean

/-! ## Section 1: Pythagorean Triples and Jeśmanowicz's Conjectures -/

/-- `(A, B, C)` is a positive-integer Pythagorean triple (`A^2 + B^2 = C^2`). -/
def PythagoreanTripleNat (A B C : ℕ) : Prop :=
  1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ C ∧ A ^ 2 + B ^ 2 = C ^ 2

/-- `(a, b, c)` is a normalized primitive Pythagorean triple (`a^2 + b^2 = c^2`, `gcd(a, b) = 1`,
and `b` is the even leg). -/
def PrimitivePythagoreanTripleNat (a b c : ℕ) : Prop :=
  PythagoreanTripleNat a b c ∧ Nat.Coprime a b ∧ Even b

/-- **Jeśmanowicz's Conjecture for Primitive Pythagorean Triples (`n = 1`, 1956)**:
For every primitive Pythagorean triple `(a, b, c)`, `a^x + b^y = c^z` in positive integers
`(x, y, z)` implies `(x, y, z) = (2, 2, 2)`. -/
def JesmanowiczPrimitiveConjecture : Prop :=
  ∀ a b c x y z : ℕ,
    PrimitivePythagoreanTripleNat a b c →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    a ^ x + b ^ y = c ^ z →
      x = 2 ∧ y = 2 ∧ z = 2

/-- **Jeśmanowicz's Scaled Conjecture (1956)**:
For every primitive Pythagorean triple `(a, b, c)` and scale `n ≥ 1`, `(a n)^x + (b n)^y = (c n)^z`
in positive integers `(x, y, z)` implies `(x, y, z) = (2, 2, 2)`. -/
def JesmanowiczScaledConjecture : Prop :=
  ∀ a b c n x y z : ℕ,
    PrimitivePythagoreanTripleNat a b c →
    1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z →
    (a * n) ^ x + (b * n) ^ y = (c * n) ^ z →
      x = 2 ∧ y = 2 ∧ z = 2

/-- **General Pythagorean Exponential Conjecture**:
For every positive-integer Pythagorean triple `A^2 + B^2 = C^2`, `A^x + B^y = C^z` in positive
integers `(x, y, z)` implies `(x, y, z) = (2, 2, 2)`. -/
def JesmanowiczGeneralConjecture : Prop :=
  ∀ A B C x y z : ℕ,
    PythagoreanTripleNat A B C →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    A ^ x + B ^ y = C ^ z →
      x = 2 ∧ y = 2 ∧ z = 2

/-! ## Section 2: Opposite Parity and Exact Scaled-to-General Equivalence -/

private theorem sq_mod_four_zero_or_one (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · left
    have h4 : (u + u) ^ 2 = 4 * u ^ 2 := by ring
    rw [h4, Nat.mul_mod_right]
  · right
    have h4 : (2 * u + 1) ^ 2 = 1 + (u * (u + 1)) * 4 := by ring
    rw [h4, Nat.add_mul_mod_self_right]

/-- In any coprime Pythagorean triple `a^2 + b^2 = c^2`, exactly one of `a, b` is even and the
other is odd. -/
theorem coprime_pythagorean_opposite_parity {a b c : ℕ}
    (hpyth : PythagoreanTripleNat a b c) (hcop : Nat.Coprime a b) :
    (Odd a ∧ Even b) ∨ (Even a ∧ Odd b) := by
  rcases hpyth with ⟨_, _, _, hsq⟩
  rcases Nat.even_or_odd a with ha_ev | ha_odd
  · right
    refine ⟨ha_ev, ?_⟩
    rcases Nat.even_or_odd b with hb_ev | hb_odd
    · exfalso
      rcases ha_ev with ⟨u, rfl⟩
      rcases hb_ev with ⟨v, rfl⟩
      have h2a : 2 ∣ u + u := ⟨u, by ring⟩
      have h2b : 2 ∣ v + v := ⟨v, by ring⟩
      have h2g : 2 ∣ Nat.gcd (u + u) (v + v) := Nat.dvd_gcd h2a h2b
      rw [hcop] at h2g
      have := Nat.le_of_dvd (by decide) h2g
      omega
    · exact hb_odd
  · left
    refine ⟨ha_odd, ?_⟩
    rcases Nat.even_or_odd b with hb_ev | hb_odd
    · exact hb_ev
    · exfalso
      rcases ha_odd with ⟨u, rfl⟩
      rcases hb_odd with ⟨v, rfl⟩
      have hlhs_mod : ((2 * u + 1) ^ 2 + (2 * v + 1) ^ 2) % 4 = 2 := by
        have h : (2 * u + 1) ^ 2 + (2 * v + 1) ^ 2 = 2 + (u * (u + 1) + v * (v + 1)) * 4 := by
          ring
        rw [h, Nat.add_mul_mod_self_right]
      rw [hsq] at hlhs_mod
      rcases sq_mod_four_zero_or_one c with hc0 | hc1 <;> omega

private theorem dvd_of_sq_dvd_sq :
    ∀ d C : ℕ, d ^ 2 ∣ C ^ 2 → d ∣ C := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro C hsq
    by_cases hd0 : d = 0
    · subst hd0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_dvd_iff,
        sq_eq_zero_iff] at hsq
      rw [hsq]
    · by_cases hd1 : d = 1
      · subst hd1
        exact one_dvd C
      · let p := Nat.minFac d
        have hp : Nat.Prime p := Nat.minFac_prime hd1
        have hpd : p ∣ d := Nat.minFac_dvd d
        rcases hpd with ⟨d', hd_eq⟩
        have hp_C2 : p ∣ C ^ 2 := dvd_trans ⟨p * d' ^ 2, by rw [hd_eq]; ring⟩ hsq
        have hp_C : p ∣ C := hp.dvd_of_dvd_pow hp_C2
        rcases hp_C with ⟨C', hC_eq⟩
        have hd'_sq : d' ^ 2 ∣ C' ^ 2 := by
          rw [hd_eq, hC_eq] at hsq
          rcases hsq with ⟨w, hw⟩
          have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp.pos
          refine ⟨w, Nat.mul_left_cancel hp2_pos ?_⟩
          linarith [show p ^ 2 * C' ^ 2 = (p * C') ^ 2 by ring,
            show p ^ 2 * (d' ^ 2 * w) = (p * d') ^ 2 * w by ring]
        have hd'_lt : d' < d := by
          have hp2 := hp.two_le
          have hd'_pos : 0 < d' := by
            by_contra h0
            have : d' = 0 := by omega
            rw [this, mul_zero] at hd_eq
            exact hd0 hd_eq
          nlinarith
        have hd'_C' : d' ∣ C' := ih d' hd'_lt C' hd'_sq
        rw [hd_eq, hC_eq]
        exact Nat.mul_dvd_mul_left p hd'_C'

/-- Every positive-integer Pythagorean triple `(A, B, C)` factors uniquely up to leg order as a
positive scale `n = gcd(A, B)` of a normalized `PrimitivePythagoreanTripleNat`. -/
theorem pythagorean_decomp_primitive {A B C : ℕ} (hpyth : PythagoreanTripleNat A B C) :
    ∃ a b c n : ℕ,
      1 ≤ n ∧
      PrimitivePythagoreanTripleNat a b c ∧
      c * n = C ∧
      ((a * n = A ∧ b * n = B) ∨ (b * n = A ∧ a * n = B)) := by
  rcases hpyth with ⟨hA1, hB1, hC1, hsq⟩
  let n : ℕ := Nat.gcd A B
  have hn_pos : 1 ≤ n := Nat.gcd_pos_of_pos_left B (by omega)
  let a0 : ℕ := A / n
  let b0 : ℕ := B / n
  have ha0_mul : a0 * n = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hb0_mul : b0 * n = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have ha0_pos : 1 ≤ a0 :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at ha0_mul; omega
  have hb0_pos : 1 ≤ b0 :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hb0_mul; omega
  have hcop0 : Nat.Coprime a0 b0 := by
    have hg : Nat.gcd (a0 * n) (b0 * n) = 1 * n := by
      rw [ha0_mul, hb0_mul, one_mul]
    rw [Nat.gcd_mul_right] at hg
    exact Nat.mul_right_cancel (by omega : 0 < n) hg
  have hn2_dvd : n ^ 2 ∣ C ^ 2 := by
    rw [← hsq, ← ha0_mul, ← hb0_mul]
    exact ⟨a0 ^ 2 + b0 ^ 2, by ring⟩
  have hn_dvd_C : n ∣ C := dvd_of_sq_dvd_sq n C hn2_dvd
  let c : ℕ := C / n
  have hc_mul : c * n = C := Nat.div_mul_cancel hn_dvd_C
  have hc_pos : 1 ≤ c :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hc_mul; omega
  have hsq0 : a0 ^ 2 + b0 ^ 2 = c ^ 2 := by
    rw [← ha0_mul, ← hb0_mul, ← hc_mul] at hsq
    have hn2_pos : 0 < n ^ 2 := Nat.pow_pos (by omega)
    refine Nat.mul_right_cancel hn2_pos ?_
    calc
      (a0 ^ 2 + b0 ^ 2) * n ^ 2 = (a0 * n) ^ 2 + (b0 * n) ^ 2 := by ring
      _ = (c * n) ^ 2 := hsq
      _ = c ^ 2 * n ^ 2 := by ring
  have hpyth0 : PythagoreanTripleNat a0 b0 c := ⟨ha0_pos, hb0_pos, hc_pos, hsq0⟩
  rcases coprime_pythagorean_opposite_parity hpyth0 hcop0 with ⟨_, hb0_ev⟩ | ⟨ha0_ev, _⟩
  · exact ⟨a0, b0, c, n, hn_pos, ⟨hpyth0, hcop0, hb0_ev⟩, hc_mul, Or.inl ⟨ha0_mul, hb0_mul⟩⟩
  · have hpyth_swap : PythagoreanTripleNat b0 a0 c :=
      ⟨hb0_pos, ha0_pos, hc_pos, by linarith⟩
    exact ⟨b0, a0, c, n, hn_pos, ⟨hpyth_swap, hcop0.symm, ha0_ev⟩, hc_mul,
      Or.inr ⟨ha0_mul, hb0_mul⟩⟩

/-- **Exact Non-Weakening Equivalence (`JesmanowiczGeneralConjecture ↔ JesmanowiczScaledConjecture`)**:
The general Pythagorean exponential conjecture for all positive-integer triples `A^2 + B^2 = C^2` is
unconditionally equivalent to Jeśmanowicz's scaled primitive conjecture. -/
theorem jesmanowicz_general_iff_scaled :
    JesmanowiczGeneralConjecture ↔ JesmanowiczScaledConjecture := by
  constructor
  · intro hgen a b c n x y z hprim hn1 hx hy hz hEq
    rcases hprim with ⟨⟨ha1, hb1, hc1, hsq⟩, _, _⟩
    have hpyth_n : PythagoreanTripleNat (a * n) (b * n) (c * n) :=
      ⟨Nat.mul_pos ha1 hn1, Nat.mul_pos hb1 hn1, Nat.mul_pos hc1 hn1, by
        calc
          (a * n) ^ 2 + (b * n) ^ 2 = (a ^ 2 + b ^ 2) * n ^ 2 := by ring
          _ = c ^ 2 * n ^ 2 := by rw [hsq]
          _ = (c * n) ^ 2 := by ring⟩
    exact hgen (a * n) (b * n) (c * n) x y z hpyth_n hx hy hz hEq
  · intro hscaled A B C x y z hpyth hx hy hz hEq
    rcases pythagorean_decomp_primitive hpyth with
      ⟨a, b, c, n, hn1, hprim, hc_eq, hlegs⟩
    rcases hlegs with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
    · rw [← ha_eq, ← hb_eq, ← hc_eq] at hEq
      exact hscaled a b c n x y z hprim hn1 hx hy hz hEq
    · rw [← hb_eq, ← ha_eq, ← hc_eq, add_comm] at hEq
      rcases hscaled a b c n y x z hprim hn1 hy hx hz hEq with ⟨hy2, hx2, hz2⟩
      exact ⟨hx2, hy2, hz2⟩

/-! ## Section 3: Universal `4 ∣ b`, `c ≡ 1 (mod 4)`, and `a ≡ 3 (mod 4) ⟹ Even x` Laws -/

private theorem exists_prime_three_mod_four_dvd :
    ∀ c : ℕ, c % 4 = 3 → ∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ p ∣ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc4
    have hc_ge3 : 3 ≤ c := by omega
    let p := Nat.minFac c
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpc : p ∣ c := Nat.minFac_dvd c
    have hp_ne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpc
      rcases hpc with ⟨u, hu⟩
      omega
    have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
    have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp_odd with ⟨u, hu⟩
      omega
    rcases hp_mod4 with hp1 | hp3
    · rcases hpc with ⟨q, hcq⟩
      have hq4 : q % 4 = 3 := by
        have hmod : (p * q) % 4 = 3 := by rw [← hcq]; exact hc4
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmod
        exact hmod
      have hq_lt : q < c := by
        have hp2 := hp.two_le
        have hq_pos : 0 < q := by omega
        nlinarith
      rcases ih q hq_lt hq4 with ⟨r, hr, hr4, hrq⟩
      exact ⟨r, hr, hr4, dvd_trans hrq ⟨p, by rw [hcq]; ring⟩⟩
    · exact ⟨p, hp, hp3, hpc⟩

/-- **Universal Modulo-4 & Coprimality Structure of Primitive Pythagorean Triples**:
For **every** normalized primitive Pythagorean triple `(a, b, c)` (`Even b`):
1. `Odd a`, `4 ∣ b`, and `Odd c`;
2. `Nat.Coprime a c` and `Nat.Coprime b c`;
3. `3 ≤ a`, `4 ≤ b`, and `5 ≤ c`;
4. **`c % 4 = 1`** unconditionally;
5. for any positive integers `(x, y, z)` with `a^x + b^y = c^z`, `a^x % 4 = 1` (and hence
   `a % 4 = 3 → Even x`). -/
theorem primitive_pythagorean_mod_four_and_leg_parity {a b c : ℕ}
    (hprim : PrimitivePythagoreanTripleNat a b c) :
    Odd a ∧
    4 ∣ b ∧
    Odd c ∧
    Nat.Coprime a c ∧
    Nat.Coprime b c ∧
    3 ≤ a ∧
    4 ≤ b ∧
    5 ≤ c ∧
    c % 4 = 1 ∧
    (∀ x y z : ℕ, 1 ≤ y → a ^ x + b ^ y = c ^ z → a ^ x % 4 = 1 ∧ (a % 4 = 3 → Even x)) := by
  rcases hprim with ⟨hpyth, hcop, hb_ev⟩
  have ha_odd : Odd a := by
    rcases coprime_pythagorean_opposite_parity hpyth hcop with ⟨hao, _⟩ | ⟨hae, _⟩
    · exact hao
    · exfalso
      rcases hae with ⟨u, rfl⟩
      rcases hb_ev with ⟨v, rfl⟩
      have h2g : 2 ∣ Nat.gcd (u + u) (v + v) := Nat.dvd_gcd ⟨u, by ring⟩ ⟨v, by ring⟩
      rw [hcop] at h2g
      have := Nat.le_of_dvd (by decide) h2g
      omega
  rcases hpyth with ⟨ha1, hb1, hc1, hsq⟩
  have hc_odd : Odd c := by
    rcases ha_odd with ⟨u, hu⟩
    rcases hb_ev with ⟨v, hv⟩
    have hc2_odd : Odd (c ^ 2) := by
      rw [← hsq, hu, hv]
      exact ⟨2 * u ^ 2 + 2 * u + 2 * v ^ 2, by ring⟩
    rcases Nat.even_or_odd c with ⟨w, rfl⟩ | hco
    · exfalso
      rcases hc2_odd with ⟨z, hz⟩
      have : (w + w) ^ 2 = 2 * (2 * w ^ 2) := by ring
      omega
    · exact hco
  have h4_b : 4 ∣ b := by
    rcases ha_odd with ⟨u, hu⟩
    rcases hc_odd with ⟨w, hw⟩
    rcases hb_ev with ⟨v, hv⟩
    have hdiff : (2 * u + 1) ^ 2 + 4 * v ^ 2 = (2 * w + 1) ^ 2 := by
      calc
        (2 * u + 1) ^ 2 + 4 * v ^ 2 = a ^ 2 + b ^ 2 := by rw [hu, hv]; ring
        _ = c ^ 2 := hsq
        _ = (2 * w + 1) ^ 2 := by rw [hw]
    rcases Nat.even_mul_succ_self u with ⟨ru, hru⟩
    rcases Nat.even_mul_succ_self w with ⟨rw', hrw⟩
    have h1 : (2 * u + 1) ^ 2 = 8 * ru + 1 := by
      linarith [show (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 by ring]
    have h2 : (2 * w + 1) ^ 2 = 8 * rw' + 1 := by
      linarith [show (2 * w + 1) ^ 2 = 4 * (w * (w + 1)) + 1 by ring]
    have hv_ev : Even v := by
      rcases Nat.even_or_odd v with hve | ⟨rv, hrv⟩
      · exact hve
      · exfalso
        have hv_sq : 4 * v ^ 2 = 8 * (2 * rv ^ 2 + 2 * rv) + 4 := by
          rw [hrv]; ring
        omega
    rcases hv_ev with ⟨rv, hrv⟩
    exact ⟨rv, by omega⟩
  have hcop_ac : Nat.Coprime a c := by
    by_contra hnot
    let p := Nat.minFac (Nat.gcd a c)
    have hp : Nat.Prime p := Nat.minFac_prime hnot
    have hpg : p ∣ Nat.gcd a c := Nat.minFac_dvd _
    have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a c)
    have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_right a c)
    have hpb2 : p ∣ b ^ 2 := by
      rcases hpa with ⟨ua, hua⟩
      rcases hpc with ⟨uc, huc⟩
      have hsq' : (p * ua) ^ 2 + b ^ 2 = (p * uc) ^ 2 := by
        rw [← hua, ← huc]; exact hsq
      refine ⟨p * (uc ^ 2 - ua ^ 2), ?_⟩
      have hle : ua ^ 2 ≤ uc ^ 2 := by
        by_contra hgt
        have : (p * uc) ^ 2 < (p * ua) ^ 2 := by nlinarith [hp.pos]
        omega
      zify [hle] at hsq' ⊢
      linarith [show (p : ℤ) * ((p : ℤ) * ((uc : ℤ) ^ 2 - (ua : ℤ) ^ 2)) =
        ((p : ℤ) * (uc : ℤ)) ^ 2 - ((p : ℤ) * (ua : ℤ)) ^ 2 by ring]
    have hpb : p ∣ b := hp.dvd_of_dvd_pow hpb2
    have hpg_ab : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop] at hpg_ab
    have := Nat.le_of_dvd (by decide) hpg_ab
    have := hp.two_le
    omega
  have hcop_bc : Nat.Coprime b c := by
    by_contra hnot
    let p := Nat.minFac (Nat.gcd b c)
    have hp : Nat.Prime p := Nat.minFac_prime hnot
    have hpg : p ∣ Nat.gcd b c := Nat.minFac_dvd _
    have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_left b c)
    have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_right b c)
    have hpa2 : p ∣ a ^ 2 := by
      rcases hpb with ⟨ub, hub⟩
      rcases hpc with ⟨uc, huc⟩
      have hsq' : a ^ 2 + (p * ub) ^ 2 = (p * uc) ^ 2 := by
        rw [← hub, ← huc]; exact hsq
      refine ⟨p * (uc ^ 2 - ub ^ 2), ?_⟩
      have hle : ub ^ 2 ≤ uc ^ 2 := by
        by_contra hgt
        have : (p * uc) ^ 2 < (p * ub) ^ 2 := by nlinarith [hp.pos]
        omega
      zify [hle] at hsq' ⊢
      linarith [show (p : ℤ) * ((p : ℤ) * ((uc : ℤ) ^ 2 - (ub : ℤ) ^ 2)) =
        ((p : ℤ) * (uc : ℤ)) ^ 2 - ((p : ℤ) * (ub : ℤ)) ^ 2 by ring]
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg_ab : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop] at hpg_ab
    have := Nat.le_of_dvd (by decide) hpg_ab
    have := hp.two_le
    omega
  have hb4 : 4 ≤ b := Nat.le_of_dvd (by omega) h4_b
  have ha3 : 3 ≤ a := by
    rcases ha_odd with ⟨u, hu⟩
    by_contra hlt3
    have ha_eq1 : a = 1 := by omega
    rw [ha_eq1] at hsq
    have hdiff : (c - b) * (c + b) = 1 := by
      have hcb_le : b ≤ c := by nlinarith
      zify [hcb_le]
      have hsq_int : (1 : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 := by exact_mod_cast hsq
      linarith [show ((c : ℤ) - (b : ℤ)) * ((c : ℤ) + (b : ℤ)) = (c : ℤ) ^ 2 - (b : ℤ) ^ 2 by ring]
    have : c + b ≤ 1 := Nat.le_of_dvd (by decide) ⟨c - b, by linarith⟩
    omega
  have hc5 : 5 ≤ c := by nlinarith
  have hc_mod4 : c % 4 = 1 := by
    have hc_cases : c % 4 = 1 ∨ c % 4 = 3 := by
      rcases hc_odd with ⟨w, hw⟩
      omega
    rcases hc_cases with hc1' | hc3
    · exact hc1'
    · exfalso
      rcases exists_prime_three_mod_four_dvd c hc3 with ⟨p, hp, hp4, hpc⟩
      have : Fact p.Prime := ⟨hp⟩
      have hpb_not : ¬ (p ∣ b) := fun hpb => by
        have hpg : p ∣ Nat.gcd b c := Nat.dvd_gcd hpb hpc
        rw [hcop_bc] at hpg
        have := Nat.le_of_dvd (by decide) hpg
        have := hp.two_le
        omega
      have hb_ne0 : ((b : ℕ) : ZMod p) ≠ 0 :=
        fun h0 => hpb_not ((ZMod.natCast_eq_zero_iff b p).1 h0)
      have hsq_z : ((a : ℕ) : ZMod p) ^ 2 + ((b : ℕ) : ZMod p) ^ 2 = 0 := by
        have hc_z : ((c : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).2 hpc
        have hcast := congrArg (Nat.cast : ℕ → ZMod p) hsq
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hc_z, zero_pow (by decide)] at hcast
        exact hcast
      let u : ZMod p := ((a : ℕ) : ZMod p) * (((b : ℕ) : ZMod p))⁻¹
      have hu_sq : u ^ 2 = -1 := by
        dsimp [u]
        rw [mul_pow, inv_pow]
        have ha2 : ((a : ℕ) : ZMod p) ^ 2 = -(((b : ℕ) : ZMod p) ^ 2) :=
          eq_neg_of_add_eq_zero_left hsq_z
        rw [ha2, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb_ne0)]
      have hu_ne0 : u ≠ 0 := by
        intro hu0
        rw [hu0, zero_pow (by decide)] at hu_sq
        exact one_ne_zero (neg_eq_zero.1 hu_sq.symm)
      have hhalf_odd : Odd ((p - 1) / 2) := ⟨p / 4, by
        have hdiv := Nat.div_add_mod p 4
        omega⟩
      have h2half : 2 * ((p - 1) / 2) = p - 1 := by omega
      have hfermat : u ^ (p - 1) = 1 := by
        simpa [ZMod.card p] using FiniteField.pow_card_sub_one_eq_one u hu_ne0
      have hneg1 : u ^ (p - 1) = -1 := by
        rw [← h2half, pow_mul, hu_sq, hhalf_odd.neg_one_pow]
      rw [hfermat] at hneg1
      have h20 : ((2 : ℕ) : ZMod p) = 0 := by
        have h11 : (1 : ZMod p) + 1 = 0 := by
          calc
            (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [← hneg1]
            _ = 0 := by ring
        have h2c : ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        rw [h2c]
        exact h11
      have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h20
      have := Nat.le_of_dvd (by decide) hp_dvd2
      omega
  refine ⟨ha_odd, h4_b, hc_odd, hcop_ac, hcop_bc, ha3, hb4, hc5, hc_mod4, ?_⟩
  intro x y z hy1 hEq
  have hby4 : b ^ y % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow h4_b (by omega))
  have hcz4 : c ^ z % 4 = 1 := by
    have hc_z4 : ((c : ℕ) : ZMod 4) = 1 := by
      have hdiv := (Nat.div_add_mod c 4).symm
      conv_lhs => rw [hdiv, hc_mod4]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
        show (4 : ZMod 4) = ((4 : ℕ) : ZMod 4) by norm_num, ZMod.natCast_self, mul_zero,
        zero_add, Nat.cast_one]
    have hcz_z4 : ((c ^ z : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
      rw [Nat.cast_pow, hc_z4, one_pow, Nat.cast_one]
    have hv := congrArg ZMod.val hcz_z4
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by decide : 1 < 4)] at hv
  have hax4 : a ^ x % 4 = 1 := by
    have hmod := congrArg (· % 4) hEq
    rw [Nat.add_mod, hby4, add_zero, Nat.mod_mod, hcz4] at hmod
    exact hmod
  refine ⟨hax4, ?_⟩
  intro ha4
  rcases Nat.even_or_odd x with hev | ⟨k, rfl⟩
  · exact hev
  · exfalso
    have ha_z4 : ((a : ℕ) : ZMod 4) = -1 := by
      have hnat : a + 1 = 4 * (a / 4 + 1) := by
        have hdiv := Nat.div_add_mod a 4
        omega
      have hc := congrArg (Nat.cast : ℕ → ZMod 4) hnat
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have hax_z4 : ((a ^ (2 * k + 1) : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
      rw [Nat.cast_pow, ha_z4, Odd.neg_one_pow ⟨k, rfl⟩]
      decide
    have hv := congrArg ZMod.val hax_z4
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by decide : 3 < 4), hax4] at hv
    omega

/-! ## Section 4: Diagonal (`x = y = z`) and Equal-Leg (`x = y`) Exponent Laws -/

/-- **Unconditional Diagonal Exponent Theorem**:
For **every** Pythagorean triple `A^2 + B^2 = C^2` and `x : ℕ`,
`A^x + B^x = C^x ↔ x = 2`. -/
theorem pythagorean_diagonal_exp_iff {A B C : ℕ}
    (hpyth : PythagoreanTripleNat A B C) (x : ℕ) :
    A ^ x + B ^ x = C ^ x ↔ x = 2 := by
  rcases hpyth with ⟨hA1, hB1, hC1, hsq⟩
  have hA_lt : A < C := by nlinarith
  have hB_lt : B < C := by nlinarith
  constructor
  · intro hEq
    by_cases hx2 : x = 2
    · exact hx2
    · exfalso
      by_cases hx_lt2 : x < 2
      · have hx_cases : x = 0 ∨ x = 1 := by omega
        rcases hx_cases with rfl | rfl
        · simp at hEq
        · simp only [pow_one] at hEq
          have : (A + B) ^ 2 = C ^ 2 := by rw [hEq]
          nlinarith
      · have hx3 : 3 ≤ x := by omega
        let d : ℕ := x - 2
        have hxd : x = d + 2 := by omega
        have hd1 : 1 ≤ d := by omega
        have hAd : A ^ d < C ^ d := Nat.pow_lt_pow_left hA_lt (by omega)
        have hBd : B ^ d < C ^ d := Nat.pow_lt_pow_left hB_lt (by omega)
        have hlt : A ^ x + B ^ x < C ^ x := by
          rw [hxd, pow_add, pow_add, pow_add]
          calc
            A ^ d * A ^ 2 + B ^ d * B ^ 2
                < C ^ d * A ^ 2 + C ^ d * B ^ 2 :=
                  Nat.add_lt_add
                    ((Nat.mul_lt_mul_right (by nlinarith)).2 hAd)
                    ((Nat.mul_lt_mul_right (by nlinarith)).2 hBd)
            _ = C ^ d * (A ^ 2 + B ^ 2) := by ring
            _ = C ^ d * C ^ 2 := by rw [hsq]
        omega
  · rintro rfl
    exact hsq

/-- **Equal-Leg Dominance Theorem (`A^x + B^x = C^z` with `(x, z) ≠ (2, 2)` forces `3 ≤ x` and `2 ≤ z < x`)**:
For every Pythagorean triple `A^2 + B^2 = C^2` and positive integers `(x, z) ≠ (2, 2)` satisfying
`A^x + B^x = C^z`, one has `3 ≤ x`, `2 ≤ z`, and `z < x`. -/
theorem pythagorean_equal_legs_z_lt_x {A B C x z : ℕ}
    (hpyth : PythagoreanTripleNat A B C) (hx1 : 1 ≤ x) (hz1 : 1 ≤ z)
    (hEq : A ^ x + B ^ x = C ^ z) (hne : ¬ (x = 2 ∧ z = 2)) :
    3 ≤ x ∧ 2 ≤ z ∧ z < x := by
  -- First note `A ≥ 3, B ≥ 3, C ≥ 5` from primitive decomposition
  have hbounds : 3 ≤ A ∧ 3 ≤ B ∧ 5 ≤ C := by
    rcases pythagorean_decomp_primitive hpyth with ⟨a, b, c, n, hn1, hprim, hc_eq, hlegs⟩
    rcases primitive_pythagorean_mod_four_and_leg_parity hprim with
      ⟨_, _, _, _, _, ha3, hb4, hc5, _, _⟩
    have hcn : 5 ≤ c * n := by nlinarith
    rcases hlegs with ⟨ha_eq, hb_eq⟩ | ⟨hb_eq, ha_eq⟩
    · exact ⟨by nlinarith, by nlinarith, by omega⟩
    · exact ⟨by nlinarith, by nlinarith, by omega⟩
  rcases hbounds with ⟨hA3, hB3, hC5⟩
  rcases hpyth with ⟨hA1, hB1, hC1, hsq⟩
  have hx_ne1 : x ≠ 1 := by
    rintro rfl
    simp only [pow_one] at hEq
    by_cases hz_eq1 : z = 1
    · rw [hz_eq1, pow_one] at hEq
      have : (A + B) ^ 2 = C ^ 2 := by rw [hEq]
      nlinarith
    · have hz2 : 2 ≤ z := by omega
      have hCz_ge : C ^ 2 ≤ C ^ z := Nat.pow_le_pow_right (by omega) hz2
      rw [← hsq] at hCz_ge
      nlinarith
  have hx_ne2 : x ≠ 2 := by
    rintro rfl
    rw [hsq] at hEq
    have hz_eq2 : z = 2 := by
      by_contra hne2
      rcases lt_trichotomy z 2 with hlt | heq | hgt
      · have hz_1 : z = 1 := by omega
        rw [hz_1, pow_one] at hEq
        nlinarith
      · exact hne2 heq
      · have : C ^ 2 < C ^ z := Nat.pow_lt_pow_right (by omega : 1 < C) hgt
        omega
    exact hne ⟨rfl, hz_eq2⟩
  have hx3 : 3 ≤ x := by omega
  have hz2 : 2 ≤ z := by
    by_contra hlt2
    have hz_1 : z = 1 := by omega
    rw [hz_1, pow_one] at hEq
    have hAx_ge : A ^ 2 ≤ A ^ x := Nat.pow_le_pow_right (by omega) (by omega)
    have hBx_ge : B ^ 2 ≤ B ^ x := Nat.pow_le_pow_right (by omega) (by omega)
    have : C ^ 2 ≤ C := by linarith
    nlinarith
  have hz_lt_x : z < x := by
    let d : ℕ := x - 2
    have hxd : x = d + 2 := by omega
    have hd1 : 1 ≤ d := by omega
    have hA_lt : A < C := by nlinarith
    have hB_lt : B < C := by nlinarith
    have hAd : A ^ d < C ^ d := Nat.pow_lt_pow_left hA_lt (by omega)
    have hBd : B ^ d < C ^ d := Nat.pow_lt_pow_left hB_lt (by omega)
    have hCz_lt_Cx : C ^ z < C ^ x := by
      rw [← hEq, hxd, pow_add, pow_add, pow_add]
      calc
        A ^ d * A ^ 2 + B ^ d * B ^ 2
            < C ^ d * A ^ 2 + C ^ d * B ^ 2 :=
              Nat.add_lt_add
                ((Nat.mul_lt_mul_right (by nlinarith)).2 hAd)
                ((Nat.mul_lt_mul_right (by nlinarith)).2 hBd)
        _ = C ^ d * (A ^ 2 + B ^ 2) := by ring
        _ = C ^ d * C ^ 2 := by rw [hsq]
    by_contra hnot_lt
    have hx_le_z : x ≤ z := by omega
    have hCx_le_Cz : C ^ x ≤ C ^ z := Nat.pow_le_pow_right (by omega) hx_le_z
    omega
  exact ⟨hx3, hz2, hz_lt_x⟩

end TruthMines.JesmanowiczPythagorean
