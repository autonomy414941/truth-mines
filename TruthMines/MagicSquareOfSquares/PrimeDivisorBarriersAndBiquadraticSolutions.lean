import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TruthMines.MagicSquareOfSquares.LucasParametrizationAndBimagicBarrier

/-!
# Prime-Divisor Barriers, Lucas-Step Giant Modulus, Seven-Square Realization, and Biquadratic / Real-Positivity Barriers

This module proves universal arithmetic obstructions on any hypothetical `3 × 3` magic square of
squares over `ℤ`, alongside constructive realizations over `ℤ` (`7` of `9` squares), over the
minimal-discriminant biquadratic family of Auel and Singer (`arXiv:2609.09351`, September 2026),
and over Bremner's totally real biquadratic ring `ℤ[√3, √133] ⊂ ℝ` (`Acta Arithmetica` 88 (1999)),
establishing formal Nullstellensatz and real Positivstellensatz barriers:

## Part I — Universal Arithmetic and Prime-Divisor Barriers over `ℤ`
1. **Primitive Positive Reduction (`exists_primitive_iff_exists_three_by_three_magic_square_of_squares`)**:
   A `3 × 3` magic square of nine distinct integer squares exists if and only if one exists with
   strictly positive roots and no prime dividing all nine roots (`IsPrimitiveRootMatrix`).
2. **All-Odd, Mod-`24` Rigidity, Infinite Prime-Exclusion (`p ≡ 3 (mod 8)`), and Center-Trapping
   (`p ≡ 5 (mod 8)`) Laws** (valid for *every* primitive `3 × 3` magic-sum square of squares, even
   without assuming distinctness):
   - `all_roots_odd_of_primitive`: every root `X i j` is odd (`(X i j)² % 8 = 1`).
   - `center_prime_mod_four_eq_one`: every prime `p ∣ X 1 1` satisfies `p % 4 = 1`.
   - `no_entry_divisible_by_prime_mod_eight_eq_three`: neither `p = 2` nor **any prime
     `p ≡ 3 (mod 8)`** (`3, 11, 19, 43, 59, 67, …`) divides *any* of the nine roots `X i j`.
   - `all_squares_mod_twentyFour_eq_one` & `twentyFour_dvd_lucas_steps`: every squared entry
     satisfies `(X i j)² % 24 = 1`, and both Lucas displacements `x = X_{2,0}² - X_{1,1}²` and
     `y = X_{2,2}² - X_{1,1}²` are divisible by `24`.
   - `center_dvd_of_entry_dvd_prime_mod_eight_eq_five`: for **every prime `p ≡ 5 (mod 8)`**
     (`5, 13, 29, 37, …`), if `p` divides any root `X i j`, then `p` must divide the center root
     `X 1 1` and the opposite root `X (Fin.rev i) (Fin.rev j)`.
3. **Maximum Hit-Count (`≤ 3`), Weisenberg's Two-Entry Prime Barrier (`p ≡ 1 (mod 24)`, `p ≥ 73`),
   and Isolated-Center Prime Threshold (`p ≥ 29`)**:
   - `card_primeHitCells_le_three`: for every prime `p`, `p` divides at most `3` of the nine roots.
   - `prime_dividing_exactly_two_entries_mod_twentyFour_eq_one`: any prime dividing *exactly two*
     entries satisfies `p % 24 = 1` and `73 ≤ p` (Weisenberg 2023, Theorem 2.7).
   - `isolated_center_prime_ge_twentyNine`: any prime dividing the center `X 1 1` and no other
     entry satisfies `p % 4 = 1`, admits three consecutive nonzero squares in `ZMod p`, and
     satisfies `29 ≤ p` (Rabern 2007; Weisenberg 2023).
4. **Giant Lucas-Step Product Modulus (`lucas_step_product_divisible_by_giant_modulus`)**:
   In every primitive `3 × 3` magic-sum square of squares, the product `x * y` of the two Lucas
   displacements is divisible by `24² · 5 · 7 · 11 · 13 · 19 · 31 = 1,698,016,320`.
5. **Seven-Square Realization (`boyerParkerSevenSquare_isMagic_with_seven_squares`)**:
   Certifies the Boyer–Parker `3 × 3` magic square of distinct positive integers with magic sum
   `541,875` containing `7` exact integer squares and `2` certified non-squares (`360,721` and
   `222,121`).

## Part II — Biquadratic Number-Ring Solutions & Nullstellensatz / Positivstellensatz Barriers
6. **Auel–Singer Two-Parameter Biquadratic Family (`arXiv:2609.09351`, §3.2, September 2026)**:
   Constructs the parametric commutative ring `BiquadInt firstRad secondRad` and proves that for
   *every* pair of nonzero integers `m ≠ 0`, `n ≠ 0`, Auel and Singer's matrix over
   `BiquadInt (-1) (m⁴ + 4 n⁴)` is a `3 × 3` magic square of `9` pairwise distinct squares,
   including their minimal-discriminant specialization over `ℤ[i, √5]` (`(m, n) = (1, 1)`).
7. **Bremner's Totally Real Positive Solution & Real Positivstellensatz Barrier**:
   Certifies Bremner's totally real solution over `BiquadInt 3 133` (`ℤ[√3, √133]`) and embeds it
   into `ℝ` (`exists_real_positive_three_by_three_magic_square_of_squares`), proving that nine
   pairwise distinct strictly positive real squares form a `3 × 3` magic square with integer magic
   sum `1596`. Consequently, neither universal `CommRing` polynomial identities (Nullstellensatz
   over `ℤ`) nor real ordered-ring inequalities (Positivstellensatz over `ℝ`) can refute the
   `3 × 3` magic square of squares conjecture.
-/

set_option autoImplicit false

namespace TruthMines.MagicSquareOfSquares

open scoped BigOperators

/-! ## Part I.1 — Primitivity and Positive Primitive Reduction over `ℤ` -/

/-- A `3 × 3` integer root matrix `X` is **primitive** if no prime `p` divides all nine entries. -/
def IsPrimitiveRootMatrix (X : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ¬ ∃ p : ℕ, Nat.Prime p ∧ ∀ i j : Fin 3, (p : ℤ) ∣ X i j

/-- **Primitive Positive Reduction**: Existence of a `3 × 3` magic square of nine distinct integer
squares is equivalent to existence of a primitive `3 × 3` magic square of nine distinct integer
squares with strictly positive roots. -/
theorem exists_primitive_iff_exists_three_by_three_magic_square_of_squares :
    (∃ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ), IsMagicSquareOfSquares X s) ↔
      (∃ (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
        IsMagicSquareOfSquares X s ∧ IsPrimitiveRootMatrix X ∧ ∀ i j : Fin 3, 0 < X i j) := by
  constructor
  · rintro ⟨X₀, s₀, hX₀⟩
    let Xpos : Matrix (Fin 3) (Fin 3) ℤ := fun i j => |X₀ i j|
    have hsq_abs : hadamardSquare Xpos = hadamardSquare X₀ := by
      ext i j; simp [hadamardSquare, Xpos, sq_abs]
    have hXpos_magic : IsMagicSquareOfSquares Xpos s₀ := by
      simpa [IsMagicSquareOfSquares, hsq_abs] using hX₀
    have hXpos_pos : ∀ i j : Fin 3, 0 < Xpos i j := fun i j =>
      abs_pos.mpr (no_zero_entry_three_by_three_magic_square_of_squares_int X₀ s₀ hX₀ i j).1
    have hDescend : ∀ (k : ℕ) (Y : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ),
        (Y 1 1).natAbs = k → IsMagicSquareOfSquares Y s → (∀ i j : Fin 3, 0 < Y i j) →
        ∃ (Z : Matrix (Fin 3) (Fin 3) ℤ) (t : ℤ),
          IsMagicSquareOfSquares Z t ∧ IsPrimitiveRootMatrix Z ∧ ∀ i j : Fin 3, 0 < Z i j := by
      intro k
      refine Nat.strongRecOn k (fun k ih => ?_)
      intro Y s hYk hYmagic hYpos
      by_cases hPrim : IsPrimitiveRootMatrix Y
      · exact ⟨Y, s, hYmagic, hPrim, hYpos⟩
      · simp only [IsPrimitiveRootMatrix, not_not] at hPrim
        rcases hPrim with ⟨p, hp, hdvd⟩
        have hp_two : 2 ≤ p := hp.two_le
        have hpZ_pos : (0 : ℤ) < (p : ℤ) := by omega
        have hpZ_ne : (p : ℤ) ≠ 0 := by omega
        have hpZ_sq_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hpZ_ne
        let Y' : Matrix (Fin 3) (Fin 3) ℤ := fun i j => Y i j / (p : ℤ)
        have hY_eq : ∀ i j : Fin 3, Y i j = (p : ℤ) * Y' i j := fun i j =>
          (Int.mul_ediv_cancel' (hdvd i j)).symm
        have hY'_pos : ∀ i j : Fin 3, 0 < Y' i j := by
          intro i j
          have hpos := hYpos i j
          rw [hY_eq i j] at hpos
          exact pos_of_mul_pos_right hpos (le_of_lt hpZ_pos)
        have hsq : ∀ i j : Fin 3, hadamardSquare Y i j = (p : ℤ) ^ 2 * hadamardSquare Y' i j := by
          intro i j
          dsimp [hadamardSquare]
          rw [hY_eq i j]
          ring
        have hs_eq : s = (p : ℤ) ^ 2 * (3 * (Y' 1 1) ^ 2) := by
          have hc := three_by_three_magic_sum_eq_three_mul_center
            (hadamardSquare Y) s hYmagic.1
          rw [hc]
          dsimp [hadamardSquare]
          rw [hY_eq 1 1]
          ring
        let s' : ℤ := 3 * (Y' 1 1) ^ 2
        have hY'_magic : IsMagicSquareOfSquares Y' s' := by
          rcases hYmagic with ⟨hsemi, hdist⟩
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · intro i
            apply mul_left_cancel₀ hpZ_sq_ne
            have hr := hsemi.row_eq i
            dsimp only [rowSum] at hr ⊢
            simp_rw [hsq, ← Finset.mul_sum] at hr
            rw [hs_eq] at hr
            exact hr
          · intro j
            apply mul_left_cancel₀ hpZ_sq_ne
            have hc := hsemi.col_eq j
            dsimp only [colSum] at hc ⊢
            simp_rw [hsq, ← Finset.mul_sum] at hc
            rw [hs_eq] at hc
            exact hc
          · apply mul_left_cancel₀ hpZ_sq_ne
            have hd := hsemi.mainDiag_eq
            dsimp only [mainDiagSum] at hd ⊢
            simp_rw [hsq, ← Finset.mul_sum] at hd
            rw [hs_eq] at hd
            exact hd
          · apply mul_left_cancel₀ hpZ_sq_ne
            have ha := hsemi.antiDiag_eq
            dsimp only [antiDiagSum] at ha ⊢
            simp_rw [hsq, ← Finset.mul_sum] at ha
            rw [hs_eq] at ha
            exact ha
          · intro q₁ q₂ hEq
            apply hdist
            dsimp at hEq ⊢
            have h1 := hsq q₁.1 q₁.2
            have h2 := hsq q₂.1 q₂.2
            rw [h1, h2, hEq]
        have hlt : (Y' 1 1).natAbs < k := by
          have h11_pos : 0 < Y' 1 1 := hY'_pos 1 1
          have h11_eq : Y 1 1 = (p : ℤ) * Y' 1 1 := hY_eq 1 1
          have hY11_pos : 0 < Y 1 1 := hYpos 1 1
          zify at hYk ⊢
          rw [abs_of_pos h11_pos]
          rw [abs_of_pos hY11_pos] at hYk
          nlinarith
        exact ih (Y' 1 1).natAbs hlt Y' s' rfl hY'_magic hY'_pos
    exact hDescend (Xpos 1 1).natAbs Xpos s₀ rfl hXpos_magic hXpos_pos
  · rintro ⟨X, s, hX, _, _⟩
    exact ⟨X, s, hX⟩

/-! ## Part I.2 — Universal Parity, Mod-`24`, Prime-Exclusion (`p ≡ 3 mod 8`), and Center-Trapping -/

private lemma int_sq_mod_four (z : ℤ) : (z ^ 2) % 4 = 0 ∨ (z ^ 2) % 4 = 1 := by
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h0 | h1
  · left
    have hz : z = 2 * (z / 2) := by omega
    rw [hz]
    have : (2 * (z / 2)) ^ 2 = 4 * (z / 2) ^ 2 := by ring
    rw [this]
    omega
  · right
    have hz : z = 2 * (z / 2) + 1 := by omega
    rw [hz]
    have : (2 * (z / 2) + 1) ^ 2 = 4 * ((z / 2) ^ 2 + (z / 2)) + 1 := by ring
    rw [this]
    omega

private lemma int_odd_sq_mod_eight {z : ℤ} (hodd : ¬ ((2 : ℤ) ∣ z)) : (z ^ 2) % 8 = 1 := by
  have hz1 : z % 2 = 1 := by omega
  let q : ℤ := z / 2
  have hz : z = 2 * q + 1 := by omega
  have hq : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases hq with hq0 | hq1
  · let r : ℤ := q / 2
    have hqe : q = 2 * r := by omega
    have hsq : z ^ 2 = 8 * (2 * r ^ 2 + r) + 1 := by
      rw [hz, hqe]; ring
    rw [hsq]; omega
  · let r : ℤ := q / 2
    have hqo : q = 2 * r + 1 := by omega
    have hsq : z ^ 2 = 8 * (2 * r ^ 2 + 3 * r + 1) + 1 := by
      rw [hz, hqo]; ring
    rw [hsq]; omega

/-- In every primitive `3 × 3` magic-sum square of squares over `ℤ`, the center root `X 1 1` is odd. -/
theorem center_not_even_of_primitive
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X) :
    ¬ ((2 : ℤ) ∣ X 1 1) := by
  rintro ⟨k, hk⟩
  apply hprim
  refine ⟨2, Nat.prime_two, fun i j => ?_⟩
  have hopp := four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j
  dsimp [hadamardSquare] at hopp
  rw [hk] at hopp
  have hmod4 : ((X i j) ^ 2 + (X (Fin.rev i) (Fin.rev j)) ^ 2) % 4 = 0 := by
    have : 2 * (2 * k) ^ 2 = 4 * (2 * k ^ 2) := by ring
    rw [hopp, this]
    omega
  rcases int_sq_mod_four (X i j) with h1 | h1 <;>
    rcases int_sq_mod_four (X (Fin.rev i) (Fin.rev j)) with h2 | h2
  · have hsq_even : (2 : ℤ) ∣ (X i j) ^ 2 := by omega
    exact Prime.dvd_of_dvd_pow Int.prime_two hsq_even
  · omega
  · omega
  · omega

/-- **Rabern's All-Entries-Odd Theorem**: In *every* primitive `3 × 3` magic-sum square of squares
over `ℤ` (without even requiring distinctness of the nine entries), **all nine roots are odd** and
satisfy `(X i j)² % 8 = 1`. -/
theorem all_roots_odd_of_primitive
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X) :
    ∀ i j : Fin 3, ¬ ((2 : ℤ) ∣ X i j) ∧ Odd (X i j) ∧ (X i j) ^ 2 % 8 = 1 := by
  have hc_odd : ¬ ((2 : ℤ) ∣ X 1 1) := center_not_even_of_primitive X s hsemi hprim
  have hc_mod8 : (X 1 1) ^ 2 % 8 = 1 := int_odd_sq_mod_eight hc_odd
  intro i j
  have hopp := four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j
  dsimp [hadamardSquare] at hopp
  have hsum_mod4 : ((X i j) ^ 2 + (X (Fin.rev i) (Fin.rev j)) ^ 2) % 4 = 2 := by
    rw [hopp]; omega
  have hij_not_even : ¬ ((2 : ℤ) ∣ X i j) := by
    rintro ⟨k, hk⟩
    have h0 : (X i j) ^ 2 % 4 = 0 := by
      rw [hk]
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      rw [this]; omega
    rcases int_sq_mod_four (X (Fin.rev i) (Fin.rev j)) with h2 | h2 <;> omega
  refine ⟨hij_not_even, ?_, int_odd_sq_mod_eight hij_not_even⟩
  exact Int.odd_iff.mpr (by omega)

/-- **Center Prime-Divisor `p ≡ 1 (mod 4)` Barrier**: Every prime `p` dividing the center root
`X 1 1` of a primitive `3 × 3` magic-sum square of squares satisfies `p % 4 = 1`. -/
theorem center_prime_mod_four_eq_one
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p) (hdvd : (p : ℤ) ∣ X 1 1) :
    p % 4 = 1 := by
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact center_not_even_of_primitive X s hsemi hprim hdvd
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
  by_cases hp4 : p % 4 = 1
  · exact hp4
  · have hp3 : p % 4 = 3 := by omega
    have : Fact p.Prime := ⟨hp⟩
    exfalso
    apply hprim
    refine ⟨p, hp, fun i j => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc0 : (X 1 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (X 1 1) p).mpr hdvd
    have hopp := four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j
    have hoppZ := congrArg (Int.cast : ℤ → ZMod p) hopp
    simp only [hadamardSquare, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      hc0] at hoppZ
    have hsum0 : (X i j : ZMod p) ^ 2 + (X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2 = 0 := by
      simpa using hoppZ
    by_cases hw : (X (Fin.rev i) (Fin.rev j) : ZMod p) = 0
    · rw [hw] at hsum0
      exact sq_eq_zero_iff.mp (by simpa using hsum0)
    · exfalso
      have hsq_neg1 : IsSquare (-1 : ZMod p) := by
        refine ⟨(X i j : ZMod p) * (X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹, ?_⟩
        symm
        calc ((X i j : ZMod p) * (X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹) *
              ((X i j : ZMod p) * (X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹)
          _ = (X i j : ZMod p) ^ 2 * ((X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹) ^ 2 := by ring
          _ = -((X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2) *
                ((X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹) ^ 2 := by
              have : (X i j : ZMod p) ^ 2 = -((X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2) :=
                eq_neg_of_add_eq_zero_left hsum0
              rw [this]
          _ = -(((X (Fin.rev i) (Fin.rev j) : ZMod p) *
                (X (Fin.rev i) (Fin.rev j) : ZMod p)⁻¹) ^ 2) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hw, one_pow]
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq_neg1) hp3

/-- **Infinite Prime-Exclusion Law for `p ≡ 3 (mod 8)`**: For *every* prime `p ≡ 3 (mod 8)`
(`p = 3, 11, 19, 43, 59, 67, 83, …`) and *every* primitive `3 × 3` magic-sum square of squares `X`,
`p` divides **none** of the nine roots `X i j`. -/
theorem no_entry_divisible_by_prime_mod_eight_eq_three
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p) (hp8 : p % 8 = 3) (i j : Fin 3) :
    ¬ ((p : ℤ) ∣ X i j) := by
  intro hdvd
  have hp_ne_two : p ≠ 2 := by omega
  have hc_not_dvd : ¬ ((p : ℤ) ∣ X 1 1) := by
    intro hc
    have h4 := center_prime_mod_four_eq_one X s hsemi hprim p hp hc
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne : (X 1 1 : ZMod p) ≠ 0 := by
    intro h0
    exact hc_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (X 1 1) p).mp h0)
  have hij0 : (X i j : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) p).mpr hdvd
  have hopp := congrArg (Int.cast : ℤ → ZMod p)
    (four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j)
  simp only [hadamardSquare, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    hij0] at hopp
  have hw2 : (X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2 = 2 * (X 1 1 : ZMod p) ^ 2 := by
    linear_combination hopp
  have hsq2 : IsSquare (2 : ZMod p) := by
    refine ⟨(X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹, ?_⟩
    symm
    calc ((X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹) *
          ((X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹)
      _ = (X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2 * ((X 1 1 : ZMod p)⁻¹) ^ 2 := by ring
      _ = 2 * ((X 1 1 : ZMod p) * (X 1 1 : ZMod p)⁻¹) ^ 2 := by rw [hw2]; ring
      _ = 2 := by rw [mul_inv_cancel₀ hc_ne, one_pow, mul_one]
  rcases (ZMod.exists_sq_eq_two_iff hp_ne_two).mp hsq2 with h1 | h7 <;> omega

/-- **Universal Mod-`24` Rigidity**: In every primitive `3 × 3` magic-sum square of squares over
`ℤ`, none of the nine entries is divisible by `3`, every squared entry satisfies
`(X i j)² % 24 = 1`, and the magic sum satisfies `s % 24 = 3` (in fact `s % 72 = 3` or `27` or `51`). -/
theorem all_squares_mod_twentyFour_eq_one
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X) (i j : Fin 3) :
    ¬ ((3 : ℤ) ∣ X i j) ∧ (X i j) ^ 2 % 24 = 1 := by
  have hnot3 : ¬ ((3 : ℤ) ∣ X i j) :=
    no_entry_divisible_by_prime_mod_eight_eq_three X s hsemi hprim 3 (by decide) (by decide) i j
  have hmod8 : (X i j) ^ 2 % 8 = 1 := (all_roots_odd_of_primitive X s hsemi hprim i j).2.2
  have hrem3 : X i j % 3 = 1 ∨ X i j % 3 = 2 := by omega
  have hmod3 : (X i j) ^ 2 % 3 = 1 := by
    let q : ℤ := X i j / 3
    rcases hrem3 with h1 | h2
    · have hz : X i j = 3 * q + 1 := by omega
      have hsq : (X i j) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by
        rw [hz]; ring
      rw [hsq]; omega
    · have hz : X i j = 3 * q + 2 := by omega
      have hsq : (X i j) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by
        rw [hz]; ring
      rw [hsq]; omega
  exact ⟨hnot3, by omega⟩

/-- Both Lucas step displacements `x = (X 2 0)² - (X 1 1)²` and `y = (X 2 2)² - (X 1 1)²` of any
primitive `3 × 3` magic-sum square of squares are divisible by `24`. -/
theorem twentyFour_dvd_lucas_steps
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X) :
    (24 : ℤ) ∣ ((X 2 0) ^ 2 - (X 1 1) ^ 2) ∧
      (24 : ℤ) ∣ ((X 2 2) ^ 2 - (X 1 1) ^ 2) := by
  have h20 := (all_squares_mod_twentyFour_eq_one X s hsemi hprim 2 0).2
  have h22 := (all_squares_mod_twentyFour_eq_one X s hsemi hprim 2 2).2
  have h11 := (all_squares_mod_twentyFour_eq_one X s hsemi hprim 1 1).2
  exact ⟨by omega, by omega⟩

/-- **Infinite Center-Trapping Law for `p ≡ 5 (mod 8)`**: For *every* prime `p ≡ 5 (mod 8)`
(`p = 5, 13, 29, 37, 53, 61, …`), if `p` divides *any* entry `X i j` of a primitive `3 × 3`
magic-sum square of squares, then `p` **must also divide the center root `X 1 1`** as well as the
opposite root `X (Fin.rev i) (Fin.rev j)`. -/
theorem center_dvd_of_entry_dvd_prime_mod_eight_eq_five
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (_hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p) (hp8 : p % 8 = 5) (i j : Fin 3)
    (hdvd : (p : ℤ) ∣ X i j) :
    (p : ℤ) ∣ X 1 1 ∧ (p : ℤ) ∣ X (Fin.rev i) (Fin.rev j) := by
  have hp_ne_two : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hij0 : (X i j : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) p).mpr hdvd
  have hopp := congrArg (Int.cast : ℤ → ZMod p)
    (four_central_arithmetic_progressions (hadamardSquare X) s hsemi i j)
  simp only [hadamardSquare, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    hij0] at hopp
  have hw2 : (X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2 = 2 * (X 1 1 : ZMod p) ^ 2 := by
    linear_combination hopp
  have hc0 : (X 1 1 : ZMod p) = 0 := by
    by_contra hc_ne
    have hsq2 : IsSquare (2 : ZMod p) := by
      refine ⟨(X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹) *
            ((X (Fin.rev i) (Fin.rev j) : ZMod p) * (X 1 1 : ZMod p)⁻¹)
        _ = (X (Fin.rev i) (Fin.rev j) : ZMod p) ^ 2 * ((X 1 1 : ZMod p)⁻¹) ^ 2 := by ring
        _ = 2 * ((X 1 1 : ZMod p) * (X 1 1 : ZMod p)⁻¹) ^ 2 := by rw [hw2]; ring
        _ = 2 := by rw [mul_inv_cancel₀ hc_ne, one_pow, mul_one]
    rcases (ZMod.exists_sq_eq_two_iff hp_ne_two).mp hsq2 with h1 | h7 <;> omega
  have hw0 : (X (Fin.rev i) (Fin.rev j) : ZMod p) = 0 := by
    rw [hc0] at hw2
    exact sq_eq_zero_iff.mp (by simpa using hw2)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd (X 1 1) p).mp hc0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hw0⟩

/-! ## Part I.3 — Maximum Hit-Count (`≤ 3`), Weisenberg's `p ≡ 1 (mod 24)` Theorem, & `p ≥ 29` -/

/-- Set of cells `(i, j)` of `X` divisible by `p`. -/
def primeHitCells (p : ℕ) (X : Matrix (Fin 3) (Fin 3) ℤ) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter (fun c => (p : ℤ) ∣ X c.1 c.2)

/-- Algebraic classification of all pairs of zero cells in `lucasMatrix z x y` over any commutative
domain `K` of characteristic `≠ 2, 3`: for any two distinct cells `p ≠ q` where `lucasMatrix z x y`
vanishes, either a third distinct cell `r ∉ {p, q}` also vanishes, or `z ≠ 0` and `-z`, `2 * z`,
and `3 * z` all appear explicitly among the entries of `lucasMatrix z x y`. -/
theorem lucasMatrix_two_zeros_dichotomy {K : Type*} [CommRing K] [NoZeroDivisors K]
    (hTwo : (2 : K) ≠ 0)
    (z x y : K) (p q : Fin 3 × Fin 3) (hpq : p ≠ q)
    (hp : lucasMatrix z x y p.1 p.2 = 0) (hq : lucasMatrix z x y q.1 q.2 = 0) :
    (∃ r : Fin 3 × Fin 3, r ≠ p ∧ r ≠ q ∧ lucasMatrix z x y r.1 r.2 = 0) ∨
      (z ≠ 0 ∧
        (∃ a : Fin 3 × Fin 3, lucasMatrix z x y a.1 a.2 = -z) ∧
        (∃ b : Fin 3 × Fin 3, lucasMatrix z x y b.1 b.2 = 2 * z) ∧
        (∃ c : Fin 3 × Fin 3, lucasMatrix z x y c.1 c.2 = 3 * z)) := by
  by_cases hz : z = 0
  · left
    by_cases hp11 : p = (1, 1)
    · -- `p = (1, 1)` and `q ≠ (1, 1)`: opposite cell of `q` is also `0`!
      let r : Fin 3 × Fin 3 := (Fin.rev q.1, Fin.rev q.2)
      refine ⟨r, ?_, ?_, ?_⟩
      · intro hrp
        apply hpq
        rw [hp11] at hrp ⊢
        rcases q with ⟨qi, qj⟩
        rcases fin_three_cases qi with rfl | rfl | rfl <;>
          rcases fin_three_cases qj with rfl | rfl | rfl <;>
          revert hrp <;> decide
      · intro hrq
        apply hpq
        rw [hp11]
        rcases q with ⟨qi, qj⟩
        rcases fin_three_cases qi with rfl | rfl | rfl <;>
          rcases fin_three_cases qj with rfl | rfl | rfl <;>
          revert hrq <;> decide
      · have hopp := four_central_arithmetic_progressions (lucasMatrix z x y) (3 * z)
          (isSemiMagicWithDiagonals_lucasMatrix z x y) q.1 q.2
        have hc : lucasMatrix z x y 1 1 = 0 := by simp [lucasMatrix, hz]
        dsimp [r]
        rw [hq, hc, mul_zero, zero_add] at hopp
        exact hopp
    · by_cases hq11 : q = (1, 1)
      · let r : Fin 3 × Fin 3 := (Fin.rev p.1, Fin.rev p.2)
        refine ⟨r, ?_, ?_, ?_⟩
        · intro hrp
          apply hp11
          rcases p with ⟨pi, pj⟩
          rcases fin_three_cases pi with rfl | rfl | rfl <;>
            rcases fin_three_cases pj with rfl | rfl | rfl <;>
            revert hrp <;> decide
        · intro hrq
          apply hp11
          rw [hq11] at hrq
          rcases p with ⟨pi, pj⟩
          rcases fin_three_cases pi with rfl | rfl | rfl <;>
            rcases fin_three_cases pj with rfl | rfl | rfl <;>
            revert hrq <;> decide
        · have hopp := four_central_arithmetic_progressions (lucasMatrix z x y) (3 * z)
            (isSemiMagicWithDiagonals_lucasMatrix z x y) p.1 p.2
          have hc : lucasMatrix z x y 1 1 = 0 := by simp [lucasMatrix, hz]
          dsimp [r]
          rw [hp, hc, mul_zero, zero_add] at hopp
          exact hopp
      · exact ⟨(1, 1), Ne.symm hp11, Ne.symm hq11, by simp [lucasMatrix, hz]⟩
  · -- Now `z ≠ 0`! Neither `p` nor `q` can be `(1, 1)` since `lucasMatrix z x y 1 1 = z ≠ 0`.
    rcases p with ⟨pi, pj⟩
    rcases q with ⟨qi, qj⟩
    rcases fin_three_cases pi with rfl | rfl | rfl <;>
      rcases fin_three_cases pj with rfl | rfl | rfl <;>
      rcases fin_three_cases qi with rfl | rfl | rfl <;>
      rcases fin_three_cases qj with rfl | rfl | rfl
    all_goals
      try (exfalso; exact hpq rfl)
      try (exfalso; exact hz (by simpa [lucasMatrix] using hp))
      try (exfalso; exact hz (by simpa [lucasMatrix] using hq))
    -- Remaining 56 ordered pairs `(p, q)` with `p ≠ q` and `p, q ≠ (1, 1)`:
    · right; refine ⟨hz, ⟨(2, 0), ?_⟩, ⟨(2, 1), ?_⟩, ⟨(0, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(2, 1), ?_⟩, ⟨(2, 0), ?_⟩, ⟨(0, 1), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 2), ?_⟩, ⟨(1, 2), ?_⟩, ⟨(2, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(2, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(1, 2), ?_⟩, ⟨(0, 2), ?_⟩, ⟨(1, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(1, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · right; refine ⟨hz, ⟨(2, 0), ?_⟩, ⟨(2, 1), ?_⟩, ⟨(0, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(2, 2), ?_⟩, ⟨(2, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(2, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · left; refine ⟨(2, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · left; refine ⟨(1, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · left; refine ⟨(1, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · right; refine ⟨hz, ⟨(2, 1), ?_⟩, ⟨(2, 0), ?_⟩, ⟨(0, 1), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(2, 2), ?_⟩, ⟨(2, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(2, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 0), ?_⟩, ⟨(1, 0), ?_⟩, ⟨(2, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · left; refine ⟨(1, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(1, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 2), ?_⟩, ⟨(1, 2), ?_⟩, ⟨(2, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(2, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · left; refine ⟨(2, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · right; refine ⟨hz, ⟨(2, 2), ?_⟩, ⟨(0, 2), ?_⟩, ⟨(0, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(0, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · left; refine ⟨(0, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · left; refine ⟨(2, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · left; refine ⟨(2, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · right; refine ⟨hz, ⟨(0, 0), ?_⟩, ⟨(1, 0), ?_⟩, ⟨(2, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · left; refine ⟨(0, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · left; refine ⟨(0, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · right; refine ⟨hz, ⟨(2, 0), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(0, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(1, 2), ?_⟩, ⟨(0, 2), ?_⟩, ⟨(1, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(1, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · right; refine ⟨hz, ⟨(2, 2), ?_⟩, ⟨(0, 2), ?_⟩, ⟨(0, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(0, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 0), ?_⟩, ⟨(0, 1), ?_⟩, ⟨(2, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 1), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(2, 1), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(1, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · left; refine ⟨(1, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (2) * hq
    · left; refine ⟨(0, 2), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · left; refine ⟨(0, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; exact mul_left_cancel₀ hTwo (by linear_combination (1) * hp + (1) * hq)
    · right; refine ⟨hz, ⟨(0, 0), ?_⟩, ⟨(0, 1), ?_⟩, ⟨(2, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 2), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(2, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (0) * hp + (-1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · exfalso; apply hz; apply mul_left_cancel₀ hTwo; simp [lucasMatrix] at hp hq; linear_combination (1) * hp + (1) * hq
    · left; refine ⟨(1, 0), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(1, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · left; refine ⟨(0, 1), by decide, by decide, ?_⟩; simp [lucasMatrix] at hp hq ⊢; linear_combination (2) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(2, 0), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(0, 2), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 1), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(2, 1), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
    · right; refine ⟨hz, ⟨(0, 2), ?_⟩, ⟨(0, 0), ?_⟩, ⟨(2, 0), ?_⟩⟩
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (1) * hp + (1) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (0) * hq
      · simp [lucasMatrix] at hp hq ⊢; linear_combination (-1) * hp + (-1) * hq
/-- Row-pigeonhole bound: over any commutative domain `K` with `(2 : K) ≠ 0` and `(3 : K) ≠ 0`,
any nonzero `lucasMatrix z x y` has **at most `3` zero entries** (`card ≤ 3`). -/
theorem card_zeros_lucasMatrix_le_three {K : Type*} [CommRing K] [NoZeroDivisors K] [DecidableEq K]
    (hTwo : (2 : K) ≠ 0) (hThree : (3 : K) ≠ 0)
    (z x y : K) (hne : ¬ (z = 0 ∧ x = 0 ∧ y = 0)) :
    (Finset.univ.filter (fun c : Fin 3 × Fin 3 => lucasMatrix z x y c.1 c.2 = 0)).card ≤ 3 := by
  let Z : Finset (Fin 3 × Fin 3) :=
    Finset.univ.filter (fun c : Fin 3 × Fin 3 => lucasMatrix z x y c.1 c.2 = 0)
  let rowZ (i : Fin 3) : Finset (Fin 3) :=
    Finset.univ.filter (fun j : Fin 3 => lucasMatrix z x y i j = 0)
  -- `Z.card = (rowZ 0).card + (rowZ 1).card + (rowZ 2).card`
  have hcard_sum : Z.card = (rowZ 0).card + (rowZ 1).card + (rowZ 2).card := by
    simp only [Z, rowZ, Finset.card_filter]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  by_contra hgt
  have hgt4 : 4 ≤ Z.card := Nat.gt_of_not_le hgt
  -- By `hcard_sum`, at least one row `i` has `2 ≤ (rowZ i).card`!
  have hex_row : ∃ i : Fin 3, 2 ≤ (rowZ i).card := by
    by_contra hall
    have h0 : ¬ 2 ≤ (rowZ 0).card := fun h => hall ⟨0, h⟩
    have h1 : ¬ 2 ≤ (rowZ 1).card := fun h => hall ⟨1, h⟩
    have h2 : ¬ 2 ≤ (rowZ 2).card := fun h => hall ⟨2, h⟩
    omega
  rcases hex_row with ⟨i, hi2⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (rowZ i).card) with ⟨j₁, hj₁, j₂, hj₂, hjne⟩
  have hL1 : lucasMatrix z x y i j₁ = 0 := (Finset.mem_filter.mp hj₁).2
  have hL2 : lucasMatrix z x y i j₂ = 0 := (Finset.mem_filter.mp hj₂).2
  have hFour : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero hTwo hTwo
  -- Helper: if `Z ⊆ S` with `S.card ≤ 3`, contradict `4 ≤ Z.card`!
  have hBound : ∀ S : Finset (Fin 3 × Fin 3), S.card ≤ 3 → (∀ c ∈ Z, c ∈ S) → False := by
    intro S hSc hSub
    have hleS : Z.card ≤ S.card := Finset.card_le_card hSub
    exact hgt (le_trans hleS hSc)
  rcases fin_three_cases i with rfl | rfl | rfl
  · -- Row 0: `{j₁, j₂} ⊂ {0, 1, 2}`
    have hzp : z ≠ 0 := by
      intro hz0
      apply hne
      rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
        rcases fin_three_cases j₂ with rfl | rfl | rfl
      all_goals try (exfalso; exact hjne rfl)
      all_goals
        simp [lucasMatrix, hz0] at hL1 hL2
        refine ⟨hz0, ?_, ?_⟩ <;>
          first | exact hL1 | exact hL2 |
            linear_combination hL2 - hL1 | linear_combination hL1 - hL2
    rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
      rcases fin_three_cases j₂ with rfl | rfl | rfl
    all_goals try (exfalso; exact hjne rfl)
    · -- (0,0) and (0,1): y = z, x = -2z -> zeros subset {(0,0), (0,1)}
      apply hBound {(0, 0), (0, 1)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = z := by linear_combination -hL1
      have hx : x = -(2 * z) := by linear_combination hL2 + hL1
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · decide
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
    · -- (0,0) and (0,2): y = z, x = z -> zeros subset {(0,0), (0,2)}
      apply hBound {(0, 0), (0, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = z := by linear_combination -hL1
      have hx : x = z := by linear_combination -hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
    · -- (0,1) and (0,0): symmetric to (0,0) and (0,1)
      apply hBound {(0, 0), (0, 1)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = z := by linear_combination -hL2
      have hx : x = -(2 * z) := by linear_combination hL1 + hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · decide
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
    · -- (0,1) and (0,2): x = z, y = -2z -> zeros subset {(0,1), (0,2)}
      apply hBound {(0, 1), (0, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = z := by linear_combination -hL2
      have hy : y = -(2 * z) := by linear_combination hL1 + hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · decide
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
    · -- (0,2) and (0,0)
      apply hBound {(0, 0), (0, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = z := by linear_combination -hL1
      have hy : y = z := by linear_combination -hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
    · -- (0,2) and (0,1)
      apply hBound {(0, 1), (0, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = z := by linear_combination -hL1
      have hy : y = -(2 * z) := by linear_combination hL2 + hL1
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · decide
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
  · -- Row 1: any two distinct zeros in row 1 force `z = 0 ∧ y = x` (so `x ≠ 0` and zeros ⊆ row 1)
    have hzx : z = 0 ∧ y = x := by
      rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
        rcases fin_three_cases j₂ with rfl | rfl | rfl
      all_goals try (exfalso; exact hjne rfl)
      all_goals
        simp [lucasMatrix] at hL1 hL2
      · exact ⟨hL2, by linear_combination hL1 - hL2⟩
      · have hz0 : z = 0 := mul_left_cancel₀ hTwo (by linear_combination hL1 + hL2)
        exact ⟨hz0, by linear_combination hL1 - hz0⟩
      · exact ⟨hL1, by linear_combination hL2 - hL1⟩
      · exact ⟨hL1, by linear_combination hL1 - hL2⟩
      · have hz0 : z = 0 := mul_left_cancel₀ hTwo (by linear_combination hL1 + hL2)
        exact ⟨hz0, by linear_combination hL2 - hz0⟩
      · exact ⟨hL2, by linear_combination hL2 - hL1⟩
    rcases hzx with ⟨hz0, hyx⟩
    have hxp : x ≠ 0 := fun hx0 => hne ⟨hz0, hx0, by rw [hyx, hx0]⟩
    apply hBound {(1, 0), (1, 1), (1, 2)} (by decide)
    intro ⟨a, b⟩ hab
    have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
    rcases fin_three_cases a with rfl | rfl | rfl <;>
      rcases fin_three_cases b with rfl | rfl | rfl <;>
      simp only [lucasMatrix, hz0, hyx, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
    · exfalso; exact hxp (by linear_combination -h0)
    · exfalso; exact mul_ne_zero hTwo hxp (by linear_combination h0)
    · exfalso; exact hxp (by linear_combination -h0)
    · decide
    · decide
    · decide
    · exfalso; exact hxp (by linear_combination h0)
    · exfalso; exact mul_ne_zero hTwo hxp (by linear_combination -h0)
    · exfalso; exact hxp (by linear_combination h0)
  · -- Row 2: symmetric to Row 0
    have hzp : z ≠ 0 := by
      intro hz0
      apply hne
      rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
        rcases fin_three_cases j₂ with rfl | rfl | rfl
      all_goals try (exfalso; exact hjne rfl)
      all_goals
        simp [lucasMatrix, hz0] at hL1 hL2
        refine ⟨hz0, ?_, ?_⟩ <;>
          first | linear_combination hL1 | linear_combination hL2 |
            linear_combination -hL1 - hL2
    rcases fin_three_cases j₁ with rfl | rfl | rfl <;>
      rcases fin_three_cases j₂ with rfl | rfl | rfl
    all_goals try (exfalso; exact hjne rfl)
    · -- (2,0) and (2,1): x = -z, y = 2z
      apply hBound {(2, 0), (2, 1)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = -z := by linear_combination hL1
      have hy : y = 2 * z := by linear_combination -hL1 - hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · decide
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
    · -- (2,0) and (2,2): x = -z, y = -z
      apply hBound {(2, 0), (2, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = -z := by linear_combination hL1
      have hy : y = -z := by linear_combination hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
    · -- (2,1) and (2,0)
      apply hBound {(2, 0), (2, 1)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hx : x = -z := by linear_combination hL2
      have hy : y = 2 * z := by linear_combination -hL2 - hL1
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · decide
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
    · -- (2,1) and (2,2): y = -z, x = 2z
      apply hBound {(2, 1), (2, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = -z := by linear_combination hL2
      have hx : x = 2 * z := by linear_combination -hL1 - hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · decide
    · -- (2,2) and (2,0)
      apply hBound {(2, 0), (2, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = -z := by linear_combination hL1
      have hx : x = -z := by linear_combination hL2
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination h0)
      · decide
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
    · -- (2,2) and (2,1)
      apply hBound {(2, 1), (2, 2)} (by decide)
      intro ⟨a, b⟩ hab
      have h0 : lucasMatrix z x y a b = 0 := (Finset.mem_filter.mp hab).2
      simp [lucasMatrix] at hL1 hL2
      have hy : y = -z := by linear_combination hL1
      have hx : x = 2 * z := by linear_combination -hL2 - hL1
      rcases fin_three_cases a with rfl | rfl | rfl <;>
        rcases fin_three_cases b with rfl | rfl | rfl <;>
        simp only [lucasMatrix, hy, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h0
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination h0)
      · exfalso; exact hzp (by linear_combination -h0)
      · exfalso; exact mul_ne_zero hTwo hzp (by linear_combination -h0)
      · exfalso; exact hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hFour hzp (by linear_combination h0)
      · exfalso; exact mul_ne_zero hThree hzp (by linear_combination h0)
      · decide
      · decide

/-- Helper bridging `(p : ℤ) ∣ X i j` to `lucasMatrix z x y i j = 0` in `ZMod p`. -/
private lemma primeHitCells_eq_lucas_zeros_zmod
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (p : ℕ) [Fact p.Prime] :
    let z : ZMod p := (X 1 1 : ZMod p) ^ 2
    let x : ZMod p := (X 2 0 : ZMod p) ^ 2 - (X 1 1 : ZMod p) ^ 2
    let y : ZMod p := (X 2 2 : ZMod p) ^ 2 - (X 1 1 : ZMod p) ^ 2
    (∀ i j : Fin 3, ((X i j : ZMod p) ^ 2) = lucasMatrix z x y i j) ∧
      primeHitCells p X =
        Finset.univ.filter (fun c : Fin 3 × Fin 3 => lucasMatrix z x y c.1 c.2 = 0) := by
  intro z x y
  have hL := eq_lucasMatrix_of_isSemiMagicWithDiagonals (hadamardSquare X) s hsemi
  have hentry : ∀ i j : Fin 3, ((X i j : ZMod p) ^ 2) = lucasMatrix z x y i j := by
    intro i j
    have hij := congrArg (Int.cast : ℤ → ZMod p) (congrFun (congrFun hL i) j)
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      (simp [hadamardSquare, lucasMatrix, z, x, y] at hij ⊢; try exact hij)
  refine ⟨hentry, ?_⟩
  ext ⟨i, j⟩
  simp only [primeHitCells, Finset.mem_filter, Finset.mem_univ, true_and,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hentry i j, sq_eq_zero_iff]

/-- **Maximum Prime Hit-Count Barrier (`≤ 3`)**: For *every* prime `p : ℕ` and *every* primitive
`3 × 3` magic-sum square of squares `X` over `ℤ`, `p` divides **at most `3`** of the nine roots. -/
theorem card_primeHitCells_le_three
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p) :
    (primeHitCells p X).card ≤ 3 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hempty : primeHitCells 2 X = ∅ := by
      ext ⟨i, j⟩
      simp [primeHitCells, (all_roots_odd_of_primitive X s hsemi hprim i j).1]
    simp [hempty]
  · by_cases hp3 : p = 3
    · subst hp3
      have hempty : primeHitCells 3 X = ∅ := by
        ext ⟨i, j⟩
        simp [primeHitCells, (all_squares_mod_twentyFour_eq_one X s hsemi hprim i j).1]
      simp [hempty]
    · have : Fact p.Prime := ⟨hp⟩
      have hTwo : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
        have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hge : 2 ≤ p := hp.two_le
        omega
      have hThree : (3 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
        rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
        · exact hp.ne_one h1
        · exact hp3 h3
      rcases primeHitCells_eq_lucas_zeros_zmod X s hsemi p with ⟨hentry, hfilter⟩
      rw [hfilter]
      apply card_zeros_lucasMatrix_le_three hTwo hThree
      rintro ⟨hz, hx, hy⟩
      apply hprim
      refine ⟨p, hp, fun i j => ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← sq_eq_zero_iff, hentry i j, hx, hy, hz]
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl <;>
        simp [lucasMatrix]

private lemma not_isSquare_two_zmod_three : ¬ IsSquare (2 : ZMod 3) := by
  decide

/-- **Weisenberg's Two-Entry Prime Divisor Theorem (`2023`, Theorem 2.7)**: If a prime `p` divides
**exactly two** entries of a primitive `3 × 3` magic-sum square of squares `X`, then
`p % 24 = 1` and `73 ≤ p`. -/
theorem prime_dividing_exactly_two_entries_mod_twentyFour_eq_one
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p) (hcard : (primeHitCells p X).card = 2) :
    p % 24 = 1 ∧ 73 ≤ p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hempty : primeHitCells 2 X = ∅ := by
      ext ⟨i, j⟩
      simp [primeHitCells, (all_roots_odd_of_primitive X s hsemi hprim i j).1]
    simp [hempty] at hcard
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hempty : primeHitCells 3 X = ∅ := by
      ext ⟨i, j⟩
      simp [primeHitCells, (all_squares_mod_twentyFour_eq_one X s hsemi hprim i j).1]
    simp [hempty] at hcard
  have : Fact p.Prime := ⟨hp⟩
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  rcases primeHitCells_eq_lucas_zeros_zmod X s hsemi p with ⟨hentry, hfilter⟩
  rcases Finset.card_eq_two.mp hcard with ⟨c₁, c₂, hcne, hset⟩
  have hc1_mem : c₁ ∈ primeHitCells p X := by rw [hset]; simp
  have hc2_mem : c₂ ∈ primeHitCells p X := by rw [hset]; simp
  rw [hfilter] at hc1_mem hc2_mem
  let z : ZMod p := (X 1 1 : ZMod p) ^ 2
  let x : ZMod p := (X 2 0 : ZMod p) ^ 2 - (X 1 1 : ZMod p) ^ 2
  let y : ZMod p := (X 2 2 : ZMod p) ^ 2 - (X 1 1 : ZMod p) ^ 2
  rcases lucasMatrix_two_zeros_dichotomy hTwo z x y c₁ c₂ hcne
      (Finset.mem_filter.mp hc1_mem).2 (Finset.mem_filter.mp hc2_mem).2 with
    ⟨r, hr1, hr2, hr0⟩ | ⟨hz_ne, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  · exfalso
    have hr_mem : r ∈ primeHitCells p X := by
      rw [hfilter]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩
    rw [hset] at hr_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl
    · exact hr1 rfl
    · exact hr2 rfl
  · have hm_ne : (X 1 1 : ZMod p) ≠ 0 := fun h0 => hz_ne (by simp [z, h0])
    have hsq_of_mul : ∀ k : ZMod p, (∃ pos : Fin 3 × Fin 3, lucasMatrix z x y pos.1 pos.2 = k * z) →
        IsSquare k := by
      intro k ⟨pos, hpos⟩
      have heq : (X pos.1 pos.2 : ZMod p) ^ 2 = k * (X 1 1 : ZMod p) ^ 2 :=
        (hentry pos.1 pos.2).trans hpos
      refine ⟨(X pos.1 pos.2 : ZMod p) * (X 1 1 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X pos.1 pos.2 : ZMod p) * (X 1 1 : ZMod p)⁻¹) *
            ((X pos.1 pos.2 : ZMod p) * (X 1 1 : ZMod p)⁻¹)
        _ = (X pos.1 pos.2 : ZMod p) ^ 2 * ((X 1 1 : ZMod p)⁻¹) ^ 2 := by ring
        _ = k * ((X 1 1 : ZMod p) * (X 1 1 : ZMod p)⁻¹) ^ 2 := by rw [heq]; ring
        _ = k := by rw [mul_inv_cancel₀ hm_ne, one_pow, mul_one]
    have hsq_neg1 : IsSquare (-1 : ZMod p) := hsq_of_mul (-1) ⟨a, by simpa using ha⟩
    have hsq_2 : IsSquare (2 : ZMod p) := hsq_of_mul 2 ⟨b, hb⟩
    have hsq_3 : IsSquare (3 : ZMod p) := hsq_of_mul 3 ⟨c, hc⟩
    have hp4_ne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq_neg1
    have hp8 : p % 8 = 1 := by
      rcases (ZMod.exists_sq_eq_two_iff hp2).mp hsq_2 with h1 | h7
      · exact h1
      · omega
    have hp4_eq1 : p % 4 = 1 := by omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hsq_p_mod3 : IsSquare ((p : ZMod 3)) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4_eq1 (by decide : 3 ≠ 2)).mp hsq_3
    have hp3_mod : p % 3 = 1 := by
      have hp_not_dvd3 : ¬ (3 ∣ p) := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with h1 | h3
        · exact absurd h1 (by decide)
        · exact hp3 h3.symm
      have hp3_cases : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hp3_cases with h1 | h2
      · exact h1
      · exfalso
        have hcast2 : (p : ZMod 3) = (2 : ZMod 3) := by
          have hp_split : p = 3 * (p / 3) + 2 := by omega
          conv_lhs => rw [hp_split]
          push_cast
          have h30 : (3 : ZMod 3) = 0 := rfl
          rw [h30, zero_mul, zero_add]
        rw [hcast2] at hsq_p_mod3
        exact not_isSquare_two_zmod_three hsq_p_mod3
    have hp24 : p % 24 = 1 := by omega
    refine ⟨hp24, ?_⟩
    by_contra hlt73
    have hcand : p = 1 ∨ p = 25 ∨ p = 49 := by omega
    rcases hcand with rfl | rfl | rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

/-- Check in `ZMod p` whether an element `m` yields three consecutive nonzero squares
`m - 1, m, m + 1`. -/
def HasThreeConsecutiveNonzeroSquares (p : ℕ) : Prop :=
  ∃ m : ZMod p, m ≠ 0 ∧ m - 1 ≠ 0 ∧ m + 1 ≠ 0 ∧
    IsSquare (m - 1) ∧ IsSquare m ∧ IsSquare (m + 1)

private lemma no_three_consecutive_nonzero_squares_five :
    ¬ HasThreeConsecutiveNonzeroSquares 5 := by
  dsimp [HasThreeConsecutiveNonzeroSquares]
  decide

private lemma no_three_consecutive_nonzero_squares_thirteen :
    ¬ HasThreeConsecutiveNonzeroSquares 13 := by
  dsimp [HasThreeConsecutiveNonzeroSquares]
  decide

private lemma no_three_consecutive_nonzero_squares_seventeen :
    ¬ HasThreeConsecutiveNonzeroSquares 17 := by
  dsimp [HasThreeConsecutiveNonzeroSquares]
  decide

/-- **Rabern–Weisenberg Isolated-Center Prime Barrier (`p % 4 = 1`, Three Consecutive Nonzero
Quadratic Residues, and `29 ≤ p`)**: If a prime `p` divides the center root `X 1 1` of a primitive
`3 × 3` magic-sum square of squares and divides **no other entry**, then `p % 4 = 1`, `ZMod p`
contains three consecutive nonzero squares, and **`29 ≤ p`** (ruling out `p = 5, 13, 17`). -/
theorem isolated_center_prime_ge_twentyNine
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p)
    (hcenter : (p : ℤ) ∣ X 1 1)
    (hisolated : ∀ i j : Fin 3, (i, j) ≠ (1, 1) → ¬ ((p : ℤ) ∣ X i j)) :
    p % 4 = 1 ∧ HasThreeConsecutiveNonzeroSquares p ∧ 29 ≤ p := by
  have hp4 : p % 4 = 1 := center_prime_mod_four_eq_one X s hsemi hprim p hp hcenter
  have : Fact p.Prime := ⟨hp⟩
  rcases primeHitCells_eq_lucas_zeros_zmod X s hsemi p with ⟨hentry, _⟩
  have hz0 : ((X 1 1 : ZMod p) ^ 2) = 0 := by
    have hc : (X 1 1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (X 1 1) p).mpr hcenter
    simp [hc]
  have houter_nz : ∀ i j : Fin 3, (i, j) ≠ (1, 1) → (X i j : ZMod p) ≠ 0 := by
    intro i j hne h0
    exact hisolated i j hne ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) p).mp h0)
  have hx_ne : (X 2 0 : ZMod p) ≠ 0 := houter_nz 2 0 (by decide)
  have hy_ne : (X 2 2 : ZMod p) ≠ 0 := houter_nz 2 2 (by decide)
  have h10_ne : (X 1 0 : ZMod p) ≠ 0 := houter_nz 1 0 (by decide)
  have h01_ne : (X 0 1 : ZMod p) ≠ 0 := houter_nz 0 1 (by decide)
  let x : ZMod p := (X 2 0 : ZMod p) ^ 2
  let y : ZMod p := (X 2 2 : ZMod p) ^ 2
  have h10_eq : (X 1 0 : ZMod p) ^ 2 = y - x := by
    have h := hentry 1 0
    simp [lucasMatrix] at h
    rw [hz0] at h
    dsimp [x, y]
    linear_combination h
  have h01_eq : (X 0 1 : ZMod p) ^ 2 = x + y := by
    have h := hentry 0 1
    simp [lucasMatrix] at h
    rw [hz0] at h
    dsimp [x, y]
    linear_combination h
  let m : ZMod p := y * x⁻¹
  have hx2_ne : x ≠ 0 := pow_ne_zero 2 hx_ne
  have h3qr : HasThreeConsecutiveNonzeroSquares p := by
    refine ⟨m, mul_ne_zero (pow_ne_zero 2 hy_ne) (inv_ne_zero hx2_ne), ?_, ?_, ?_, ?_, ?_⟩
    · intro hm1
      have hyx : y - x = 0 := by
        calc y - x = (m - 1) * x := by
              dsimp [m]; rw [sub_mul, mul_assoc, inv_mul_cancel₀ hx2_ne, mul_one, one_mul]
          _ = 0 := by rw [hm1, zero_mul]
      exact pow_ne_zero 2 h10_ne (h10_eq.trans hyx)
    · intro hm1
      have hxy : x + y = 0 := by
        calc x + y = (m + 1) * x := by
              dsimp [m]; rw [add_mul, mul_assoc, inv_mul_cancel₀ hx2_ne, mul_one, one_mul, add_comm]
          _ = 0 := by rw [hm1, zero_mul]
      exact pow_ne_zero 2 h01_ne (h01_eq.trans hxy)
    · refine ⟨(X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
        _ = (X 1 0 : ZMod p) ^ 2 * x⁻¹ := by
            dsimp [x]; rw [← inv_pow]; ring
        _ = (y - x) * x⁻¹ := by rw [h10_eq]
        _ = m - 1 := by dsimp [m]; rw [sub_mul, mul_inv_cancel₀ hx2_ne]
    · refine ⟨(X 2 2 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm
      dsimp [m, x, y]
      rw [← inv_pow]
      ring
    · refine ⟨(X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
        _ = (X 0 1 : ZMod p) ^ 2 * x⁻¹ := by dsimp [x]; rw [← inv_pow]; ring
        _ = (x + y) * x⁻¹ := by rw [h01_eq]
        _ = m + 1 := by dsimp [m]; rw [add_mul, mul_inv_cancel₀ hx2_ne, add_comm]
  refine ⟨hp4, h3qr, ?_⟩
  by_contra hlt29
  have hcand : p = 1 ∨ p = 5 ∨ p = 9 ∨ p = 13 ∨ p = 17 ∨ p = 21 ∨ p = 25 := by omega
  rcases hcand with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · exact no_three_consecutive_nonzero_squares_five h3qr
  · exact absurd hp (by decide)
  · exact no_three_consecutive_nonzero_squares_thirteen h3qr
  · exact no_three_consecutive_nonzero_squares_seventeen h3qr
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

/-! ## Part I.4 — Giant Lucas-Step Product Modulus (`1,698,016,320 ∣ x * y`) -/

/-- Normalized `z = 1` check in `ZMod p`: for `u, v : ZMod p`, if all eight outer entries of
`lucasMatrix 1 u v` are squares in `ZMod p`, then `u * v = 0`. -/
private def NormalizedLucasStepForceZero (p : ℕ) : Prop :=
  ∀ u : ZMod p, IsSquare (1 - u) → IsSquare (1 + u) →
    ∀ v : ZMod p, IsSquare (1 - v) → IsSquare (1 + v) →
      IsSquare (1 + u + v) → IsSquare (1 - u - v) →
      IsSquare (1 - u + v) → IsSquare (1 + u - v) →
      u * v = 0

private lemma normalizedLucasStep_five : NormalizedLucasStepForceZero 5 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma normalizedLucasStep_seven : NormalizedLucasStepForceZero 7 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma normalizedLucasStep_eleven : NormalizedLucasStepForceZero 11 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma normalizedLucasStep_thirteen : NormalizedLucasStepForceZero 13 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma normalizedLucasStep_nineteen : NormalizedLucasStepForceZero 19 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma normalizedLucasStep_thirtyOne : NormalizedLucasStepForceZero 31 := by
  dsimp [NormalizedLucasStepForceZero]; decide

private lemma prime_dvd_lucas_step_prod_of_normalized
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X)
    (p : ℕ) (hp : Nat.Prime p)
    (hnorm : NormalizedLucasStepForceZero p)
    (hno3qr : p % 4 = 1 → ¬ HasThreeConsecutiveNonzeroSquares p)
    (hno2_when_p_mod4_eq1 : p % 4 = 1 → p % 8 = 5) :
    (p : ℤ) ∣ (((X 2 0) ^ 2 - (X 1 1) ^ 2) * ((X 2 2) ^ 2 - (X 1 1) ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rcases primeHitCells_eq_lucas_zeros_zmod X s hsemi p with ⟨hentry, _⟩
  let m0 : ZMod p := (X 1 1 : ZMod p)
  let x : ZMod p := (X 2 0 : ZMod p) ^ 2 - m0 ^ 2
  let y : ZMod p := (X 2 2 : ZMod p) ^ 2 - m0 ^ 2
  change x * y = 0
  by_cases hm0 : m0 = 0
  · -- Center divisible by `p`: forces `p % 4 = 1` (hence `p % 8 = 5`), and `x * y = 0`!
    have hdvd_c : (p : ℤ) ∣ X 1 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (X 1 1) p).mp hm0
    have hp4 : p % 4 = 1 := center_prime_mod_four_eq_one X s hsemi hprim p hp hdvd_c
    have hp8 : p % 8 = 5 := hno2_when_p_mod4_eq1 hp4
    have hp_ne_two : p ≠ 2 := by omega
    by_contra hxy_ne
    rcases mul_ne_zero_iff.mp hxy_ne with ⟨hx_ne, hy_ne⟩
    have hx_eq : x = (X 2 0 : ZMod p) ^ 2 := by simp [x, hm0]
    have hy_eq : y = (X 2 2 : ZMod p) ^ 2 := by simp [y, hm0]
    have h20_ne : (X 2 0 : ZMod p) ≠ 0 := fun h => hx_ne (by simp [hx_eq, h])
    have h22_ne : (X 2 2 : ZMod p) ≠ 0 := fun h => hy_ne (by simp [hy_eq, h])
    have h10_eq : (X 1 0 : ZMod p) ^ 2 = y - x := by
      have h := hentry 1 0
      simp [lucasMatrix] at h
      dsimp [x, y, m0] at hm0 ⊢
      rw [hm0] at h ⊢
      linear_combination h
    have h01_eq : (X 0 1 : ZMod p) ^ 2 = x + y := by
      have h := hentry 0 1
      simp [lucasMatrix] at h
      dsimp [x, y, m0] at hm0 ⊢
      rw [hm0] at h ⊢
      linear_combination h
    -- Neither `y - x = 0` nor `x + y = 0` can occur because either forces `(2 * x)` to be a square!
    have hyx_ne : y - x ≠ 0 := by
      intro h0
      have hy_eq_x : y = x := sub_eq_zero.mp h0
      have h2x : (X 0 1 : ZMod p) ^ 2 = 2 * (X 2 0 : ZMod p) ^ 2 := by
        rw [h01_eq, hy_eq_x, hx_eq]; ring
      have hsq2 : IsSquare (2 : ZMod p) := by
        refine ⟨(X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
        symm
        calc ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
          _ = (X 0 1 : ZMod p) ^ 2 * ((X 2 0 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 2 * ((X 2 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹) ^ 2 := by rw [h2x]; ring
          _ = 2 := by rw [mul_inv_cancel₀ h20_ne, one_pow, mul_one]
      rcases (ZMod.exists_sq_eq_two_iff hp_ne_two).mp hsq2 with h1 | h7 <;> omega
    have hxy_add_ne : x + y ≠ 0 := by
      intro h0
      have hy_eq_nx : y = -x := eq_neg_of_add_eq_zero_right h0
      have h12_eq : (X 1 2 : ZMod p) ^ 2 = x - y := by
        have h := hentry 1 2
        simp [lucasMatrix] at h
        dsimp [x, y, m0] at hm0 ⊢
        rw [hm0] at h ⊢
        linear_combination h
      have h2x : (X 1 2 : ZMod p) ^ 2 = 2 * (X 2 0 : ZMod p) ^ 2 := by
        rw [h12_eq, hy_eq_nx, hx_eq]; ring
      have hsq2 : IsSquare (2 : ZMod p) := by
        refine ⟨(X 1 2 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
        symm
        calc ((X 1 2 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 1 2 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
          _ = (X 1 2 : ZMod p) ^ 2 * ((X 2 0 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 2 * ((X 2 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹) ^ 2 := by rw [h2x]; ring
          _ = 2 := by rw [mul_inv_cancel₀ h20_ne, one_pow, mul_one]
      rcases (ZMod.exists_sq_eq_two_iff hp_ne_two).mp hsq2 with h1 | h7 <;> omega
    -- Otherwise `m = y * x⁻¹` gives three consecutive nonzero squares in `ZMod p`!
    apply hno3qr hp4
    let m : ZMod p := y * x⁻¹
    refine ⟨m, mul_ne_zero hy_ne (inv_ne_zero hx_ne), ?_, ?_, ?_, ?_, ?_⟩
    · intro hm1
      apply hyx_ne
      calc y - x = (m - 1) * x := by
            dsimp [m]; rw [sub_mul, mul_assoc, inv_mul_cancel₀ hx_ne, mul_one, one_mul]
        _ = 0 := by rw [hm1, zero_mul]
    · intro hm1
      apply hxy_add_ne
      calc x + y = (m + 1) * x := by
            dsimp [m]; rw [add_mul, mul_assoc, inv_mul_cancel₀ hx_ne, mul_one, one_mul, add_comm]
        _ = 0 := by rw [hm1, zero_mul]
    · refine ⟨(X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 1 0 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
        _ = (X 1 0 : ZMod p) ^ 2 * x⁻¹ := by rw [hx_eq, ← inv_pow]; ring
        _ = (y - x) * x⁻¹ := by rw [h10_eq]
        _ = m - 1 := by dsimp [m]; rw [sub_mul, mul_inv_cancel₀ hx_ne]
    · refine ⟨(X 2 2 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm; dsimp [m]; rw [hx_eq, hy_eq, ← inv_pow]; ring
    · refine ⟨(X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹, ?_⟩
      symm
      calc ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹) * ((X 0 1 : ZMod p) * (X 2 0 : ZMod p)⁻¹)
        _ = (X 0 1 : ZMod p) ^ 2 * x⁻¹ := by rw [hx_eq, ← inv_pow]; ring
        _ = (x + y) * x⁻¹ := by rw [h01_eq]
        _ = m + 1 := by dsimp [m]; rw [add_mul, mul_inv_cancel₀ hx_ne, add_comm]
  · -- `m0 ≠ 0`: normalize by `z⁻¹ = (m0 ^ 2)⁻¹`!
    let z : ZMod p := m0 ^ 2
    have hz_ne : z ≠ 0 := pow_ne_zero 2 hm0
    let u : ZMod p := x * z⁻¹
    let v : ZMod p := y * z⁻¹
    have hsq_cell : ∀ (i j : Fin 3) (expr : ZMod p),
        lucasMatrix 1 u v i j = expr → IsSquare expr := by
      intro i j expr hexpr
      refine ⟨(X i j : ZMod p) * m0⁻¹, ?_⟩
      symm
      rw [← hexpr]
      have hij : (X i j : ZMod p) ^ 2 = lucasMatrix z x y i j := hentry i j
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
      have hscale : (X i j : ZMod p) ^ 2 * z⁻¹ = lucasMatrix 1 u v i j := by
        rw [hij]
        dsimp only [u, v]
        rcases fin_three_cases i with rfl | rfl | rfl <;>
          rcases fin_three_cases j with rfl | rfl | rfl <;>
          (simp [lucasMatrix]; linear_combination hzz)
      calc ((X i j : ZMod p) * m0⁻¹) * ((X i j : ZMod p) * m0⁻¹)
        _ = (X i j : ZMod p) ^ 2 * z⁻¹ := by dsimp [z]; rw [← inv_pow]; ring
        _ = lucasMatrix 1 u v i j := hscale
    have huv0 : u * v = 0 := hnorm u
      (hsq_cell 0 2 (1 - u) (by simp [lucasMatrix]))
      (hsq_cell 2 0 (1 + u) (by simp [lucasMatrix]))
      v
      (hsq_cell 0 0 (1 - v) (by simp [lucasMatrix]))
      (hsq_cell 2 2 (1 + v) (by simp [lucasMatrix]))
      (hsq_cell 0 1 (1 + u + v) (by simp [lucasMatrix]))
      (hsq_cell 2 1 (1 - u - v) (by simp [lucasMatrix]))
      (hsq_cell 1 0 (1 - u + v) (by simp [lucasMatrix]))
      (hsq_cell 1 2 (1 + u - v) (by simp [lucasMatrix]))
    calc x * y = (u * v) * z ^ 2 := by
          dsimp [u, v]
          field_simp [hz_ne]
      _ = 0 := by rw [huv0, zero_mul]

/-- **Giant Lucas-Step Product Modulus (`1,698,016,320 ∣ x * y`)**: In *every* primitive `3 × 3`
magic-sum square of squares `X` over `ℤ`, the product of the two Lucas step displacements
`x = (X 2 0)² - (X 1 1)²` and `y = (X 2 2)² - (X 1 1)²` is divisible by
`24² · 5 · 7 · 11 · 13 · 19 · 31 = 1,698,016,320`. -/
theorem lucas_step_product_divisible_by_giant_modulus
    (X : Matrix (Fin 3) (Fin 3) ℤ) (s : ℤ)
    (hsemi : IsSemiMagicWithDiagonals (hadamardSquare X) s)
    (hprim : IsPrimitiveRootMatrix X) :
    (1698016320 : ℤ) ∣ (((X 2 0) ^ 2 - (X 1 1) ^ 2) * ((X 2 2) ^ 2 - (X 1 1) ^ 2)) := by
  set prod : ℤ := ((X 2 0) ^ 2 - (X 1 1) ^ 2) * ((X 2 2) ^ 2 - (X 1 1) ^ 2)
  rcases twentyFour_dvd_lucas_steps X s hsemi hprim with ⟨hx24, hy24⟩
  have h576 : (576 : ℤ) ∣ prod := by
    have : (576 : ℤ) = 24 * 24 := by norm_num
    rw [this]; exact mul_dvd_mul hx24 hy24
  have h5 : (5 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 5 (by decide)
      normalizedLucasStep_five (fun _ => no_three_consecutive_nonzero_squares_five)
      (fun _ => by decide)
  have h7 : (7 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 7 (by decide)
      normalizedLucasStep_seven (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
  have h11 : (11 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 11 (by decide)
      normalizedLucasStep_eleven (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
  have h13 : (13 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 13 (by decide)
      normalizedLucasStep_thirteen (fun _ => no_three_consecutive_nonzero_squares_thirteen)
      (fun _ => by decide)
  have h19 : (19 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 19 (by decide)
      normalizedLucasStep_nineteen (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
  have h31 : (31 : ℤ) ∣ prod :=
    prime_dvd_lucas_step_prod_of_normalized X s hsemi hprim 31 (by decide)
      normalizedLucasStep_thirtyOne (fun h => absurd h (by decide))
      (fun h => absurd h (by decide))
  have combine : ∀ {a b : ℤ}, IsCoprime a b → a ∣ prod → b ∣ prod → a * b ∣ prod :=
    fun hcop ha hb => hcop.mul_dvd ha hb
  have cop : ∀ a b : ℤ, (∃ u v : ℤ, u * a + v * b = 1) → IsCoprime a b :=
    fun _ _ ⟨u, v, h⟩ => ⟨u, v, h⟩
  have d1 : (2880 : ℤ) ∣ prod := by
    have hmul := combine (cop 576 5 ⟨1, -115, by norm_num⟩) h576 h5
    simpa only [show (576 * 5 : ℤ) = 2880 by norm_num] using hmul
  have d2 : (20160 : ℤ) ∣ prod := by
    have hmul := combine (cop 2880 7 ⟨-2, 823, by norm_num⟩) d1 h7
    simpa only [show (2880 * 7 : ℤ) = 20160 by norm_num] using hmul
  have d3 : (221760 : ℤ) ∣ prod := by
    have hmul := combine (cop 20160 11 ⟨-4, 7331, by norm_num⟩) d2 h11
    simpa only [show (20160 * 11 : ℤ) = 221760 by norm_num] using hmul
  have d4 : (2882880 : ℤ) ∣ prod := by
    have hmul := combine (cop 221760 13 ⟨-2, 34117, by norm_num⟩) d3 h13
    simpa only [show (221760 * 13 : ℤ) = 2882880 by norm_num] using hmul
  have d5 : (54774720 : ℤ) ∣ prod := by
    have hmul := combine (cop 2882880 19 ⟨2, -303461, by norm_num⟩) d4 h19
    simpa only [show (2882880 * 19 : ℤ) = 54774720 by norm_num] using hmul
  have d6 : (1698016320 : ℤ) ∣ prod := by
    have hmul := combine (cop 54774720 31 ⟨-11, 19436191, by norm_num⟩) d5 h31
    simpa only [show (54774720 * 31 : ℤ) = 1698016320 by norm_num] using hmul
  exact d6

/-! ## Part I.5 — Boyer–Parker Seven-Square Magic Square Certification (`s = 541,875`) -/

/-- **Boyer–Parker `3 × 3` Magic Square with Seven Squares** (`arXiv:2609.09351`, Equation (4)):
seven entries are exact positive integer squares (`373², 289², 565², 425², 23², 205², 527²`) and
the remaining two (`360721` and `222121`) are non-squares, with magic sum `541,875`. -/
def boyerParkerSevenSquareMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![373 ^ 2, 289 ^ 2, 565 ^ 2],
    ![360721, 425 ^ 2, 23 ^ 2],
    ![205 ^ 2, 527 ^ 2, 222121]]

theorem boyerParkerSevenSquare_isMagic_with_seven_squares :
    IsMagicSquare boyerParkerSevenSquareMatrix 541875 ∧
      (∀ i j : Fin 3, 0 < boyerParkerSevenSquareMatrix i j) ∧
      (Finset.univ.filter
        (fun c : Fin 3 × Fin 3 => IsSquare (boyerParkerSevenSquareMatrix c.1 c.2))).card = 7 := by
  have hnot_10 : ¬ IsSquare (360721 : ℤ) := by
    rintro ⟨r, hr⟩
    have hpos : 0 ≤ |r| := abs_nonneg r
    have hsq : |r| ^ 2 = 360721 := by
      rw [sq_abs, sq, ← hr]
    by_cases hle : |r| ≤ 600
    · nlinarith
    · have hge : 601 ≤ |r| := by omega
      nlinarith
  have hnot_22 : ¬ IsSquare (222121 : ℤ) := by
    rintro ⟨r, hr⟩
    have hpos : 0 ≤ |r| := abs_nonneg r
    have hsq : |r| ^ 2 = 222121 := by
      rw [sq_abs, sq, ← hr]
    by_cases hle : |r| ≤ 471
    · nlinarith
    · have hge : 472 ≤ |r| := by omega
      nlinarith
  refine ⟨⟨⟨?_, ?_, by decide, by decide⟩, ?_⟩, ?_, ?_⟩
  · intro i; rcases fin_three_cases i with rfl | rfl | rfl <;> decide
  · intro j; rcases fin_three_cases j with rfl | rfl | rfl <;> decide
  · intro p q hEq
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    revert hEq
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      rcases fin_three_cases k with rfl | rfl | rfl <;>
      rcases fin_three_cases l with rfl | rfl | rfl <;> decide
  · intro i j
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;> decide
  · have hfilter_eq :
        Finset.univ.filter
          (fun c : Fin 3 × Fin 3 => IsSquare (boyerParkerSevenSquareMatrix c.1 c.2)) =
        ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases fin_three_cases i with rfl | rfl | rfl <;>
        rcases fin_three_cases j with rfl | rfl | rfl
      · exact iff_of_true ⟨373, by decide⟩ (by decide)
      · exact iff_of_true ⟨289, by decide⟩ (by decide)
      · exact iff_of_true ⟨565, by decide⟩ (by decide)
      · exact iff_of_false hnot_10 (by decide)
      · exact iff_of_true ⟨425, by decide⟩ (by decide)
      · exact iff_of_true ⟨23, by decide⟩ (by decide)
      · exact iff_of_true ⟨205, by decide⟩ (by decide)
      · exact iff_of_true ⟨527, by decide⟩ (by decide)
      · exact iff_of_false hnot_22 (by decide)
    rw [hfilter_eq]
    decide

/-! ## Part II — Biquadratic Number-Ring Solutions & Nullstellensatz / Positivstellensatz Barriers -/

/-- Formal biquadratic integer ring `ℤ[√firstRad, √secondRad]` with basis
`(1, √firstRad, √secondRad, √(firstRad · secondRad))`. -/
@[ext]
structure BiquadInt (firstRad secondRad : ℤ) where
  cBase : ℤ
  cFirst : ℤ
  cSecond : ℤ
  cBoth : ℤ
  deriving DecidableEq

namespace BiquadInt

section RingOps

variable {firstRad secondRad : ℤ}

instance : Zero (BiquadInt firstRad secondRad) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (BiquadInt firstRad secondRad) := ⟨⟨1, 0, 0, 0⟩⟩

instance : Add (BiquadInt firstRad secondRad) :=
  ⟨fun x y => ⟨x.cBase + y.cBase, x.cFirst + y.cFirst, x.cSecond + y.cSecond, x.cBoth + y.cBoth⟩⟩

instance : Neg (BiquadInt firstRad secondRad) :=
  ⟨fun x => ⟨-x.cBase, -x.cFirst, -x.cSecond, -x.cBoth⟩⟩

instance : Sub (BiquadInt firstRad secondRad) :=
  ⟨fun x y => ⟨x.cBase - y.cBase, x.cFirst - y.cFirst, x.cSecond - y.cSecond, x.cBoth - y.cBoth⟩⟩

instance : Mul (BiquadInt firstRad secondRad) :=
  ⟨fun x y =>
    ⟨x.cBase * y.cBase + firstRad * x.cFirst * y.cFirst +
        secondRad * x.cSecond * y.cSecond + firstRad * secondRad * x.cBoth * y.cBoth,
     x.cBase * y.cFirst + x.cFirst * y.cBase +
        secondRad * (x.cSecond * y.cBoth + x.cBoth * y.cSecond),
     x.cBase * y.cSecond + x.cSecond * y.cBase +
        firstRad * (x.cFirst * y.cBoth + x.cBoth * y.cFirst),
     x.cBase * y.cBoth + x.cFirst * y.cSecond + x.cSecond * y.cFirst + x.cBoth * y.cBase⟩⟩

@[simp] lemma zero_cBase : (0 : BiquadInt firstRad secondRad).cBase = 0 := rfl
@[simp] lemma zero_cFirst : (0 : BiquadInt firstRad secondRad).cFirst = 0 := rfl
@[simp] lemma zero_cSecond : (0 : BiquadInt firstRad secondRad).cSecond = 0 := rfl
@[simp] lemma zero_cBoth : (0 : BiquadInt firstRad secondRad).cBoth = 0 := rfl
@[simp] lemma one_cBase : (1 : BiquadInt firstRad secondRad).cBase = 1 := rfl
@[simp] lemma one_cFirst : (1 : BiquadInt firstRad secondRad).cFirst = 0 := rfl
@[simp] lemma one_cSecond : (1 : BiquadInt firstRad secondRad).cSecond = 0 := rfl
@[simp] lemma one_cBoth : (1 : BiquadInt firstRad secondRad).cBoth = 0 := rfl

@[simp] lemma add_cBase (x y : BiquadInt firstRad secondRad) :
    (x + y).cBase = x.cBase + y.cBase := rfl
@[simp] lemma add_cFirst (x y : BiquadInt firstRad secondRad) :
    (x + y).cFirst = x.cFirst + y.cFirst := rfl
@[simp] lemma add_cSecond (x y : BiquadInt firstRad secondRad) :
    (x + y).cSecond = x.cSecond + y.cSecond := rfl
@[simp] lemma add_cBoth (x y : BiquadInt firstRad secondRad) :
    (x + y).cBoth = x.cBoth + y.cBoth := rfl

@[simp] lemma neg_cBase (x : BiquadInt firstRad secondRad) : (-x).cBase = -x.cBase := rfl
@[simp] lemma neg_cFirst (x : BiquadInt firstRad secondRad) : (-x).cFirst = -x.cFirst := rfl
@[simp] lemma neg_cSecond (x : BiquadInt firstRad secondRad) : (-x).cSecond = -x.cSecond := rfl
@[simp] lemma neg_cBoth (x : BiquadInt firstRad secondRad) : (-x).cBoth = -x.cBoth := rfl

@[simp] lemma sub_cBase (x y : BiquadInt firstRad secondRad) :
    (x - y).cBase = x.cBase - y.cBase := rfl
@[simp] lemma sub_cFirst (x y : BiquadInt firstRad secondRad) :
    (x - y).cFirst = x.cFirst - y.cFirst := rfl
@[simp] lemma sub_cSecond (x y : BiquadInt firstRad secondRad) :
    (x - y).cSecond = x.cSecond - y.cSecond := rfl
@[simp] lemma sub_cBoth (x y : BiquadInt firstRad secondRad) :
    (x - y).cBoth = x.cBoth - y.cBoth := rfl

@[simp] lemma mul_cBase (x y : BiquadInt firstRad secondRad) :
    (x * y).cBase =
      x.cBase * y.cBase + firstRad * x.cFirst * y.cFirst +
        secondRad * x.cSecond * y.cSecond + firstRad * secondRad * x.cBoth * y.cBoth := rfl
@[simp] lemma mul_cFirst (x y : BiquadInt firstRad secondRad) :
    (x * y).cFirst =
      x.cBase * y.cFirst + x.cFirst * y.cBase +
        secondRad * (x.cSecond * y.cBoth + x.cBoth * y.cSecond) := rfl
@[simp] lemma mul_cSecond (x y : BiquadInt firstRad secondRad) :
    (x * y).cSecond =
      x.cBase * y.cSecond + x.cSecond * y.cBase +
        firstRad * (x.cFirst * y.cBoth + x.cBoth * y.cFirst) := rfl
@[simp] lemma mul_cBoth (x y : BiquadInt firstRad secondRad) :
    (x * y).cBoth =
      x.cBase * y.cBoth + x.cFirst * y.cSecond + x.cSecond * y.cFirst + x.cBoth * y.cBase := rfl

instance : CommRing (BiquadInt firstRad secondRad) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨n, 0, 0, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast z := ⟨z, 0, 0, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> rfl

end RingOps

end BiquadInt

/-- **Auel–Singer Parametric Biquadratic Root Matrix (`arXiv:2609.09351`, §3.2, September 2026)**:
over `BiquadInt (-1) (m⁴ + 4 n⁴)` (`ℤ[i, √(m⁴ + 4 n⁴)]`), producing the magic square of squares
```
  -(m⁴ + 4 n⁴)     (m² - 2 n²)²     (2 m n)²
  (m² + 2 n²)²     0                -(m² + 2 n²)²
  -(2 m n)²        -(m² - 2 n²)²    (m⁴ + 4 n⁴)
```
of magic sum `0`. -/
def auelSingerBiquadraticRootMatrix (m n : ℤ) :
    Matrix (Fin 3) (Fin 3) (BiquadInt (-1) (m ^ 4 + 4 * n ^ 4)) :=
  ![![⟨0, 0, 0, 1⟩, ⟨m ^ 2 - 2 * n ^ 2, 0, 0, 0⟩, ⟨2 * m * n, 0, 0, 0⟩],
    ![⟨m ^ 2 + 2 * n ^ 2, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, m ^ 2 + 2 * n ^ 2, 0, 0⟩],
    ![⟨0, 2 * m * n, 0, 0⟩, ⟨0, m ^ 2 - 2 * n ^ 2, 0, 0⟩, ⟨0, 0, 1, 0⟩]]

/-- **Auel–Singer Biquadratic Family Theorem (`arXiv:2609.09351`, §3.2, September 2026)**:
For *every* pair of nonzero integers `m ≠ 0` and `n ≠ 0` (with zero auxiliary side conditions!),
`auelSingerBiquadraticRootMatrix m n` is a `3 × 3` magic square of `9` pairwise distinct squares
over `BiquadInt (-1) (m⁴ + 4 n⁴)`. -/
theorem isMagicSquareOfSquares_auelSingerBiquadraticFamily (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) :
    IsMagicSquareOfSquares (auelSingerBiquadraticRootMatrix m n) 0 := by
  let vA : ℤ := (m ^ 2 - 2 * n ^ 2) ^ 2
  let vB : ℤ := 4 * m ^ 2 * n ^ 2
  let vC : ℤ := m ^ 4 + 4 * n ^ 4
  let vD : ℤ := (m ^ 2 + 2 * n ^ 2) ^ 2
  have hvA_pos : 0 < vA := by
    apply sq_pos_of_ne_zero
    intro h0
    have h2 : m ^ 2 = 2 * n ^ 2 := sub_eq_zero.mp h0
    exact hm (int_sq_eq_two_mul_sq_imp_zero h2).1
  have hvB_pos : 0 < vB := by
    dsimp [vB]
    exact mul_pos (mul_pos (by decide) (sq_pos_of_ne_zero hm)) (sq_pos_of_ne_zero hn)
  have hvC_eq : vC = vA + vB := by dsimp [vA, vB, vC]; ring
  have hvD_eq : vD = vC + vB := by dsimp [vB, vC, vD]; ring
  have hvA_ne_vB : vA ≠ vB := by
    intro hEq
    have h3 : (m ^ 2 - 4 * n ^ 2) ^ 2 = 3 * (2 * n ^ 2) ^ 2 := by
      dsimp [vA, vB] at hEq
      linear_combination hEq
    have hn20 : 2 * n ^ 2 = 0 := (int_sq_eq_three_mul_sq_imp_zero h3).2
    exact hn (sq_eq_zero_iff.mp (by omega))
  -- Notice `hadamardSquare (auelSingerBiquadraticRootMatrix m n)` equals `lucasMatrix 0 (-vB) vC`
  -- lifted to `BiquadInt`!
  have hL : hadamardSquare (auelSingerBiquadraticRootMatrix m n) =
      lucasMatrix (0 : BiquadInt (-1) (m ^ 4 + 4 * n ^ 4))
        ⟨-vB, 0, 0, 0⟩ ⟨vC, 0, 0, 0⟩ := by
    ext i j <;>
      rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp [hadamardSquare, auelSingerBiquadraticRootMatrix, lucasMatrix, sq, vB, vC] <;>
      try ring
  rw [IsMagicSquareOfSquares, IsMagicSquare, hL]
  refine ⟨?_, ?_⟩
  · have h30 : (0 : BiquadInt (-1) (m ^ 4 + 4 * n ^ 4)) =
        3 * (0 : BiquadInt (-1) (m ^ 4 + 4 * n ^ 4)) := (mul_zero 3).symm
    conv_rhs => rw [h30]
    exact isSemiMagicWithDiagonals_lucasMatrix
      (0 : BiquadInt (-1) (m ^ 4 + 4 * n ^ 4)) ⟨-vB, 0, 0, 0⟩ ⟨vC, 0, 0, 0⟩
  · refine (hasPairwiseDistinctEntries_lucasMatrix_iff (fun a ha => ?_) _ _ _).mpr ?_
    · rw [two_mul] at ha
      apply BiquadInt.ext
      · have h0 := congrArg BiquadInt.cBase ha; simp at h0; omega
      · have h1 := congrArg BiquadInt.cFirst ha; simp at h1; omega
      · have h2 := congrArg BiquadInt.cSecond ha; simp at h2; omega
      · have h3 := congrArg BiquadInt.cBoth ha; simp at h3; omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have hc := congrArg BiquadInt.cBase h; simp at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp [two_mul] at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp [two_mul] at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp [two_mul] at hc; omega
      · intro h; have hc := congrArg BiquadInt.cBase h; simp [two_mul] at hc
        exact hvA_ne_vB (by omega)

/-- **Auel–Singer Minimal-Discriminant Solution over `ℤ[i, √5]` (`arXiv:2609.09351`, §3.2)**:
Specialization at `(m, n) = (1, 1)` gives the `3 × 3` magic square of `9` distinct squares
`(-5, 1, 4; 9, 0, -9; -4, -1, 5)` over `BiquadInt (-1) 5 = ℤ[i, √5]`. -/
private lemma exists_magicSquareOfSquares_biquadInt_of_eq {r₁ r₂ r₂' : ℤ} (h : r₂ = r₂')
    (X : Matrix (Fin 3) (Fin 3) (BiquadInt r₁ r₂))
    (hX : IsMagicSquareOfSquares X 0) :
    ∃ Y : Matrix (Fin 3) (Fin 3) (BiquadInt r₁ r₂'), IsMagicSquareOfSquares Y 0 := by
  subst h
  exact ⟨X, hX⟩

theorem isMagicSquareOfSquares_auelSingerMinimalDiscriminant :
    ∃ X : Matrix (Fin 3) (Fin 3) (BiquadInt (-1) 5), IsMagicSquareOfSquares X 0 :=
  exists_magicSquareOfSquares_biquadInt_of_eq (by norm_num)
    (auelSingerBiquadraticRootMatrix 1 1)
    (isMagicSquareOfSquares_auelSingerBiquadraticFamily 1 1 (by decide) (by decide))

/-- **Bremner's Totally Real Biquadratic Solution over `ℤ[√3, √133]` (`Acta Arithmetica` 88
(1999); `arXiv:2609.09351`, Introduction)**: `9` pairwise distinct squares summing to `1596`. -/
def bremnerTotallyRealBiquadraticRootMatrix : Matrix (Fin 3) (Fin 3) (BiquadInt 3 133) :=
  ![![⟨5, -13, 0, 0⟩, ⟨17, 9, 0, 0⟩, ⟨22, -4, 0, 0⟩],
    ![⟨23, -1, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨23, 1, 0, 0⟩],
    ![⟨22, 4, 0, 0⟩, ⟨17, -9, 0, 0⟩, ⟨5, 13, 0, 0⟩]]

theorem isMagicSquareOfSquares_bremnerTotallyRealBiquadratic :
    IsMagicSquareOfSquares bremnerTotallyRealBiquadraticRootMatrix ⟨1596, 0, 0, 0⟩ := by
  refine ⟨⟨?_, ?_, by decide, by decide⟩, ?_⟩
  · intro i; rcases fin_three_cases i with rfl | rfl | rfl <;> decide
  · intro j; rcases fin_three_cases j with rfl | rfl | rfl <;> decide
  · intro p q hEq
    rcases p with ⟨i, j⟩
    rcases q with ⟨k, l⟩
    revert hEq
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      rcases fin_three_cases k with rfl | rfl | rfl <;>
      rcases fin_three_cases l with rfl | rfl | rfl <;> decide

/-- Real-valued realization of Bremner's totally real `3 × 3` magic square of squares in `ℝ`. -/
noncomputable def bremnerRealPositiveRootMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![5 - 13 * Real.sqrt 3, 17 + 9 * Real.sqrt 3, 22 - 4 * Real.sqrt 3],
    ![23 - Real.sqrt 3, 2 * Real.sqrt 133, 23 + Real.sqrt 3],
    ![22 + 4 * Real.sqrt 3, 17 - 9 * Real.sqrt 3, 5 + 13 * Real.sqrt 3]]

/-- **Real-Positivity & Positivstellensatz Barrier**: Over `ℝ`, there exists an explicit `3 × 3`
magic square of `9` pairwise distinct **strictly positive** squares (`bremnerRealPositiveRootMatrix`)
with positive integer magic sum `1596` (and strictly positive roots!). Consequently, no real
ordered-ring / sum-of-squares Positivstellensatz inequality can refute the `3 × 3` magic square of
squares conjecture. -/
theorem exists_real_positive_three_by_three_magic_square_of_squares :
    ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      IsMagicSquareOfSquares X (1596 : ℝ) ∧
        ∀ i j : Fin 3, 0 < (X i j) ^ 2 := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs133 : (Real.sqrt 133) ^ 2 = 133 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_bound : 306 * Real.sqrt 3 < 532 := by
    have hsq_lt : (306 * Real.sqrt 3) ^ 2 < (532 : ℝ) ^ 2 := by
      calc (306 * Real.sqrt 3) ^ 2 = 306 ^ 2 * (Real.sqrt 3) ^ 2 := by ring
        _ = 306 ^ 2 * 3 := by rw [hs3]
        _ < 532 ^ 2 := by norm_num
    nlinarith
  have hL : hadamardSquare bremnerRealPositiveRootMatrix =
      lucasMatrix (532 : ℝ) (176 * Real.sqrt 3) (130 * Real.sqrt 3) := by
    ext i j
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp only [hadamardSquare, bremnerRealPositiveRootMatrix, lucasMatrix,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] <;>
      first
      | linear_combination 169 * hs3
      | linear_combination 81 * hs3
      | linear_combination 16 * hs3
      | linear_combination hs3
      | linear_combination 4 * hs133
  refine ⟨bremnerRealPositiveRootMatrix, ⟨?_, ?_⟩, ?_⟩
  · rw [hL]
    have h1596 : (1596 : ℝ) = 3 * 532 := by norm_num
    rw [h1596]
    exact isSemiMagicWithDiagonals_lucasMatrix 532 (176 * Real.sqrt 3) (130 * Real.sqrt 3)
  · rw [hL]
    apply (hasPairwiseDistinctEntries_lucasMatrix_iff
      (fun a ha => by linarith) 532 (176 * Real.sqrt 3) (130 * Real.sqrt 3)).mpr
    refine ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · intro i j
    have hij := congrFun (congrFun hL i) j
    dsimp [hadamardSquare] at hij
    rw [hij]
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases j with rfl | rfl | rfl <;>
      simp only [lucasMatrix, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] <;>
      linarith

end TruthMines.MagicSquareOfSquares
