import TruthMines.SumOfThreeCubes.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Infinite Rational Parametric Families and Mahler-Lehmer Infinite Integer Families

Establishes:
1. **Manin-Ryley Infinite Rational Multiplicity (`infinitely_many_rational_three_cubes`)**:
   Every rational number `r : ℚ` (including integers `r ≡ 4, 5 (mod 9)` obstructed over `ℤ` and
   all open cases such as `114`) admits **infinitely many** distinct representations as a sum of
   three rational cubes `x ^ 3 + y ^ 3 + z ^ 3 = r`.
2. **Mahler (1936) and Lehmer (1956) Infinite Integer Families**:
   Settles Heath-Brown's Infinite-Multiplicity Conjecture unconditionally on the infinite scaling
   classes `k = d ^ 3` (`infinitely_many_int_three_cubes_cube`) and `k = 2 * d ^ 3`
   (`infinitely_many_int_three_cubes_two_mul_cube`) for all `d : ℤ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumOfThreeCubes

/-- Manin's degree-nine parametric rational family representing `r : ℚ` as a sum of three
rational cubes for every nonzero parameter `p : ℚ`. -/
def maninRationalTriple (r p : ℚ) : ℚ × ℚ × ℚ :=
  let d : ℚ := 3 * p ^ 2 * (9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6)
  ((27 * r ^ 3 - p ^ 9) / d,
   (-27 * r ^ 3 + 9 * r * p ^ 6 + p ^ 9) / d,
   (27 * r ^ 2 * p ^ 3 + 9 * r * p ^ 6) / d)

private theorem maninQuadraticFactor_pos (r : ℚ) {p : ℚ} (hp : p ≠ 0) :
    0 < 9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6 := by
  have hp_six : 0 < p ^ 6 := by positivity
  have hsq : 0 ≤ (3 * r + p ^ 3 / 2) ^ 2 := sq_nonneg _
  have hid : 9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6 =
      (3 * r + p ^ 3 / 2) ^ 2 + (3 / 4 : ℚ) * p ^ 6 := by ring
  linarith

private theorem maninDenom_pos (r : ℚ) {p : ℚ} (hp : p ≠ 0) :
    0 < 3 * p ^ 2 * (9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6) := by
  have hp_two : 0 < p ^ 2 := by positivity
  have hqf : 0 < 9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6 := maninQuadraticFactor_pos r hp
  positivity

/-- For every `r : ℚ` and every nonzero `p : ℚ`, `maninRationalTriple r p` sums to `r` in cubes. -/
theorem maninRationalTriple_sum_cubes (r : ℚ) {p : ℚ} (hp : p ≠ 0) :
    (maninRationalTriple r p).1 ^ 3 + (maninRationalTriple r p).2.1 ^ 3 +
      (maninRationalTriple r p).2.2 ^ 3 = r := by
  dsimp [maninRationalTriple]
  set d : ℚ := 3 * p ^ 2 * (9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6)
  have hd : d ≠ 0 := ne_of_gt (maninDenom_pos r hp)
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hcomb : ((27 * r ^ 3 - p ^ 9) / d) ^ 3 +
      ((-27 * r ^ 3 + 9 * r * p ^ 6 + p ^ 9) / d) ^ 3 +
      ((27 * r ^ 2 * p ^ 3 + 9 * r * p ^ 6) / d) ^ 3 =
      ((27 * r ^ 3 - p ^ 9) ^ 3 + (-27 * r ^ 3 + 9 * r * p ^ 6 + p ^ 9) ^ 3 +
        (27 * r ^ 2 * p ^ 3 + 9 * r * p ^ 6) ^ 3) / d ^ 3 := by ring
  rw [hcomb, div_eq_iff hd3]
  dsimp [d]
  ring

private theorem maninPairSum_eq (r : ℚ) {p : ℚ} (hp : p ≠ 0) :
    (maninRationalTriple r p).1 + (maninRationalTriple r p).2.1 =
      (3 * r * p ^ 4) / (9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6) := by
  dsimp [maninRationalTriple]
  set qf : ℚ := 9 * r ^ 2 + 3 * r * p ^ 3 + p ^ 6
  have hqf : qf ≠ 0 := ne_of_gt (maninQuadraticFactor_pos r hp)
  have hd : 3 * p ^ 2 * qf ≠ 0 := ne_of_gt (maninDenom_pos r hp)
  rw [← add_div, div_eq_div_iff hd hqf]
  ring

private theorem maninReciprocal_strictMono {r u v : ℚ}
    (hu : 3 * |r| + 2 ≤ u) (huv : u < v) :
    (9 * r ^ 2 + 3 * r * u ^ 3 + u ^ 6) / u ^ 4 <
      (9 * r ^ 2 + 3 * r * v ^ 3 + v ^ 6) / v ^ 4 := by
  have habs : 0 ≤ |r| := abs_nonneg r
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hu4 : 0 < u ^ 4 := by positivity
  have hv4 : 0 < v ^ 4 := by positivity
  rw [div_lt_div_iff₀ hu4 hv4]
  suffices hdiff : 0 < (9 * r ^ 2 + 3 * r * v ^ 3 + v ^ 6) * u ^ 4 -
      (9 * r ^ 2 + 3 * r * u ^ 3 + u ^ 6) * v ^ 4 by linarith
  have hfac : (9 * r ^ 2 + 3 * r * v ^ 3 + v ^ 6) * u ^ 4 -
      (9 * r ^ 2 + 3 * r * u ^ 3 + u ^ 6) * v ^ 4 =
      (v - u) * (u ^ 4 * v ^ 4 * (u + v) - 3 * r * u ^ 3 * v ^ 3 -
        9 * r ^ 2 * (u + v) * (u ^ 2 + v ^ 2)) := by ring
  rw [hfac]
  have hvu : 0 < v - u := by linarith
  apply mul_pos hvu
  have hr_le : r ≤ |r| := le_abs_self r
  have h_abs_u : 3 * |r| < u := by linarith
  have h_abs_v : 3 * |r| < v := by linarith
  have h9_u2 : 9 * r ^ 2 < u ^ 2 := by
    have hsq : (3 * |r|) ^ 2 < u ^ 2 := by nlinarith
    have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
    linarith
  have h1 : 3 * r * u ^ 3 * v ^ 3 ≤ u ^ 4 * v ^ 3 := by
    have hru : 3 * r ≤ u := by linarith
    have hu3v3 : 0 ≤ u ^ 3 * v ^ 3 := by positivity
    nlinarith
  have h2 : 9 * r ^ 2 * (u + v) * (u ^ 2 + v ^ 2) ≤ u ^ 2 * (u + v) * (2 * v ^ 2) := by
    have huv_pos : 0 < u + v := by linarith
    have huv2 : u ^ 2 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith
    have hleft : 9 * r ^ 2 * (u + v) ≤ u ^ 2 * (u + v) :=
      mul_le_mul_of_nonneg_right (le_of_lt h9_u2) (le_of_lt huv_pos)
    have hmed : 9 * r ^ 2 * (u + v) * (u ^ 2 + v ^ 2) ≤
        (u ^ 2 * (u + v)) * (u ^ 2 + v ^ 2) :=
      mul_le_mul_of_nonneg_right hleft (by positivity)
    have hright : (u ^ 2 * (u + v)) * (u ^ 2 + v ^ 2) ≤
        (u ^ 2 * (u + v)) * (2 * v ^ 2) :=
      mul_le_mul_of_nonneg_left huv2 (by positivity)
    linarith
  have hv_ge_two : (2 : ℚ) ≤ v := by linarith
  have hu_ge_two : (2 : ℚ) ≤ u := by linarith
  have hmain : u ^ 4 * v ^ 3 + u ^ 2 * (u + v) * (2 * v ^ 2) < u ^ 4 * v ^ 4 * (u + v) := by
    have h_u2v2 : 0 < u ^ 2 * v ^ 2 := by positivity
    have h_inner : u ^ 2 * v + 2 * (u + v) < u ^ 2 * v ^ 2 * (u + v) := by
      have hu2_ge : 4 ≤ u ^ 2 := by nlinarith
      have hv2_ge : 4 ≤ v ^ 2 := by nlinarith
      have hu2v2_ge : 4 ≤ u ^ 2 * v ^ 2 := by nlinarith
      have hu2v_le : u ^ 2 * v ≤ u ^ 2 * v ^ 2 := by nlinarith [sq_nonneg u]
      have huv_ge : 4 ≤ u + v := by linarith
      nlinarith
    nlinarith
  linarith

/-- **Infinite Rational Multiplicity Theorem (Strengthened Ryley-Richmond-Manin Theorem)**:
Every rational number `r : ℚ` has infinitely many distinct representations `x ^ 3 + y ^ 3 + z ^ 3 = r`
with `(x, y, z) ∈ ℚ³`. -/
theorem infinitely_many_rational_three_cubes (r : ℚ) :
    Set.Infinite { t : ℚ × ℚ × ℚ | t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = r } := by
  by_cases hr : r = 0
  · subst hr
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℚ), -(n : ℚ), (0 : ℚ)))
      ?_ ?_
    · intro a b hab
      have h1 : (a : ℚ) = (b : ℚ) := congrArg Prod.fst hab
      exact_mod_cast h1
    · intro n
      dsimp
      ring
  · let pSeq : ℕ → ℚ := fun n => (3 * |r| + 2) + (n : ℚ)
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => maninRationalTriple r (pSeq n)) ?_ ?_
    · intro a b hab
      by_contra hne
      have hp_ge : ∀ k : ℕ, 3 * |r| + 2 ≤ pSeq k := by
        intro k; dsimp [pSeq]; linarith [show (0 : ℚ) ≤ (k : ℚ) from Nat.cast_nonneg k]
      have hp_ne : ∀ k : ℕ, pSeq k ≠ 0 := by
        intro k
        have := hp_ge k
        have : (0 : ℚ) ≤ |r| := abs_nonneg r
        linarith
      dsimp at hab
      have hsum_eq : (maninRationalTriple r (pSeq a)).1 + (maninRationalTriple r (pSeq a)).2.1 =
          (maninRationalTriple r (pSeq b)).1 + (maninRationalTriple r (pSeq b)).2.1 := by
        rw [hab]
      rw [maninPairSum_eq r (hp_ne a), maninPairSum_eq r (hp_ne b)] at hsum_eq
      have hpa4 : pSeq a ^ 4 ≠ 0 := pow_ne_zero 4 (hp_ne a)
      have hpb4 : pSeq b ^ 4 ≠ 0 := pow_ne_zero 4 (hp_ne b)
      have hqa : 9 * r ^ 2 + 3 * r * pSeq a ^ 3 + pSeq a ^ 6 ≠ 0 :=
        ne_of_gt (maninQuadraticFactor_pos r (hp_ne a))
      have hqb : 9 * r ^ 2 + 3 * r * pSeq b ^ 3 + pSeq b ^ 6 ≠ 0 :=
        ne_of_gt (maninQuadraticFactor_pos r (hp_ne b))
      have hrecip : (9 * r ^ 2 + 3 * r * pSeq a ^ 3 + pSeq a ^ 6) / pSeq a ^ 4 =
          (9 * r ^ 2 + 3 * r * pSeq b ^ 3 + pSeq b ^ 6) / pSeq b ^ 4 := by
        rw [div_eq_div_iff hqa hqb] at hsum_eq
        rw [div_eq_div_iff hpa4 hpb4]
        have hdiff : (3 * r) * ((9 * r ^ 2 + 3 * r * pSeq a ^ 3 + pSeq a ^ 6) * pSeq b ^ 4 -
            (9 * r ^ 2 + 3 * r * pSeq b ^ 3 + pSeq b ^ 6) * pSeq a ^ 4) = 0 := by
          linear_combination -hsum_eq
        rcases mul_eq_zero.mp hdiff with h3r | hzero
        · exfalso; apply hr; linarith
        · linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hplt : pSeq a < pSeq b := by
          dsimp [pSeq]; linarith [show (a : ℚ) < (b : ℚ) by exact_mod_cast hlt]
        exact ne_of_lt (maninReciprocal_strictMono (hp_ge a) hplt) hrecip
      · have hpgt : pSeq b < pSeq a := by
          dsimp [pSeq]; linarith [show (b : ℚ) < (a : ℚ) by exact_mod_cast hgt]
        exact ne_of_gt (maninReciprocal_strictMono (hp_ge b) hpgt) hrecip
    · intro n
      have hpn : pSeq n ≠ 0 := by
        dsimp [pSeq]
        have : (0 : ℚ) ≤ |r| := abs_nonneg r
        have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        linarith
      exact maninRationalTriple_sum_cubes r hpn

/-- Mahler's (1936) degree-four integer polynomial parameterization of `1` as a sum of three cubes. -/
def mahlerOneTriple (t : ℤ) : ℤ × ℤ × ℤ :=
  (9 * t ^ 4, 3 * t - 9 * t ^ 4, 1 - 9 * t ^ 3)

theorem mahlerOneTriple_sum_cubes (t : ℤ) :
    (mahlerOneTriple t).1 ^ 3 + (mahlerOneTriple t).2.1 ^ 3 + (mahlerOneTriple t).2.2 ^ 3 = 1 := by
  dsimp [mahlerOneTriple]
  ring

/-- Lehmer's (1956) degree-three integer polynomial parameterization of `2` as a sum of three cubes. -/
def lehmerTwoTriple (t : ℤ) : ℤ × ℤ × ℤ :=
  (1 + 6 * t ^ 3, 1 - 6 * t ^ 3, -6 * t ^ 2)

theorem lehmerTwoTriple_sum_cubes (t : ℤ) :
    (lehmerTwoTriple t).1 ^ 3 + (lehmerTwoTriple t).2.1 ^ 3 + (lehmerTwoTriple t).2.2 ^ 3 = 2 := by
  dsimp [lehmerTwoTriple]
  ring

/-- **Heath-Brown's Conjecture for All Cubes `d ^ 3`**: Every integer cube `d ^ 3` has infinitely
many distinct representations as a sum of three integer cubes. -/
theorem infinitely_many_int_three_cubes_cube (d : ℤ) :
    Set.Infinite { u : ℤ × ℤ × ℤ | u.1 ^ 3 + u.2.1 ^ 3 + u.2.2 ^ 3 = d ^ 3 } := by
  by_cases hd : d = 0
  · subst hd
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n : ℤ), -(n : ℤ), (0 : ℤ))) ?_ ?_
    · intro a b hab
      exact Int.ofNat.inj (congrArg Prod.fst hab)
    · intro n; dsimp; ring
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ =>
        let m := mahlerOneTriple (n + 1 : ℤ)
        (d * m.1, d * m.2.1, d * m.2.2)) ?_ ?_
    · intro a b hab
      have h1 : d * (9 * ((a : ℤ) + 1) ^ 4) = d * (9 * ((b : ℤ) + 1) ^ 4) :=
        congrArg Prod.fst hab
      have h2 : ((a : ℤ) + 1) ^ 4 = ((b : ℤ) + 1) ^ 4 := by
        have h9 : 9 * ((a : ℤ) + 1) ^ 4 = 9 * ((b : ℤ) + 1) ^ 4 :=
          mul_left_cancel₀ hd h1
        linarith
      have h2n : (a + 1) ^ 4 = (b + 1) ^ 4 := by exact_mod_cast h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Nat.pow_lt_pow_left (by omega : a + 1 < b + 1) (by norm_num)) h2n
      · exact ne_of_gt (Nat.pow_lt_pow_left (by omega : b + 1 < a + 1) (by norm_num)) h2n
    · intro n
      dsimp
      have hm := mahlerOneTriple_sum_cubes ((n : ℤ) + 1)
      calc
        (d * (mahlerOneTriple ((n : ℤ) + 1)).1) ^ 3 +
            (d * (mahlerOneTriple ((n : ℤ) + 1)).2.1) ^ 3 +
            (d * (mahlerOneTriple ((n : ℤ) + 1)).2.2) ^ 3
          = d ^ 3 * ((mahlerOneTriple ((n : ℤ) + 1)).1 ^ 3 +
              (mahlerOneTriple ((n : ℤ) + 1)).2.1 ^ 3 +
              (mahlerOneTriple ((n : ℤ) + 1)).2.2 ^ 3) := by ring
        _ = d ^ 3 := by rw [hm, mul_one]

/-- **Heath-Brown's Conjecture for All Doubled Cubes `2 * d ^ 3`**: Every integer of the form
`2 * d ^ 3` has infinitely many distinct representations as a sum of three integer cubes. -/
theorem infinitely_many_int_three_cubes_two_mul_cube (d : ℤ) :
    Set.Infinite { u : ℤ × ℤ × ℤ | u.1 ^ 3 + u.2.1 ^ 3 + u.2.2 ^ 3 = 2 * d ^ 3 } := by
  by_cases hd : d = 0
  · subst hd
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n : ℤ), -(n : ℤ), (0 : ℤ))) ?_ ?_
    · intro a b hab
      exact Int.ofNat.inj (congrArg Prod.fst hab)
    · intro n; dsimp; ring
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ =>
        let l := lehmerTwoTriple (n + 1 : ℤ)
        (d * l.1, d * l.2.1, d * l.2.2)) ?_ ?_
    · intro a b hab
      have h3 : d * (-6 * ((a : ℤ) + 1) ^ 2) = d * (-6 * ((b : ℤ) + 1) ^ 2) :=
        congrArg (fun p => p.2.2) hab
      have h2 : ((a : ℤ) + 1) ^ 2 = ((b : ℤ) + 1) ^ 2 := by
        have h6 : -6 * ((a : ℤ) + 1) ^ 2 = -6 * ((b : ℤ) + 1) ^ 2 :=
          mul_left_cancel₀ hd h3
        linarith
      have h2n : (a + 1) ^ 2 = (b + 1) ^ 2 := by exact_mod_cast h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Nat.pow_lt_pow_left (by omega : a + 1 < b + 1) (by norm_num)) h2n
      · exact ne_of_gt (Nat.pow_lt_pow_left (by omega : b + 1 < a + 1) (by norm_num)) h2n
    · intro n
      dsimp
      have hl := lehmerTwoTriple_sum_cubes ((n : ℤ) + 1)
      calc
        (d * (lehmerTwoTriple ((n : ℤ) + 1)).1) ^ 3 +
            (d * (lehmerTwoTriple ((n : ℤ) + 1)).2.1) ^ 3 +
            (d * (lehmerTwoTriple ((n : ℤ) + 1)).2.2) ^ 3
          = d ^ 3 * ((lehmerTwoTriple ((n : ℤ) + 1)).1 ^ 3 +
              (lehmerTwoTriple ((n : ℤ) + 1)).2.1 ^ 3 +
              (lehmerTwoTriple ((n : ℤ) + 1)).2.2 ^ 3) := by ring
        _ = 2 * d ^ 3 := by rw [hl]; ring

end TruthMines.SumOfThreeCubes
