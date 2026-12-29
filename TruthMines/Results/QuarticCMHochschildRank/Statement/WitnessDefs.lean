module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.Results.QuarticCMHochschildRank.Statement.MatrixModel

/-!
# Explicit `ℚ(√6)` Algebraic Sharpness and Non-Vacuity Witness at Rank `112`

This module constructs the concrete quadratic field `QSqrt6` (`ℚ(√6)`), its `ℚ`-fixing Galois
involution `qSqrt6Conj`, the totally positive CM parameter `qSqrt6ParamU = 1 / 12` (satisfying
`∀ x : QSqrt6, x ^ 2 + qSqrt6ParamU ≠ 0`), the `qSqrt6Conj`-Hermitian `5 × 5` polynomial matrix
`qSqrt6WitnessEntry` with `e₀₀ = 1`, and the degree-`6` Chern series `qSqrt6ChernSeries` in
`DolbeaultCohomology QSqrt6 8`.

We verify unconditionally that these data satisfy all hypotheses of the headline rank-`112` theorem
together with **all four** codimension-two regular-immersion Hankel identities `(3, 3)`, `(3, 4)`,
`(3, 5)`, and `(4, 4)` in `DolbeaultCohomology QSqrt6 8`, and achieve
`contractionNumber qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry = 112`.
Note that this provides an algebraic sharpness and non-vacuity witness on the Dolbeault exterior
algebra rather than a geometric existence claim for a smooth subvariety on a specific abelian
eightfold.
-/

@[expose] public section

namespace TruthMines.QuarticCMHochschildRank

open Matrix
open scoped BigOperators

/-! ## 1. The Quadratic Field `ℚ(√6)` -/

/-- Concrete quadratic extension `ℚ(√6)` represented as `re + im · √6` with `(re, im) ∈ ℚ × ℚ`. -/
@[ext]
structure QSqrt6 where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QSqrt6

instance : Zero QSqrt6 := ⟨⟨0, 0⟩⟩
instance : One QSqrt6 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt6 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QSqrt6 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QSqrt6 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QSqrt6 :=
  ⟨fun x y => ⟨x.re * y.re + 6 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast QSqrt6 := ⟨fun n => ⟨(n : ℚ), 0⟩⟩
instance : IntCast QSqrt6 := ⟨fun z => ⟨(z : ℚ), 0⟩⟩
instance : NNRatCast QSqrt6 := ⟨fun q => ⟨(q : ℚ), 0⟩⟩
instance : RatCast QSqrt6 := ⟨fun q => ⟨q, 0⟩⟩

instance : CommRing QSqrt6 where
  add_assoc a b c := QSqrt6.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := QSqrt6.ext (zero_add a.re) (zero_add a.im)
  add_zero a := QSqrt6.ext (add_zero a.re) (add_zero a.im)
  nsmul := nsmulRec
  add_comm a b := QSqrt6.ext (add_comm a.re b.re) (add_comm a.im b.im)
  mul_assoc a b c := QSqrt6.ext (by show (a.re * b.re + 6 * a.im * b.im) * c.re + 6 * (a.re * b.im + a.im * b.re) * c.im = a.re * (b.re * c.re + 6 * b.im * c.im) + 6 * a.im * (b.re * c.im + b.im * c.re); ring) (by show (a.re * b.re + 6 * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + 6 * b.im * c.im); ring)
  one_mul a := QSqrt6.ext (by show 1 * a.re + 6 * 0 * a.im = a.re; ring) (by show 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := QSqrt6.ext (by show a.re * 1 + 6 * a.im * 0 = a.re; ring) (by show a.re * 0 + a.im * 1 = a.im; ring)
  npow n a := npowRec n a
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zero_mul a := QSqrt6.ext (by show 0 * a.re + 6 * 0 * a.im = 0; ring) (by show 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := QSqrt6.ext (by show a.re * 0 + 6 * a.im * 0 = 0; ring) (by show a.re * 0 + a.im * 0 = 0; ring)
  left_distrib a b c := QSqrt6.ext (by show a.re * (b.re + c.re) + 6 * a.im * (b.im + c.im) = (a.re * b.re + 6 * a.im * b.im) + (a.re * c.re + 6 * a.im * c.im); ring) (by show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := QSqrt6.ext (by show (a.re + b.re) * c.re + 6 * (a.im + b.im) * c.im = (a.re * c.re + 6 * a.im * c.im) + (b.re * c.re + 6 * b.im * c.im); ring) (by show (a.re + b.re) * c.im + (a.im + b.im) * c.re = (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  natCast n := ⟨(n : ℚ), 0⟩
  natCast_zero := QSqrt6.ext Nat.cast_zero rfl
  natCast_succ n := QSqrt6.ext (Nat.cast_succ n) (add_zero 0).symm
  sub_eq_add_neg a b := QSqrt6.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  zsmul := zsmulRec
  neg_add_cancel a := QSqrt6.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  intCast z := ⟨(z : ℚ), 0⟩
  intCast_ofNat n := QSqrt6.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := QSqrt6.ext (by show (Int.negSucc n : ℚ) = -(((n + 1 : ℕ) : ℚ)); simp [Int.negSucc_eq]) (neg_zero.symm)
  mul_comm a b := QSqrt6.ext (by show a.re * b.re + 6 * a.im * b.im = b.re * a.re + 6 * b.im * a.im; ring) (by show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)

private lemma int_sq_eq_six_mul_sq :
    ∀ n : ℕ, ∀ A B : ℤ, A.natAbs ≤ n → A ^ 2 = 6 * B ^ 2 → A = 0 ∧ B = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro A B hAn hEq
      by_cases hA0 : A = 0
      · subst hA0
        have hB2 : B ^ 2 = 0 := by omega
        exact ⟨rfl, sq_eq_zero_iff.mp hB2⟩
      · exfalso
        have hA3 : 3 ∣ A := by
          have hmod : (A % 3) * (A % 3) % 3 = 0 := by
            have hmul : (A * A) % 3 = 0 := by
              have h1 : A * A = 6 * (B * B) := by linear_combination hEq
              omega
            rwa [Int.mul_emod] at hmul
          have hr := Int.emod_nonneg A (by norm_num : (3 : ℤ) ≠ 0)
          have hlt := Int.emod_lt_of_pos A (by norm_num : (0 : ℤ) < 3)
          have hrem : A % 3 = 0 := by
            have hcases : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
            rcases hcases with h | h | h <;> simp [h] at hmod
            exact h
          exact Int.dvd_of_emod_eq_zero hrem
        rcases hA3 with ⟨A₁, rfl⟩
        have hEq1 : 3 * (A₁ * A₁) = 2 * (B * B) := by
          have h9 : 9 * A₁ ^ 2 = 6 * B ^ 2 := by linear_combination hEq
          linarith
        have hB3 : 3 ∣ B := by
          have hmod : (2 * ((B % 3) * (B % 3))) % 3 = 0 := by
            rw [Int.mul_emod, Int.mul_emod (B % 3), Int.emod_emod, ← Int.mul_emod B B, ← Int.mul_emod]
            omega
          have hr := Int.emod_nonneg B (by norm_num : (3 : ℤ) ≠ 0)
          have hlt := Int.emod_lt_of_pos B (by norm_num : (0 : ℤ) < 3)
          have hrem : B % 3 = 0 := by
            have hcases : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 := by omega
            rcases hcases with h | h | h <;> simp [h] at hmod
            exact h
          exact Int.dvd_of_emod_eq_zero hrem
        rcases hB3 with ⟨B₁, rfl⟩
        have hEq2 : A₁ ^ 2 = 6 * B₁ ^ 2 := by
          have h3 : 3 * (A₁ ^ 2) = 18 * (B₁ ^ 2) := by linear_combination hEq1
          omega
        have hmul_abs : (3 * A₁).natAbs = 3 * A₁.natAbs := Int.natAbs_mul 3 A₁
        have hpos_abs : 0 < (3 * A₁).natAbs := Int.natAbs_pos.mpr hA0
        have hA1_0 := (ih A₁.natAbs (by omega) A₁ B₁ (le_refl _) hEq2).1
        exact hA0 (by simp [hA1_0])

lemma norm_ne_zero {x : QSqrt6} (hx : x ≠ 0) : x.re ^ 2 - 6 * x.im ^ 2 ≠ 0 := by
  intro hnorm
  apply hx
  have ha_den : (x.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.re.den_nz
  have hb_den : (x.im.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.im.den_nz
  have ha_eq : x.re * (x.re.den : ℚ) = (x.re.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den x.re]
    exact div_mul_cancel₀ _ ha_den
  have hb_eq : x.im * (x.im.den : ℚ) = (x.im.num : ℚ) := by
    conv_lhs => arg 1; rw [← Rat.num_div_den x.im]
    exact div_mul_cancel₀ _ hb_den
  let A : ℤ := x.re.num * (x.im.den : ℤ)
  let B : ℤ := x.im.num * (x.re.den : ℤ)
  have hAQ : (A : ℚ) = x.re * (x.re.den : ℚ) * (x.im.den : ℚ) := by
    dsimp [A]; push_cast; rw [ha_eq]
  have hBQ : (B : ℚ) = x.im * (x.im.den : ℚ) * (x.re.den : ℚ) := by
    dsimp [B]; push_cast; rw [hb_eq]
  have hABQ : (A : ℚ) ^ 2 = 6 * (B : ℚ) ^ 2 := by
    rw [hAQ, hBQ]
    linear_combination ((x.re.den : ℚ) ^ 2 * (x.im.den : ℚ) ^ 2) * hnorm
  have hABZ : A ^ 2 = 6 * B ^ 2 := by exact_mod_cast hABQ
  obtain ⟨hA0, hB0⟩ := int_sq_eq_six_mul_sq A.natAbs A B (le_refl _) hABZ
  have hre0 : x.re = 0 := by
    have : x.re * (x.re.den : ℚ) * (x.im.den : ℚ) = 0 := by rw [← hAQ, hA0]; simp
    rcases mul_eq_zero.mp this with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_right ha_den
    · exact absurd h2 hb_den
  have him0 : x.im = 0 := by
    have : x.im * (x.im.den : ℚ) * (x.re.den : ℚ) = 0 := by rw [← hBQ, hB0]; simp
    rcases mul_eq_zero.mp this with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_right hb_den
    · exact absurd h2 ha_den
  exact QSqrt6.ext hre0 him0

instance : Inv QSqrt6 :=
  ⟨fun x =>
    let d := x.re ^ 2 - 6 * x.im ^ 2
    ⟨x.re / d, -x.im / d⟩⟩

instance : Div QSqrt6 := ⟨fun x y => x * y⁻¹⟩

instance : Field QSqrt6 where
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  zpow n a := zpowRec npowRec n a
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  exists_pair_ne := ⟨0, 1, by decide⟩
  nnratCast q := ⟨(q : ℚ), 0⟩
  ratCast q := ⟨q, 0⟩
  mul_inv_cancel a ha := by
    have hd : a.re ^ 2 - 6 * a.im ^ 2 ≠ 0 := norm_ne_zero ha
    ext
    · show a.re * (a.re / (a.re ^ 2 - 6 * a.im ^ 2)) + 6 * a.im * (-a.im / (a.re ^ 2 - 6 * a.im ^ 2)) = 1
      field_simp [hd]
      ring
    · show a.re * (-a.im / (a.re ^ 2 - 6 * a.im ^ 2)) + a.im * (a.re / (a.re ^ 2 - 6 * a.im ^ 2)) = 0
      field_simp [hd]
      ring
  inv_zero := QSqrt6.ext (by show (0 : ℚ) / (0 ^ 2 - 6 * 0 ^ 2) = 0; norm_num) (by show -(0 : ℚ) / (0 ^ 2 - 6 * 0 ^ 2) = 0; norm_num)
  nnratCast_def q := by
    have hden : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    ext
    · show (q : ℚ) = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2)) + 6 * 0 * (-0 / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2))
      have hq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := by
        conv_lhs => rw [← NNRat.num_div_den q]
        push_cast
        rfl
      rw [hq]
      field_simp [hden]
      ring
    · show (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2)) + 0 * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2))
      norm_num
  nnqsmul q a := (q : QSqrt6) * a
  nnqsmul_def _ _ := rfl
  ratCast_def q := by
    have hden : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    ext
    · show q = (q.num : ℚ) * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2)) + 6 * 0 * (-0 / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2))
      conv_lhs => rw [← Rat.num_div_den q]
      field_simp [hden]
      ring
    · show (0 : ℚ) = (q.num : ℚ) * (-0 / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2)) + 0 * ((q.den : ℚ) / ((q.den : ℚ) ^ 2 - 6 * 0 ^ 2))
      norm_num
  qsmul q a := (q : QSqrt6) * a
  qsmul_def _ _ := rfl

instance : CharZero QSqrt6 :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg QSqrt6.re h)⟩

end QSqrt6

/-! ## 2. Explicit `ℚ(√6)` Witness Data and Algebraic Identities -/

/-- The `ℚ`-fixing Galois conjugation `a + b√6 ↦ a - b√6` on `QSqrt6`. -/
def qSqrt6Conj : QSqrt6 ≃+* QSqrt6 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := QSqrt6.ext rfl (neg_neg x.im)
  right_inv x := QSqrt6.ext rfl (neg_neg x.im)
  map_mul' x y := QSqrt6.ext (by show x.re * y.re + 6 * x.im * y.im = x.re * y.re + 6 * (-x.im) * (-y.im); ring) (by show -(x.re * y.im + x.im * y.re) = x.re * (-y.im) + (-x.im) * y.re; ring)
  map_add' x y := QSqrt6.ext rfl (by show -(x.im + y.im) = -x.im + -y.im; ring)

/-- Totally positive CM Weil parameter `u = 1 / 12 ∈ ℚ ⊂ ℚ(√6)`. -/
def qSqrt6ParamU : QSqrt6 := ⟨1 / 12, 0⟩

/-- Explicit `qSqrt6Conj`-Hermitian `5 × 5` polynomial derivative matrix over `ℚ(√6)` with
`e₀₀ = 1`, `e₂₀ = e₀₂ = -2`, `e₄₀ = e₀₄ = 13/2`, `e₃₁ = -(13/24)√6`, `e₁₃ = (13/24)√6`, and
`e₄₂ = e₂₄ = -169/360`. -/
def qSqrt6WitnessEntry : Entry QSqrt6 :=
  !![ ⟨1, 0⟩,       ⟨0, 0⟩,          ⟨-2, 0⟩,         ⟨0, 0⟩,         ⟨13 / 2, 0⟩
    ; ⟨0, 0⟩,       ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨0, 13 / 24⟩,   ⟨0, 0⟩
    ; ⟨-2, 0⟩,      ⟨0, 0⟩,          ⟨0, 0⟩,          ⟨0, 0⟩,         ⟨-169 / 360, 0⟩
    ; ⟨0, 0⟩,       ⟨0, -13 / 24⟩,   ⟨0, 0⟩,          ⟨0, 0⟩,         ⟨0, 0⟩
    ; ⟨13 / 2, 0⟩,  ⟨0, 0⟩,          ⟨-169 / 360, 0⟩, ⟨0, 0⟩,         ⟨0, 0⟩ ]

/-- Explicit degree-`k` (`0 ≤ k ≤ 6`) Chern table in `TwoPlaceCoh QSqrt6` for `qSqrt6WitnessEntry`
at `u = v = 1 / 12`. -/
def qSqrt6TwoPlaceC : ℕ → TwoPlaceCoh QSqrt6
  | 0 => twoPlaceUnit
  | 1 => fun _ _ => 0
  | 2 => fun i j =>
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then ⟨1, 0⟩
      else if (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) then ⟨-1, 0⟩
      else 0
  | 3 => fun _ _ => 0
  | 4 => fun i j =>
      if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then ⟨-13 / 12, 0⟩
      else if i = 1 ∧ j = 3 then ⟨0, -13 / 24⟩
      else if i = 3 ∧ j = 1 then ⟨0, 13 / 24⟩
      else if (i = 2 ∧ j = 2) ∨ (i = 5 ∧ j = 5) then ⟨1, 0⟩
      else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then ⟨-1, 0⟩
      else 0
  | 5 => fun _ _ => 0
  | 6 => fun i j =>
      if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then ⟨13 / 144, 0⟩
      else if (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) then ⟨13 / 12, 0⟩
      else 0
  | _ + 7 => fun _ _ => 0

/-- Embedded Chern series `c : ℕ → DolbeaultCohomology QSqrt6 8` of the `ℚ(√6)` witness. -/
noncomputable def qSqrt6ChernSeries : ℕ → DolbeaultCohomology QSqrt6 8 :=
  fun k => twoPlaceEmbed qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) (qSqrt6TwoPlaceC k)

end TruthMines.QuarticCMHochschildRank
