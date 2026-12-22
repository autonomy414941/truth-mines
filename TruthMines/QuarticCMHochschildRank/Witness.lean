module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import TruthMines.QuarticCMHochschildRank.TwoPlaceBridge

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

@[simp] lemma zero_re : (0 : QSqrt6).re = 0 := rfl
@[simp] lemma zero_im : (0 : QSqrt6).im = 0 := rfl
@[simp] lemma one_re : (1 : QSqrt6).re = 1 := rfl
@[simp] lemma one_im : (1 : QSqrt6).im = 0 := rfl
@[simp] lemma add_re (x y : QSqrt6) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QSqrt6) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QSqrt6) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QSqrt6) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QSqrt6) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QSqrt6) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QSqrt6) : (x * y).re = x.re * y.re + 6 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QSqrt6) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QSqrt6).re = (n : ℚ) := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QSqrt6).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QSqrt6).re = (z : ℚ) := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QSqrt6).im = 0 := rfl
@[simp] lemma nnratCast_re (q : ℚ≥0) : (q : QSqrt6).re = (q : ℚ) := rfl
@[simp] lemma nnratCast_im (q : ℚ≥0) : (q : QSqrt6).im = 0 := rfl
@[simp] lemma ratCast_re (q : ℚ) : (q : QSqrt6).re = q := rfl
@[simp] lemma ratCast_im (q : ℚ) : (q : QSqrt6).im = 0 := rfl

instance : CommRing QSqrt6 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  npow n a := npowRec n a
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  natCast n := ⟨(n : ℚ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  intCast z := ⟨(z : ℚ), 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]
  mul_comm a b := by ext <;> simp <;> ring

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
  ext <;> simp [hre0, him0]

instance : Inv QSqrt6 :=
  ⟨fun x =>
    let d := x.re ^ 2 - 6 * x.im ^ 2
    ⟨x.re / d, -x.im / d⟩⟩

instance : Div QSqrt6 := ⟨fun x y => x * y⁻¹⟩

@[simp] lemma inv_re (x : QSqrt6) :
    (x⁻¹).re = x.re / (x.re ^ 2 - 6 * x.im ^ 2) := rfl

@[simp] lemma inv_im (x : QSqrt6) :
    (x⁻¹).im = -x.im / (x.re ^ 2 - 6 * x.im ^ 2) := rfl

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
    · simp only [mul_re, inv_re, inv_im, one_re]
      field_simp [hd]
      ring
    · simp only [mul_im, inv_re, inv_im, one_im]
      field_simp [hd]
      ring
  inv_zero := by ext <;> simp
  nnratCast_def q := by
    have hden : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    ext
    · change (q : ℚ) = ((⟨(q.num : ℚ), 0⟩ : QSqrt6) * (⟨(q.den : ℚ), 0⟩ : QSqrt6)⁻¹).re
      simp only [mul_re, inv_re, inv_im]
      have hq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := by
        conv_lhs => rw [← NNRat.num_div_den q]
        push_cast
        rfl
      rw [hq]
      field_simp [hden]
      ring
    · change (0 : ℚ) = ((⟨(q.num : ℚ), 0⟩ : QSqrt6) * (⟨(q.den : ℚ), 0⟩ : QSqrt6)⁻¹).im
      simp
  nnqsmul q a := (q : QSqrt6) * a
  nnqsmul_def _ _ := rfl
  ratCast_def q := by
    have hden : ((q.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    ext
    · change q = ((⟨(q.num : ℚ), 0⟩ : QSqrt6) * (⟨(q.den : ℚ), 0⟩ : QSqrt6)⁻¹).re
      simp only [mul_re, inv_re, inv_im]
      conv_lhs => rw [← Rat.num_div_den q]
      field_simp [hden]
      ring
    · change (0 : ℚ) = ((⟨(q.num : ℚ), 0⟩ : QSqrt6) * (⟨(q.den : ℚ), 0⟩ : QSqrt6)⁻¹).im
      simp
  qsmul q a := (q : QSqrt6) * a
  qsmul_def _ _ := rfl

instance : CharZero QSqrt6 :=
  ⟨fun _ _ h => Nat.cast_injective (congrArg QSqrt6.re h)⟩

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QSqrt6).re = (OfNat.ofNat n : ℚ) := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : QSqrt6).im = 0 := rfl
@[simp] lemma div_re (x y : QSqrt6) : (x / y).re = (x * y⁻¹).re := rfl
@[simp] lemma div_im (x y : QSqrt6) : (x / y).im = (x * y⁻¹).im := rfl

end QSqrt6

/-! ## 2. Explicit `ℚ(√6)` Witness Data and Algebraic Identities -/

/-- The `ℚ`-fixing Galois conjugation `a + b√6 ↦ a - b√6` on `QSqrt6`. -/
def qSqrt6Conj : QSqrt6 ≃+* QSqrt6 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by ext <;> (simp; try ring)
  map_add' x y := by ext <;> (simp; try ring)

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

lemma qSqrt6Conj_inv (x : QSqrt6) : qSqrt6Conj (qSqrt6Conj x) = x := by
  ext <;> simp [qSqrt6Conj]

lemma qSqrt6Conj_fix (x : QSqrt6) (hx : qSqrt6Conj x = x) : ∃ t : ℚ, (t : QSqrt6) = x := by
  refine ⟨x.re, ?_⟩
  have him : -x.im = x.im := congrArg QSqrt6.im hx
  have him0 : x.im = 0 := by linarith
  ext <;> simp [him0]

lemma qSqrt6ParamU_nonsq (x : QSqrt6) : x ^ 2 + qSqrt6ParamU ≠ 0 := by
  intro h
  have hre : (x ^ 2 + qSqrt6ParamU).re = 0 := by rw [h]; rfl
  rw [sq] at hre
  dsimp [qSqrt6ParamU] at hre
  have hpos : (0 : ℚ) < x.re * x.re + 6 * x.im * x.im + 1 / 12 := by
    have h1 : 0 ≤ x.re * x.re := mul_self_nonneg x.re
    have h2 : 0 ≤ x.im * x.im := mul_self_nonneg x.im
    linarith
  linarith

lemma qSqrt6WitnessEntry_herm (i j : Fin 5) :
    qSqrt6Conj (qSqrt6WitnessEntry i j) = qSqrt6WitnessEntry j i := by
  fin_cases i <;> fin_cases j <;> (ext <;> dsimp [qSqrt6Conj, qSqrt6WitnessEntry] <;> norm_num)

lemma qSqrt6WitnessEntry_zero_zero : qSqrt6WitnessEntry 0 0 = 1 := rfl

private def qSqrt6NewtonRHS (t : ℕ) : TwoPlaceCoh QSqrt6 :=
  ∑ i ∈ Finset.range (t + 1),
    ((-1 : QSqrt6) ^ i * ((i + 1).factorial : QSqrt6)) •
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (twoPlaceCh qSqrt6WitnessEntry (i + 1)) (qSqrt6TwoPlaceC (t - i))

private lemma qSqrt6_newton_0 : ((1 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 1 = qSqrt6NewtonRHS 0 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; rw [Finset.sum_singleton]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC,
      twoPlaceUnit, qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_1 : ((2 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 2 = qSqrt6NewtonRHS 1 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_newton_2 : ((3 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 3 = qSqrt6NewtonRHS 2 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_3 : ((4 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 4 = qSqrt6NewtonRHS 3 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_newton_4 : ((5 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 5 = qSqrt6NewtonRHS 4 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> simp

private lemma qSqrt6_newton_5 : ((6 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC 6 = qSqrt6NewtonRHS 5 := by
  funext a b; fin_cases a <;> fin_cases b <;>
  · dsimp [qSqrt6NewtonRHS]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp [twoPlaceCupFast, placeConvolve, twoPlaceCh, qSqrt6TwoPlaceC, twoPlaceUnit,
      qSqrt6ParamU, qSqrt6Conj, qSqrt6WitnessEntry, Nat.factorial]
    ext <;> first | (simp; done) | (simp; norm_num)

private lemma qSqrt6_twoPlace_newton_step (k : Fin 6) :
    ((k.val + 1 : ℕ) : QSqrt6) • qSqrt6TwoPlaceC (k.val + 1) = qSqrt6NewtonRHS k.val := by
  fin_cases k
  · exact qSqrt6_newton_0
  · exact qSqrt6_newton_1
  · exact qSqrt6_newton_2
  · exact qSqrt6_newton_3
  · exact qSqrt6_newton_4
  · exact qSqrt6_newton_5

theorem qSqrt6ChernSeries_isChern :
    IsChernSeriesThrough QSqrt6 6
      (quarticCMCharDeg qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry)
      qSqrt6ChernSeries := by
  refine ⟨by dsimp [qSqrt6ChernSeries, qSqrt6TwoPlaceC]; exact twoPlaceEmbed_unit _ _, ?_⟩
  intro k hk1 hk6
  let k' : Fin 6 := ⟨k - 1, by omega⟩
  have hk_eq : k = k'.val + 1 := by dsimp [k']; omega
  rw [hk_eq]
  have hstep := congrArg (twoPlaceEmbed qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU))
    (qSqrt6_twoPlace_newton_step k')
  dsimp [qSqrt6NewtonRHS] at hstep
  rw [LinearMap.map_smul, map_sum] at hstep
  dsimp [qSqrt6ChernSeries]
  rw [hstep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, ← twoPlaceCup_eq_fast, twoPlaceEmbed_cup, twoPlaceEmbed_ch]

private lemma qSqrt6_twoPlace_minors :
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 3) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 4) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 4) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 5) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 5) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 2) (qSqrt6TwoPlaceC 6) ∧
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 4) (qSqrt6TwoPlaceC 4) =
    twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
      (qSqrt6TwoPlaceC 3) (qSqrt6TwoPlaceC 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · funext a b
    fin_cases a <;> fin_cases b <;>
      dsimp [twoPlaceCupFast, placeConvolve, qSqrt6TwoPlaceC, qSqrt6ParamU, qSqrt6Conj] <;>
      (apply QSqrt6.ext <;> (simp only [QSqrt6.zero_re, QSqrt6.zero_im, QSqrt6.add_re,
        QSqrt6.add_im, QSqrt6.mul_re, QSqrt6.mul_im]; ring))

theorem qSqrt6ChernSeries_minors :
    HasChernMinor qSqrt6ChernSeries 3 3 ∧
    HasChernMinor qSqrt6ChernSeries 3 4 ∧
    HasChernMinor qSqrt6ChernSeries 3 5 ∧
    HasChernMinor qSqrt6ChernSeries 4 4 := by
  rcases qSqrt6_twoPlace_minors with ⟨h33, h34, h35, h44⟩
  have liftMinor : ∀ i j : ℕ,
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (qSqrt6TwoPlaceC i) (qSqrt6TwoPlaceC j) =
      twoPlaceCupFast qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU)
        (qSqrt6TwoPlaceC (i - 1)) (qSqrt6TwoPlaceC (j + 1)) →
      HasChernMinor qSqrt6ChernSeries i j := by
    intro i j hEq
    dsimp [HasChernMinor, qSqrt6ChernSeries]
    rw [← twoPlaceEmbed_cup, ← twoPlaceEmbed_cup, twoPlaceCup_eq_fast, twoPlaceCup_eq_fast, hEq]
  exact ⟨liftMinor 3 3 h33, liftMinor 3 4 h34, liftMinor 3 5 h35, liftMinor 4 4 h44⟩

theorem qSqrt6_witness_contractionNumber_eq_112 :
    contractionNumber qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry = 112 := by
  apply maximal_of_full qSqrt6Conj qSqrt6ParamU qSqrt6WitnessEntry qSqrt6WitnessEntry_herm
  · refine ⟨0, 2, ?_⟩
    intro h
    have him := congrArg QSqrt6.im h
    dsimp [qSqrt6WitnessEntry] at him
    norm_num at him
  · change (hankel qSqrt6WitnessEntry).rank = Fintype.card (Fin 2)
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
    intro y
    refine ⟨fun j =>
      if j = ((0 : Fin 3), (0 : Fin 5)) then ⟨-1 / 2, 0⟩ * y 1
      else if j = ((1 : Fin 3), (0 : Fin 5)) then ⟨-1 / 2, 0⟩ * y 0
      else 0, ?_⟩
    funext i
    dsimp [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_add ((0 : Fin 3), (0 : Fin 5)) ((1 : Fin 3), (0 : Fin 5))]
    · fin_cases i <;>
      · dsimp [hankel, qSqrt6WitnessEntry]
        ext <;> (simp; ring)
    · decide
    · intro x _ hne
      rw [ite_eq_right hne.1, ite_eq_right hne.2, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry).rank = Fintype.card (Fin 4)
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card]
    intro y
    let v0 : QSqrt6 := ⟨-2 / 3, 0⟩ * y 1 + ⟨1 / 3, 0⟩ * y 3
    let v1 : QSqrt6 := ⟨-8 / 15, 0⟩ * y 0 + ⟨-2 / 15, 0⟩ * y 2
    let v3 : QSqrt6 := ⟨1 / 3, 0⟩ * y 1 + ⟨-2 / 3, 0⟩ * y 3
    let v4 : QSqrt6 := ⟨2 / 15, 0⟩ * y 0 + ⟨8 / 15, 0⟩ * y 2
    let wVec : BlockCol → QSqrt6 := fun j => match j with
      | .inl 0 => v0
      | .inl 1 => v1
      | .inl 3 => v3
      | .inl 4 => v4
      | _ => 0
    refine ⟨wVec, ?_⟩
    funext i
    change ∑ j : BlockCol, kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i j * wVec j = y i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hzero1 : (∑ x : MixedCol,
        kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i (.inr (.inl x)) * wVec (.inr (.inl x))) = 0 := by
      simp [wVec]
    have hzero2 : (∑ x : MixedCol,
        kernelMatrix qSqrt6ParamU qSqrt6WitnessEntry i (.inr (.inr x)) * wVec (.inr (.inr x))) = 0 := by
      simp [wVec]
    rw [hzero1, hzero2, add_zero, add_zero]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    fin_cases i <;>
    · dsimp [kernelMatrix, kernelBase, qSqrt6ParamU, qSqrt6WitnessEntry, wVec, v0, v1, v3, v4]
      ext <;> (simp; ring)

/-- Full concrete `ℚ(√6)` algebraic witness theorem once the weight-space bridge equality
`hochschildContractionRank2 = contractionNumber` is supplied. -/
theorem qSqrt6_quartic_cm_lci_rank_112_witness_of_bridge
    (hbridge :
      hochschildContractionRank2
        (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) =
      contractionNumber qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) :
    (∀ x : QSqrt6, qSqrt6Conj (qSqrt6Conj x) = x) ∧
    (∀ x : QSqrt6, qSqrt6Conj x = x → ∃ t : ℚ, (t : QSqrt6) = x) ∧
    (∀ x : QSqrt6, x ^ 2 + qSqrt6ParamU ≠ 0) ∧
    (∀ i j : Fin 5, qSqrt6Conj (qSqrt6WitnessEntry i j) = qSqrt6WitnessEntry j i) ∧
    qSqrt6WitnessEntry 0 0 = 1 ∧
    IsChernSeriesThrough QSqrt6 6
      (quarticCMCharDeg qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry)
      qSqrt6ChernSeries ∧
    HasChernMinor qSqrt6ChernSeries 3 3 ∧
    HasChernMinor qSqrt6ChernSeries 3 4 ∧
    HasChernMinor qSqrt6ChernSeries 3 5 ∧
    HasChernMinor qSqrt6ChernSeries 4 4 ∧
    hochschildContractionRank2
      (quarticCMCharacter qSqrt6ParamU (qSqrt6Conj qSqrt6ParamU) qSqrt6WitnessEntry) = 112 := by
  rcases qSqrt6ChernSeries_minors with ⟨h33, h34, h35, h44⟩
  refine ⟨qSqrt6Conj_inv, qSqrt6Conj_fix, qSqrt6ParamU_nonsq, qSqrt6WitnessEntry_herm,
    qSqrt6WitnessEntry_zero_zero, qSqrt6ChernSeries_isChern, h33, h34, h35, h44, ?_⟩
  rw [hbridge, qSqrt6_witness_contractionNumber_eq_112]

end TruthMines.QuarticCMHochschildRank
