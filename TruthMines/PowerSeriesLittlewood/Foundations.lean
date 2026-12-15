/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Formal Power Series Continued Fractions and Diophantine Foundations

This module sets up the exact function-field Diophantine approximation model on
`k((X⁻¹))` following Boris Adamczewski and Yann Bugeaud, *On the Littlewood
conjecture in fields of power series*, in *Probability and Number Theory — Kanazawa 2005*, Adv. Stud. Pure Math. **49** (2007),
1–20 (`doi:10.2969/aspm/04910001`, `arXiv:math/0511680`).

Under the uniformizer identification `T = X⁻¹`, `LaurentSeries k = HahnSeries ℤ k`
models `k((X⁻¹))`:
* `polyToLaurent : Polynomial k →+* LaurentSeries k` embeds `k[X]` via
  `X ↦ T⁻¹ = HahnSeries.single (-1) 1`, so a nonzero polynomial `P` of degree `d`
  has valuation order `-d` and norm `laurentNorm (polyToLaurent P) = 2 ^ d`.
* `laurentNorm F = 2 ^ (-F.order)` (and `0` at `0`) is the non-Archimedean
  ultrametric absolute value `|F|` on `k((X⁻¹))`.
* `intPartPoly F : Polynomial k` and `fracPart F : LaurentSeries k` give the
  canonical decomposition `F = polyToLaurent (intPartPoly F) + fracPart F`, and
  `distToPoly F = ⨅ P : Polynomial k, laurentNorm (F - polyToLaurent P)` equals
  `laurentNorm (fracPart F)`.
* Polynomial continuants `polyWordMat`, infinite continued-fraction evaluation
  `evalPolyCF`, and Gauss continued-fraction extraction `gaussQuot` provide
  exact degree additivity and badly approximable (`Bad`) bounds.
-/

noncomputable section

open scoped Classical Polynomial Matrix

namespace TruthMines.PowerSeriesLittlewood

section EmbeddingAndNorm

variable {k : Type*} [Field k]

/-- The uniformizer `X = T⁻¹` inside `k((T)) = k((X⁻¹))`. -/
def invUniformizer (k : Type*) [Field k] : LaurentSeries k :=
  HahnSeries.single (-1 : ℤ) (1 : k)

/-- Canonical ring embedding `k[X] →+* k((X⁻¹))` sending `X ↦ T⁻¹`. -/
def polyToLaurent : Polynomial k →+* LaurentSeries k :=
  Polynomial.eval₂RingHom HahnSeries.C (invUniformizer k)

lemma invUniformizer_pow (m : ℕ) :
    (invUniformizer k) ^ m = HahnSeries.single (-(m : ℤ)) (1 : k) := by
  induction m with
  | zero =>
    simp [invUniformizer]
  | succ m ih =>
    rw [pow_succ, ih, invUniformizer, HahnSeries.single_mul_single]
    have hidx : -(m : ℤ) + (-1 : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, mul_one]

lemma polyToLaurent_monomial (m : ℕ) (a : k) :
    polyToLaurent (Polynomial.monomial m a) = HahnSeries.single (-(m : ℤ)) a := by
  change Polynomial.eval₂ HahnSeries.C (invUniformizer k) (Polynomial.monomial m a) = _
  rw [Polynomial.eval₂_monomial, invUniformizer_pow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

lemma coeff_polyToLaurent (P : Polynomial k) (n : ℤ) :
    (polyToLaurent P).coeff n = if n ≤ 0 then P.coeff (-n).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, hp, hq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial m a =>
    rw [polyToLaurent_monomial]
    by_cases hn : n = -(m : ℤ)
    · subst hn
      have hle : -(m : ℤ) ≤ 0 := by omega
      simp [hle]
    · simp only [HahnSeries.coeff_single_of_ne hn]
      split_ifs with hle
      · have hne : (-n).toNat ≠ m := by omega
        symm
        exact Polynomial.coeff_monomial_of_ne a hne
      · rfl

lemma polyToLaurent_injective : Function.Injective (polyToLaurent (k := k)) := by
  intro P Q hPQ
  ext m
  have h := congr_arg (fun F : LaurentSeries k => F.coeff (-(m : ℤ))) hPQ
  simpa [coeff_polyToLaurent] using h

@[simp]
lemma polyToLaurent_eq_zero_iff (P : Polynomial k) :
    polyToLaurent P = 0 ↔ P = 0 :=
  ⟨fun h => polyToLaurent_injective (by simpa using h), fun h => by simp [h]⟩

lemma order_polyToLaurent {P : Polynomial k} (hP : P ≠ 0) :
    (polyToLaurent P).order = -(P.natDegree : ℤ) := by
  have hne : polyToLaurent P ≠ 0 := (polyToLaurent_eq_zero_iff P).not.mpr hP
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [coeff_polyToLaurent]
    have hle : -(P.natDegree : ℤ) ≤ 0 := by omega
    simp only [hle, ↓reduceIte, neg_neg, Int.toNat_natCast]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  · rw [HahnSeries.le_order_iff_forall hne]
    intro j hj
    rw [coeff_polyToLaurent]
    have hle : j ≤ 0 := by omega
    simp only [hle, ↓reduceIte]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

/-- Non-Archimedean degree norm `|F| = 2 ^ (-F.order)` on `k((X⁻¹))`
(Adamczewski–Bugeaud 2007, §1). -/
def laurentNorm (F : LaurentSeries k) : ℝ :=
  if F = 0 then 0 else (2 : ℝ) ^ (-F.order)

@[simp]
lemma laurentNorm_zero : laurentNorm (0 : LaurentSeries k) = 0 := by
  simp [laurentNorm]

lemma laurentNorm_of_ne_zero {F : LaurentSeries k} (hF : F ≠ 0) :
    laurentNorm F = (2 : ℝ) ^ (-F.order) := by
  simp [laurentNorm, hF]

lemma laurentNorm_pos_of_ne_zero {F : LaurentSeries k} (hF : F ≠ 0) :
    0 < laurentNorm F := by
  rw [laurentNorm_of_ne_zero hF]
  positivity

lemma laurentNorm_nonneg (F : LaurentSeries k) : 0 ≤ laurentNorm F := by
  by_cases hF : F = 0
  · simp [hF]
  · exact (laurentNorm_pos_of_ne_zero hF).le

@[simp]
lemma laurentNorm_eq_zero_iff (F : LaurentSeries k) :
    laurentNorm F = 0 ↔ F = 0 := by
  by_cases hF : F = 0
  · simp [hF]
  · simp [hF, (laurentNorm_pos_of_ne_zero hF).ne']

@[simp]
lemma laurentNorm_one : laurentNorm (1 : LaurentSeries k) = 1 := by
  have h1 : (1 : LaurentSeries k) ≠ 0 := one_ne_zero
  simp [laurentNorm, h1]

@[simp]
lemma laurentNorm_neg (F : LaurentSeries k) : laurentNorm (-F) = laurentNorm F := by
  by_cases hF : F = 0
  · simp [hF]
  · have hneg : -F ≠ 0 := neg_ne_zero.mpr hF
    simp [laurentNorm, hF, hneg, HahnSeries.order_neg]

lemma laurentNorm_mul (F G : LaurentSeries k) :
    laurentNorm (F * G) = laurentNorm F * laurentNorm G := by
  by_cases hF : F = 0
  · simp [hF]
  by_cases hG : G = 0
  · simp [hG]
  have hFG : F * G ≠ 0 := mul_ne_zero hF hG
  rw [laurentNorm_of_ne_zero hFG, laurentNorm_of_ne_zero hF, laurentNorm_of_ne_zero hG,
    HahnSeries.order_mul hF hG, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

lemma laurentNorm_inv (F : LaurentSeries k) :
    laurentNorm F⁻¹ = (laurentNorm F)⁻¹ := by
  by_cases hF : F = 0
  · simp [hF]
  · have hmul : laurentNorm (F * F⁻¹) = laurentNorm F * laurentNorm F⁻¹ := laurentNorm_mul F F⁻¹
    rw [mul_inv_cancel₀ hF, laurentNorm_one] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm

lemma laurentNorm_div (F G : LaurentSeries k) :
    laurentNorm (F / G) = laurentNorm F / laurentNorm G := by
  rw [div_eq_mul_inv, laurentNorm_mul, laurentNorm_inv, div_eq_mul_inv]

lemma laurentNorm_add_le (F G : LaurentSeries k) :
    laurentNorm (F + G) ≤ max (laurentNorm F) (laurentNorm G) := by
  by_cases hFG : F + G = 0
  · simp [hFG, laurentNorm_nonneg]
  by_cases hF : F = 0
  · simp [hF]
  by_cases hG : G = 0
  · simp [hG]
  rw [laurentNorm_of_ne_zero hFG, laurentNorm_of_ne_zero hF, laurentNorm_of_ne_zero hG]
  have hord : min F.order G.order ≤ (F + G).order := HahnSeries.min_order_le_order_add hFG
  rcases min_cases F.order G.order with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · apply le_max_of_le_left
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  · apply le_max_of_le_right
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega

lemma laurentNorm_sub_le (F G : LaurentSeries k) :
    laurentNorm (F - G) ≤ max (laurentNorm F) (laurentNorm G) := by
  simpa [sub_eq_add_neg] using laurentNorm_add_le F (-G)

lemma laurentNorm_add_eq_left {F G : LaurentSeries k} (h : laurentNorm G < laurentNorm F) :
    laurentNorm (F + G) = laurentNorm F := by
  have hFG_le : laurentNorm (F + G) ≤ laurentNorm F :=
    (laurentNorm_add_le F G).trans (max_eq_left h.le).le
  have hF_le : laurentNorm F ≤ max (laurentNorm (F + G)) (laurentNorm G) := by
    have hsplit : F = (F + G) - G := by ring
    calc laurentNorm F = laurentNorm ((F + G) - G) := by rw [← hsplit]
      _ ≤ max (laurentNorm (F + G)) (laurentNorm G) := laurentNorm_sub_le (F + G) G
  rcases max_cases (laurentNorm (F + G)) (laurentNorm G) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith

lemma laurentNorm_polyToLaurent {P : Polynomial k} (hP : P ≠ 0) :
    laurentNorm (polyToLaurent P) = (2 : ℝ) ^ P.natDegree := by
  have hne : polyToLaurent P ≠ 0 := (polyToLaurent_eq_zero_iff P).not.mpr hP
  rw [laurentNorm_of_ne_zero hne, order_polyToLaurent hP, neg_neg, zpow_natCast]

lemma laurentNorm_polyToLaurent_ge_one {P : Polynomial k} (hP : P ≠ 0) :
    (1 : ℝ) ≤ laurentNorm (polyToLaurent P) := by
  rw [laurentNorm_polyToLaurent hP]
  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

end EmbeddingAndNorm

section FractionalPartAndDiophantine

variable {k : Type*} [Field k]

/-- Polynomial part `⌊F⌋ ∈ k[X]` collecting the `X^m = T^{-m}` (`m ≥ 0`) coefficients of `F`. -/
def intPartPoly (F : LaurentSeries k) : Polynomial k :=
  ∑ m ∈ Finset.range ((-F.order).toNat + 1), Polynomial.monomial m (F.coeff (-(m : ℤ)))

/-- Fractional part `⟨F⟩ = F - ⌊F⌋ ∈ T k⟦T⟧ = X⁻¹ k⟦X⁻¹⟧`. -/
def fracPart (F : LaurentSeries k) : LaurentSeries k :=
  F - polyToLaurent (intPartPoly F)

lemma coeff_intPartPoly (F : LaurentSeries k) (m : ℕ) :
    (intPartPoly F).coeff m = F.coeff (-(m : ℤ)) := by
  rw [intPartPoly, Polynomial.finsetSum_coeff]
  by_cases hm : m < (-F.order).toNat + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      exact Polynomial.coeff_monomial_of_ne _ hbm.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      by_cases hF : F = 0
      · simp [hF]
      · apply HahnSeries.coeff_eq_zero_of_lt_order
        omega
    · intro b hb
      have hbm : m ≠ b := by
        have := Finset.mem_range.mp hb
        omega
      exact Polynomial.coeff_monomial_of_ne _ hbm

lemma coeff_polyToLaurent_intPartPoly (F : LaurentSeries k) (n : ℤ) :
    (polyToLaurent (intPartPoly F)).coeff n = if n ≤ 0 then F.coeff n else 0 := by
  rw [coeff_polyToLaurent]
  split_ifs with hn
  · rw [coeff_intPartPoly]
    congr 1
    omega
  · rfl

lemma coeff_fracPart (F : LaurentSeries k) (n : ℤ) :
    (fracPart F).coeff n = if 0 < n then F.coeff n else 0 := by
  rw [fracPart, HahnSeries.coeff_sub, coeff_polyToLaurent_intPartPoly]
  by_cases hn : 0 < n
  · have hnot : ¬ (n ≤ 0) := by omega
    simp [hn, hnot]
  · have hle : n ≤ 0 := by omega
    simp [hn, hle]

lemma order_fracPart_ge_one {F : LaurentSeries k} (h : fracPart F ≠ 0) :
    (1 : ℤ) ≤ (fracPart F).order := by
  rw [HahnSeries.le_order_iff_forall h]
  intro j hj
  rw [coeff_fracPart]
  have hnot : ¬ (0 < j) := by omega
  simp [hnot]

lemma laurentNorm_fracPart_le_half (F : LaurentSeries k) :
    laurentNorm (fracPart F) ≤ (1 : ℝ) / 2 := by
  by_cases h : fracPart F = 0
  · simp [h]
  · rw [laurentNorm_of_ne_zero h]
    have hord : (1 : ℤ) ≤ (fracPart F).order := order_fracPart_ge_one h
    calc (2 : ℝ) ^ (-(fracPart F).order)
        ≤ (2 : ℝ) ^ (-1 : ℤ) := by
          apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          omega
      _ = (1 : ℝ) / 2 := by norm_num

lemma laurentNorm_fracPart_lt_one (F : LaurentSeries k) :
    laurentNorm (fracPart F) < 1 :=
  lt_of_le_of_lt (laurentNorm_fracPart_le_half F) (by norm_num)

lemma intPartPoly_add_fracPart (F : LaurentSeries k) :
    polyToLaurent (intPartPoly F) + fracPart F = F := by
  simp [fracPart]

lemma intPartPoly_eq_of_norm_sub_lt_one {F : LaurentSeries k} {P : Polynomial k}
    (h : laurentNorm (F - polyToLaurent P) < 1) :
    intPartPoly F = P := by
  by_contra hne
  have hdiff : intPartPoly F - P ≠ 0 := sub_ne_zero.mpr hne
  have hge : (1 : ℝ) ≤ laurentNorm (polyToLaurent (intPartPoly F - P)) :=
    laurentNorm_polyToLaurent_ge_one hdiff
  have heq : polyToLaurent (intPartPoly F - P) = (F - polyToLaurent P) - fracPart F := by
    rw [fracPart, map_sub]
    ring
  have hlt : laurentNorm (polyToLaurent (intPartPoly F - P)) < 1 := by
    rw [heq]
    calc laurentNorm ((F - polyToLaurent P) - fracPart F)
        ≤ max (laurentNorm (F - polyToLaurent P)) (laurentNorm (fracPart F)) :=
          laurentNorm_sub_le _ _
      _ < 1 := max_lt h (laurentNorm_fracPart_lt_one F)
  linarith

lemma fracPart_polyToLaurent (P : Polynomial k) :
    fracPart (polyToLaurent P) = 0 := by
  have h0 : intPartPoly (polyToLaurent P) = P := by
    apply intPartPoly_eq_of_norm_sub_lt_one
    simp
  simp [fracPart, h0]

lemma fracPart_add_polyToLaurent (F : LaurentSeries k) (P : Polynomial k) :
    fracPart (F + polyToLaurent P) = fracPart F := by
  have hP : intPartPoly (F + polyToLaurent P) = intPartPoly F + P := by
    apply intPartPoly_eq_of_norm_sub_lt_one
    have heq : (F + polyToLaurent P) - polyToLaurent (intPartPoly F + P) = fracPart F := by
      rw [fracPart, map_add]
      ring
    rw [heq]
    exact laurentNorm_fracPart_lt_one F
  rw [fracPart, hP, map_add, fracPart]
  ring

lemma fracPart_eq_self_of_norm_lt_one {R : LaurentSeries k} (hR : laurentNorm R < 1) :
    fracPart R = R := by
  have h0 : intPartPoly R = 0 := by
    apply intPartPoly_eq_of_norm_sub_lt_one
    simpa using hR
  simp [fracPart, h0]

/-- Distance `‖F‖ = inf_{P ∈ k[X]} |F - P|` to the nearest polynomial in `k[X]`. -/
def distToPoly (F : LaurentSeries k) : ℝ :=
  ⨅ P : Polynomial k, laurentNorm (F - polyToLaurent P)

lemma laurentNorm_fracPart_le_sub_poly (F : LaurentSeries k) (P : Polynomial k) :
    laurentNorm (fracPart F) ≤ laurentNorm (F - polyToLaurent P) := by
  by_cases hP : P = intPartPoly F
  · subst hP
    rfl
  · have hdiff : intPartPoly F - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
    have hge : (1 : ℝ) ≤ laurentNorm (polyToLaurent (intPartPoly F - P)) :=
      laurentNorm_polyToLaurent_ge_one hdiff
    have hlt : laurentNorm (fracPart F) < laurentNorm (polyToLaurent (intPartPoly F - P)) :=
      lt_of_lt_of_le (laurentNorm_fracPart_lt_one F) hge
    have hsplit : F - polyToLaurent P = polyToLaurent (intPartPoly F - P) + fracPart F := by
      rw [fracPart, map_sub]
      ring
    rw [hsplit, laurentNorm_add_eq_left hlt]
    exact hlt.le

lemma distToPoly_eq_norm_fracPart (F : LaurentSeries k) :
    distToPoly F = laurentNorm (fracPart F) := by
  rw [distToPoly]
  apply le_antisymm
  · exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun P => laurentNorm_nonneg _⟩ (intPartPoly F)
  · exact le_ciInf fun P => laurentNorm_fracPart_le_sub_poly F P

lemma distToPoly_nonneg (F : LaurentSeries k) : 0 ≤ distToPoly F := by
  rw [distToPoly_eq_norm_fracPart]
  exact laurentNorm_nonneg _

lemma distToPoly_eq_norm_of_lt_one {R : LaurentSeries k} (hR : laurentNorm R < 1) :
    distToPoly R = laurentNorm R := by
  rw [distToPoly_eq_norm_fracPart, fracPart_eq_self_of_norm_lt_one hR]

@[simp]
lemma distToPoly_polyToLaurent (P : Polynomial k) : distToPoly (polyToLaurent P) = 0 := by
  rw [distToPoly_eq_norm_fracPart, fracPart_polyToLaurent, laurentNorm_zero]

lemma distToPoly_add_polyToLaurent (F : LaurentSeries k) (P : Polynomial k) :
    distToPoly (F + polyToLaurent P) = distToPoly F := by
  rw [distToPoly_eq_norm_fracPart, distToPoly_eq_norm_fracPart, fracPart_add_polyToLaurent]

@[simp]
lemma distToPoly_neg (F : LaurentSeries k) : distToPoly (-F) = distToPoly F := by
  have h1 : distToPoly (-F) ≤ distToPoly F := by
    rw [distToPoly_eq_norm_fracPart (-F), distToPoly_eq_norm_fracPart F]
    have hsub : -F - polyToLaurent (-intPartPoly F) = -fracPart F := by
      rw [fracPart, map_neg]
      ring
    calc laurentNorm (fracPart (-F))
        ≤ laurentNorm (-F - polyToLaurent (-intPartPoly F)) :=
          laurentNorm_fracPart_le_sub_poly (-F) (-intPartPoly F)
      _ = laurentNorm (-fracPart F) := by rw [hsub]
      _ = laurentNorm (fracPart F) := laurentNorm_neg _
  have h2 : distToPoly F ≤ distToPoly (-F) := by
    rw [distToPoly_eq_norm_fracPart F, distToPoly_eq_norm_fracPart (-F)]
    have hsub : F - polyToLaurent (-intPartPoly (-F)) = -fracPart (-F) := by
      rw [fracPart, map_neg]
      ring
    calc laurentNorm (fracPart F)
        ≤ laurentNorm (F - polyToLaurent (-intPartPoly (-F))) :=
          laurentNorm_fracPart_le_sub_poly F (-intPartPoly (-F))
      _ = laurentNorm (-fracPart (-F)) := by rw [hsub]
      _ = laurentNorm (fracPart (-F)) := laurentNorm_neg _
  exact le_antisymm h1 h2

lemma distToPoly_poly_mul_le (P : Polynomial k) (F : LaurentSeries k) :
    distToPoly (polyToLaurent P * F) ≤ laurentNorm (polyToLaurent P) * distToPoly F := by
  rw [distToPoly_eq_norm_fracPart (polyToLaurent P * F), distToPoly_eq_norm_fracPart F]
  have hsub : polyToLaurent P * F - polyToLaurent (P * intPartPoly F) =
      polyToLaurent P * fracPart F := by
    rw [fracPart, map_mul]
    ring
  calc laurentNorm (fracPart (polyToLaurent P * F))
      ≤ laurentNorm (polyToLaurent P * F - polyToLaurent (P * intPartPoly F)) :=
        laurentNorm_fracPart_le_sub_poly (polyToLaurent P * F) (P * intPartPoly F)
    _ = laurentNorm (polyToLaurent P * fracPart F) := by rw [hsub]
    _ = laurentNorm (polyToLaurent P) * laurentNorm (fracPart F) := laurentNorm_mul _ _

/-- Rationality over `k(X)` inside `k((X⁻¹))`. -/
def IsRationalSeries (Θ : LaurentSeries k) : Prop :=
  ∃ P Q : Polynomial k, Q ≠ 0 ∧ Θ = polyToLaurent P / polyToLaurent Q

/-- Irrationality over `k(X)` inside `k((X⁻¹))`. -/
def IsIrrationalSeries (Θ : LaurentSeries k) : Prop :=
  ¬ IsRationalSeries Θ

/-- The set `Bad` of badly approximable formal power series in `k((X⁻¹))`
(Adamczewski–Bugeaud 2007, §1): `inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ > 0`. -/
def IsBadlyApproxSeries (Θ : LaurentSeries k) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : Polynomial k, q ≠ 0 →
    c ≤ laurentNorm (polyToLaurent q) * distToPoly (polyToLaurent q * Θ)

lemma isIrrationalSeries_of_isBadlyApprox {Θ : LaurentSeries k}
    (hΘ : IsBadlyApproxSeries Θ) : IsIrrationalSeries Θ := by
  rcases hΘ with ⟨c, hc, hbound⟩
  rintro ⟨P, Q, hQ, rfl⟩
  have hQ0 : polyToLaurent Q ≠ 0 := (polyToLaurent_eq_zero_iff Q).not.mpr hQ
  have hmul : polyToLaurent Q * (polyToLaurent P / polyToLaurent Q) = polyToLaurent P :=
    mul_div_cancel₀ _ hQ0
  have hle := hbound Q hQ
  rw [hmul, distToPoly_polyToLaurent, mul_zero] at hle
  linarith

/-- Linear independence of `1, Θ, Φ` over `k[X]` (non-triviality condition in
Adamczewski–Bugeaud 2007, §1–2). -/
def ArePolyLinearlyIndependent (Θ Φ : LaurentSeries k) : Prop :=
  ∀ A B C : Polynomial k,
    polyToLaurent A * Θ + polyToLaurent B * Φ + polyToLaurent C = 0 →
      A = 0 ∧ B = 0 ∧ C = 0

/-- The function-field Littlewood conjecture property for a pair `(Θ, Φ)` in `k((X⁻¹))`:
`inf_{q ∈ k[X] \ {0}} |q| · ‖q Θ‖ · ‖q Φ‖ = 0`. -/
def SatisfiesLittlewoodSeries (Θ Φ : LaurentSeries k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q : Polynomial k, q ≠ 0 ∧
    laurentNorm (polyToLaurent q) *
      distToPoly (polyToLaurent q * Θ) *
      distToPoly (polyToLaurent q * Φ) < ε

/-- The quadratic Littlewood property of Adamczewski–Bugeaud (2007) Question 2 (eq. 2.2):
`liminf_{deg q → +∞} |q|² · ‖q Θ‖ · ‖q Φ‖ < +∞`. -/
def QuadraticLittlewoodSeriesBounded (Θ Φ : LaurentSeries k) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, ∃ q : Polynomial k, q ≠ 0 ∧ D ≤ q.natDegree ∧
    (laurentNorm (polyToLaurent q)) ^ 2 *
      distToPoly (polyToLaurent q * Θ) *
      distToPoly (polyToLaurent q * Φ) ≤ C

lemma nat_cast_le_two_pow (D : ℕ) : (D : ℝ) ≤ (2 : ℝ) ^ D := by
  induction D with
  | zero => norm_num
  | succ n ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
    linarith

lemma satisfiesLittlewoodSeries_of_quadraticBounded {Θ Φ : LaurentSeries k}
    (h : QuadraticLittlewoodSeriesBounded Θ Φ) :
    SatisfiesLittlewoodSeries Θ Φ := by
  rcases h with ⟨C, hC, hseq⟩
  intro ε hε
  obtain ⟨D, hD⟩ : ∃ D : ℕ, C / ε < (2 : ℝ) ^ D := by
    rcases exists_nat_gt (C / ε) with ⟨D, hD⟩
    exact ⟨D, lt_of_lt_of_le hD (nat_cast_le_two_pow D)⟩
  rcases hseq D with ⟨q, hq0, hdeg, hbound⟩
  refine ⟨q, hq0, ?_⟩
  have hnorm_ge : (2 : ℝ) ^ D ≤ laurentNorm (polyToLaurent q) := by
    rw [laurentNorm_polyToLaurent hq0]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg
  have hnorm_gt : C / ε < laurentNorm (polyToLaurent q) := lt_of_lt_of_le hD hnorm_ge
  have hnorm_pos : 0 < laurentNorm (polyToLaurent q) :=
    laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff q).not.mpr hq0)
  have hdiv : C / laurentNorm (polyToLaurent q) < ε := by
    rw [div_lt_iff₀ hnorm_pos]
    rw [div_lt_iff₀ hε] at hnorm_gt
    linarith
  have hprod_le :
      laurentNorm (polyToLaurent q) *
        distToPoly (polyToLaurent q * Θ) *
        distToPoly (polyToLaurent q * Φ) ≤ C / laurentNorm (polyToLaurent q) := by
    rw [le_div_iff₀ hnorm_pos]
    calc laurentNorm (polyToLaurent q) *
          distToPoly (polyToLaurent q * Θ) *
          distToPoly (polyToLaurent q * Φ) *
          laurentNorm (polyToLaurent q)
        = (laurentNorm (polyToLaurent q)) ^ 2 *
            distToPoly (polyToLaurent q * Θ) *
            distToPoly (polyToLaurent q * Φ) := by ring
      _ ≤ C := hbound
  exact lt_of_le_of_lt hprod_le hdiv

/-- Rational homography (`PGL₂(k(X))`) equivalence over `k[X]`:
`Φ₂ = (A Φ₁ + B) / (C Φ₁ + D)` with `A D - B C ≠ 0`. -/
def ArePolyHomographic (Φ₁ Φ₂ : LaurentSeries k) : Prop :=
  ∃ A B C D : Polynomial k,
    A * D - B * C ≠ 0 ∧
    polyToLaurent C * Φ₁ + polyToLaurent D ≠ 0 ∧
    Φ₂ = (polyToLaurent A * Φ₁ + polyToLaurent B) /
         (polyToLaurent C * Φ₁ + polyToLaurent D)

lemma arePolyHomographic_refl (Φ : LaurentSeries k) : ArePolyHomographic Φ Φ := by
  refine ⟨1, 0, 0, 1, ?_, ?_, ?_⟩ <;> simp

private lemma field_mobius_inv_den {L : Type*} [Field L] {a b c d x : L}
    (hden : c * x + d ≠ 0) :
    -c * ((a * x + b) / (c * x + d)) + a = (a * d - b * c) / (c * x + d) := by
  rw [eq_div_iff hden, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden]
  ring

private lemma field_mobius_inv_eq {L : Type*} [Field L] {a b c d x : L}
    (hden : c * x + d ≠ 0) (hdet : a * d - b * c ≠ 0) :
    x = (d * ((a * x + b) / (c * x + d)) + -b) / (-c * ((a * x + b) / (c * x + d)) + a) := by
  rw [field_mobius_inv_den hden]
  have hnum : d * ((a * x + b) / (c * x + d)) + -b = (x * (a * d - b * c)) / (c * x + d) := by
    rw [eq_div_iff hden, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [hnum, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ hdet]

private lemma field_mobius_comp_den {L : Type*} [Field L] {a₁ b₁ c₁ d₁ c₂ d₂ x : L}
    (hden₁ : c₁ * x + d₁ ≠ 0) :
    c₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + d₂ =
      ((c₂ * a₁ + d₂ * c₁) * x + (c₂ * b₁ + d₂ * d₁)) / (c₁ * x + d₁) := by
  rw [eq_div_iff hden₁, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hden₁]
  ring

private lemma field_mobius_comp_eq {L : Type*} [Field L] {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x : L}
    (hden₁ : c₁ * x + d₁ ≠ 0) :
    (a₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + b₂) /
      (c₂ * ((a₁ * x + b₁) / (c₁ * x + d₁)) + d₂) =
    ((a₂ * a₁ + b₂ * c₁) * x + (a₂ * b₁ + b₂ * d₁)) /
      ((c₂ * a₁ + d₂ * c₁) * x + (c₂ * b₁ + d₂ * d₁)) := by
  rw [field_mobius_comp_den hden₁, field_mobius_comp_den hden₁, div_div_div_cancel_right₀ hden₁]

lemma arePolyHomographic_symm {Φ₁ Φ₂ : LaurentSeries k}
    (h : ArePolyHomographic Φ₁ Φ₂) :
    ArePolyHomographic Φ₂ Φ₁ := by
  rcases h with ⟨A, B, C, D, hdet, hden, rfl⟩
  have hdetL : polyToLaurent A * polyToLaurent D - polyToLaurent B * polyToLaurent C ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (polyToLaurent_eq_zero_iff _).not.mpr hdet
  refine ⟨D, -B, -C, A, by convert hdet using 1; ring, ?_, ?_⟩
  · rw [map_neg, field_mobius_inv_den hden]
    exact div_ne_zero hdetL hden
  · rw [map_neg, map_neg]
    exact field_mobius_inv_eq hden hdetL

lemma arePolyHomographic_trans {Φ₁ Φ₂ Φ₃ : LaurentSeries k}
    (h12 : ArePolyHomographic Φ₁ Φ₂) (h23 : ArePolyHomographic Φ₂ Φ₃) :
    ArePolyHomographic Φ₁ Φ₃ := by
  rcases h12 with ⟨A₁, B₁, C₁, D₁, hdet₁, hden₁, rfl⟩
  rcases h23 with ⟨A₂, B₂, C₂, D₂, hdet₂, hden₂, rfl⟩
  refine ⟨A₂ * A₁ + B₂ * C₁, A₂ * B₁ + B₂ * D₁, C₂ * A₁ + D₂ * C₁, C₂ * B₁ + D₂ * D₁,
    ?_, ?_, ?_⟩
  · have hmul :
        (A₂ * A₁ + B₂ * C₁) * (C₂ * B₁ + D₂ * D₁) -
        (A₂ * B₁ + B₂ * D₁) * (C₂ * A₁ + D₂ * C₁) =
        (A₂ * D₂ - B₂ * C₂) * (A₁ * D₁ - B₁ * C₁) := by ring
    rw [hmul]; exact mul_ne_zero hdet₂ hdet₁
  · intro h0
    apply hden₂
    have hcomp := field_mobius_comp_den (a₁ := polyToLaurent A₁) (b₁ := polyToLaurent B₁)
      (c₂ := polyToLaurent C₂) (d₂ := polyToLaurent D₂) hden₁
    simp only [← map_mul, ← map_add] at hcomp
    rw [hcomp, h0, zero_div]
  · have hcomp := field_mobius_comp_eq (a₁ := polyToLaurent A₁) (b₁ := polyToLaurent B₁)
      (a₂ := polyToLaurent A₂) (b₂ := polyToLaurent B₂)
      (c₂ := polyToLaurent C₂) (d₂ := polyToLaurent D₂) hden₁
    simpa only [← map_mul, ← map_add] using hcomp

/-- Setoid of `PGL₂(k(X))` rational homography equivalence on `k((X⁻¹))`. -/
def polyHomographySetoid (k : Type*) [Field k] : Setoid (LaurentSeries k) where
  r := ArePolyHomographic
  iseqv :=
    { refl := arePolyHomographic_refl
      symm := arePolyHomographic_symm
      trans := arePolyHomographic_trans }

end FractionalPartAndDiophantine

section ContinuantsAndInfiniteCF

variable {k : Type*} [Field k]

/-- Single continued-fraction step matrix `[[a, 1], [1, 0]]` over `k[X]`. -/
def polyCFMat (a : Polynomial k) : Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  !![a, 1; 1, 0]

/-- Product of step matrices along a finite word of partial quotients in `k[X]`. -/
def polyWordMat (W : List (Polynomial k)) : Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  (W.map polyCFMat).prod

/-- Convergent denominator `K(b₁, …, bₙ) = (polyWordMat W)₀₀` of `[0; b₁, …, bₙ]`. -/
def wordDen (W : List (Polynomial k)) : Polynomial k :=
  polyWordMat W 0 0

/-- Convergent numerator `K(b₂, …, bₙ) = (polyWordMat W)₁₀` of `[0; b₁, …, bₙ]`. -/
def wordNum (W : List (Polynomial k)) : Polynomial k :=
  polyWordMat W 1 0

@[simp]
lemma polyWordMat_nil :
    polyWordMat ([] : List (Polynomial k)) = (1 : Matrix (Fin 2) (Fin 2) (Polynomial k)) := rfl

lemma polyWordMat_cons (a : Polynomial k) (W : List (Polynomial k)) :
    polyWordMat (a :: W) = polyCFMat a * polyWordMat W := by
  simp [polyWordMat]

lemma polyWordMat_append (U V : List (Polynomial k)) :
    polyWordMat (U ++ V) = polyWordMat U * polyWordMat V := by
  simp [polyWordMat, List.map_append, List.prod_append]

lemma polyWordMat_snoc (W : List (Polynomial k)) (a : Polynomial k) :
    polyWordMat (W ++ [a]) = polyWordMat W * polyCFMat a := by
  simp [polyWordMat]

lemma det_polyCFMat (a : Polynomial k) : (polyCFMat a).det = -1 := by
  simp [polyCFMat, Matrix.det_fin_two]

lemma det_polyWordMat (W : List (Polynomial k)) :
    (polyWordMat W).det = (-1 : Polynomial k) ^ W.length := by
  induction W with
  | nil => simp [polyWordMat]
  | cons a W ih =>
    rw [polyWordMat_cons, Matrix.det_mul, det_polyCFMat, ih, List.length_cons, pow_succ']

lemma isCoprime_wordDen_wordNum (W : List (Polynomial k)) :
    IsCoprime (wordDen W) (wordNum W) := by
  have hdet := det_polyWordMat W
  rw [Matrix.det_fin_two] at hdet
  refine ⟨(-1 : Polynomial k) ^ W.length * polyWordMat W 1 1,
    -((-1 : Polynomial k) ^ W.length * polyWordMat W 0 1), ?_⟩
  have hsq : ((-1 : Polynomial k) ^ W.length) * ((-1 : Polynomial k) ^ W.length) = 1 := by
    rw [← mul_pow]
    simp
  calc (-1 : Polynomial k) ^ W.length * polyWordMat W 1 1 * wordDen W +
        -((-1 : Polynomial k) ^ W.length * polyWordMat W 0 1) * wordNum W
      = (-1 : Polynomial k) ^ W.length *
          (polyWordMat W 0 0 * polyWordMat W 1 1 - polyWordMat W 0 1 * polyWordMat W 1 0) := by
          simp [wordDen, wordNum]; ring
    _ = (-1 : Polynomial k) ^ W.length * (-1 : Polynomial k) ^ W.length := by rw [hdet]
    _ = 1 := hsq

lemma isCoprime_wordDen_right (W : List (Polynomial k)) :
    IsCoprime (wordDen W) (polyWordMat W 0 1) := by
  have hdet := det_polyWordMat W
  rw [Matrix.det_fin_two] at hdet
  refine ⟨(-1 : Polynomial k) ^ W.length * polyWordMat W 1 1,
    -((-1 : Polynomial k) ^ W.length * polyWordMat W 1 0), ?_⟩
  have hsq : ((-1 : Polynomial k) ^ W.length) * ((-1 : Polynomial k) ^ W.length) = 1 := by
    rw [← mul_pow]
    simp
  calc (-1 : Polynomial k) ^ W.length * polyWordMat W 1 1 * wordDen W +
        -((-1 : Polynomial k) ^ W.length * polyWordMat W 1 0) * polyWordMat W 0 1
      = (-1 : Polynomial k) ^ W.length *
          (polyWordMat W 0 0 * polyWordMat W 1 1 - polyWordMat W 0 1 * polyWordMat W 1 0) := by
          simp [wordDen]; ring
    _ = (-1 : Polynomial k) ^ W.length * (-1 : Polynomial k) ^ W.length := by rw [hdet]
    _ = 1 := hsq

lemma polyCFMat_transpose (a : Polynomial k) : (polyCFMat a).transpose = polyCFMat a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma polyWordMat_reverse (W : List (Polynomial k)) :
    polyWordMat W.reverse = (polyWordMat W).transpose := by
  induction W with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | cons a W ih =>
    rw [List.reverse_cons, polyWordMat_snoc, ih, polyWordMat_cons, Matrix.transpose_mul,
      polyCFMat_transpose]

lemma wordDen_reverse (W : List (Polynomial k)) :
    wordDen W.reverse = wordDen W := by
  simp [wordDen, polyWordMat_reverse]

/-- Exact degree invariance along positive-degree continued-fraction words:
`polyWordMat W 0 0 ≠ 0`, `deg (M₀₀) = ∑ deg aᵢ`, and `M₀₁ = 0 ∨ deg M₀₁ < deg M₀₀`. -/
lemma polyWordMat_deg_props :
    ∀ (W : List (Polynomial k)), (∀ a ∈ W, 1 ≤ a.natDegree) →
      polyWordMat W 0 0 ≠ 0 ∧
      (polyWordMat W 0 0).natDegree = (W.map Polynomial.natDegree).sum ∧
      (polyWordMat W 0 1 = 0 ∨ (polyWordMat W 0 1).natDegree < (polyWordMat W 0 0).natDegree) := by
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨one_ne_zero, by simp [polyWordMat], Or.inl rfl⟩
  | append_singleton W a ih =>
    intro hW
    have hW_init : ∀ x ∈ W, 1 ≤ x.natDegree := fun x hx =>
      hW x (List.mem_append_left _ hx)
    have ha : 1 ≤ a.natDegree := hW a (by simp)
    have ha0 : a ≠ 0 := by
      intro h0
      simp [h0] at ha
    rcases ih hW_init with ⟨h00_ne, h00_deg, h01_lt⟩
    rw [polyWordMat_snoc]
    have hm00 : (polyWordMat W * polyCFMat a) 0 0 = polyWordMat W 0 0 * a + polyWordMat W 0 1 := by
      simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : (polyWordMat W * polyCFMat a) 0 1 = polyWordMat W 0 0 := by
      simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hm00, hm01]
    have hlt_prod :
        polyWordMat W 0 1 = 0 ∨
          (polyWordMat W 0 1).natDegree < (polyWordMat W 0 0 * a).natDegree := by
      rw [Polynomial.natDegree_mul h00_ne ha0]
      rcases h01_lt with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (by omega)
    have hsum_deg :
        (polyWordMat W 0 0 * a + polyWordMat W 0 1).natDegree =
          (polyWordMat W 0 0).natDegree + a.natDegree := by
      rcases hlt_prod with h0 | hlt
      · simp [h0, Polynomial.natDegree_mul h00_ne ha0]
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_mul h00_ne ha0]
    have hsum_ne : polyWordMat W 0 0 * a + polyWordMat W 0 1 ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hsum_deg
      omega
    refine ⟨hsum_ne, ?_, Or.inr (by omega)⟩
    simp [List.map_append, List.sum_append, hsum_deg, h00_deg]

lemma wordDen_ne_zero {W : List (Polynomial k)} (hW : ∀ a ∈ W, 1 ≤ a.natDegree) :
    wordDen W ≠ 0 :=
  (polyWordMat_deg_props W hW).1

lemma natDegree_wordDen {W : List (Polynomial k)} (hW : ∀ a ∈ W, 1 ≤ a.natDegree) :
    (wordDen W).natDegree = (W.map Polynomial.natDegree).sum :=
  (polyWordMat_deg_props W hW).2.1

/-- Prefix `[b₀, …, b_{n-1}]` of an infinite partial-quotient sequence `b : ℕ → k[X]`. -/
def prefixWord (b : ℕ → Polynomial k) : ℕ → List (Polynomial k)
  | 0 => []
  | n + 1 => prefixWord b n ++ [b n]

@[simp]
lemma prefixWord_zero (b : ℕ → Polynomial k) : prefixWord b 0 = [] := rfl

lemma prefixWord_succ (b : ℕ → Polynomial k) (n : ℕ) :
    prefixWord b (n + 1) = prefixWord b n ++ [b n] := rfl

@[simp]
lemma length_prefixWord (b : ℕ → Polynomial k) (n : ℕ) :
    (prefixWord b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixWord_succ, ih]

lemma mem_prefixWord_deg {b : ℕ → Polynomial k} (hb : ∀ i, 1 ≤ (b i).natDegree) :
    ∀ n : ℕ, ∀ a ∈ prefixWord b n, 1 ≤ a.natDegree
  | 0, _, ha => by simp at ha
  | n + 1, a, ha => by
    rw [prefixWord_succ, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact mem_prefixWord_deg hb n a ha
    · exact hb n

lemma natDegree_wordDen_prefixWord_succ {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    (wordDen (prefixWord b (n + 1))).natDegree =
      (wordDen (prefixWord b n)).natDegree + (b n).natDegree := by
  have h1 := natDegree_wordDen (mem_prefixWord_deg hb (n + 1))
  have h0 := natDegree_wordDen (mem_prefixWord_deg hb n)
  rw [h1, h0, prefixWord_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton]

lemma natDegree_wordDen_prefixWord_mono {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) {n m : ℕ} (hnm : n ≤ m) :
    (wordDen (prefixWord b n)).natDegree ≤ (wordDen (prefixWord b m)).natDegree := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [natDegree_wordDen_prefixWord_succ hb m]
    omega

lemma natDegree_wordDen_prefixWord_ge {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    n ≤ (wordDen (prefixWord b n)).natDegree := by
  induction n with
  | zero => simp [wordDen, polyWordMat]
  | succ n ih =>
    rw [natDegree_wordDen_prefixWord_succ hb n]
    have := hb n
    omega

/-- `n`-th convergent rational series `p_n / q_n ∈ k((X⁻¹))` of `[0; b₀, b₁, …]`. -/
def convApprox (b : ℕ → Polynomial k) (n : ℕ) : LaurentSeries k :=
  polyToLaurent (wordNum (prefixWord b n)) / polyToLaurent (wordDen (prefixWord b n))

lemma convApprox_zero (b : ℕ → Polynomial k) : convApprox b 0 = 0 := by
  simp [convApprox, prefixWord, wordNum, wordDen, polyWordMat]

lemma convApprox_succ_sub (b : ℕ → Polynomial k) (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    convApprox b (n + 1) - convApprox b n =
      (-1 : LaurentSeries k) ^ n /
        (polyToLaurent (wordDen (prefixWord b n)) *
         polyToLaurent (wordDen (prefixWord b (n + 1)))) := by
  have hqn : polyToLaurent (wordDen (prefixWord b n)) ≠ 0 :=
    (polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb n))
  have hqn1 : polyToLaurent (wordDen (prefixWord b (n + 1))) ≠ 0 :=
    (polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb (n + 1)))
  have hmat : polyWordMat (prefixWord b (n + 1)) =
      polyWordMat (prefixWord b n) * polyCFMat (b n) := by
    rw [prefixWord_succ, polyWordMat_snoc]
  have hden1 : wordDen (prefixWord b (n + 1)) =
      wordDen (prefixWord b n) * b n + polyWordMat (prefixWord b n) 0 1 := by
    simp [wordDen, hmat, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hnum1 : wordNum (prefixWord b (n + 1)) =
      wordNum (prefixWord b n) * b n + polyWordMat (prefixWord b n) 1 1 := by
    simp [wordNum, hmat, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet := det_polyWordMat (prefixWord b n)
  rw [Matrix.det_fin_two, length_prefixWord] at hdet
  have hcross :
      wordNum (prefixWord b (n + 1)) * wordDen (prefixWord b n) -
      wordNum (prefixWord b n) * wordDen (prefixWord b (n + 1)) =
      (-1 : Polynomial k) ^ n := by
    rw [hden1, hnum1]
    calc (wordNum (prefixWord b n) * b n + polyWordMat (prefixWord b n) 1 1) *
            wordDen (prefixWord b n) -
          wordNum (prefixWord b n) *
            (wordDen (prefixWord b n) * b n + polyWordMat (prefixWord b n) 0 1)
        = polyWordMat (prefixWord b n) 0 0 * polyWordMat (prefixWord b n) 1 1 -
            polyWordMat (prefixWord b n) 0 1 * polyWordMat (prefixWord b n) 1 0 := by
            simp [wordDen, wordNum]; ring
      _ = (-1 : Polynomial k) ^ n := hdet
  have hmap := congr_arg (polyToLaurent (k := k)) hcross
  simp only [map_sub, map_mul, map_pow, map_neg, map_one] at hmap
  rw [convApprox, convApprox, div_sub_div _ _ hqn1 hqn]
  have hnum_comm :
      polyToLaurent (wordNum (prefixWord b (n + 1))) * polyToLaurent (wordDen (prefixWord b n)) -
      polyToLaurent (wordDen (prefixWord b (n + 1))) * polyToLaurent (wordNum (prefixWord b n)) =
      (-1 : LaurentSeries k) ^ n := by
    linear_combination hmap
  rw [hnum_comm, mul_comm (polyToLaurent (wordDen (prefixWord b (n + 1))))]

lemma laurentNorm_neg_one_pow (m : ℕ) : laurentNorm ((-1 : LaurentSeries k) ^ m) = 1 := by
  induction m with
  | zero => simp
  | succ r ih => rw [pow_succ, laurentNorm_mul, ih, laurentNorm_neg, laurentNorm_one, mul_one]

lemma order_convApprox_succ_sub {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    (convApprox b (n + 1) - convApprox b n).order =
      ((wordDen (prefixWord b n)).natDegree +
       (wordDen (prefixWord b (n + 1))).natDegree : ℤ) := by
  have hsub := convApprox_succ_sub b hb n
  have hqn0 : wordDen (prefixWord b n) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb n)
  have hqn10 : wordDen (prefixWord b (n + 1)) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb (n + 1))
  have hne : convApprox b (n + 1) - convApprox b n ≠ 0 := by
    rw [hsub]
    apply div_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact mul_ne_zero ((polyToLaurent_eq_zero_iff _).not.mpr hqn0)
        ((polyToLaurent_eq_zero_iff _).not.mpr hqn10)
  have hnorm :
      laurentNorm (convApprox b (n + 1) - convApprox b n) =
        (2 : ℝ) ^ (-(((wordDen (prefixWord b n)).natDegree +
          (wordDen (prefixWord b (n + 1))).natDegree : ℤ))) := by
    rw [hsub, laurentNorm_div, laurentNorm_neg_one_pow, laurentNorm_mul,
      laurentNorm_polyToLaurent hqn0, laurentNorm_polyToLaurent hqn10, ← pow_add, one_div,
      zpow_neg]
    norm_cast
  rw [laurentNorm_of_ne_zero hne] at hnorm
  have hinj := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnorm
  omega

lemma coeff_convApprox_eq_of_lt {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) {n m : ℕ} (hnm : n ≤ m) (h : ℤ)
    (hh : h < ((wordDen (prefixWord b n)).natDegree +
      (wordDen (prefixWord b (n + 1))).natDegree : ℤ)) :
    (convApprox b m).coeff h = (convApprox b n).coeff h := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have h1 : (wordDen (prefixWord b n)).natDegree ≤ (wordDen (prefixWord b m)).natDegree :=
      natDegree_wordDen_prefixWord_mono hb hnm
    have h2 : (wordDen (prefixWord b (n + 1))).natDegree ≤ (wordDen (prefixWord b (m + 1))).natDegree :=
      natDegree_wordDen_prefixWord_mono hb (Nat.succ_le_succ hnm)
    have hord := order_convApprox_succ_sub hb m
    have hzero : (convApprox b (m + 1) - convApprox b m).coeff h = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hzero
    rw [hzero, ih]

/-- Infinite continued-fraction value `[0; b₀, b₁, b₂, …] ∈ k((X⁻¹))` constructed from
stabilizing convergent coefficients. -/
def evalPolyCF (b : ℕ → Polynomial k) : LaurentSeries k :=
  HahnSeries.ofSuppBddBelow
    (fun h : ℤ => if h ≤ 0 then 0 else (convApprox b h.toNat).coeff h)
    ⟨1, by
      intro h hh
      simp only [Function.mem_support, ne_eq] at hh
      by_contra hlt
      have hle : h ≤ 0 := by omega
      exact hh (by simp [hle])⟩

lemma coeff_evalPolyCF_eq_convApprox {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) (h : ℤ)
    (hh : h < ((wordDen (prefixWord b n)).natDegree +
      (wordDen (prefixWord b (n + 1))).natDegree : ℤ)) :
    (evalPolyCF b).coeff h = (convApprox b n).coeff h := by
  change (if h ≤ 0 then 0 else (convApprox b h.toNat).coeff h) = (convApprox b n).coeff h
  split_ifs with hle
  · symm
    have h0 := coeff_convApprox_eq_of_lt hb (Nat.zero_le n) h (by
      have h1 : 1 ≤ (wordDen (prefixWord b (0 + 1))).natDegree := natDegree_wordDen_prefixWord_ge hb 1
      omega)
    rw [h0, convApprox_zero]
    simp
  · by_cases hhn : h.toNat ≤ n
    · symm
      apply coeff_convApprox_eq_of_lt hb hhn h
      have h1 := natDegree_wordDen_prefixWord_ge hb h.toNat
      have h2 := natDegree_wordDen_prefixWord_ge hb (h.toNat + 1)
      omega
    · exact coeff_convApprox_eq_of_lt hb (by omega) h hh

lemma laurentNorm_evalPolyCF_sub_convApprox {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    laurentNorm (evalPolyCF b - convApprox b n) =
      1 / (laurentNorm (polyToLaurent (wordDen (prefixWord b n))) *
           laurentNorm (polyToLaurent (wordDen (prefixWord b (n + 1))))) := by
  let D : ℤ := ((wordDen (prefixWord b n)).natDegree +
    (wordDen (prefixWord b (n + 1))).natDegree : ℤ)
  have hstep_ord : (convApprox b (n + 1) - convApprox b n).order = D :=
    order_convApprox_succ_sub hb n
  have hstep_ne : convApprox b (n + 1) - convApprox b n ≠ 0 := by
    rw [convApprox_succ_sub b hb n]
    apply div_ne_zero
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact mul_ne_zero
        ((polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb n)))
        ((polyToLaurent_eq_zero_iff _).not.mpr (wordDen_ne_zero (mem_prefixWord_deg hb (n + 1))))
  have htail_gt : D < ((wordDen (prefixWord b (n + 1))).natDegree +
      (wordDen (prefixWord b (n + 2))).natDegree : ℤ) := by
    have h1 : (wordDen (prefixWord b (n + 1))).natDegree =
        (wordDen (prefixWord b n)).natDegree + (b n).natDegree :=
      natDegree_wordDen_prefixWord_succ hb n
    have h2 : (wordDen (prefixWord b (n + 2))).natDegree =
        (wordDen (prefixWord b (n + 1))).natDegree + (b (n + 1)).natDegree :=
      natDegree_wordDen_prefixWord_succ hb (n + 1)
    have hb0 := hb n; have hb1 := hb (n + 1)
    dsimp [D]; omega
  have hcoeffD : (evalPolyCF b - convApprox b n).coeff D ≠ 0 := by
    rw [HahnSeries.coeff_sub, coeff_evalPolyCF_eq_convApprox hb (n + 1) D htail_gt,
      ← HahnSeries.coeff_sub, ← hstep_ord]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hstep_ne
  have hdiff_ne : evalPolyCF b - convApprox b n ≠ 0 := by
    intro h0
    simp [h0] at hcoeffD
  have hord_eq : (evalPolyCF b - convApprox b n).order = D := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero hcoeffD
    · rw [HahnSeries.le_order_iff_forall hdiff_ne]
      intro j hj
      rw [HahnSeries.coeff_sub, coeff_evalPolyCF_eq_convApprox hb n j hj, sub_self]
  have hqn0 : wordDen (prefixWord b n) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb n)
  have hqn10 : wordDen (prefixWord b (n + 1)) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb (n + 1))
  rw [laurentNorm_of_ne_zero hdiff_ne, hord_eq, laurentNorm_polyToLaurent hqn0,
    laurentNorm_polyToLaurent hqn10, ← pow_add, one_div, zpow_neg]
  dsimp [D]
  norm_cast

lemma distToPoly_wordDen_mul_evalPolyCF {b : ℕ → Polynomial k}
    (hb : ∀ i, 1 ≤ (b i).natDegree) (n : ℕ) :
    distToPoly (polyToLaurent (wordDen (prefixWord b n)) * evalPolyCF b) =
      1 / laurentNorm (polyToLaurent (wordDen (prefixWord b (n + 1)))) := by
  have hqn0 : wordDen (prefixWord b n) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb n)
  have hqn10 : wordDen (prefixWord b (n + 1)) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb (n + 1))
  have hqnL : polyToLaurent (wordDen (prefixWord b n)) ≠ 0 :=
    (polyToLaurent_eq_zero_iff _).not.mpr hqn0
  have hqn_pos : 0 < laurentNorm (polyToLaurent (wordDen (prefixWord b n))) :=
    laurentNorm_pos_of_ne_zero hqnL
  have hrem :
      polyToLaurent (wordDen (prefixWord b n)) * evalPolyCF b -
        polyToLaurent (wordNum (prefixWord b n)) =
      polyToLaurent (wordDen (prefixWord b n)) * (evalPolyCF b - convApprox b n) := by
    rw [convApprox, mul_sub, mul_div_cancel₀ _ hqnL]
  have hrem_norm :
      laurentNorm (polyToLaurent (wordDen (prefixWord b n)) * evalPolyCF b -
        polyToLaurent (wordNum (prefixWord b n))) =
      1 / laurentNorm (polyToLaurent (wordDen (prefixWord b (n + 1)))) := by
    rw [hrem, laurentNorm_mul, laurentNorm_evalPolyCF_sub_convApprox hb n, mul_one_div,
      div_eq_div_iff (mul_ne_zero hqn_pos.ne'
        (laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff _).not.mpr hqn10)).ne')
        (laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff _).not.mpr hqn10)).ne']
    ring
  have hlt1 :
      1 / laurentNorm (polyToLaurent (wordDen (prefixWord b (n + 1)))) < 1 := by
    rw [laurentNorm_polyToLaurent hqn10]
    have hdeg1 : 1 ≤ (wordDen (prefixWord b (n + 1))).natDegree := by
      have := natDegree_wordDen_prefixWord_ge hb (n + 1)
      omega
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (wordDen (prefixWord b (n + 1))).natDegree := by
      calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (wordDen (prefixWord b (n + 1))).natDegree :=
          pow_le_pow_right₀ (by norm_num) hdeg1
    rw [div_lt_one (by linarith)]
    exact hgt1
  have hsplit :
      polyToLaurent (wordDen (prefixWord b n)) * evalPolyCF b =
      (polyToLaurent (wordDen (prefixWord b n)) * evalPolyCF b -
        polyToLaurent (wordNum (prefixWord b n))) +
      polyToLaurent (wordNum (prefixWord b n)) := by ring
  rw [hsplit, distToPoly_add_polyToLaurent,
    distToPoly_eq_norm_of_lt_one (by rw [hrem_norm]; exact hlt1), hrem_norm]

/-- Uniform Legendre lower bound in `k((X⁻¹))`: if every partial quotient `b i` has
`1 ≤ deg (b i) ≤ M`, then `evalPolyCF b ∈ Bad` with explicit lower constant `2 ^ (-M)`. -/
lemma isBadlyApproxSeries_evalPolyCF {b : ℕ → Polynomial k} {M : ℕ}
    (hb_pos : ∀ i, 1 ≤ (b i).natDegree) (hb_le : ∀ i, (b i).natDegree ≤ M) :
    (∀ q : Polynomial k, q ≠ 0 →
      (1 : ℝ) / (2 : ℝ) ^ M ≤
        laurentNorm (polyToLaurent q) * distToPoly (polyToLaurent q * evalPolyCF b)) ∧
    IsBadlyApproxSeries (evalPolyCF b) := by
  have hmain : ∀ q : Polynomial k, q ≠ 0 →
      (1 : ℝ) / (2 : ℝ) ^ M ≤
        laurentNorm (polyToLaurent q) * distToPoly (polyToLaurent q * evalPolyCF b) := by
    intro q hq
    have hex : ∃ n : ℕ, (wordDen (prefixWord b n)).natDegree ≤ q.natDegree ∧
        q.natDegree < (wordDen (prefixWord b (n + 1))).natDegree := by
      let S : ℕ → Prop := fun m => q.natDegree < (wordDen (prefixWord b m)).natDegree
      have hS_ex : ∃ m, S m := ⟨q.natDegree + 1, by
        have := natDegree_wordDen_prefixWord_ge hb_pos (q.natDegree + 1)
        dsimp [S]; omega⟩
      let m₀ := Nat.find hS_ex
      have hm₀_spec : q.natDegree < (wordDen (prefixWord b m₀)).natDegree := Nat.find_spec hS_ex
      have hm₀_pos : 0 < m₀ := by
        by_contra h0
        have hm0 : m₀ = 0 := by omega
        rw [hm0, prefixWord_zero] at hm₀_spec
        simp [wordDen, polyWordMat] at hm₀_spec
      refine ⟨m₀ - 1, ?_, ?_⟩
      · have hnot : ¬ S (m₀ - 1) := Nat.find_min hS_ex (by omega)
        dsimp [S] at hnot
        omega
      · simpa [show m₀ - 1 + 1 = m₀ by omega] using hm₀_spec
    rcases hex with ⟨n, hdeg_ge, hdeg_lt⟩
    let qn := wordDen (prefixWord b n)
    let pn := wordNum (prefixWord b n)
    let qn1 := wordDen (prefixWord b (n + 1))
    let P := intPartPoly (polyToLaurent q * evalPolyCF b)
    have hqn0 : qn ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb_pos n)
    have hqn10 : qn1 ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb_pos (n + 1))
    have hstep_deg : qn1.natDegree = qn.natDegree + (b n).natDegree :=
      natDegree_wordDen_prefixWord_succ hb_pos n
    have hrem_n :
        laurentNorm (polyToLaurent qn * evalPolyCF b - polyToLaurent pn) =
          1 / laurentNorm (polyToLaurent qn1) := by
      have hqnL : polyToLaurent qn ≠ 0 := (polyToLaurent_eq_zero_iff _).not.mpr hqn0
      have hqn1L : polyToLaurent qn1 ≠ 0 := (polyToLaurent_eq_zero_iff _).not.mpr hqn10
      have hqn_pos : 0 < laurentNorm (polyToLaurent qn) := laurentNorm_pos_of_ne_zero hqnL
      have hqn1_pos : 0 < laurentNorm (polyToLaurent qn1) := laurentNorm_pos_of_ne_zero hqn1L
      have hrel : polyToLaurent qn * evalPolyCF b - polyToLaurent pn =
          polyToLaurent qn * (evalPolyCF b - convApprox b n) := by
        dsimp [qn, pn]; rw [convApprox, mul_sub, mul_div_cancel₀ _ hqnL]
      rw [hrel, laurentNorm_mul, laurentNorm_evalPolyCF_sub_convApprox hb_pos n]
      change laurentNorm (polyToLaurent qn) *
          (1 / (laurentNorm (polyToLaurent qn) * laurentNorm (polyToLaurent qn1))) =
        1 / laurentNorm (polyToLaurent qn1)
      field_simp [hqn_pos.ne', hqn1_pos.ne']
    by_cases hcross : q * pn - P * qn = 0
    · have hcop : IsCoprime qn pn := isCoprime_wordDen_wordNum (prefixWord b n)
      have hdvd_q : qn ∣ q := by
        have hdvd_mul : qn ∣ pn * q := ⟨P, by linear_combination hcross⟩
        exact hcop.dvd_of_dvd_mul_left hdvd_mul
      rcases hdvd_q with ⟨u, rfl⟩
      have hu0 : u ≠ 0 := right_ne_zero_of_mul hq
      have hP : P = u * pn := by
        have hmul_eq : qn * (u * pn - P) = 0 := by linear_combination hcross
        have hup : u * pn - P = 0 := (mul_eq_zero.mp hmul_eq).resolve_left hqn0
        linear_combination -hup
      have hdiff_u :
          polyToLaurent (qn * u) * evalPolyCF b - polyToLaurent P =
            polyToLaurent u * (polyToLaurent qn * evalPolyCF b - polyToLaurent pn) := by
        rw [hP]; simp only [map_mul]; ring
      have hdist_eq :
          distToPoly (polyToLaurent (qn * u) * evalPolyCF b) =
            laurentNorm (polyToLaurent u) / laurentNorm (polyToLaurent qn1) := by
        rw [distToPoly_eq_norm_fracPart]
        change laurentNorm (polyToLaurent (qn * u) * evalPolyCF b - polyToLaurent P) = _
        rw [hdiff_u, laurentNorm_mul, hrem_n, mul_one_div]
      rw [hdist_eq, laurentNorm_polyToLaurent hq, laurentNorm_polyToLaurent hu0,
        laurentNorm_polyToLaurent hqn10]
      have hu_ge : (1 : ℝ) ≤ (2 : ℝ) ^ u.natDegree := one_le_pow₀ (by norm_num)
      have hqn_u_ge : (2 : ℝ) ^ qn.natDegree ≤ (2 : ℝ) ^ (qn * u).natDegree := by
        rw [Polynomial.natDegree_mul hqn0 hu0]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (1 : ℝ) / (2 : ℝ) ^ M
          ≤ (1 : ℝ) / (2 : ℝ) ^ (b n).natDegree := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (hb_le n)
        _ = (2 : ℝ) ^ qn.natDegree * ((1 : ℝ) / (2 : ℝ) ^ qn1.natDegree) := by
            rw [hstep_deg, pow_add]
            field_simp
        _ ≤ (2 : ℝ) ^ (qn * u).natDegree * ((2 : ℝ) ^ u.natDegree / (2 : ℝ) ^ qn1.natDegree) := by
            gcongr
    · have hlhs_ge : (1 : ℝ) ≤ laurentNorm (polyToLaurent (q * pn - P * qn)) :=
        laurentNorm_polyToLaurent_ge_one hcross
      have hid :
          polyToLaurent (q * pn - P * qn) =
            -(polyToLaurent q * (polyToLaurent qn * evalPolyCF b - polyToLaurent pn)) +
            polyToLaurent qn * (polyToLaurent q * evalPolyCF b - polyToLaurent P) := by
        simp only [map_sub, map_mul]
        ring
      have hterm1_lt :
          laurentNorm (-(polyToLaurent q * (polyToLaurent qn * evalPolyCF b - polyToLaurent pn))) < 1 := by
        rw [laurentNorm_neg, laurentNorm_mul, hrem_n, laurentNorm_polyToLaurent hq,
          laurentNorm_polyToLaurent hqn10, mul_one_div, div_lt_one (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hdeg_lt
      have hterm2_ge :
          (1 : ℝ) ≤ laurentNorm (polyToLaurent qn * (polyToLaurent q * evalPolyCF b - polyToLaurent P)) := by
        have hle : (1 : ℝ) ≤ max
            (laurentNorm (-(polyToLaurent q * (polyToLaurent qn * evalPolyCF b - polyToLaurent pn))))
            (laurentNorm (polyToLaurent qn * (polyToLaurent q * evalPolyCF b - polyToLaurent P))) := by
          calc (1 : ℝ) ≤ laurentNorm (polyToLaurent (q * pn - P * qn)) := hlhs_ge
            _ ≤ _ := by rw [hid]; exact laurentNorm_add_le _ _
        rcases le_max_iff.mp hle with h1 | h2
        · linarith
        · exact h2
      rw [laurentNorm_mul] at hterm2_ge
      have hdist_P :
          laurentNorm (polyToLaurent q * evalPolyCF b - polyToLaurent P) =
            distToPoly (polyToLaurent q * evalPolyCF b) := by
        rw [distToPoly_eq_norm_fracPart]; rfl
      rw [hdist_P] at hterm2_ge
      have hqn_le_q : laurentNorm (polyToLaurent qn) ≤ laurentNorm (polyToLaurent q) := by
        rw [laurentNorm_polyToLaurent hqn0, laurentNorm_polyToLaurent hq]
        exact pow_le_pow_right₀ (by norm_num) hdeg_ge
      calc (1 : ℝ) / (2 : ℝ) ^ M
          ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ (by norm_num)
        _ ≤ laurentNorm (polyToLaurent qn) * distToPoly (polyToLaurent q * evalPolyCF b) := hterm2_ge
        _ ≤ laurentNorm (polyToLaurent q) * distToPoly (polyToLaurent q * evalPolyCF b) :=
            mul_le_mul_of_nonneg_right hqn_le_q (distToPoly_nonneg _)
  exact ⟨hmain, ⟨(1 : ℝ) / (2 : ℝ) ^ M, by positivity, hmain⟩⟩

end ContinuantsAndInfiniteCF

section GaussConvergents

variable {k : Type*} [Field k]

/-- Gauss continued-fraction remainder sequence on `k((X⁻¹))`. -/
def gaussRem (Θ : LaurentSeries k) : ℕ → LaurentSeries k
  | 0 => Θ
  | n + 1 => (fracPart (gaussRem Θ n))⁻¹

/-- `n`-th polynomial partial quotient `a_n(X) ∈ k[X]` of `Θ ∈ k((X⁻¹))`. -/
def gaussQuot (Θ : LaurentSeries k) (n : ℕ) : Polynomial k :=
  intPartPoly (gaussRem Θ n)

private lemma field_add_div_eq {L : Type*} [Field L] {a q p : L} (hp : p ≠ 0) :
    a + q / p = (a * p + q) / p := by
  field_simp [hp]

private lemma field_gauss_zero_eq {L : Type*} [Field L] {a r : L} (hr : r ≠ 0) :
    a + r⁻¹ = (a * r + 1) / r := by
  field_simp [hr]

private lemma field_gauss_step_lin {L : Type*} [Field L] {m0 m1 a r : L} (hr : r ≠ 0) :
    (m0 * a + m1) * r + m0 = (m0 * (a + r⁻¹) + m1) * r := by
  field_simp [hr]; ring

private lemma field_gauss_rem_id {L : Type*} [Field L] {m00 m01 m10 m11 r det : L}
    (hden : m10 * r + m11 ≠ 0) (hcross : m10 * m01 - m00 * m11 = det) :
    m10 * ((m00 * r + m01) / (m10 * r + m11)) - m00 = det / (m10 * r + m11) := by
  field_simp [hden]; linear_combination hcross

lemma isIrrationalSeries_gaussRem {Θ : LaurentSeries k} (hΘ : IsIrrationalSeries Θ) :
    ∀ n : ℕ, IsIrrationalSeries (gaussRem Θ n) ∧ fracPart (gaussRem Θ n) ≠ 0 := by
  intro n
  induction n with
  | zero =>
    refine ⟨hΘ, ?_⟩
    intro h0
    apply hΘ
    refine ⟨intPartPoly Θ, 1, one_ne_zero, ?_⟩
    have hsum := (intPartPoly_add_fracPart Θ).symm
    change fracPart Θ = 0 at h0
    rw [h0, add_zero] at hsum
    rw [map_one, div_one]
    exact hsum
  | succ n ih =>
    rcases ih with ⟨hirr_n, hfrac_ne⟩
    have hirr_succ : IsIrrationalSeries (gaussRem Θ (n + 1)) := by
      rintro ⟨P, Q, hQ, heq⟩
      dsimp [gaussRem] at heq
      have hP : P ≠ 0 := by
        intro hP0; rw [hP0, map_zero, zero_div] at heq; exact inv_ne_zero hfrac_ne heq
      have hPL : polyToLaurent P ≠ 0 := (polyToLaurent_eq_zero_iff _).not.mpr hP
      have hfrac_eq : fracPart (gaussRem Θ n) = polyToLaurent Q / polyToLaurent P := by
        have := congr_arg Inv.inv heq; simpa [inv_div] using this
      apply hirr_n
      refine ⟨intPartPoly (gaussRem Θ n) * P + Q, P, hP, ?_⟩
      have hdecomp := (intPartPoly_add_fracPart (gaussRem Θ n)).symm
      calc gaussRem Θ n
          = polyToLaurent (intPartPoly (gaussRem Θ n)) + polyToLaurent Q / polyToLaurent P := by
              rw [← hfrac_eq]; exact hdecomp
        _ = (polyToLaurent (intPartPoly (gaussRem Θ n)) * polyToLaurent P + polyToLaurent Q) /
              polyToLaurent P := field_add_div_eq hPL
        _ = polyToLaurent (intPartPoly (gaussRem Θ n) * P + Q) / polyToLaurent P := by
              rw [map_add, map_mul]
    refine ⟨hirr_succ, ?_⟩
    intro h0
    apply hirr_succ
    refine ⟨intPartPoly (gaussRem Θ (n + 1)), 1, one_ne_zero, ?_⟩
    have hsum := (intPartPoly_add_fracPart (gaussRem Θ (n + 1))).symm
    rw [h0, add_zero] at hsum
    rw [map_one, div_one]
    exact hsum

lemma natDegree_gaussQuot_succ_ge_one {Θ : LaurentSeries k} (hΘ : IsIrrationalSeries Θ) (n : ℕ) :
    1 ≤ (gaussQuot Θ (n + 1)).natDegree := by
  have hfrac_ne := (isIrrationalSeries_gaussRem hΘ n).2
  have hord_frac : (1 : ℤ) ≤ (fracPart (gaussRem Θ n)).order := order_fracPart_ge_one hfrac_ne
  have hnorm_gt : (1 : ℝ) < laurentNorm (gaussRem Θ (n + 1)) := by
    dsimp [gaussRem]
    rw [laurentNorm_inv, laurentNorm_of_ne_zero hfrac_ne, ← zpow_neg, neg_neg]
    calc (1 : ℝ) < (2 : ℝ) ^ (1 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (fracPart (gaussRem Θ n)).order :=
          zpow_le_zpow_right₀ (by norm_num) hord_frac
  have hquot_ne : gaussQuot Θ (n + 1) ≠ 0 := by
    intro h0
    have hdecomp := (intPartPoly_add_fracPart (gaussRem Θ (n + 1))).symm
    change gaussRem Θ (n + 1) = polyToLaurent (gaussQuot Θ (n + 1)) + _ at hdecomp
    rw [h0, map_zero, zero_add] at hdecomp
    have := laurentNorm_fracPart_lt_one (gaussRem Θ (n + 1))
    rw [← hdecomp] at this
    linarith
  have hnorm_quot : laurentNorm (polyToLaurent (gaussQuot Θ (n + 1))) =
      laurentNorm (gaussRem Θ (n + 1)) := by
    have hdecomp := (intPartPoly_add_fracPart (gaussRem Θ (n + 1))).symm
    change gaussRem Θ (n + 1) = polyToLaurent (gaussQuot Θ (n + 1)) + _ at hdecomp
    have hlt : laurentNorm (fracPart (gaussRem Θ (n + 1))) <
        laurentNorm (polyToLaurent (gaussQuot Θ (n + 1))) :=
      lt_of_lt_of_le (laurentNorm_fracPart_lt_one _) (laurentNorm_polyToLaurent_ge_one hquot_ne)
    rw [hdecomp, laurentNorm_add_eq_left hlt]
  rw [laurentNorm_polyToLaurent hquot_ne] at hnorm_quot
  rw [← hnorm_quot] at hnorm_gt
  by_contra hlt
  have h0 : (gaussQuot Θ (n + 1)).natDegree = 0 := by omega
  rw [h0] at hnorm_gt
  norm_num at hnorm_gt

/-- Full Möbius matrix `B(a₀) B(a₁) … B(a_m)` of `Θ ∈ k((X⁻¹))`. -/
def gaussFullMat (Θ : LaurentSeries k) (m : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial k) :=
  polyCFMat (gaussQuot Θ 0) * polyWordMat (prefixWord (fun i => gaussQuot Θ (i + 1)) m)

/-- Convergent denominator `q_m(Θ) = K(a₁, …, a_m)` of `Θ ∈ k((X⁻¹))`. -/
def gaussDen (Θ : LaurentSeries k) (m : ℕ) : Polynomial k :=
  wordDen (prefixWord (fun i => gaussQuot Θ (i + 1)) m)

/-- Convergent numerator `p_m(Θ)` of `Θ = a₀ + [0; a₁, a₂, …]`. -/
def gaussNum (Θ : LaurentSeries k) (m : ℕ) : Polynomial k :=
  gaussQuot Θ 0 * gaussDen Θ m + wordNum (prefixWord (fun i => gaussQuot Θ (i + 1)) m)

lemma gaussFullMat_entries (Θ : LaurentSeries k) (m : ℕ) :
    gaussFullMat Θ m 0 0 = gaussNum Θ m ∧
    gaussFullMat Θ m 1 0 = gaussDen Θ m ∧
    gaussFullMat Θ m 1 1 = polyWordMat (prefixWord (fun i => gaussQuot Θ (i + 1)) m) 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [gaussFullMat, gaussNum, gaussDen, wordDen, wordNum, polyCFMat, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [gaussFullMat, gaussDen, wordDen, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [gaussFullMat, polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma gaussFullMat_succ (Θ : LaurentSeries k) (m : ℕ) :
    gaussFullMat Θ (m + 1) = gaussFullMat Θ m * polyCFMat (gaussQuot Θ (m + 1)) := by
  simp [gaussFullMat, prefixWord_succ, polyWordMat_snoc, Matrix.mul_assoc]

lemma det_gaussFullMat (Θ : LaurentSeries k) (m : ℕ) :
    (gaussFullMat Θ m).det = (-1 : Polynomial k) ^ (m + 1) := by
  rw [gaussFullMat, Matrix.det_mul, det_polyCFMat, det_polyWordMat, length_prefixWord, pow_succ']

lemma gaussRem_mobius_identity {Θ : LaurentSeries k} (hΘ : IsIrrationalSeries Θ) :
    ∀ m : ℕ,
      polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
        polyToLaurent (gaussFullMat Θ m 1 1) ≠ 0 ∧
      Θ = (polyToLaurent (gaussFullMat Θ m 0 0) * gaussRem Θ (m + 1) +
            polyToLaurent (gaussFullMat Θ m 0 1)) /
          (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
            polyToLaurent (gaussFullMat Θ m 1 1)) := by
  intro m
  induction m with
  | zero =>
    have hfrac_ne := (isIrrationalSeries_gaussRem hΘ 0).2
    have hrem1_ne : gaussRem Θ 1 ≠ 0 := inv_ne_zero hfrac_ne
    have h00 : gaussFullMat Θ 0 0 0 = gaussQuot Θ 0 := by simp [gaussFullMat, polyCFMat]
    have h01 : gaussFullMat Θ 0 0 1 = 1 := by simp [gaussFullMat, polyCFMat]
    have h10 : gaussFullMat Θ 0 1 0 = 1 := by simp [gaussFullMat, polyCFMat]
    have h11 : gaussFullMat Θ 0 1 1 = 0 := by simp [gaussFullMat, polyCFMat]
    rw [h00, h01, h10, h11, map_one, map_zero, one_mul, add_zero]
    refine ⟨hrem1_ne, ?_⟩
    have hdecomp := (intPartPoly_add_fracPart Θ).symm
    have hinv : fracPart Θ = (gaussRem Θ 1)⁻¹ := (inv_inv (fracPart Θ)).symm
    calc Θ = polyToLaurent (gaussQuot Θ 0) + (gaussRem Θ 1)⁻¹ := by
          rw [← hinv]; exact hdecomp
      _ = (polyToLaurent (gaussQuot Θ 0) * gaussRem Θ 1 + 1) / gaussRem Θ 1 :=
          field_gauss_zero_eq hrem1_ne
  | succ m ih =>
    rcases ih with ⟨hden_m, hΘ_eq⟩
    have hfrac_ne := (isIrrationalSeries_gaussRem hΘ (m + 1)).2
    have hrem_ne : gaussRem Θ (m + 2) ≠ 0 := inv_ne_zero hfrac_ne
    have hrel : gaussRem Θ (m + 1) =
        polyToLaurent (gaussQuot Θ (m + 1)) + (gaussRem Θ (m + 2))⁻¹ := by
      have := (intPartPoly_add_fracPart (gaussRem Θ (m + 1))).symm
      simpa [gaussQuot, gaussRem] using this
    have hm00 : gaussFullMat Θ (m + 1) 0 0 =
        gaussFullMat Θ m 0 0 * gaussQuot Θ (m + 1) + gaussFullMat Θ m 0 1 := by
      rw [gaussFullMat_succ]; simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : gaussFullMat Θ (m + 1) 0 1 = gaussFullMat Θ m 0 0 := by
      rw [gaussFullMat_succ]; simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hm10 : gaussFullMat Θ (m + 1) 1 0 =
        gaussFullMat Θ m 1 0 * gaussQuot Θ (m + 1) + gaussFullMat Θ m 1 1 := by
      rw [gaussFullMat_succ]; simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hm11 : gaussFullMat Θ (m + 1) 1 1 = gaussFullMat Θ m 1 0 := by
      rw [gaussFullMat_succ]; simp [polyCFMat, Matrix.mul_apply, Fin.sum_univ_two]
    have hden_eq :
        polyToLaurent (gaussFullMat Θ (m + 1) 1 0) * gaussRem Θ (m + 2) +
          polyToLaurent (gaussFullMat Θ (m + 1) 1 1) =
        (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
          polyToLaurent (gaussFullMat Θ m 1 1)) * gaussRem Θ (m + 2) := by
      rw [hm10, hm11, map_add, map_mul, hrel]
      exact field_gauss_step_lin hrem_ne
    have hnum_eq :
        polyToLaurent (gaussFullMat Θ (m + 1) 0 0) * gaussRem Θ (m + 2) +
          polyToLaurent (gaussFullMat Θ (m + 1) 0 1) =
        (polyToLaurent (gaussFullMat Θ m 0 0) * gaussRem Θ (m + 1) +
          polyToLaurent (gaussFullMat Θ m 0 1)) * gaussRem Θ (m + 2) := by
      rw [hm00, hm01, map_add, map_mul, hrel]
      exact field_gauss_step_lin hrem_ne
    refine ⟨by rw [hden_eq]; exact mul_ne_zero hden_m hrem_ne, ?_⟩
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ hrem_ne]
    exact hΘ_eq

/-- Every `Θ ∈ Bad(k((X⁻¹)))` admits a sequence of convergent pairs
`(gaussNum Θ m, gaussDen Θ m)` with uniformly bounded partial-quotient degree `M_Θ ≥ 1`
and exact approximation `‖q_m(X) · Θ‖ = 1 / |q_{m+1}(X)|`. -/
lemma badlyApprox_gauss_convergents {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ m : ℕ,
        gaussDen Θ m ≠ 0 ∧
        m ≤ (gaussDen Θ m).natDegree ∧
        (gaussDen Θ (m + 1)).natDegree =
          (gaussDen Θ m).natDegree + (gaussQuot Θ (m + 1)).natDegree ∧
        1 ≤ (gaussQuot Θ (m + 1)).natDegree ∧
        (gaussQuot Θ (m + 1)).natDegree ≤ M ∧
        laurentNorm (polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m)) =
          1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) ∧
        distToPoly (polyToLaurent (gaussDen Θ m) * Θ) =
          1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) := by
  have hirr : IsIrrationalSeries Θ := isIrrationalSeries_of_isBadlyApprox hΘ
  have hb_pos : ∀ i : ℕ, 1 ≤ (gaussQuot Θ (i + 1)).natDegree :=
    natDegree_gaussQuot_succ_ge_one hirr
  have hexact : ∀ m : ℕ,
      gaussDen Θ m ≠ 0 ∧
      m ≤ (gaussDen Θ m).natDegree ∧
      (gaussDen Θ (m + 1)).natDegree =
        (gaussDen Θ m).natDegree + (gaussQuot Θ (m + 1)).natDegree ∧
      laurentNorm (polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m)) =
        1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) ∧
      distToPoly (polyToLaurent (gaussDen Θ m) * Θ) =
        1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) := by
    intro m
    have hqm_ne : gaussDen Θ m ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb_pos m)
    have hqm1_ne : gaussDen Θ (m + 1) ≠ 0 := wordDen_ne_zero (mem_prefixWord_deg hb_pos (m + 1))
    have hdeg_ge : m ≤ (gaussDen Θ m).natDegree := natDegree_wordDen_prefixWord_ge hb_pos m
    have hdeg_step : (gaussDen Θ (m + 1)).natDegree =
        (gaussDen Θ m).natDegree + (gaussQuot Θ (m + 1)).natDegree :=
      natDegree_wordDen_prefixWord_succ hb_pos m
    rcases gaussRem_mobius_identity hirr m with ⟨hden_L, hΘ_eq⟩
    rcases gaussFullMat_entries Θ m with ⟨hMm00, hMm10, hMm11⟩
    have hdetMm := det_gaussFullMat Θ m
    rw [Matrix.det_fin_two] at hdetMm
    have hrem_id :
        polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m) =
          (-1 : LaurentSeries k) ^ (m + 2) /
            (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
              polyToLaurent (gaussFullMat Θ m 1 1)) := by
      have hcross :
          gaussFullMat Θ m 1 0 * gaussFullMat Θ m 0 1 -
          gaussFullMat Θ m 0 0 * gaussFullMat Θ m 1 1 =
          (-1 : Polynomial k) ^ (m + 2) := by
        rw [pow_succ _ (m + 1), ← hdetMm]; ring
      have hmap := congr_arg (polyToLaurent (k := k)) hcross
      simp only [map_sub, map_mul, map_pow, map_neg, map_one] at hmap
      calc polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m)
          = polyToLaurent (gaussFullMat Θ m 1 0) *
              ((polyToLaurent (gaussFullMat Θ m 0 0) * gaussRem Θ (m + 1) +
                  polyToLaurent (gaussFullMat Θ m 0 1)) /
                (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
                  polyToLaurent (gaussFullMat Θ m 1 1))) -
              polyToLaurent (gaussFullMat Θ m 0 0) := by
                rw [← hMm10, ← hMm00, ← hΘ_eq]
        _ = (-1 : LaurentSeries k) ^ (m + 2) /
              (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
                polyToLaurent (gaussFullMat Θ m 1 1)) :=
              field_gauss_rem_id hden_L hmap
    have ha_ne : gaussQuot Θ (m + 1) ≠ 0 := by
      have := hb_pos m; intro h0; simp [h0] at this
    have hrem_norm : laurentNorm (gaussRem Θ (m + 1)) =
        (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree := by
      have hdecomp := (intPartPoly_add_fracPart (gaussRem Θ (m + 1))).symm
      change gaussRem Θ (m + 1) = polyToLaurent (gaussQuot Θ (m + 1)) + _ at hdecomp
      have hlt : laurentNorm (fracPart (gaussRem Θ (m + 1))) <
          laurentNorm (polyToLaurent (gaussQuot Θ (m + 1))) :=
        lt_of_lt_of_le (laurentNorm_fracPart_lt_one _) (laurentNorm_polyToLaurent_ge_one ha_ne)
      rw [hdecomp, laurentNorm_add_eq_left hlt, laurentNorm_polyToLaurent ha_ne]
    have hden_norm :
        laurentNorm (polyToLaurent (gaussFullMat Θ m 1 0) * gaussRem Θ (m + 1) +
          polyToLaurent (gaussFullMat Θ m 1 1)) =
          laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) := by
      rw [hMm10, hMm11]
      let W := prefixWord (fun i => gaussQuot Θ (i + 1)) m
      have hlt :
          laurentNorm (polyToLaurent (polyWordMat W 0 1)) <
            laurentNorm (polyToLaurent (gaussDen Θ m) * gaussRem Θ (m + 1)) := by
        rw [laurentNorm_mul, laurentNorm_polyToLaurent hqm_ne, hrem_norm, ← pow_add]
        by_cases h01 : polyWordMat W 0 1 = 0
        · simp [h01]
        · rw [laurentNorm_polyToLaurent h01]
          apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
          rcases (polyWordMat_deg_props W (mem_prefixWord_deg hb_pos m)).2.2 with h0 | hlt_w
          · exact absurd h0 h01
          · have hWden : polyWordMat W 0 0 = gaussDen Θ m := rfl
            rw [hWden] at hlt_w
            have := hb_pos m
            omega
      rw [laurentNorm_add_eq_left hlt, laurentNorm_mul, laurentNorm_polyToLaurent hqm_ne,
        hrem_norm, ← pow_add, ← hdeg_step, laurentNorm_polyToLaurent hqm1_ne]
    have hnorm_eq :
        laurentNorm (polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m)) =
          1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) := by
      rw [hrem_id, laurentNorm_div, laurentNorm_neg_one_pow, hden_norm]
    have hdist_eq :
        distToPoly (polyToLaurent (gaussDen Θ m) * Θ) =
          1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) := by
      have hlt1 : 1 / laurentNorm (polyToLaurent (gaussDen Θ (m + 1))) < 1 := by
        rw [laurentNorm_polyToLaurent hqm1_ne, div_lt_one (by positivity)]
        have h1 : 1 ≤ (gaussDen Θ (m + 1)).natDegree := by rw [hdeg_step]; have := hb_pos m; omega
        calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (gaussDen Θ (m + 1)).natDegree := pow_le_pow_right₀ (by norm_num) h1
      have hsp : polyToLaurent (gaussDen Θ m) * Θ =
          (polyToLaurent (gaussDen Θ m) * Θ - polyToLaurent (gaussNum Θ m)) +
            polyToLaurent (gaussNum Θ m) := by ring
      rw [hsp, distToPoly_add_polyToLaurent,
        distToPoly_eq_norm_of_lt_one (by rw [hnorm_eq]; exact hlt1), hnorm_eq]
    exact ⟨hqm_ne, hdeg_ge, hdeg_step, hnorm_eq, hdist_eq⟩
  rcases hΘ with ⟨c, hc, hbad⟩
  rcases exists_nat_gt (1 / c) with ⟨K₀, hK₀⟩
  refine ⟨max 1 K₀, le_max_left _ _, fun m => ?_⟩
  rcases hexact m with ⟨hqm_ne, hdeg_ge, hdeg_step, hnorm_eq, hdist_eq⟩
  refine ⟨hqm_ne, hdeg_ge, hdeg_step, hb_pos m, ?_, hnorm_eq, hdist_eq⟩
  have hle_c := hbad (gaussDen Θ m) hqm_ne
  have hqm1_ne : gaussDen Θ (m + 1) ≠ 0 := (hexact (m + 1)).1
  rw [hdist_eq, laurentNorm_polyToLaurent hqm_ne, laurentNorm_polyToLaurent hqm1_ne,
    hdeg_step, pow_add] at hle_c
  have hcancel :
      (2 : ℝ) ^ (gaussDen Θ m).natDegree *
        (1 / ((2 : ℝ) ^ (gaussDen Θ m).natDegree * (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree)) =
      1 / (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree := by
    have hpos_m : (2 : ℝ) ^ (gaussDen Θ m).natDegree ≠ 0 := by positivity
    have hpos_a : (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree ≠ 0 := by positivity
    field_simp [hpos_m, hpos_a]
  rw [hcancel] at hle_c
  have hpow_le : (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree ≤ 1 / c := by
    rw [le_div_iff₀ hc]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree := by positivity
    rw [le_div_iff₀ hpos2] at hle_c
    linarith
  have hnat_lt : (gaussQuot Θ (m + 1)).natDegree < K₀ := by
    by_contra hge
    have hge' : K₀ ≤ (gaussQuot Θ (m + 1)).natDegree := le_of_not_gt hge
    have h1 : (K₀ : ℝ) ≤ (2 : ℝ) ^ K₀ := nat_cast_le_two_pow K₀
    have h2 : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ (gaussQuot Θ (m + 1)).natDegree :=
      pow_le_pow_right₀ (by norm_num) hge'
    linarith
  exact le_trans hnat_lt.le (le_max_right 1 K₀)

end GaussConvergents

end TruthMines.PowerSeriesLittlewood
