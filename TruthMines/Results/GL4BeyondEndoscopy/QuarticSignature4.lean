-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-!
# Three-Torus Quartic Signature Partition and Vandermonde Discriminant Classification

Establishes the algebraic and signature-partition foundation of **Clause (3)** of
`Claim.gl4_beyond_endoscopy_isolation` on the regular quartic Hitchin–Steinberg base
`{quarticDiscPoly b c ≠ 0, c ≠ 0}`:

1. **Universal Vieta–Vandermonde discriminant identity**:
   For `P(X) = (X - z₀)(X - z₁)(X - z₂)(X - z₃) = steinbergCharPoly 4 b c`,
   `quarticDiscPoly b c = ((z₀ - z₁)(z₀ - z₂)(z₀ - z₃)(z₁ - z₂)(z₁ - z₃)(z₂ - z₃))²`.
2. **Exact characteristic polynomials & strict signature classification on `T_{4,0}, T_{2,1}, T_{0,2}`**:
   - Every regular `t : splitTorus4` with `charpoly = steinbergCharPoly 4 b c` satisfies
     `0 < quarticDiscPoly b c` and `IsSplitQuarticPoint b c`.
   - Every regular `t : mixedTorus4` with `charpoly = steinbergCharPoly 4 b c` satisfies
     `quarticDiscPoly b c < 0` (`IsMixedQuarticPoint b c`).
   - Every regular `t : ellipticTorus4` with `charpoly = steinbergCharPoly 4 b c` satisfies
     `0 < quarticDiscPoly b c` and `IsEllipticQuarticPoint b c`.
3. **Mutual exclusivity & complete three-torus cover**:
   `Ω_{4, 0}(c)`, `Ω_{2, 1}(c)`, and `Ω_{0, 2}(c)` are pairwise disjoint and every regular
   `(b, c)` with `quarticDiscPoly b c ≠ 0` and `c ≠ 0` lies in one of the three chambers together
   with a concrete torus representative in `splitTorus4`, `mixedTorus4`, or `ellipticTorus4`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open Matrix MeasureTheory MeasureTheory.Measure Polynomial Set Topology
open scoped BigOperators Classical ENNReal Matrix Matrix.Norms.Operator Polynomial Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

noncomputable section

/-! ## 1. Expansion of `steinbergCharPoly 4` and Universal Vieta–Vandermonde Identity -/

/-- Explicit degree-4 expansion `steinbergCharPoly 4 b c = X^4 - b₀ X^3 + b₁ X^2 - b₂ X + c`. -/
lemma steinbergCharPoly4_eq {R : Type*} [CommRing R] (b : Fin 3 → R) (c : R) :
    steinbergCharPoly 4 b c =
      X ^ 4 - C (b 0) * X ^ 3 + C (b 1) * X ^ 2 - C (b 2) * X + C c := by
  unfold steinbergCharPoly
  change X ^ 4 + (∑ i : Fin 3, C ((-1 : R) ^ ((i : ℕ) + 1) * b i) * X ^ (3 - (i : ℕ))) +
    C ((-1 : R) ^ 4 * c) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Two quartic `steinbergCharPoly 4` polynomials over a commutative ring are equal if and only if
their coefficient tuples `(b, c)` are equal. -/
lemma steinbergCharPoly4_inj {R : Type*} [CommRing R]
    {b b' : Fin 3 → R} {c c' : R}
    (h : steinbergCharPoly 4 b c = steinbergCharPoly 4 b' c') :
    b = b' ∧ c = c' := by
  rw [steinbergCharPoly4_eq, steinbergCharPoly4_eq] at h
  have hc0 := congrArg (fun P : R[X] => P.coeff 0) h
  have hc1 := congrArg (fun P : R[X] => P.coeff 1) h
  have hc2 := congrArg (fun P : R[X] => P.coeff 2) h
  have hc3 := congrArg (fun P : R[X] => P.coeff 3) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0 hc1 hc2 hc3
  norm_num at hc0 hc1 hc2 hc3
  refine ⟨?_, hc0⟩
  ext i
  fin_cases i
  · exact hc3
  · exact hc2
  · exact hc1

/-- Vieta symmetric coefficient tuple `(b₀, b₁, b₂)` of four roots `(z₀, z₁, z₂, z₃)`. -/
def vietaQuarticB {R : Type*} [CommRing R] (z₀ z₁ z₂ z₃ : R) : Fin 3 → R :=
  ![z₀ + z₁ + z₂ + z₃,
    z₀ * z₁ + z₀ * z₂ + z₀ * z₃ + z₁ * z₂ + z₁ * z₃ + z₂ * z₃,
    z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃]

/-- Vieta factorization `(X - z₀)(X - z₁)(X - z₂)(X - z₃) = steinbergCharPoly 4 (vietaQuarticB ...) (z₀ z₁ z₂ z₃)`. -/
lemma steinbergCharPoly4_vieta {R : Type*} [CommRing R] (z₀ z₁ z₂ z₃ : R) :
    (X - C z₀) * (X - C z₁) * (X - C z₂) * (X - C z₃) =
      steinbergCharPoly 4 (vietaQuarticB z₀ z₁ z₂ z₃) (z₀ * z₁ * z₂ * z₃) := by
  rw [steinbergCharPoly4_eq]
  have h0 : vietaQuarticB z₀ z₁ z₂ z₃ 0 = z₀ + z₁ + z₂ + z₃ := rfl
  have h1 : vietaQuarticB z₀ z₁ z₂ z₃ 1 =
      z₀ * z₁ + z₀ * z₂ + z₀ * z₃ + z₁ * z₂ + z₁ * z₃ + z₂ * z₃ := rfl
  have h2 : vietaQuarticB z₀ z₁ z₂ z₃ 2 =
      z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃ := rfl
  rw [h0, h1, h2]
  simp only [map_add, map_mul]
  ring

/-- **Universal Vieta–Vandermonde quartic discriminant identity**:
`quarticDiscPoly (vietaQuarticB z₀ z₁ z₂ z₃) (z₀ z₁ z₂ z₃) = ∏_{0 ≤ i < j < 4} (z_i - z_j)^2`. -/
theorem quarticDiscPoly_vieta {R : Type*} [CommRing R] (z₀ z₁ z₂ z₃ : R) :
    quarticDiscPoly (vietaQuarticB z₀ z₁ z₂ z₃) (z₀ * z₁ * z₂ * z₃) =
      ((z₀ - z₁) * (z₀ - z₂) * (z₀ - z₃) * (z₁ - z₂) * (z₁ - z₃) * (z₂ - z₃)) ^ 2 := by
  unfold quarticDiscPoly
  have h0 : vietaQuarticB z₀ z₁ z₂ z₃ 0 = z₀ + z₁ + z₂ + z₃ := rfl
  have h1 : vietaQuarticB z₀ z₁ z₂ z₃ 1 =
      z₀ * z₁ + z₀ * z₂ + z₀ * z₃ + z₁ * z₂ + z₁ * z₃ + z₂ * z₃ := rfl
  have h2 : vietaQuarticB z₀ z₁ z₂ z₃ 2 =
      z₀ * z₁ * z₂ + z₀ * z₁ * z₃ + z₀ * z₂ * z₃ + z₁ * z₂ * z₃ := rfl
  rw [h0, h1, h2]
  ring

lemma map_steinbergCharPoly4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Fin 3 → R) (c : R) :
    (steinbergCharPoly 4 b c).map φ =
      steinbergCharPoly 4 (fun i => φ (b i)) (φ c) := by
  rw [steinbergCharPoly4_eq, steinbergCharPoly4_eq]
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

lemma map_quarticDiscPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : Fin 3 → R) (c : R) :
    φ (quarticDiscPoly b c) = quarticDiscPoly (fun i => φ (b i)) (φ c) := by
  unfold quarticDiscPoly
  simp [map_add, map_sub, map_mul, map_pow, map_ofNat]

/-! ## 2. Mutual Exclusivity of `IsSplitQuarticPoint`, `IsMixedQuarticPoint`, `IsEllipticQuarticPoint` -/

/-- When `steinbergCharPoly 4 b c` splits into four real roots `u₀, u₁, u₂, u₃`, its discriminant is
a square in `ℝ` (`0 ≤ quarticDiscPoly b c`). -/
lemma quarticDiscPoly_pos_of_four_real_roots {b : Fin 3 → ℝ} {c : ℝ}
    (hD : quarticDiscPoly b c ≠ 0) (u₀ u₁ u₂ u₃ : ℝ)
    (hP : (X - C u₀) * (X - C u₁) * (X - C u₂) * (X - C u₃) = steinbergCharPoly 4 b c) :
    0 < quarticDiscPoly b c := by
  rw [steinbergCharPoly4_vieta] at hP
  obtain ⟨rfl, rfl⟩ := steinbergCharPoly4_inj hP.symm
  rw [quarticDiscPoly_vieta] at hD ⊢
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hD)

/-- Characteristic polynomial of `splitTorusHom4 d` (`d : Fin 4 → ℝˣ`). -/
lemma charpoly_splitTorusHom4 (d : Fin 4 → ℝˣ) :
    (splitTorusHom4 d).val.charpoly =
      (X - C (d 0 : ℝ)) * (X - C (d 1 : ℝ)) * (X - C (d 2 : ℝ)) * (X - C (d 3 : ℝ)) := by
  change (Matrix.diagonal (fun i : Fin 4 => (d i : ℝ))).charpoly = _
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_four]

/-- Characteristic polynomial of `mixedMat4 u₀ u₁ z` over `ℝ`. -/
lemma charpoly_mixedMat4 (u₀ u₁ : ℝ) (z : ℂ) :
    (mixedMat4 u₀ u₁ z).charpoly =
      (X - C u₀) * (X - C u₁) *
        (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)) := by
  let M := (mixedMat4 u₀ u₁ z).charmatrix
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three]
  change (-1) ^ (0 : ℕ) * M 0 0 *
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
       M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1) ^ (1 : ℕ) * M 0 1 *
      (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
       M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1) ^ (2 : ℕ) * M 0 2 *
      (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
       M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1) ^ (3 : ℕ) * M 0 3 *
      (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
       M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) = _
  have hM :
      M 0 0 = X - C u₀ ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 0 = 0 ∧ M 1 1 = X - C u₁ ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = X - C z.re ∧ M 2 3 = C z.im ∧
      M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = -C z.im ∧ M 3 3 = X - C z.re := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [M, Matrix.charmatrix, mixedMat4]
  rcases hM with ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Characteristic polynomial of `ellipticMat4 z₁ z₂` over `ℝ`. -/
lemma charpoly_ellipticMat4 (z₁ z₂ : ℂ) :
    (ellipticMat4 z₁ z₂).charpoly =
      (X ^ 2 - C (2 * z₁.re) * X + C (z₁.re ^ 2 + z₁.im ^ 2)) *
        (X ^ 2 - C (2 * z₂.re) * X + C (z₂.re ^ 2 + z₂.im ^ 2)) := by
  let M := (ellipticMat4 z₁ z₂).charmatrix
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three]
  change (-1) ^ (0 : ℕ) * M 0 0 *
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
       M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
    (-1) ^ (1 : ℕ) * M 0 1 *
      (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 - M 1 2 * M 2 0 * M 3 3 +
       M 1 2 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
    (-1) ^ (2 : ℕ) * M 0 2 *
      (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 - M 1 1 * M 2 0 * M 3 3 +
       M 1 1 * M 2 3 * M 3 0 + M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) +
    (-1) ^ (3 : ℕ) * M 0 3 *
      (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 - M 1 1 * M 2 0 * M 3 2 +
       M 1 1 * M 2 2 * M 3 0 + M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) = _
  have hM :
      M 0 0 = X - C z₁.re ∧ M 0 1 = C z₁.im ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧
      M 1 0 = -C z₁.im ∧ M 1 1 = X - C z₁.re ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧
      M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = X - C z₂.re ∧ M 2 3 = C z₂.im ∧
      M 3 0 = 0 ∧ M 3 1 = 0 ∧ M 3 2 = -C z₂.im ∧ M 3 3 = X - C z₂.re := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [M, Matrix.charmatrix, ellipticMat4]
  rcases hM with ⟨e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Every regular `t : splitTorus4` with `charpoly = steinbergCharPoly 4 b c` lies in the split
signature chamber `IsSplitQuarticPoint b c` and satisfies `0 < quarticDiscPoly b c`. -/
theorem isSplitQuarticPoint_of_splitTorus4 {b : Fin 3 → ℝ} {c : ℝ}
    (hD : quarticDiscPoly b c ≠ 0) (t : splitTorus4)
    (ht : t.val.val.charpoly = steinbergCharPoly 4 b c) :
    IsSplitQuarticPoint b c ∧ 0 < quarticDiscPoly b c := by
  rcases t with ⟨_, d, rfl⟩
  rw [charpoly_splitTorusHom4] at ht
  have hpos : 0 < quarticDiscPoly b c := by
    rw [steinbergCharPoly4_vieta] at ht
    obtain ⟨hb_eq, hc_eq⟩ := steinbergCharPoly4_inj ht
    rw [← hb_eq, ← hc_eq] at hD ⊢
    rw [quarticDiscPoly_vieta] at hD ⊢
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hD)
  refine ⟨⟨hD, fun z hz => ?_⟩, hpos⟩
  have hev : Polynomial.eval₂ (algebraMap ℝ ℂ) z (steinbergCharPoly 4 b c) = 0 := hz
  rw [← ht] at hev
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, Algebra.algebraMap_eq_smul_one] at hev
  have hmul : (z - ((d 0 : ℝ) : ℂ)) * (z - ((d 1 : ℝ) : ℂ)) *
      (z - ((d 2 : ℝ) : ℂ)) * (z - ((d 3 : ℝ) : ℂ)) = 0 := by
    simpa using hev
  rcases mul_eq_zero.mp hmul with h012 | h3
  · rcases mul_eq_zero.mp h012 with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · rw [sub_eq_zero.mp h0]; simp
      · rw [sub_eq_zero.mp h1]; simp
    · rw [sub_eq_zero.mp h2]; simp
  · rw [sub_eq_zero.mp h3]; simp

/-- Over `ℂ`, `X^2 - 2 Re(z) X + (Re(z)^2 + Im(z)^2) = (X - z)(X - conj z)`. -/
private lemma map_real_quad_conj_factor (z : ℂ) :
    (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)).map (algebraMap ℝ ℂ) =
      (X - C z) * (X - C (starRingEnd ℂ z)) := by
  apply Polynomial.ext
  intro n
  have hadd : z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hmul : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hpoly : (X - C z) * (X - C (starRingEnd ℂ z)) =
      X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) := by
    simp only [map_add, map_mul]; ring
  rw [hpoly, hadd, hmul]
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

/-- Every regular `t : mixedTorus4` with `charpoly = steinbergCharPoly 4 b c` lies in the mixed
signature chamber `IsMixedQuarticPoint b c` (`quarticDiscPoly b c < 0`). -/
theorem isMixedQuarticPoint_of_mixedTorus4 {b : Fin 3 → ℝ} {c : ℝ}
    (hD : quarticDiscPoly b c ≠ 0) (t : mixedTorus4)
    (ht : t.val.val.charpoly = steinbergCharPoly 4 b c) :
    IsMixedQuarticPoint b c := by
  rcases t with ⟨_, ⟨u₀, u₁, z⟩, rfl⟩
  change quarticDiscPoly b c < 0
  have htC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht
  change ((mixedMat4 (u₀ : ℝ) (u₁ : ℝ) (z : ℂ)).charpoly).map (algebraMap ℝ ℂ) =
    (steinbergCharPoly 4 b c).map (algebraMap ℝ ℂ) at htC
  rw [charpoly_mixedMat4, Polynomial.map_mul, Polynomial.map_mul,
      map_real_quad_conj_factor, map_steinbergCharPoly4] at htC
  have hlin (r : ℝ) : (X - C r).map (algebraMap ℝ ℂ) = X - C (r : ℂ) := by simp
  rw [hlin (u₀ : ℝ), hlin (u₁ : ℝ), ← mul_assoc,
      steinbergCharPoly4_vieta ((u₀ : ℝ) : ℂ) ((u₁ : ℝ) : ℂ) (z : ℂ) (starRingEnd ℂ (z : ℂ))] at htC
  obtain ⟨hbC, hcC⟩ := steinbergCharPoly4_inj htC
  have hDC : ((quarticDiscPoly b c : ℝ) : ℂ) =
      ((-4 * (z : ℂ).im ^ 2 * ((u₀ : ℝ) - (u₁ : ℝ)) ^ 2 *
        (((u₀ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 *
        (((u₁ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hm : (algebraMap ℝ ℂ) (quarticDiscPoly b c) =
        quarticDiscPoly (fun i => (algebraMap ℝ ℂ) (b i)) ((algebraMap ℝ ℂ) c) :=
      map_quarticDiscPoly (algebraMap ℝ ℂ) b c
    change (algebraMap ℝ ℂ) (quarticDiscPoly b c) = _
    rw [hm, ← hbC, ← hcC, quarticDiscPoly_vieta]
    apply Complex.ext <;> simp [sq] <;> ring
  have hDR : quarticDiscPoly b c =
      -4 * (z : ℂ).im ^ 2 * ((u₀ : ℝ) - (u₁ : ℝ)) ^ 2 *
        (((u₀ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 *
        (((u₁ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 :=
    Complex.ofReal_injective hDC
  have hle : quarticDiscPoly b c ≤ 0 := by
    rw [hDR]
    have hnn : 0 ≤ 4 * (z : ℂ).im ^ 2 * ((u₀ : ℝ) - (u₁ : ℝ)) ^ 2 *
        (((u₀ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 *
        (((u₁ : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2) ^ 2 := by positivity
    linarith
  exact lt_of_le_of_ne hle hD

/-- Every regular `t : ellipticTorus4` with `charpoly = steinbergCharPoly 4 b c` lies in the
elliptic signature chamber `IsEllipticQuarticPoint b c` and satisfies `0 < quarticDiscPoly b c`. -/
theorem isEllipticQuarticPoint_of_ellipticTorus4 {b : Fin 3 → ℝ} {c : ℝ}
    (hD : quarticDiscPoly b c ≠ 0) (t : ellipticTorus4)
    (ht : t.val.val.charpoly = steinbergCharPoly 4 b c) :
    IsEllipticQuarticPoint b c ∧ 0 < quarticDiscPoly b c := by
  rcases t with ⟨_, ⟨z₁, z₂⟩, rfl⟩
  have htC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht
  change ((ellipticMat4 (z₁ : ℂ) (z₂ : ℂ)).charpoly).map (algebraMap ℝ ℂ) =
    (steinbergCharPoly 4 b c).map (algebraMap ℝ ℂ) at htC
  rw [charpoly_ellipticMat4, Polynomial.map_mul,
      map_real_quad_conj_factor (z₁ : ℂ), map_real_quad_conj_factor (z₂ : ℂ),
      ← mul_assoc,
      steinbergCharPoly4_vieta (z₁ : ℂ) (starRingEnd ℂ (z₁ : ℂ))
        (z₂ : ℂ) (starRingEnd ℂ (z₂ : ℂ)),
      map_steinbergCharPoly4] at htC
  obtain ⟨hbC, hcC⟩ := steinbergCharPoly4_inj htC
  let w₁ : ℂ := z₁
  let w₂ : ℂ := z₂
  have hDC : ((quarticDiscPoly b c : ℝ) : ℂ) =
      ((16 * w₁.im ^ 2 * w₂.im ^ 2 *
        ((w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2) ^ 2 *
        ((w₁.re - w₂.re) ^ 2 + (w₁.im + w₂.im) ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hm : (algebraMap ℝ ℂ) (quarticDiscPoly b c) =
        quarticDiscPoly (fun i => (algebraMap ℝ ℂ) (b i)) ((algebraMap ℝ ℂ) c) :=
      map_quarticDiscPoly (algebraMap ℝ ℂ) b c
    change (algebraMap ℝ ℂ) (quarticDiscPoly b c) = _
    rw [hm, ← hbC, ← hcC, quarticDiscPoly_vieta]
    dsimp [w₁, w₂]
    apply Complex.ext <;> simp [sq] <;> ring
  have hDR : quarticDiscPoly b c =
      16 * w₁.im ^ 2 * w₂.im ^ 2 *
        ((w₁.re - w₂.re) ^ 2 + (w₁.im - w₂.im) ^ 2) ^ 2 *
        ((w₁.re - w₂.re) ^ 2 + (w₁.im + w₂.im) ^ 2) ^ 2 :=
    Complex.ofReal_injective hDC
  have him1 : w₁.im ≠ 0 := fun h0 => hD (by rw [hDR, h0]; ring)
  have him2 : w₂.im ≠ 0 := fun h0 => hD (by rw [hDR, h0]; ring)
  have hpos : 0 < quarticDiscPoly b c := by
    refine lt_of_le_of_ne ?_ (Ne.symm hD)
    rw [hDR]; positivity
  refine ⟨⟨hD, fun x hx => ?_⟩, hpos⟩
  rw [← ht] at hx
  change (ellipticMat4 w₁ w₂).charpoly.eval x = 0 at hx
  rw [charpoly_ellipticMat4, eval_mul] at hx
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
  rcases mul_eq_zero.mp hx with hq1 | hq2
  · have hsq : (x - w₁.re) ^ 2 + w₁.im ^ 2 = 0 := by linarith
    have : w₁.im ^ 2 > 0 := sq_pos_of_ne_zero him1
    nlinarith [sq_nonneg (x - w₁.re)]
  · have hsq : (x - w₂.re) ^ 2 + w₂.im ^ 2 = 0 := by linarith
    have : w₂.im ^ 2 > 0 := sq_pos_of_ne_zero him2
    nlinarith [sq_nonneg (x - w₂.re)]

/-! ## 3. Complete Three-Torus Factorization and Mutual Exclusivity -/

private lemma steinbergCharPoly4_monic_deg_eval0 (b : Fin 3 → ℝ) (c : ℝ) :
    (steinbergCharPoly 4 b c).Monic ∧
    (steinbergCharPoly 4 b c).natDegree = 4 ∧
    (steinbergCharPoly 4 b c).eval 0 = c := by
  have hc4 : (steinbergCharPoly 4 b c).coeff 4 = 1 := by
    rw [steinbergCharPoly4_eq]
    simp [coeff_X_pow]
  have hgt : ∀ n : ℕ, 4 < n → (steinbergCharPoly 4 b c).coeff n = 0 := by
    intro n hn
    rw [steinbergCharPoly4_eq]
    have h4 : n ≠ 4 := by omega
    have h3 : n ≠ 3 := by omega
    have h2 : n ≠ 2 := by omega
    have h1 : 1 ≠ n := by omega
    have h0 : n ≠ 0 := by omega
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      h4, h3, h2, h1, h0, ite_false, mul_zero, add_zero, sub_zero]
  have hdeg : (steinbergCharPoly 4 b c).natDegree = 4 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (by rw [hc4]; exact one_ne_zero)
  have hmon : (steinbergCharPoly 4 b c).Monic := by
    rw [Monic.def, leadingCoeff, hdeg, hc4]
  have hev0 : (steinbergCharPoly 4 b c).eval 0 = c := by
    rw [steinbergCharPoly4_eq]
    simp
  exact ⟨hmon, hdeg, hev0⟩

private lemma eval₂_real_complex_ofReal (Q : ℝ[X]) (x : ℝ) :
    Polynomial.eval₂ (algebraMap ℝ ℂ) (x : ℂ) Q = ((Polynomial.eval x Q : ℝ) : ℂ) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [eval₂_add, Polynomial.eval_add, hp, hq, Complex.ofReal_add]
  | monomial n a =>
      rw [eval₂_monomial, Polynomial.eval_monomial]
      change (a : ℂ) * (x : ℂ) ^ n = ((a * x ^ n : ℝ) : ℂ)
      push_cast; rfl

private lemma exists_real_or_nonreal_root {Q : ℝ[X]} (hQ : Q.Monic) (hd : 0 < Q.natDegree) :
    (∃ u : ℝ, Q.eval u = 0) ∨
      (∃ z : ℂ, z.im ≠ 0 ∧ Polynomial.eval₂ (algebraMap ℝ ℂ) z Q = 0) := by
  let QC : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  have hQC_deg : QC.natDegree = Q.natDegree := hQ.natDegree_map (algebraMap ℝ ℂ)
  have hne : QC.degree ≠ 0 :=
    (natDegree_pos_iff_degree_pos.mp (hQC_deg ▸ hd)).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root QC hne
  have hev : Polynomial.eval₂ (algebraMap ℝ ℂ) z Q = 0 := by
    simpa [QC, eval_map] using hz
  by_cases him : z.im = 0
  · left
    refine ⟨z.re, ?_⟩
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
    rw [hz_eq, eval₂_real_complex_ofReal] at hev
    exact Complex.ofReal_eq_zero.mp hev
  · exact Or.inr ⟨z, him, hev⟩

private lemma monic_natDegree_zero_eq_one {R : ℝ[X]} (hR : R.Monic) (hd : R.natDegree = 0) :
    R = 1 := by
  ext m
  cases m with
  | zero =>
      have hl : R.coeff 0 = R.leadingCoeff := by rw [leadingCoeff, hd]
      rw [hl, hR.leadingCoeff, coeff_one_zero]
  | succ k =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_one]

private lemma monic_natDegree_one_eq_X_sub_C {R : ℝ[X]} (hR : R.Monic) (hd : R.natDegree = 1) :
    ∃ u : ℝ, R = X - C u := by
  refine ⟨-R.coeff 0, ?_⟩
  ext m
  cases m with
  | zero => simp
  | succ k =>
      cases k with
      | zero =>
          have hl : R.coeff 1 = R.leadingCoeff := by rw [leadingCoeff, hd]
          simp [hl, hR.leadingCoeff]
      | succ j =>
          have hgt : R.natDegree < j + 2 := by omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]
          have hne1 : 1 ≠ j + 1 + 1 := by omega
          simp only [coeff_sub, coeff_X, coeff_C, hne1, Nat.succ_ne_zero, ite_false, sub_zero]

private lemma real_linear_factor_of_root {Q : ℝ[X]} {n : ℕ} {u : ℝ}
    (hQ : Q.Monic) (hd : Q.natDegree = n + 1) (hu : Q.eval u = 0) :
    ∃ R : ℝ[X], R.Monic ∧ R.natDegree = n ∧ Q = (X - C u) * R := by
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hu
  have hX : (X - C u).Monic := monic_X_sub_C u
  have hR_ne : R ≠ 0 := fun h0 => hQ.ne_zero (by rw [hR, h0, mul_zero])
  have hR_monic : R.Monic := by
    rw [Monic.def]
    have hl := congrArg leadingCoeff hR
    rw [hQ.leadingCoeff, leadingCoeff_mul, hX.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hR_deg : R.natDegree = n := by
    have hnd := congrArg natDegree hR
    rw [hd, natDegree_mul hX.ne_zero hR_ne, natDegree_X_sub_C] at hnd
    omega
  exact ⟨R, hR_monic, hR_deg, hR⟩

private lemma real_quad_factor_of_nonreal_root {Q : ℝ[X]} {n : ℕ} {z : ℂ}
    (hQ : Q.Monic) (hd : Q.natDegree = n + 2) (hz_im : z.im ≠ 0)
    (hz : Polynomial.eval₂ (algebraMap ℝ ℂ) z Q = 0) :
    ∃ R : ℝ[X], R.Monic ∧ R.natDegree = n ∧
      Q = (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)) * R := by
  let F : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)
  have hFc2 : F.coeff 2 = 1 := by
    simp only [F, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hFgt : ∀ m : ℕ, 2 < m → F.coeff m = 0 := by
    intro m hm
    have h2 : m ≠ 2 := by omega
    have h1 : 1 ≠ m := by omega
    have h0 : m ≠ 0 := by omega
    simp only [F, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      h2, h1, h0, ite_false, mul_zero, add_zero, sub_zero]
  have hF_deg : F.natDegree = 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr hFgt)
      (by rw [hFc2]; exact one_ne_zero)
  have hF_monic : F.Monic := by rw [Monic.def, leadingCoeff, hF_deg, hFc2]
  let R : ℝ[X] := Q /ₘ F
  let M : ℝ[X] := Q %ₘ F
  have hdiv : M + F * R = Q := Polynomial.modByMonic_add_div Q F
  have hM_lt : M.degree < ((2 : ℕ) : WithBot ℕ) := by
    have hlt := Polynomial.degree_modByMonic_lt Q hF_monic
    rwa [degree_eq_natDegree hF_monic.ne_zero, hF_deg] at hlt
  have hM_eq : M = C (M.coeff 1) * X + C (M.coeff 0) := by
    ext m
    cases m with
    | zero => simp
    | succ k =>
        cases k with
        | zero => simp
        | succ j =>
            have h2j : 2 ≤ j + 2 := by omega
            have hle : ((2 : ℕ) : WithBot ℕ) ≤ ((j + 2 : ℕ) : WithBot ℕ) :=
              WithBot.coe_le_coe.mpr h2j
            rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hM_lt hle)]
            have hne1 : 1 ≠ j + 1 + 1 := by omega
            simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, hne1, Nat.succ_ne_zero,
              ite_false, mul_zero, add_zero]
  have hF_ev : Polynomial.eval₂ (algebraMap ℝ ℂ) z F = 0 := by
    rw [← eval_map, map_real_quad_conj_factor z]
    simp
  have hM_ev : Polynomial.eval₂ (algebraMap ℝ ℂ) z M = 0 := by
    have hsum := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z) hdiv
    rw [eval₂_add, eval₂_mul, hF_ev, zero_mul, add_zero, hz] at hsum
    exact hsum
  rw [hM_eq] at hM_ev
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, Algebra.algebraMap_eq_smul_one] at hM_ev
  have hlin : (M.coeff 1 : ℂ) * z + (M.coeff 0 : ℂ) = 0 := by simpa using hM_ev
  have him_eq : M.coeff 1 * z.im = 0 := by
    have h := congrArg Complex.im hlin
    simpa using h
  have hc1 : M.coeff 1 = 0 := (mul_eq_zero.mp him_eq).resolve_right hz_im
  have hc0 : M.coeff 0 = 0 := by
    rw [hc1] at hlin
    simpa using hlin
  have hM0 : M = 0 := by rw [hM_eq, hc1, hc0]; simp
  have hQ_eq : Q = F * R := by rw [← hdiv, hM0, zero_add]
  have hR_ne : R ≠ 0 := fun h0 => hQ.ne_zero (by rw [hQ_eq, h0, mul_zero])
  have hR_monic : R.Monic := by
    rw [Monic.def]
    have hl := congrArg leadingCoeff hQ_eq
    rw [hQ.leadingCoeff, leadingCoeff_mul, hF_monic.leadingCoeff, one_mul] at hl
    exact hl.symm
  have hR_deg : R.natDegree = n := by
    have hnd := congrArg natDegree hQ_eq
    rw [hd, natDegree_mul hF_monic.ne_zero hR_ne, hF_deg] at hnd
    omega
  exact ⟨R, hR_monic, hR_deg, hQ_eq⟩

private lemma splitTorus4_of_four_factors {b : Fin 3 → ℝ} {c : ℝ} (hc : c ≠ 0)
    (u₀ u₁ u₂ u₃ : ℝ)
    (hP : steinbergCharPoly 4 b c = (X - C u₀) * (X - C u₁) * (X - C u₂) * (X - C u₃)) :
    ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c := by
  have hev := (steinbergCharPoly4_monic_deg_eval0 b c).2.2
  rw [hP] at hev
  simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at hev
  have hprod : u₀ * u₁ * u₂ * u₃ ≠ 0 := by
    intro h0; apply hc; linarith
  have hu3 : u₃ ≠ 0 := right_ne_zero_of_mul hprod
  have h012 : u₀ * u₁ * u₂ ≠ 0 := left_ne_zero_of_mul hprod
  have hu2 : u₂ ≠ 0 := right_ne_zero_of_mul h012
  have h01 : u₀ * u₁ ≠ 0 := left_ne_zero_of_mul h012
  have hu1 : u₁ ≠ 0 := right_ne_zero_of_mul h01
  have hu0 : u₀ ≠ 0 := left_ne_zero_of_mul h01
  let d : Fin 4 → ℝˣ := ![Units.mk0 u₀ hu0, Units.mk0 u₁ hu1, Units.mk0 u₂ hu2, Units.mk0 u₃ hu3]
  refine ⟨⟨splitTorusHom4 d, d, rfl⟩, ?_⟩
  rw [charpoly_splitTorusHom4, hP]
  rfl

private lemma mixedTorus4_of_factors {b : Fin 3 → ℝ} {c : ℝ} (hc : c ≠ 0)
    (u₀ u₁ : ℝ) (z : ℂ) (hz_im : z.im ≠ 0)
    (hP : steinbergCharPoly 4 b c =
      (X - C u₀) * (X - C u₁) * (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2))) :
    ∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c := by
  have hev := (steinbergCharPoly4_monic_deg_eval0 b c).2.2
  rw [hP] at hev
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hev
  have hprod : u₀ * u₁ * (z.re ^ 2 + z.im ^ 2) ≠ 0 := by
    intro h0; apply hc; linarith
  have hu01 : u₀ * u₁ ≠ 0 := left_ne_zero_of_mul hprod
  have hu0 : u₀ ≠ 0 := left_ne_zero_of_mul hu01
  have hu1 : u₁ ≠ 0 := right_ne_zero_of_mul hu01
  have hz0 : z ≠ 0 := fun h0 => hz_im (by simp [h0])
  let p : ℝˣ × ℝˣ × ℂˣ := (Units.mk0 u₀ hu0, Units.mk0 u₁ hu1, Units.mk0 z hz0)
  refine ⟨⟨mixedTorusHom4 p, p, rfl⟩, ?_⟩
  change (mixedMat4 u₀ u₁ z).charpoly = steinbergCharPoly 4 b c
  rw [charpoly_mixedMat4, hP]

private lemma ellipticTorus4_of_factors {b : Fin 3 → ℝ} {c : ℝ}
    (z₁ z₂ : ℂ) (hz₁_im : z₁.im ≠ 0) (hz₂_im : z₂.im ≠ 0)
    (hP : steinbergCharPoly 4 b c =
      (X ^ 2 - C (2 * z₁.re) * X + C (z₁.re ^ 2 + z₁.im ^ 2)) *
        (X ^ 2 - C (2 * z₂.re) * X + C (z₂.re ^ 2 + z₂.im ^ 2))) :
    ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c := by
  have hz₁ : z₁ ≠ 0 := fun h0 => hz₁_im (by simp [h0])
  have hz₂ : z₂ ≠ 0 := fun h0 => hz₂_im (by simp [h0])
  let p : ℂˣ × ℂˣ := (Units.mk0 z₁ hz₁, Units.mk0 z₂ hz₂)
  refine ⟨⟨ellipticTorusHom4 p, p, rfl⟩, ?_⟩
  change (ellipticMat4 z₁ z₂).charpoly = steinbergCharPoly 4 b c
  rw [charpoly_ellipticMat4, hP]

/-- Every quartic `steinbergCharPoly 4 b c` with `c ≠ 0` is the characteristic polynomial of an
element in `splitTorus4`, `mixedTorus4`, or `ellipticTorus4`. -/
theorem exists_torus4_rep_of_ne_zero (b : Fin 3 → ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
    (∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
    (∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) := by
  obtain ⟨hmon, hdeg, _⟩ := steinbergCharPoly4_monic_deg_eval0 b c
  rcases exists_real_or_nonreal_root hmon (by omega) with ⟨u₀, hu₀⟩ | ⟨z₁, hz₁_im, hz₁⟩
  · obtain ⟨Q₃, hQ₃_mon, hQ₃_deg, hP₃⟩ := real_linear_factor_of_root hmon hdeg hu₀
    rcases exists_real_or_nonreal_root hQ₃_mon (by omega) with ⟨u₁, hu₁⟩ | ⟨z, hz_im, hz⟩
    · obtain ⟨Q₂, hQ₂_mon, hQ₂_deg, hQ₃_eq⟩ := real_linear_factor_of_root hQ₃_mon hQ₃_deg hu₁
      rcases exists_real_or_nonreal_root hQ₂_mon (by omega) with ⟨u₂, hu₂⟩ | ⟨z, hz_im, hz⟩
      · obtain ⟨Q₁, hQ₁_mon, hQ₁_deg, hQ₂_eq⟩ := real_linear_factor_of_root hQ₂_mon hQ₂_deg hu₂
        obtain ⟨u₃, hQ₁_eq⟩ := monic_natDegree_one_eq_X_sub_C hQ₁_mon hQ₁_deg
        left
        refine splitTorus4_of_four_factors hc u₀ u₁ u₂ u₃ ?_
        rw [hP₃, hQ₃_eq, hQ₂_eq, hQ₁_eq]
        ring
      · obtain ⟨Q₀, hQ₀_mon, hQ₀_deg, hQ₂_eq⟩ :=
          real_quad_factor_of_nonreal_root hQ₂_mon hQ₂_deg hz_im hz
        have hQ₀_eq := monic_natDegree_zero_eq_one hQ₀_mon hQ₀_deg
        right; left
        refine mixedTorus4_of_factors hc u₀ u₁ z hz_im ?_
        rw [hP₃, hQ₃_eq, hQ₂_eq, hQ₀_eq]
        ring
    · obtain ⟨Q₁, hQ₁_mon, hQ₁_deg, hQ₃_eq⟩ :=
        real_quad_factor_of_nonreal_root hQ₃_mon hQ₃_deg hz_im hz
      obtain ⟨u₁, hQ₁_eq⟩ := monic_natDegree_one_eq_X_sub_C hQ₁_mon hQ₁_deg
      right; left
      refine mixedTorus4_of_factors hc u₀ u₁ z hz_im ?_
      rw [hP₃, hQ₃_eq, hQ₁_eq]
      ring
  · obtain ⟨Q₂, hQ₂_mon, hQ₂_deg, hP₂⟩ :=
      real_quad_factor_of_nonreal_root hmon hdeg hz₁_im hz₁
    rcases exists_real_or_nonreal_root hQ₂_mon (by omega) with ⟨u₀, hu₀⟩ | ⟨z₂, hz₂_im, hz₂⟩
    · obtain ⟨Q₁, hQ₁_mon, hQ₁_deg, hQ₂_eq⟩ := real_linear_factor_of_root hQ₂_mon hQ₂_deg hu₀
      obtain ⟨u₁, hQ₁_eq⟩ := monic_natDegree_one_eq_X_sub_C hQ₁_mon hQ₁_deg
      right; left
      refine mixedTorus4_of_factors hc u₀ u₁ z₁ hz₁_im ?_
      rw [hP₂, hQ₂_eq, hQ₁_eq]
      ring
    · obtain ⟨Q₀, hQ₀_mon, hQ₀_deg, hQ₂_eq⟩ :=
        real_quad_factor_of_nonreal_root hQ₂_mon hQ₂_deg hz₂_im hz₂
      have hQ₀_eq := monic_natDegree_zero_eq_one hQ₀_mon hQ₀_deg
      right; right
      refine ellipticTorus4_of_factors z₁ z₂ hz₁_im hz₂_im ?_
      rw [hP₂, hQ₂_eq, hQ₀_eq, mul_one]

/-- Pairwise mutual exclusivity of `IsSplitQuarticPoint`, `IsMixedQuarticPoint`, and
`IsEllipticQuarticPoint` across all `(b, c)` (even without `c ≠ 0`). -/
theorem quarticSignature_mutually_exclusive (b : Fin 3 → ℝ) (c : ℝ) :
    ¬ (IsSplitQuarticPoint b c ∧ IsMixedQuarticPoint b c) ∧
    ¬ (IsSplitQuarticPoint b c ∧ IsEllipticQuarticPoint b c) ∧
    ¬ (IsMixedQuarticPoint b c ∧ IsEllipticQuarticPoint b c) := by
  obtain ⟨hmon, hdeg, _⟩ := steinbergCharPoly4_monic_deg_eval0 b c
  have hnot_se : ¬ (IsSplitQuarticPoint b c ∧ IsEllipticQuarticPoint b c) := by
    rintro ⟨hS, hE⟩
    rcases exists_real_or_nonreal_root hmon (by omega) with ⟨u, hu⟩ | ⟨z, hz_im, hz⟩
    · exact hE.2 u hu
    · exact hz_im (hS.2 z hz)
  refine ⟨?_, hnot_se, ?_⟩
  · rintro ⟨hS, hM⟩
    have hD : quarticDiscPoly b c ≠ 0 := hS.1
    rcases exists_real_or_nonreal_root hmon (by omega) with ⟨u₀, hu₀⟩ | ⟨z, hz_im, hz⟩
    · obtain ⟨Q₃, hQ₃_mon, hQ₃_deg, hP₃⟩ := real_linear_factor_of_root hmon hdeg hu₀
      rcases exists_real_or_nonreal_root hQ₃_mon (by omega) with ⟨u₁, hu₁⟩ | ⟨z, hz_im, hz⟩
      · obtain ⟨Q₂, hQ₂_mon, hQ₂_deg, hQ₃_eq⟩ := real_linear_factor_of_root hQ₃_mon hQ₃_deg hu₁
        rcases exists_real_or_nonreal_root hQ₂_mon (by omega) with ⟨u₂, hu₂⟩ | ⟨z, hz_im, hz⟩
        · obtain ⟨Q₁, hQ₁_mon, hQ₁_deg, hQ₂_eq⟩ := real_linear_factor_of_root hQ₂_mon hQ₂_deg hu₂
          obtain ⟨u₃, hQ₁_eq⟩ := monic_natDegree_one_eq_X_sub_C hQ₁_mon hQ₁_deg
          have hpos := quarticDiscPoly_pos_of_four_real_roots hD u₀ u₁ u₂ u₃ (by
            rw [hP₃, hQ₃_eq, hQ₂_eq, hQ₁_eq]; ring)
          exact not_lt.mpr (le_of_lt hpos) hM
        · have hzP : Polynomial.eval₂ (algebraMap ℝ ℂ) z (steinbergCharPoly 4 b c) = 0 := by
            rw [hP₃, hQ₃_eq, eval₂_mul, eval₂_mul, hz, mul_zero, mul_zero]
          exact hz_im (hS.2 z hzP)
      · have hzP : Polynomial.eval₂ (algebraMap ℝ ℂ) z (steinbergCharPoly 4 b c) = 0 := by
          rw [hP₃, eval₂_mul, hz, mul_zero]
        exact hz_im (hS.2 z hzP)
    · exact hz_im (hS.2 z hz)
  · rintro ⟨hM, hE⟩
    have hD : quarticDiscPoly b c ≠ 0 := hE.1
    rcases exists_real_or_nonreal_root hmon (by omega) with ⟨u₀, hu₀⟩ | ⟨z₁, hz₁_im, hz₁⟩
    · exact hE.2 u₀ hu₀
    · obtain ⟨Q₂, hQ₂_mon, hQ₂_deg, hP₂⟩ :=
        real_quad_factor_of_nonreal_root hmon hdeg hz₁_im hz₁
      rcases exists_real_or_nonreal_root hQ₂_mon (by omega) with ⟨u₀, hu₀⟩ | ⟨z₂, hz₂_im, hz₂⟩
      · apply hE.2 u₀
        rw [hP₂, eval_mul, hu₀, mul_zero]
      · obtain ⟨Q₀, hQ₀_mon, hQ₀_deg, hQ₂_eq⟩ :=
          real_quad_factor_of_nonreal_root hQ₂_mon hQ₂_deg hz₂_im hz₂
        have hQ₀_eq := monic_natDegree_zero_eq_one hQ₀_mon hQ₀_deg
        obtain ⟨t, ht⟩ := ellipticTorus4_of_factors z₁ z₂ hz₁_im hz₂_im (by
          rw [hP₂, hQ₂_eq, hQ₀_eq, mul_one])
        have hpos := (isEllipticQuarticPoint_of_ellipticTorus4 hD t ht).2
        exact not_lt.mpr (le_of_lt hpos) hM

/-! ## 4. Involutive Weyl Normalizer Conjugation Invariance and Representative Independence -/

private lemma realGLWeighted4_isHaar : IsHaarMeasure (realGLWeighted 4) := by
  obtain ⟨c, hcFin, hcEq⟩ := exists_realGLHaar_eq_smul_matrixDensity 4
  let _ : IsHaarMeasure (realGLHaar 4) := realGLHaar_isHaar 4
  have hc0 : c ≠ 0 := fun h0 => by
    have hu : (realGLHaar 4) Set.univ = 0 := by rw [hcEq, h0, zero_smul]; simp
    exact (measure_pos_of_nonempty_interior (realGLHaar 4)
      (by simp : (interior (Set.univ : Set RealGL4)).Nonempty)).ne' hu
  have hinv : realGLWeighted 4 = c⁻¹ • realGLHaar 4 := by
    rw [hcEq, smul_smul, ENNReal.inv_mul_cancel hc0 hcFin, one_smul]
  rw [hinv]
  exact Measure.IsHaarMeasure.smul (realGLHaar 4)
    (ENNReal.inv_ne_zero.mpr hcFin) (ENNReal.inv_ne_top.mpr hc0)

/-- General Weyl-involution conjugation invariance of `abelianTorusOrbital4` with respect to
`realQuotientMeasureAbelian4`: if `w ∈ GL_4(ℝ)` satisfies `w * w = 1` and normalizes `H`, then
conjugating `t ∈ H` by `w` preserves `abelianTorusOrbital4` identically. -/
theorem abelianTorusOrbital4_conj_involution
    (H : Subgroup RealGL4) (hH : IsClosed (H : Set RealGL4))
    (hComm : ∀ x y : H, x * y = y * x) (B : Set H) (V : ℝ)
    (f_inf : RealGL4 → ℂ) (w : RealGL4) (hw_sq : w * w = 1)
    (hw_mem : ∀ u : RealGL4, u ∈ H → w * u * w ∈ H) (t : H) :
    abelianTorusOrbital4 H hComm (realQuotientMeasureAbelian4 H hH hComm B V) f_inf
        ⟨w * t.val * w, hw_mem t.val t.2⟩ =
      abelianTorusOrbital4 H hComm (realQuotientMeasureAbelian4 H hH hComm B V) f_inf t := by
  let _ : LocallyCompactSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))
  let _ : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let _ : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let _ : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let _ : SecondCountableTopology H :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : H → RealGL4)).secondCountableTopology
  let _ : BorelSpace H := Subtype.borelSpace _
  let _ : IsHaarMeasure (realGLWeighted 4) := realGLWeighted4_isHaar
  have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
  let ew : H → H := fun u => ⟨w * u.val * w, hw_mem u.val u.2⟩
  have hew_invol : Function.Involutive ew := fun u => Subtype.ext (by
    change w * (w * u.val * w) * w = u.val
    calc w * (w * u.val * w) * w = (w * w) * u.val * (w * w) := by group
      _ = u.val := by simp [hw_sq])
  have hew_mul : ∀ x y : H, ew (x * y) = ew x * ew y := fun x y => Subtype.ext (by
    change w * (x.val * y.val) * w = (w * x.val * w) * (w * y.val * w)
    calc w * (x.val * y.val) * w = w * x.val * (w * w) * y.val * w := by simp [hw_sq, mul_assoc]
      _ = (w * x.val * w) * (w * y.val * w) := by group)
  have hew_cont : Continuous ew :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  have hew_meas : Measurable ew := hew_cont.measurable
  let μ0 : Measure H := Measure.haar
  let Ew : H ≃ᵐ H := ⟨⟨ew, ew, hew_invol, hew_invol⟩, hew_meas, hew_meas⟩
  let _ : SigmaFinite (μ0.map ew) := Ew.sigmaFinite_map
  let _ : IsMulLeftInvariant (μ0.map ew) := ⟨fun g => by
    have hl : Measurable (g * · : H → H) := (continuous_const_mul g).measurable
    have hr : Measurable (ew g * · : H → H) := (continuous_const_mul (ew g)).measurable
    have heq : ((g * · : H → H) ∘ ew) = (ew ∘ (ew g * · : H → H)) := by
      funext x
      change g * ew x = ew (ew g * x)
      rw [hew_mul, hew_invol g]
    rw [Measure.map_map hl hew_meas, heq, ← Measure.map_map hew_meas hr, map_mul_left_eq_self]⟩
  have hμ0_map : μ0.map ew = μ0 := by
    let C : TopologicalSpace.PositiveCompacts H := Classical.choice inferInstance
    let P : TopologicalSpace.PositiveCompacts H :=
      ⟨⟨(C : Set H) ∪ ew '' (C : Set H), C.isCompact.union (C.isCompact.image hew_cont)⟩,
        C.interior_nonempty.mono (interior_mono Set.subset_union_left)⟩
    have hh : ew ⁻¹' (C : Set H) = ew '' (C : Set H) := by
      ext x
      constructor
      · intro hx; exact ⟨ew x, hx, hew_invol x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [hew_invol y] using hy
    have hP : (μ0.map ew) (P : Set H) = μ0 (P : Set H) := by
      rw [Measure.map_apply hew_meas P.isCompact.measurableSet]
      change μ0 (ew ⁻¹' ((C : Set H) ∪ ew '' (C : Set H))) = _
      rw [Set.preimage_union, hh, Set.preimage_image_eq _ hew_invol.injective, Set.union_comm]
      rfl
    exact (haarMeasure_unique (μ0.map ew) P).trans (hP ▸ (haarMeasure_unique μ0 P).symm)
  let c : ℝ := Place.positiveOrOne (V * (μ0.real B)⁻¹)
  let η : Measure H := ENNReal.ofReal c • μ0
  have hc0 : ENNReal.ofReal c ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne'
  let _ : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ0 hc0 ENNReal.ofReal_ne_top
  let _ : IsMulRightInvariant η := ⟨fun g => by
    have hL : Measure.map (g * ·) η = η := map_mul_left_eq_self η g
    have hEq : (· * g : H → H) = (g * ·) := funext fun x => hComm x g
    rwa [hEq]⟩
  have hη_pres : MeasurePreserving ew η η := ⟨hew_meas, by
    ext s hs
    rw [Measure.map_apply hew_meas hs, Measure.smul_apply, ← Measure.map_apply hew_meas hs,
      hμ0_map, Measure.smul_apply]⟩
  let Φw : RealGL4 ⧸ H → RealGL4 ⧸ H :=
    Quotient.lift (fun x : RealGL4 => QuotientGroup.mk (x * w)) (by
      intro x y hxy
      apply QuotientGroup.eq.mpr
      have hmem : x⁻¹ * y ∈ H := QuotientGroup.leftRel_apply.mp hxy
      have hconj : (x * w)⁻¹ * (y * w) = w * (x⁻¹ * y) * w := by
        rw [_root_.mul_inv_rev, hw_inv]; group
      rw [hconj]
      exact hw_mem _ hmem)
  have hΦw_coset (g : RealGL4) : Φw (inverseCoset H g) = inverseCoset H (w * g) := by
    change QuotientGroup.mk (g⁻¹ * w) = QuotientGroup.mk ((w * g)⁻¹)
    rw [_root_.mul_inv_rev, hw_inv]
  have hΦw_invol : Function.Involutive Φw := fun q => by
    obtain ⟨g, rfl⟩ := inverseCoset_surj H q
    rw [hΦw_coset, hΦw_coset, ← mul_assoc, hw_sq, one_mul]
  have hΦw_meas : Measurable Φw :=
    QuotientGroup.measurable_from_quotient.mpr
      (QuotientGroup.measurable_coe.comp (continuous_mul_const w).measurable)
  let ΦwEquiv : (RealGL4 ⧸ H) ≃ᵐ (RealGL4 ⧸ H) :=
    ⟨⟨Φw, Φw, hΦw_invol, hΦw_invol⟩, hΦw_meas, hΦw_meas⟩
  let μQ : Measure (RealGL4 ⧸ H) := Weil.quotientMeasureLCSC H (realGLWeighted 4) η hH
  have hQuotEq : realQuotientMeasureAbelian4 H hH hComm B V = μQ := rfl
  have hμQ_map : μQ.map Φw = μQ := by
    apply Weil.quotientMeasureLCSC_unique H (realGLWeighted 4) η hH (μQ.map Φw)
    intro f hf
    rw [lintegral_map (measurable_leftAverage η hf) hΦw_meas]
    have hfw : Measurable (fun x : RealGL4 => f (w * x)) :=
      hf.comp (continuous_const_mul w).measurable
    have havg_eq (q : RealGL4 ⧸ H) :
        leftAverage H η f (Φw q) = leftAverage H η (fun x => f (w * x)) q := by
      obtain ⟨g, rfl⟩ := inverseCoset_surj H q
      rw [hΦw_coset, leftAverage_projection η hf (w * g),
        leftAverage_projection η hfw g]
      have hfu : Measurable (fun u : H => f (u.val * (w * g))) :=
        hf.comp (measurable_subtype_coe.mul measurable_const)
      rw [← hη_pres.lintegral_comp hfu]
      refine lintegral_congr fun u => ?_
      change f ((w * u.val * w) * (w * g)) = f (w * (u.val * g))
      have hmul_eq : (w * u.val * w) * (w * g) = w * (u.val * g) := by
        calc (w * u.val * w) * (w * g) = w * u.val * (w * w) * g := by group
          _ = w * (u.val * g) := by simp [hw_sq, mul_assoc]
      rw [hmul_eq]
    simp_rw [havg_eq]
    rw [Weil.lintegral_quotientMeasureLCSC H (realGLWeighted 4) η hH hfw]
    exact lintegral_mul_left_eq_self f w
  have hΦw_pres : MeasurePreserving ΦwEquiv μQ μQ := ⟨hΦw_meas, hμQ_map⟩
  rw [abelianTorusOrbital4, abelianTorusOrbital4, hQuotEq]
  rw [← hΦw_pres.integral_comp ΦwEquiv.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  obtain ⟨g, rfl⟩ := inverseCoset_surj H q
  change InverseCoset.descend H _ _ (Φw (inverseCoset H g)) =
    InverseCoset.descend H _ _ (inverseCoset H g)
  rw [hΦw_coset, descend_inverseCoset, descend_inverseCoset]
  have hconj : (w * g)⁻¹ * (w * t.val * w) * (w * g) = g⁻¹ * t.val * g := by
    rw [_root_.mul_inv_rev, hw_inv]
    calc g⁻¹ * w * (w * t.val * w) * (w * g)
        = g⁻¹ * (w * w) * t.val * (w * w) * g := by group
      _ = g⁻¹ * t.val * g := by simp [hw_sq, mul_assoc]
  rw [hconj]

private def permInvMat4 (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if j = σ i then 1 else 0

private lemma permInvMat4_sq {σ : Equiv.Perm (Fin 4)} (hσ : ∀ i : Fin 4, σ (σ i) = i) :
    permInvMat4 σ * permInvMat4 σ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permInvMat4, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (σ i) (fun j => if k = σ j then (1 : ℝ) else 0)]
  simp [hσ i, eq_comm]

private lemma permInvMat4_conj {σ : Equiv.Perm (Fin 4)} (hσ : ∀ i : Fin 4, σ (σ i) = i)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (i k : Fin 4) :
    (permInvMat4 σ * A * permInvMat4 σ) i k = A (σ i) (σ k) := by
  have h1 : ∀ r s : Fin 4, (permInvMat4 σ * A) r s = A (σ r) s := by
    intro r s
    rw [Matrix.mul_apply]
    simp only [permInvMat4, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (σ r) (fun j => A j s)]
    simp
  rw [Matrix.mul_apply]
  simp only [h1, permInvMat4, mul_ite, mul_one, mul_zero]
  have hiff : ∀ j : Fin 4, (k = σ j) ↔ (j = σ k) := fun j =>
    ⟨fun h => by rw [h, hσ j], fun h => by rw [h, hσ k]⟩
  simp_rw [hiff]
  rw [Finset.sum_ite_eq' Finset.univ (σ k) (fun j => A (σ i) j)]
  simp

private def permInvGL4 (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i : Fin 4, σ (σ i) = i) : RealGL4 :=
  ⟨permInvMat4 σ, permInvMat4 σ, permInvMat4_sq hσ, permInvMat4_sq hσ⟩

private lemma permInvGL4_sq (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i : Fin 4, σ (σ i) = i) :
    permInvGL4 σ hσ * permInvGL4 σ hσ = 1 :=
  Units.ext (permInvMat4_sq hσ)

private def diagSignGL4 (s : Fin 4 → ℝ) (hs : ∀ i : Fin 4, s i * s i = 1) : RealGL4 :=
  have hsq : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hs i]
    · simp [h]
  ⟨Matrix.diagonal s, Matrix.diagonal s, hsq, hsq⟩

private lemma diagSignGL4_sq (s : Fin 4 → ℝ) (hs : ∀ i : Fin 4, s i * s i = 1) :
    diagSignGL4 s hs * diagSignGL4 s hs = 1 :=
  Units.ext (by
    change Matrix.diagonal s * Matrix.diagonal s = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [hs i]
    · simp [h])

private lemma splitTorusOrbital4_swap (f_inf : RealGL4 → ℂ) (d : Fin 4 → ℝˣ) (r s : Fin 4) :
    splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ Equiv.swap r s), d ∘ Equiv.swap r s, rfl⟩ =
      splitTorusOrbital4 f_inf ⟨splitTorusHom4 d, d, rfl⟩ := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap r s
  have hσ : ∀ i : Fin 4, σ (σ i) = i := Equiv.swap_apply_self r s
  let w : RealGL4 := permInvGL4 σ hσ
  have hw_conj (a : Fin 4 → ℝˣ) : w * splitTorusHom4 a * w = splitTorusHom4 (a ∘ σ) := by
    apply Units.ext; ext i k
    change (permInvMat4 σ * Matrix.diagonal (fun j => (a j : ℝ)) * permInvMat4 σ) i k =
      Matrix.diagonal (fun j => (a (σ j) : ℝ)) i k
    rw [permInvMat4_conj hσ]
    by_cases h : i = k
    · subst h; simp
    · have hne : σ i ≠ σ k := fun heq => h (σ.injective heq)
      simp [h, hne]
  have hw_mem : ∀ u : RealGL4, u ∈ splitTorus4 → w * u * w ∈ splitTorus4 := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a ∘ σ, (hw_conj a).symm⟩
  have heq_sub : (⟨splitTorusHom4 (d ∘ σ), d ∘ σ, rfl⟩ : splitTorus4) =
      ⟨w * splitTorusHom4 d * w, hw_mem _ ⟨d, rfl⟩⟩ :=
    Subtype.ext (hw_conj d).symm
  rw [heq_sub]
  unfold splitTorusOrbital4 splitTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution splitTorus4 _ _ _ 16 f_inf w
    (permInvGL4_sq σ hσ) hw_mem ⟨splitTorusHom4 d, d, rfl⟩

private lemma splitTorusOrbital4_perm (f_inf : RealGL4 → ℂ) (d : Fin 4 → ℝˣ)
    (σ : Equiv.Perm (Fin 4)) :
    splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ), d ∘ σ, rfl⟩ =
      splitTorusOrbital4 f_inf ⟨splitTorusHom4 d, d, rfl⟩ := by
  let τ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 (σ.symm 0)
  let σ₁ : Equiv.Perm (Fin 4) := σ * τ₀
  have h1_0 : σ₁ 0 = 0 := by simp [σ₁, τ₀]
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 (σ₁.symm 1)
  let σ₂ : Equiv.Perm (Fin 4) := σ₁ * τ₁
  have h2_0 : σ₂ 0 = 0 := by
    have hne : σ₁.symm 1 ≠ 0 := fun h => by
      have := congrArg σ₁ h; simp [h1_0] at this
    have ht0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
    change σ₁ (τ₁ 0) = 0; rw [ht0, h1_0]
  have h2_1 : σ₂ 1 = 1 := by simp [σ₂, τ₁]
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 2 (σ₂.symm 2)
  let σ₃ : Equiv.Perm (Fin 4) := σ₂ * τ₂
  have h3_0 : σ₃ 0 = 0 := by
    have hne : σ₂.symm 2 ≠ 0 := fun h => by
      have := congrArg σ₂ h; simp [h2_0] at this
    have ht0 : τ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
    change σ₂ (τ₂ 0) = 0; rw [ht0, h2_0]
  have h3_1 : σ₃ 1 = 1 := by
    have hne : σ₂.symm 2 ≠ 1 := fun h => by
      have := congrArg σ₂ h; simp [h2_1] at this
    have ht1 : τ₂ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
    change σ₂ (τ₂ 1) = 1; rw [ht1, h2_1]
  have h3_2 : σ₃ 2 = 2 := by simp [σ₃, τ₂]
  have h3_3 : σ₃ 3 = 3 := by
    have h0 : σ₃ 3 ≠ 0 := fun h => by
      have := σ₃.injective (h.trans h3_0.symm); exact absurd this (by decide)
    have h1 : σ₃ 3 ≠ 1 := fun h => by
      have := σ₃.injective (h.trans h3_1.symm); exact absurd this (by decide)
    have h2 : σ₃ 3 ≠ 2 := fun h => by
      have := σ₃.injective (h.trans h3_2.symm); exact absurd this (by decide)
    revert h0 h1 h2
    generalize σ₃ 3 = x
    intro h0 h1 h2
    fin_cases x
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · rfl
  have hσ₃_id : d ∘ σ₃ = d := by
    funext i
    fin_cases i
    · change d (σ₃ 0) = d 0; rw [h3_0]
    · change d (σ₃ 1) = d 1; rw [h3_1]
    · change d (σ₃ 2) = d 2; rw [h3_2]
    · change d (σ₃ 3) = d 3; rw [h3_3]
  have step0 : splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ₁), d ∘ σ₁, rfl⟩ =
      splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ), d ∘ σ, rfl⟩ :=
    splitTorusOrbital4_swap f_inf (d ∘ σ) 0 (σ.symm 0)
  have step1 : splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ₂), d ∘ σ₂, rfl⟩ =
      splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ₁), d ∘ σ₁, rfl⟩ :=
    splitTorusOrbital4_swap f_inf (d ∘ σ₁) 1 (σ₁.symm 1)
  have step2 : splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ₃), d ∘ σ₃, rfl⟩ =
      splitTorusOrbital4 f_inf ⟨splitTorusHom4 (d ∘ σ₂), d ∘ σ₂, rfl⟩ :=
    splitTorusOrbital4_swap f_inf (d ∘ σ₂) 2 (σ₂.symm 2)
  have hbase : (⟨splitTorusHom4 (d ∘ σ₃), d ∘ σ₃, rfl⟩ : splitTorus4) =
      ⟨splitTorusHom4 d, d, rfl⟩ := by
    simp only [hσ₃_id]
  rw [← step0, ← step1, ← step2, hbase]

theorem splitTorusOrbital4_eq_of_charpoly_eq (f_inf : RealGL4 → ℂ)
    {b : Fin 3 → ℝ} {c : ℝ} (hD : quarticDiscPoly b c ≠ 0)
    (t₁ t₂ : splitTorus4)
    (ht₁ : t₁.val.val.charpoly = steinbergCharPoly 4 b c)
    (ht₂ : t₂.val.val.charpoly = steinbergCharPoly 4 b c) :
    splitTorusOrbital4 f_inf t₁ = splitTorusOrbital4 f_inf t₂ := by
  rcases t₁ with ⟨_, d, rfl⟩
  rcases t₂ with ⟨_, e, rfl⟩
  have hde : (splitTorusHom4 d).val.charpoly = (splitTorusHom4 e).val.charpoly :=
    ht₁.trans ht₂.symm
  rw [charpoly_splitTorusHom4] at ht₂
  rw [steinbergCharPoly4_vieta] at ht₂
  obtain ⟨hbe, hce⟩ := steinbergCharPoly4_inj ht₂
  rw [← hbe, ← hce, quarticDiscPoly_vieta] at hD
  have hprod_ne : ((e 0 : ℝ) - e 1) * ((e 0 : ℝ) - e 2) * ((e 0 : ℝ) - e 3) *
      ((e 1 : ℝ) - e 2) * ((e 1 : ℝ) - e 3) * ((e 2 : ℝ) - e 3) ≠ 0 :=
    fun h0 => hD (by rw [h0]; ring)
  have he_inj : Function.Injective e := by
    intro i j hij
    have hval : (e i : ℝ) = (e j : ℝ) := congrArg Units.val hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      dsimp at hval; exfalso; apply hprod_ne; rw [hval]; ring
  have hex : ∀ i : Fin 4, ∃ j : Fin 4, e i = d j := by
    intro i
    have hev := congrArg (Polynomial.eval (e i : ℝ)) hde
    rw [charpoly_splitTorusHom4, charpoly_splitTorusHom4] at hev
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hev
    have hrhs : ((e i : ℝ) - e 0) * ((e i : ℝ) - e 1) * ((e i : ℝ) - e 2) *
        ((e i : ℝ) - e 3) = 0 := by
      fin_cases i <;> dsimp <;> ring
    rw [hrhs] at hev
    rcases mul_eq_zero.mp hev with h012 | h3
    · rcases mul_eq_zero.mp h012 with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact ⟨0, Units.ext (sub_eq_zero.mp h0)⟩
        · exact ⟨1, Units.ext (sub_eq_zero.mp h1)⟩
      · exact ⟨2, Units.ext (sub_eq_zero.mp h2)⟩
    · exact ⟨3, Units.ext (sub_eq_zero.mp h3)⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun i j hij =>
    he_inj ((hf i).trans ((congrArg d hij).trans (hf j).symm))
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_eq : e = d ∘ σ := funext fun i => hf i
  subst he_eq
  exact (splitTorusOrbital4_perm f_inf d σ).symm

private def conjComplexUnits (z : ℂˣ) : ℂˣ :=
  Units.mk0 (starRingEnd ℂ (z : ℂ)) (fun h0 =>
    z.ne_zero (by rw [← starRingEnd_self_apply (z : ℂ), h0, map_zero]))

private lemma mixedTorusOrbital4_swap_real (f_inf : RealGL4 → ℂ) (u₀ u₁ : ℝˣ) (z : ℂˣ) :
    mixedTorusOrbital4 f_inf ⟨mixedTorusHom4 (u₁, u₀, z), (u₁, u₀, z), rfl⟩ =
      mixedTorusOrbital4 f_inf ⟨mixedTorusHom4 (u₀, u₁, z), (u₀, u₁, z), rfl⟩ := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hσ : ∀ i : Fin 4, σ (σ i) = i := Equiv.swap_apply_self 0 1
  let w : RealGL4 := permInvGL4 σ hσ
  have hw_conj (a₀ a₁ : ℝˣ) (ζ : ℂˣ) :
      w * mixedTorusHom4 (a₀, a₁, ζ) * w = mixedTorusHom4 (a₁, a₀, ζ) := by
    apply Units.ext; ext i k
    change (permInvMat4 σ * mixedMat4 (a₀ : ℝ) (a₁ : ℝ) (ζ : ℂ) * permInvMat4 σ) i k =
      mixedMat4 (a₁ : ℝ) (a₀ : ℝ) (ζ : ℂ) i k
    rw [permInvMat4_conj hσ]
    fin_cases i <;> fin_cases k <;> rfl
  have hw_mem : ∀ u : RealGL4, u ∈ mixedTorus4 → w * u * w ∈ mixedTorus4 := by
    rintro _ ⟨⟨a₀, a₁, ζ⟩, rfl⟩
    exact ⟨(a₁, a₀, ζ), (hw_conj a₀ a₁ ζ).symm⟩
  have heq_sub : (⟨mixedTorusHom4 (u₁, u₀, z), (u₁, u₀, z), rfl⟩ : mixedTorus4) =
      ⟨w * mixedTorusHom4 (u₀, u₁, z) * w, hw_mem _ ⟨(u₀, u₁, z), rfl⟩⟩ :=
    Subtype.ext (hw_conj u₀ u₁ z).symm
  rw [heq_sub]
  unfold mixedTorusOrbital4 mixedTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution mixedTorus4 _ _ _ (8 * Real.pi) f_inf w
    (permInvGL4_sq σ hσ) hw_mem ⟨mixedTorusHom4 (u₀, u₁, z), (u₀, u₁, z), rfl⟩

private lemma mixedTorusOrbital4_conj_complex (f_inf : RealGL4 → ℂ) (u₀ u₁ : ℝˣ) (z : ℂˣ) :
    mixedTorusOrbital4 f_inf
        ⟨mixedTorusHom4 (u₀, u₁, conjComplexUnits z), (u₀, u₁, conjComplexUnits z), rfl⟩ =
      mixedTorusOrbital4 f_inf ⟨mixedTorusHom4 (u₀, u₁, z), (u₀, u₁, z), rfl⟩ := by
  let s : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hs : ∀ i : Fin 4, s i * s i = 1 := by intro i; fin_cases i <;> norm_num [s]
  let w : RealGL4 := diagSignGL4 s hs
  have hw_conj (a₀ a₁ : ℝˣ) (ζ : ℂˣ) :
      w * mixedTorusHom4 (a₀, a₁, ζ) * w = mixedTorusHom4 (a₀, a₁, conjComplexUnits ζ) := by
    apply Units.ext; ext i k
    change (Matrix.diagonal s * mixedMat4 (a₀ : ℝ) (a₁ : ℝ) (ζ : ℂ) * Matrix.diagonal s) i k =
      mixedMat4 (a₀ : ℝ) (a₁ : ℝ) (starRingEnd ℂ (ζ : ℂ)) i k
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, s, mixedMat4]
  have hw_mem : ∀ u : RealGL4, u ∈ mixedTorus4 → w * u * w ∈ mixedTorus4 := by
    rintro _ ⟨⟨a₀, a₁, ζ⟩, rfl⟩
    exact ⟨(a₀, a₁, conjComplexUnits ζ), (hw_conj a₀ a₁ ζ).symm⟩
  have heq_sub :
      (⟨mixedTorusHom4 (u₀, u₁, conjComplexUnits z), (u₀, u₁, conjComplexUnits z), rfl⟩ :
        mixedTorus4) =
      ⟨w * mixedTorusHom4 (u₀, u₁, z) * w, hw_mem _ ⟨(u₀, u₁, z), rfl⟩⟩ :=
    Subtype.ext (hw_conj u₀ u₁ z).symm
  rw [heq_sub]
  unfold mixedTorusOrbital4 mixedTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution mixedTorus4 _ _ _ (8 * Real.pi) f_inf w
    (diagSignGL4_sq s hs) hw_mem ⟨mixedTorusHom4 (u₀, u₁, z), (u₀, u₁, z), rfl⟩

theorem mixedTorusOrbital4_eq_of_charpoly_eq (f_inf : RealGL4 → ℂ)
    {b : Fin 3 → ℝ} {c : ℝ} (hD : quarticDiscPoly b c ≠ 0)
    (t₁ t₂ : mixedTorus4)
    (ht₁ : t₁.val.val.charpoly = steinbergCharPoly 4 b c)
    (ht₂ : t₂.val.val.charpoly = steinbergCharPoly 4 b c) :
    mixedTorusOrbital4 f_inf t₁ = mixedTorusOrbital4 f_inf t₂ := by
  rcases t₁ with ⟨_, ⟨u₀, u₁, z⟩, rfl⟩
  rcases t₂ with ⟨_, ⟨v₀, v₁, w⟩, rfl⟩
  have hchar : (mixedMat4 (u₀ : ℝ) (u₁ : ℝ) (z : ℂ)).charpoly =
      (mixedMat4 (v₀ : ℝ) (v₁ : ℝ) (w : ℂ)).charpoly := ht₁.trans ht₂.symm
  -- Extract non-vanishing discriminant factors for `(v₀, v₁, w)` and `(u₀, u₁, z)`
  have hDisc (a₀ a₁ : ℝˣ) (ζ : ℂˣ)
      (hta : (mixedTorusHom4 (a₀, a₁, ζ)).val.charpoly = steinbergCharPoly 4 b c) :
      (ζ : ℂ).im ≠ 0 ∧ a₀ ≠ a₁ := by
    have htC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hta
    change ((mixedMat4 (a₀ : ℝ) (a₁ : ℝ) (ζ : ℂ)).charpoly).map (algebraMap ℝ ℂ) =
      (steinbergCharPoly 4 b c).map (algebraMap ℝ ℂ) at htC
    rw [charpoly_mixedMat4, Polynomial.map_mul, Polynomial.map_mul,
        map_real_quad_conj_factor, map_steinbergCharPoly4] at htC
    have hlin (r : ℝ) : (X - C r).map (algebraMap ℝ ℂ) = X - C (r : ℂ) := by simp
    rw [hlin (a₀ : ℝ), hlin (a₁ : ℝ), ← mul_assoc,
        steinbergCharPoly4_vieta ((a₀ : ℝ) : ℂ) ((a₁ : ℝ) : ℂ)
          (ζ : ℂ) (starRingEnd ℂ (ζ : ℂ))] at htC
    obtain ⟨hbC, hcC⟩ := steinbergCharPoly4_inj htC
    have hDC : ((quarticDiscPoly b c : ℝ) : ℂ) =
        ((-4 * (ζ : ℂ).im ^ 2 * ((a₀ : ℝ) - (a₁ : ℝ)) ^ 2 *
          (((a₀ : ℝ) - (ζ : ℂ).re) ^ 2 + (ζ : ℂ).im ^ 2) ^ 2 *
          (((a₁ : ℝ) - (ζ : ℂ).re) ^ 2 + (ζ : ℂ).im ^ 2) ^ 2 : ℝ) : ℂ) := by
      have hm := map_quarticDiscPoly (algebraMap ℝ ℂ) b c
      change (algebraMap ℝ ℂ) (quarticDiscPoly b c) = _
      rw [hm, ← hbC, ← hcC, quarticDiscPoly_vieta]
      apply Complex.ext <;> simp [sq] <;> ring
    have hDR := Complex.ofReal_injective hDC
    refine ⟨fun him => hD (by rw [hDR, him]; ring), fun heq => hD (by rw [hDR, heq]; ring)⟩
  obtain ⟨hz_im, _⟩ := hDisc u₀ u₁ z ht₁
  obtain ⟨hw_im, hv_ne⟩ := hDisc v₀ v₁ w ht₂
  have hv_root (x : ℝˣ) (hx : x = v₀ ∨ x = v₁) : x = u₀ ∨ x = u₁ := by
    have hev := congrArg (Polynomial.eval (x : ℝ)) hchar
    rw [charpoly_mixedMat4, charpoly_mixedMat4] at hev
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hev
    have hrhs : ((x : ℝ) - v₀) * ((x : ℝ) - v₁) *
        ((x : ℝ) ^ 2 - 2 * (w : ℂ).re * (x : ℝ) + ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2)) = 0 := by
      rcases hx with rfl | rfl <;> ring
    rw [hrhs] at hev
    have hq_pos : 0 < (x : ℝ) ^ 2 - 2 * (z : ℂ).re * (x : ℝ) +
        ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) := by
      have : (x : ℝ) ^ 2 - 2 * (z : ℂ).re * (x : ℝ) + ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) =
          ((x : ℝ) - (z : ℂ).re) ^ 2 + (z : ℂ).im ^ 2 := by ring
      rw [this]
      have : 0 < (z : ℂ).im ^ 2 := sq_pos_of_ne_zero hz_im
      nlinarith [sq_nonneg ((x : ℝ) - (z : ℂ).re)]
    have hlin0 := (mul_eq_zero.mp hev).resolve_right (ne_of_gt hq_pos)
    rcases mul_eq_zero.mp hlin0 with h0 | h1
    · exact Or.inl (Units.ext (sub_eq_zero.mp h0))
    · exact Or.inr (Units.ext (sub_eq_zero.mp h1))
  have hreal_pair : (v₀ = u₀ ∧ v₁ = u₁) ∨ (v₀ = u₁ ∧ v₁ = u₀) := by
    rcases hv_root v₀ (Or.inl rfl) with h0 | h0 <;>
    rcases hv_root v₁ (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hv_ne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hv_ne
  have hw_root : w = z ∨ w = conjComplexUnits z := by
    have hC := congrArg (fun P : ℝ[X] => (P.map (algebraMap ℝ ℂ)).eval (w : ℂ)) hchar
    rw [charpoly_mixedMat4, charpoly_mixedMat4,
        Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_mul,
        map_real_quad_conj_factor, map_real_quad_conj_factor] at hC
    have hlin (r : ℝ) : (X - C r).map (algebraMap ℝ ℂ) = X - C (r : ℂ) := by simp
    rw [hlin (u₀ : ℝ), hlin (u₁ : ℝ), hlin (v₀ : ℝ), hlin (v₁ : ℝ)] at hC
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hC
    have hrhs : ((w : ℂ) - ((v₀ : ℝ) : ℂ)) * ((w : ℂ) - ((v₁ : ℝ) : ℂ)) *
        (((w : ℂ) - (w : ℂ)) * ((w : ℂ) - starRingEnd ℂ (w : ℂ))) = 0 := by ring
    rw [hrhs] at hC
    have hnu0 : (w : ℂ) - ((u₀ : ℝ) : ℂ) ≠ 0 := fun h =>
      hw_im (by have := congrArg Complex.im (sub_eq_zero.mp h); simpa using this)
    have hnu1 : (w : ℂ) - ((u₁ : ℝ) : ℂ) ≠ 0 := fun h =>
      hw_im (by have := congrArg Complex.im (sub_eq_zero.mp h); simpa using this)
    have hzz := (mul_eq_zero.mp hC).resolve_left (mul_ne_zero hnu0 hnu1)
    rcases mul_eq_zero.mp hzz with hz1 | hz2
    · exact Or.inl (Units.ext (sub_eq_zero.mp hz1))
    · exact Or.inr (Units.ext (sub_eq_zero.mp hz2))
  rcases hreal_pair with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> rcases hw_root with hwz | hwz
  · simp only [hv0, hv1, hwz]
  · simp only [hv0, hv1, hwz]
    exact (mixedTorusOrbital4_conj_complex f_inf u₀ u₁ z).symm
  · simp only [hv0, hv1, hwz]
    exact (mixedTorusOrbital4_swap_real f_inf u₀ u₁ z).symm
  · simp only [hv0, hv1, hwz]
    rw [mixedTorusOrbital4_swap_real f_inf u₀ u₁ (conjComplexUnits z),
        mixedTorusOrbital4_conj_complex f_inf u₀ u₁ z]

private lemma ellipticTorusOrbital4_swap_blocks (f_inf : RealGL4 → ℂ) (z₁ z₂ : ℂˣ) :
    ellipticTorusOrbital4 f_inf ⟨ellipticTorusHom4 (z₂, z₁), (z₂, z₁), rfl⟩ =
      ellipticTorusOrbital4 f_inf ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩ := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hσ : ∀ i : Fin 4, σ (σ i) = i := by intro i; fin_cases i <;> decide
  let w : RealGL4 := permInvGL4 σ hσ
  have hw_conj (ζ₁ ζ₂ : ℂˣ) :
      w * ellipticTorusHom4 (ζ₁, ζ₂) * w = ellipticTorusHom4 (ζ₂, ζ₁) := by
    apply Units.ext; ext i k
    change (permInvMat4 σ * ellipticMat4 (ζ₁ : ℂ) (ζ₂ : ℂ) * permInvMat4 σ) i k =
      ellipticMat4 (ζ₂ : ℂ) (ζ₁ : ℂ) i k
    rw [permInvMat4_conj hσ]
    fin_cases i <;> fin_cases k <;> rfl
  have hw_mem : ∀ u : RealGL4, u ∈ ellipticTorus4 → w * u * w ∈ ellipticTorus4 := by
    rintro _ ⟨⟨ζ₁, ζ₂⟩, rfl⟩
    exact ⟨(ζ₂, ζ₁), (hw_conj ζ₁ ζ₂).symm⟩
  have heq_sub : (⟨ellipticTorusHom4 (z₂, z₁), (z₂, z₁), rfl⟩ : ellipticTorus4) =
      ⟨w * ellipticTorusHom4 (z₁, z₂) * w, hw_mem _ ⟨(z₁, z₂), rfl⟩⟩ :=
    Subtype.ext (hw_conj z₁ z₂).symm
  rw [heq_sub]
  unfold ellipticTorusOrbital4 ellipticTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution ellipticTorus4 _ _ _ (4 * Real.pi ^ 2) f_inf w
    (permInvGL4_sq σ hσ) hw_mem ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩

private lemma ellipticTorusOrbital4_conj_left (f_inf : RealGL4 → ℂ) (z₁ z₂ : ℂˣ) :
    ellipticTorusOrbital4 f_inf
        ⟨ellipticTorusHom4 (conjComplexUnits z₁, z₂), (conjComplexUnits z₁, z₂), rfl⟩ =
      ellipticTorusOrbital4 f_inf ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩ := by
  let s : Fin 4 → ℝ := ![1, -1, 1, 1]
  have hs : ∀ i : Fin 4, s i * s i = 1 := by intro i; fin_cases i <;> norm_num [s]
  let w : RealGL4 := diagSignGL4 s hs
  have hw_conj (ζ₁ ζ₂ : ℂˣ) :
      w * ellipticTorusHom4 (ζ₁, ζ₂) * w = ellipticTorusHom4 (conjComplexUnits ζ₁, ζ₂) := by
    apply Units.ext; ext i k
    change (Matrix.diagonal s * ellipticMat4 (ζ₁ : ℂ) (ζ₂ : ℂ) * Matrix.diagonal s) i k =
      ellipticMat4 (starRingEnd ℂ (ζ₁ : ℂ)) (ζ₂ : ℂ) i k
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, s, ellipticMat4]
  have hw_mem : ∀ u : RealGL4, u ∈ ellipticTorus4 → w * u * w ∈ ellipticTorus4 := by
    rintro _ ⟨⟨ζ₁, ζ₂⟩, rfl⟩
    exact ⟨(conjComplexUnits ζ₁, ζ₂), (hw_conj ζ₁ ζ₂).symm⟩
  have heq_sub :
      (⟨ellipticTorusHom4 (conjComplexUnits z₁, z₂), (conjComplexUnits z₁, z₂), rfl⟩ :
        ellipticTorus4) =
      ⟨w * ellipticTorusHom4 (z₁, z₂) * w, hw_mem _ ⟨(z₁, z₂), rfl⟩⟩ :=
    Subtype.ext (hw_conj z₁ z₂).symm
  rw [heq_sub]
  unfold ellipticTorusOrbital4 ellipticTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution ellipticTorus4 _ _ _ (4 * Real.pi ^ 2) f_inf w
    (diagSignGL4_sq s hs) hw_mem ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩

private lemma ellipticTorusOrbital4_conj_right (f_inf : RealGL4 → ℂ) (z₁ z₂ : ℂˣ) :
    ellipticTorusOrbital4 f_inf
        ⟨ellipticTorusHom4 (z₁, conjComplexUnits z₂), (z₁, conjComplexUnits z₂), rfl⟩ =
      ellipticTorusOrbital4 f_inf ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩ := by
  let s : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hs : ∀ i : Fin 4, s i * s i = 1 := by intro i; fin_cases i <;> norm_num [s]
  let w : RealGL4 := diagSignGL4 s hs
  have hw_conj (ζ₁ ζ₂ : ℂˣ) :
      w * ellipticTorusHom4 (ζ₁, ζ₂) * w = ellipticTorusHom4 (ζ₁, conjComplexUnits ζ₂) := by
    apply Units.ext; ext i k
    change (Matrix.diagonal s * ellipticMat4 (ζ₁ : ℂ) (ζ₂ : ℂ) * Matrix.diagonal s) i k =
      ellipticMat4 (ζ₁ : ℂ) (starRingEnd ℂ (ζ₂ : ℂ)) i k
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, s, ellipticMat4]
  have hw_mem : ∀ u : RealGL4, u ∈ ellipticTorus4 → w * u * w ∈ ellipticTorus4 := by
    rintro _ ⟨⟨ζ₁, ζ₂⟩, rfl⟩
    exact ⟨(ζ₁, conjComplexUnits ζ₂), (hw_conj ζ₁ ζ₂).symm⟩
  have heq_sub :
      (⟨ellipticTorusHom4 (z₁, conjComplexUnits z₂), (z₁, conjComplexUnits z₂), rfl⟩ :
        ellipticTorus4) =
      ⟨w * ellipticTorusHom4 (z₁, z₂) * w, hw_mem _ ⟨(z₁, z₂), rfl⟩⟩ :=
    Subtype.ext (hw_conj z₁ z₂).symm
  rw [heq_sub]
  unfold ellipticTorusOrbital4 ellipticTorusQuotientMeasure4
  exact abelianTorusOrbital4_conj_involution ellipticTorus4 _ _ _ (4 * Real.pi ^ 2) f_inf w
    (diagSignGL4_sq s hs) hw_mem ⟨ellipticTorusHom4 (z₁, z₂), (z₁, z₂), rfl⟩

theorem ellipticTorusOrbital4_eq_of_charpoly_eq (f_inf : RealGL4 → ℂ)
    {b : Fin 3 → ℝ} {c : ℝ} (hD : quarticDiscPoly b c ≠ 0)
    (t₁ t₂ : ellipticTorus4)
    (ht₁ : t₁.val.val.charpoly = steinbergCharPoly 4 b c)
    (ht₂ : t₂.val.val.charpoly = steinbergCharPoly 4 b c) :
    ellipticTorusOrbital4 f_inf t₁ = ellipticTorusOrbital4 f_inf t₂ := by
  rcases t₁ with ⟨_, ⟨z₁, z₂⟩, rfl⟩
  rcases t₂ with ⟨_, ⟨w₁, w₂⟩, rfl⟩
  have hchar : (ellipticMat4 (z₁ : ℂ) (z₂ : ℂ)).charpoly =
      (ellipticMat4 (w₁ : ℂ) (w₂ : ℂ)).charpoly := ht₁.trans ht₂.symm
  -- Distinctness of the two conjugate pairs of `(w₁, w₂)` from `quarticDiscPoly b c ≠ 0`
  have hw_sep : w₁ ≠ w₂ ∧ w₁ ≠ conjComplexUnits w₂ := by
    have htC := congrArg (Polynomial.map (algebraMap ℝ ℂ)) ht₂
    change ((ellipticMat4 (w₁ : ℂ) (w₂ : ℂ)).charpoly).map (algebraMap ℝ ℂ) =
      (steinbergCharPoly 4 b c).map (algebraMap ℝ ℂ) at htC
    rw [charpoly_ellipticMat4, Polynomial.map_mul,
        map_real_quad_conj_factor (w₁ : ℂ), map_real_quad_conj_factor (w₂ : ℂ),
        ← mul_assoc,
        steinbergCharPoly4_vieta (w₁ : ℂ) (starRingEnd ℂ (w₁ : ℂ))
          (w₂ : ℂ) (starRingEnd ℂ (w₂ : ℂ)),
        map_steinbergCharPoly4] at htC
    obtain ⟨hbC, hcC⟩ := steinbergCharPoly4_inj htC
    have hDC : ((quarticDiscPoly b c : ℝ) : ℂ) =
        ((16 * (w₁ : ℂ).im ^ 2 * (w₂ : ℂ).im ^ 2 *
          (((w₁ : ℂ).re - (w₂ : ℂ).re) ^ 2 + ((w₁ : ℂ).im - (w₂ : ℂ).im) ^ 2) ^ 2 *
          (((w₁ : ℂ).re - (w₂ : ℂ).re) ^ 2 + ((w₁ : ℂ).im + (w₂ : ℂ).im) ^ 2) ^ 2 : ℝ) : ℂ) := by
      have hm := map_quarticDiscPoly (algebraMap ℝ ℂ) b c
      change (algebraMap ℝ ℂ) (quarticDiscPoly b c) = _
      rw [hm, ← hbC, ← hcC, quarticDiscPoly_vieta]
      apply Complex.ext <;> simp [sq] <;> ring
    have hDR := Complex.ofReal_injective hDC
    refine ⟨fun heq => hD (by rw [hDR, heq]; ring), fun heq => hD ?_⟩
    have hc_eq : (w₁ : ℂ) = starRingEnd ℂ (w₂ : ℂ) := congrArg Units.val heq
    have hre : (w₁ : ℂ).re = (w₂ : ℂ).re := by simpa using congrArg Complex.re hc_eq
    have him : (w₁ : ℂ).im = -(w₂ : ℂ).im := by simpa using congrArg Complex.im hc_eq
    rw [hDR, hre, him]; ring
  have hw_in (ζ : ℂˣ) (hζ : ζ = w₁ ∨ ζ = w₂) :
      (ζ = z₁ ∨ ζ = conjComplexUnits z₁) ∨ (ζ = z₂ ∨ ζ = conjComplexUnits z₂) := by
    have hC := congrArg (fun P : ℝ[X] => (P.map (algebraMap ℝ ℂ)).eval (ζ : ℂ)) hchar
    rw [charpoly_ellipticMat4, charpoly_ellipticMat4,
        Polynomial.map_mul, Polynomial.map_mul,
        map_real_quad_conj_factor, map_real_quad_conj_factor,
        map_real_quad_conj_factor, map_real_quad_conj_factor] at hC
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hC
    have hrhs : (((ζ : ℂ) - (w₁ : ℂ)) * ((ζ : ℂ) - starRingEnd ℂ (w₁ : ℂ))) *
        (((ζ : ℂ) - (w₂ : ℂ)) * ((ζ : ℂ) - starRingEnd ℂ (w₂ : ℂ))) = 0 := by
      rcases hζ with rfl | rfl <;> ring
    rw [hrhs] at hC
    rcases mul_eq_zero.mp hC with h1 | h2
    · left
      rcases mul_eq_zero.mp h1 with ha | hb
      · exact Or.inl (Units.ext (sub_eq_zero.mp ha))
      · exact Or.inr (Units.ext (sub_eq_zero.mp hb))
    · right
      rcases mul_eq_zero.mp h2 with ha | hb
      · exact Or.inl (Units.ext (sub_eq_zero.mp ha))
      · exact Or.inr (Units.ext (sub_eq_zero.mp hb))
  have hconj_invol (u : ℂˣ) : conjComplexUnits (conjComplexUnits u) = u :=
    Units.ext (starRingEnd_self_apply (u : ℂ))
  have hnot_same {u : ℂˣ} (h1 : w₁ = u ∨ w₁ = conjComplexUnits u)
      (h2 : w₂ = u ∨ w₂ = conjComplexUnits u) : False := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hw_sep.1 (h1.trans h2.symm)
    · exact hw_sep.2 (by rw [h1, h2, hconj_invol])
    · exact hw_sep.2 (by rw [h1, ← h2])
    · exact hw_sep.1 (h1.trans h2.symm)
  rcases hw_in w₁ (Or.inl rfl) with hw1 | hw1 <;>
  rcases hw_in w₂ (Or.inr rfl) with hw2 | hw2
  · exact False.elim (hnot_same hw1 hw2)
  · rcases hw1 with h1 | h1
    · rcases hw2 with h2 | h2
      · simp only [h1, h2]
      · simp only [h1, h2]
        exact (ellipticTorusOrbital4_conj_right f_inf z₁ z₂).symm
    · rcases hw2 with h2 | h2
      · simp only [h1, h2]
        exact (ellipticTorusOrbital4_conj_left f_inf z₁ z₂).symm
      · simp only [h1, h2]
        rw [ellipticTorusOrbital4_conj_right f_inf (conjComplexUnits z₁) z₂,
            ellipticTorusOrbital4_conj_left f_inf z₁ z₂]
  · rcases hw1 with h1 | h1
    · rcases hw2 with h2 | h2
      · simp only [h1, h2]
        exact (ellipticTorusOrbital4_swap_blocks f_inf z₁ z₂).symm
      · simp only [h1, h2]
        rw [ellipticTorusOrbital4_swap_blocks f_inf (conjComplexUnits z₁) z₂,
            ellipticTorusOrbital4_conj_left f_inf z₁ z₂]
    · rcases hw2 with h2 | h2
      · simp only [h1, h2]
        rw [ellipticTorusOrbital4_swap_blocks f_inf z₁ (conjComplexUnits z₂),
            ellipticTorusOrbital4_conj_right f_inf z₁ z₂]
      · simp only [h1, h2]
        rw [ellipticTorusOrbital4_swap_blocks f_inf (conjComplexUnits z₁) (conjComplexUnits z₂),
            ellipticTorusOrbital4_conj_right f_inf (conjComplexUnits z₁) z₂,
            ellipticTorusOrbital4_conj_left f_inf z₁ z₂]
  · exact False.elim (hnot_same hw1 hw2)

/-- Complete verification of the signature-partition and representative-independence subclause
of **Clause (3)** in `Claim.gl4_beyond_endoscopy_isolation`. -/
theorem clause3_quarticSignature_partition (f_inf : RealGL4 → ℂ)
    (b : Fin 3 → ℝ) (c : ℝ) (hD : quarticDiscPoly b c ≠ 0) (hc : c ≠ 0) :
    (¬ (IsSplitQuarticPoint b c ∧ IsMixedQuarticPoint b c) ∧
     ¬ (IsSplitQuarticPoint b c ∧ IsEllipticQuarticPoint b c) ∧
     ¬ (IsMixedQuarticPoint b c ∧ IsEllipticQuarticPoint b c)) ∧
    ((IsSplitQuarticPoint b c ∧ ∃ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
     (IsMixedQuarticPoint b c ∧ ∃ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c) ∨
     (IsEllipticQuarticPoint b c ∧ ∃ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c)) ∧
    (∀ t : splitTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
      IsSplitQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = splitTorusOrbital4 f_inf t) ∧
    (∀ t : mixedTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
      IsMixedQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = mixedTorusOrbital4 f_inf t) ∧
    (∀ t : ellipticTorus4, t.val.val.charpoly = steinbergCharPoly 4 b c →
      IsEllipticQuarticPoint b c ∧ realOrbitalAtCoeff4 f_inf b c = ellipticTorusOrbital4 f_inf t) := by
  have hexcl := quarticSignature_mutually_exclusive b c
  refine ⟨hexcl, ?_, ?_, ?_, ?_⟩
  · rcases exists_torus4_rep_of_ne_zero b hc with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨(isSplitQuarticPoint_of_splitTorus4 hD t ht).1, ⟨t, ht⟩⟩
    · exact Or.inr (Or.inl ⟨isMixedQuarticPoint_of_mixedTorus4 hD t ht, ⟨t, ht⟩⟩)
    · exact Or.inr (Or.inr ⟨(isEllipticQuarticPoint_of_ellipticTorus4 hD t ht).1, ⟨t, ht⟩⟩)
  · intro t ht
    have hS := (isSplitQuarticPoint_of_splitTorus4 hD t ht).1
    refine ⟨hS, ?_⟩
    have h0 : ∃ t' : splitTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0 := ⟨t, ht, hD⟩
    unfold realOrbitalAtCoeff4
    rw [dite_eq_left h0]
    exact splitTorusOrbital4_eq_of_charpoly_eq f_inf hD h0.choose t h0.choose_spec.1 ht
  · intro t ht
    have hM := isMixedQuarticPoint_of_mixedTorus4 hD t ht
    refine ⟨hM, ?_⟩
    have hn0 : ¬ (∃ t' : splitTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0) := by
      rintro ⟨t', ht', _⟩
      exact hexcl.1 ⟨(isSplitQuarticPoint_of_splitTorus4 hD t' ht').1, hM⟩
    have h1 : ∃ t' : mixedTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0 := ⟨t, ht, hD⟩
    unfold realOrbitalAtCoeff4
    rw [dite_eq_right hn0, dite_eq_left h1]
    exact mixedTorusOrbital4_eq_of_charpoly_eq f_inf hD h1.choose t h1.choose_spec.1 ht
  · intro t ht
    have hE := (isEllipticQuarticPoint_of_ellipticTorus4 hD t ht).1
    refine ⟨hE, ?_⟩
    have hn0 : ¬ (∃ t' : splitTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0) := by
      rintro ⟨t', ht', _⟩
      exact hexcl.2.1 ⟨(isSplitQuarticPoint_of_splitTorus4 hD t' ht').1, hE⟩
    have hn1 : ¬ (∃ t' : mixedTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0) := by
      rintro ⟨t', ht', _⟩
      exact hexcl.2.2 ⟨isMixedQuarticPoint_of_mixedTorus4 hD t' ht', hE⟩
    have h2 : ∃ t' : ellipticTorus4, t'.val.val.charpoly = steinbergCharPoly 4 b c ∧
        quarticDiscPoly b c ≠ 0 := ⟨t, ht, hD⟩
    unfold realOrbitalAtCoeff4
    rw [dite_eq_right hn0, dite_eq_right hn1, dite_eq_left h2]
    exact ellipticTorusOrbital4_eq_of_charpoly_eq f_inf hD h2.choose t h2.choose_spec.1 ht

end
end TruthMines.Results.GL4BeyondEndoscopy
