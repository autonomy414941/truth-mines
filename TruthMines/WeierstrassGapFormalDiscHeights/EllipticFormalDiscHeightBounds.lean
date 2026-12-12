/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.NumberTheory.Height.NumberField
import TruthMines.WeierstrassGapFormalDiscHeights.WeierstrassSemigroupFiltration

/-!
# Smooth Weierstrass Elliptic Formal-Disc Subalgebras, Coordinate-Free $j$-Invariant Height Lower Bound, and Frey–Hellegouarch $abc$ Reduction

While `WeierstrassSemigroupFiltration.lean` proved that at **every** positive genus `g ≥ 1`,
dropping smoothness (`Algebra.Smooth F A`) from `MilnorWood.IsPointedCurve g A` allows the singular
`g`-cusp subalgebra `cuspSubalgebra F g` (`weierstrassGapSet = {1, ..., g}`) to satisfy
`FormalHeightLe g (cuspSubalgebra F g) h` (`MilnorWood.HeightLe g`) for every real `h : ℝ`
(`cuspSubalgebra_not_bddBelow_formalHeightLe`), this module establishes the complementary
**smooth positive-genus Arakelov lower bound** at `g = 1` across **every** witness allowed by
`MilnorWood.HeightLe 1` — including an **arbitrary** finite number-field extension `E / F` and
**independently chosen** `F`-algebra formal-disc embeddings `ι_v : A →ₐ[F] E⸨X⸩` at each infinite
and finite place of `E`, with an explicit curve-uniform constant:

1. **Picard construction of the formal-disc Weierstrass elliptic subalgebra
   (`ellipticSubalgebra a₄ a₆ ⊂ F⸨X⸩`)**:
   Solving `s = t^2 (1 + a₄ s^2 + a₆ s^3)` in `PowerSeries F` and setting `x_ell = s⁻¹`
   (`order = -2`, `leadingCoeff = 1`) and `y_ell = t⁻¹ s⁻¹` (`order = -3`, `leadingCoeff = 1`)
   produces `y_ell^2 = x_ell^3 + a₄ x_ell + a₆` in `F⸨X⸩`. The subalgebra
   `ellipticSubalgebra a₄ a₆ = {P(x_ell) + Q(x_ell) y_ell | P, Q ∈ F[X]}` satisfies
   `IsWeierstrassPointedSubalgebra 1 (ellipticSubalgebra a₄ a₆)` (`weierstrassGapSet = {1}`).
2. **Coordinate-free upper-triangular Tate `c₄ / Δ` extraction
   (`formalIsDisc_one_elliptic_invariant_bounds`)**:
   For **any** field extension `E / F`, **any** absolute value `v` on `E` (nonarchimedean or
   archimedean), **any** `μ ∈ E^\times`, and **any** `F`-algebra embedding
   `ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩` satisfying Alpöge's verbatim `FormalIsDisc 1 v ι μ`,
   every monic-polar pair `(f₂, f₃)` of orders `(-2, -3)` in `Submodule.span E (Set.range ι)` has
   the exact shifted form `f₂ = μ^2 ι(x_ell) + r₀`, `f₃ = μ^3 ι(y_ell) + s₁ f₂ + t₀`, hence obeys
   a generalized Weierstrass equation whose coefficients `(b₁, b₂, b₃, b₄, b₆)` are uniquely
   isolated by upper-triangular Laurent coefficients at `X^{-5}, X^{-4}, X^{-3}, X^{-2}, X^0`,
   bounding `v (shortC₄ a₄ ^ 3) * v μ ^ 12` and `v (shortDisc a₄ a₆) * v μ ^ 12` by `1` at every
   nonarchimedean place and by `ellipticArchCap = 10 ^ 24` at every place.
3. **Curve-uniform global `j`-invariant height lower bound & smooth-vs-cuspidal phase transition
   (`elliptic_formalHeightLe_one_lower_bound`, `elliptic_bddBelow_formalHeightLe_one`,
   `logHeight₁_ratCast_eq_finrank_mul`, `elliptic_rat_formalHeightLe_one_ge_jInvariant_height`)**:
   Whenever `shortDisc a₄ a₆ ≠ 0`, cancelling `shortDisc a₄ a₆` via the Number-Field Product
   Formula proves the curve-uniform lower bound
   `-(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h` (hence `BddBelow`) over
   **every** number field `F` across all extensions `E / F` and place-dependent embeddings `ι_v`,
   and over `ℚ` cancels `[E : ℚ]` unconditionally via Bézout-ultrametric base-change invariance to
   yield `Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h`.
4. **Non-weakening Frey–Hellegouarch reduction (`freyElliptic_formalHeightLe_one_ge_abc_height`)**:
   Instantiating `ellipticSubalgebra` on the Frey–Hellegouarch curve of any coprime nonzero triple
   `a + b ≠ 0` in `ℤ` yields `(1 / 2) * Real.log (max |a| (max |b| |a + b|)) - C_Frey ≤ h`.
-/

set_option autoImplicit false

namespace TruthMines.WeierstrassGapFormalDiscHeights

open scoped BigOperators LaurentSeries NumberField Polynomial PowerSeries
open Height Module NumberField

/-! ## 1. Tate generalized Weierstrass invariants and coordinate-change scaling -/

def tateB₂ {R : Type*} [CommRing R] (b₁ b₂ : R) : R := b₁ ^ 2 + 4 * b₂
def tateB₄ {R : Type*} [CommRing R] (b₁ b₃ b₄ : R) : R := 2 * b₄ + b₁ * b₃
def tateB₆ {R : Type*} [CommRing R] (b₃ b₆ : R) : R := b₃ ^ 2 + 4 * b₆
def tateB₈ {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ b₆ : R) : R :=
  b₁ ^ 2 * b₆ + 4 * b₂ * b₆ - b₁ * b₃ * b₄ + b₂ * b₃ ^ 2 - b₄ ^ 2

def tateC₄ {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ : R) : R :=
  (tateB₂ b₁ b₂) ^ 2 - 24 * tateB₄ b₁ b₃ b₄

def tateDisc {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ b₆ : R) : R :=
  -(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆ - 8 * (tateB₄ b₁ b₃ b₄) ^ 3 -
    27 * (tateB₆ b₃ b₆) ^ 2 + 9 * tateB₂ b₁ b₂ * tateB₄ b₁ b₃ b₄ * tateB₆ b₃ b₆

def shortC₄ {R : Type*} [CommRing R] (a₄ : R) : R := -48 * a₄
def shortDisc {R : Type*} [CommRing R] (a₄ a₆ : R) : R := -16 * (4 * a₄ ^ 3 + 27 * a₆ ^ 2)
def shortJInvariant {F : Type*} [Field F] (a₄ a₆ : F) : F :=
  (shortC₄ a₄) ^ 3 / shortDisc a₄ a₆

/-- Shifting any short-Weierstrass solution `Y₁^2 = X₁^3 + a₄ X₁ + a₆` in a commutative ring `R`
by `f₂ = μ^2 X₁ + r` and `f₃ = μ^3 Y₁ + s₁ f₂ + t₀` produces a generalized Weierstrass equation. -/
theorem weierstrass_shifted_equation {R : Type*} [CommRing R]
    {X₁ Y₁ f₂ f₃ μ a₄ a₆ r s₁ t₀ : R}
    (hf₂ : f₂ = μ ^ 2 * X₁ + r)
    (hf₃ : f₃ = μ ^ 3 * Y₁ + s₁ * f₂ + t₀)
    (hY : Y₁ ^ 2 = X₁ ^ 3 + a₄ * X₁ + a₆) :
    f₃ ^ 2 + (-2 * s₁) * (f₂ * f₃) + (-2 * t₀) * f₃ =
      f₂ ^ 3 + (-3 * r - s₁ ^ 2) * f₂ ^ 2 +
        (3 * r ^ 2 + a₄ * μ ^ 4 - 2 * s₁ * t₀) * f₂ +
        (-r ^ 3 - a₄ * μ ^ 4 * r + a₆ * μ ^ 6 - t₀ ^ 2) := by
  have hX₁ : μ ^ 2 * X₁ = f₂ - r := by linear_combination -hf₂
  have hY₁ : μ ^ 3 * Y₁ = f₃ - s₁ * f₂ - t₀ := by linear_combination -hf₃
  calc
    f₃ ^ 2 + (-2 * s₁) * (f₂ * f₃) + (-2 * t₀) * f₃
        = (f₃ - s₁ * f₂ - t₀) ^ 2 - s₁ ^ 2 * f₂ ^ 2 - 2 * s₁ * t₀ * f₂ - t₀ ^ 2 := by ring
    _ = (μ ^ 3 * Y₁) ^ 2 - s₁ ^ 2 * f₂ ^ 2 - 2 * s₁ * t₀ * f₂ - t₀ ^ 2 := by rw [← hY₁]
    _ = μ ^ 6 * Y₁ ^ 2 - s₁ ^ 2 * f₂ ^ 2 - 2 * s₁ * t₀ * f₂ - t₀ ^ 2 := by ring
    _ = (μ ^ 2 * X₁) ^ 3 + a₄ * μ ^ 4 * (μ ^ 2 * X₁) + a₆ * μ ^ 6 -
          s₁ ^ 2 * f₂ ^ 2 - 2 * s₁ * t₀ * f₂ - t₀ ^ 2 := by
          rw [hY]; ring
    _ = f₂ ^ 3 + (-3 * r - s₁ ^ 2) * f₂ ^ 2 +
          (3 * r ^ 2 + a₄ * μ ^ 4 - 2 * s₁ * t₀) * f₂ +
          (-r ^ 3 - a₄ * μ ^ 4 * r + a₆ * μ ^ 6 - t₀ ^ 2) := by
          rw [hX₁]; ring

theorem tateC₄_shifted {R : Type*} [CommRing R] (a₄ μ r s₁ t₀ : R) :
    tateC₄ (-2 * s₁) (-3 * r - s₁ ^ 2) (-2 * t₀) (3 * r ^ 2 + a₄ * μ ^ 4 - 2 * s₁ * t₀) =
      shortC₄ a₄ * μ ^ 4 := by
  unfold tateC₄ tateB₂ tateB₄ shortC₄
  ring

theorem tateDisc_shifted {R : Type*} [CommRing R] (a₄ a₆ μ r s₁ t₀ : R) :
    tateDisc (-2 * s₁) (-3 * r - s₁ ^ 2) (-2 * t₀)
      (3 * r ^ 2 + a₄ * μ ^ 4 - 2 * s₁ * t₀)
      (-r ^ 3 - a₄ * μ ^ 4 * r + a₆ * μ ^ 6 - t₀ ^ 2) =
      shortDisc a₄ a₆ * μ ^ 12 := by
  unfold tateDisc tateB₂ tateB₄ tateB₆ tateB₈ shortDisc
  ring

/-! ## 2. Upper-triangular Laurent coefficient bounds at nonarchimedean and archimedean places -/

/-- Explicit curve-uniform archimedean bound `(10 : ℝ) ^ 24` dominating `|tateC₄|^3` and
`|tateDisc|` for every unit-coeff monic-polar generalized Weierstrass Laurent pair `(f₂, f₃)`. -/
def ellipticArchCap : ℝ := (10 : ℝ) ^ 24

theorem one_le_ellipticArchCap : (1 : ℝ) ≤ ellipticArchCap := by
  unfold ellipticArchCap
  norm_num

theorem ellipticArchCap_pos : 0 < ellipticArchCap :=
  lt_of_lt_of_le zero_lt_one one_le_ellipticArchCap

private theorem abv_natCast_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ) (N : ℕ) :
    v (N : E) ≤ (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
      push_cast
      exact (v.add_le _ _).trans (by rw [v.map_one]; linarith)

private theorem abv_sub_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ) (x y : E) :
    v (x - y) ≤ v x + v y := by
  rw [sub_eq_add_neg, ← v.map_neg y]
  exact v.add_le x (-y)

private theorem abv_laurent_mul_coeff_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {a b : E⸨X⸩} {Na Nb : ℕ} {Ba Bb : ℝ}
    (ha_ord : -(Na : ℤ) ≤ a.order) (hb_ord : -(Nb : ℤ) ≤ b.order)
    (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb)
    (ha : ∀ n : ℤ, v (a.coeff n) ≤ Ba) (hb : ∀ n : ℤ, v (b.coeff n) ≤ Bb) (m : ℤ) :
    v ((a * b).coeff m) ≤ ((m + (Na : ℤ) + (Nb : ℤ) + 1).toNat : ℝ) * (Ba * Bb) := by
  classical
  rw [HahnSeries.coeff_mul]
  let S := Finset.antidiagonal a.isPWO_support b.isPWO_support m
  let I : Finset ℤ := Finset.Icc (-(Na : ℤ)) (m + (Nb : ℤ))
  have hcard : S.card ≤ I.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun ij hij => ?_) (fun p hp q hq hfst => ?_)
    · rw [Finset.mem_coe, Finset.mem_Icc]
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij
      have h1 : -(Na : ℤ) ≤ ij.1 := by
        by_contra hlt
        push Not at hlt
        have hne : a.coeff ij.1 ≠ 0 := by simpa using hij.1
        exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt ha_ord))
      have h2 : -(Nb : ℤ) ≤ ij.2 := by
        by_contra hlt
        push Not at hlt
        have hne : b.coeff ij.2 ≠ 0 := by simpa using hij.2.1
        exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt hb_ord))
      have hsum : ij.1 + ij.2 = m := hij.2.2
      omega
    · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq
      ext
      · exact hfst
      · have h1 := hp.2.2
        have h2 := hq.2.2
        omega
  have hI_card : (I.card : ℝ) ≤ ((m + (Na : ℤ) + (Nb : ℤ) + 1).toNat : ℝ) := by
    dsimp [I]
    rw [Int.card_Icc]
    have heq : m + (Nb : ℤ) + 1 - -(Na : ℤ) = m + (Na : ℤ) + (Nb : ℤ) + 1 := by omega
    rw [heq]
  calc
    v (∑ ij ∈ S, a.coeff ij.1 * b.coeff ij.2)
        ≤ ∑ ij ∈ S, v (a.coeff ij.1 * b.coeff ij.2) := v.sum_le _ _
    _ ≤ ∑ _ij ∈ S, (Ba * Bb) := by
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [v.map_mul]
          exact mul_le_mul (ha ij.1) (hb ij.2) (v.nonneg _) hBa
    _ = (S.card : ℝ) * (Ba * Bb) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (I.card : ℝ) * (Ba * Bb) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hBa hBb)
    _ ≤ ((m + (Na : ℤ) + (Nb : ℤ) + 1).toNat : ℝ) * (Ba * Bb) :=
          mul_le_mul_of_nonneg_right hI_card (mul_nonneg hBa hBb)

private theorem isolate_tate_coeffs {E : Type*} [Field E]
    {f₂ f₃ : E⸨X⸩} {b₁ b₂ b₃ b₄ b₆ : E}
    (hf₂_ord : f₂.order = -2) (hf₂_lc : f₂.leadingCoeff = 1)
    (hf₃_ord : f₃.order = -3) (hf₃_lc : f₃.leadingCoeff = 1)
    (hW : f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
      f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
        algebraMap E E⸨X⸩ b₆) :
    b₁ = (f₂ ^ 3).coeff (-5) - (f₃ ^ 2).coeff (-5) ∧
    b₂ = (f₃ ^ 2).coeff (-4) + b₁ * (f₂ * f₃).coeff (-4) - (f₂ ^ 3).coeff (-4) ∧
    b₃ = (f₂ ^ 3).coeff (-3) + b₂ * (f₂ ^ 2).coeff (-3) -
      (f₃ ^ 2).coeff (-3) - b₁ * (f₂ * f₃).coeff (-3) ∧
    b₄ = (f₃ ^ 2).coeff (-2) + b₁ * (f₂ * f₃).coeff (-2) + b₃ * f₃.coeff (-2) -
      (f₂ ^ 3).coeff (-2) - b₂ * (f₂ ^ 2).coeff (-2) ∧
    b₆ = (f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0 + b₃ * f₃.coeff 0 -
      (f₂ ^ 3).coeff 0 - b₂ * (f₂ ^ 2).coeff 0 - b₄ * f₂.coeff 0 := by
  have hC_mul : ∀ (c : E) (g : E⸨X⸩) (n : ℤ),
      ((algebraMap E E⸨X⸩ c) * g).coeff n = c * g.coeff n := by
    intro c g n
    rw [← laurent_smul_eq_algebraMap_mul, HahnSeries.coeff_smul, smul_eq_mul]
  have hf₂_c2 : f₂.coeff (-2) = 1 := by
    have h := hf₂_lc
    rwa [HahnSeries.leadingCoeff_eq, hf₂_ord] at h
  have hf₃_c3 : f₃.coeff (-3) = 1 := by
    have h := hf₃_lc
    rwa [HahnSeries.leadingCoeff_eq, hf₃_ord] at h
  have hf₂_lt : ∀ n : ℤ, n < -2 → f₂.coeff n = 0 :=
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf₂_ord]; exact hn)
  have hf₃_lt : ∀ n : ℤ, n < -3 → f₃.coeff n = 0 :=
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf₃_ord]; exact hn)
  have hf₂₃_ord : (f₂ * f₃).order = -5 := by
    rw [HahnSeries.order_mul_of_ne_zero (by rw [hf₂_lc, hf₃_lc, mul_one]; exact one_ne_zero),
      hf₂_ord, hf₃_ord]
    norm_num
  have hf₂₃_c5 : (f₂ * f₃).coeff (-5) = 1 := by
    have hlc : (f₂ * f₃).leadingCoeff = 1 := by
      rw [HahnSeries.leadingCoeff_mul, hf₂_lc, hf₃_lc, mul_one]
    rwa [HahnSeries.leadingCoeff_eq, hf₂₃_ord] at hlc
  have hf₂₂_ord : (f₂ ^ 2).order = -4 := by
    rw [pow_two, HahnSeries.order_mul_of_ne_zero (by rw [hf₂_lc, mul_one]; exact one_ne_zero),
      hf₂_ord]
    norm_num
  have hf₂₂_c4 : (f₂ ^ 2).coeff (-4) = 1 := by
    have hlc : (f₂ ^ 2).leadingCoeff = 1 := by
      rw [pow_two, HahnSeries.leadingCoeff_mul, hf₂_lc, mul_one]
    rwa [HahnSeries.leadingCoeff_eq, hf₂₂_ord] at hlc
  have hf₂₂_c5 : (f₂ ^ 2).coeff (-5) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf₂₂_ord]; norm_num)
  have heq : ∀ n : ℤ,
      (f₃ ^ 2).coeff n + b₁ * (f₂ * f₃).coeff n + b₃ * f₃.coeff n =
        (f₂ ^ 3).coeff n + b₂ * (f₂ ^ 2).coeff n + b₄ * f₂.coeff n +
          (if n = 0 then b₆ else 0) := by
    intro n
    have h := congrArg (fun s : E⸨X⸩ => s.coeff n) hW
    simpa only [HahnSeries.coeff_add, hC_mul, algebraMap_laurent_self_coeff] using h
  have h5 := heq (-5)
  rw [hf₂₃_c5, hf₃_lt (-5) (by norm_num), hf₂₂_c5, hf₂_lt (-5) (by norm_num)] at h5
  simp only [show (-5 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at h5
  have hb₁ : b₁ = (f₂ ^ 3).coeff (-5) - (f₃ ^ 2).coeff (-5) := by linear_combination h5
  have h4 := heq (-4)
  rw [hf₃_lt (-4) (by norm_num), hf₂₂_c4, hf₂_lt (-4) (by norm_num)] at h4
  simp only [show (-4 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at h4
  have hb₂ : b₂ = (f₃ ^ 2).coeff (-4) + b₁ * (f₂ * f₃).coeff (-4) - (f₂ ^ 3).coeff (-4) := by
    linear_combination -h4
  have h3 := heq (-3)
  rw [hf₃_c3, hf₂_lt (-3) (by norm_num)] at h3
  simp only [show (-3 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at h3
  have hb₃ : b₃ = (f₂ ^ 3).coeff (-3) + b₂ * (f₂ ^ 2).coeff (-3) -
      (f₃ ^ 2).coeff (-3) - b₁ * (f₂ * f₃).coeff (-3) := by
    linear_combination h3
  have h2 := heq (-2)
  rw [hf₂_c2] at h2
  simp only [show (-2 : ℤ) ≠ 0 by norm_num, ↓reduceIte] at h2
  have hb₄ : b₄ = (f₃ ^ 2).coeff (-2) + b₁ * (f₂ * f₃).coeff (-2) + b₃ * f₃.coeff (-2) -
      (f₂ ^ 3).coeff (-2) - b₂ * (f₂ ^ 2).coeff (-2) := by
    linear_combination -h2
  have h0 := heq 0
  simp only [↓reduceIte] at h0
  have hb₆ : b₆ = (f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0 + b₃ * f₃.coeff 0 -
      (f₂ ^ 3).coeff 0 - b₂ * (f₂ ^ 2).coeff 0 - b₄ * f₂.coeff 0 := by
    linear_combination -h0
  exact ⟨hb₁, hb₂, hb₃, hb₄, hb₆⟩

private theorem nonarch_sub_le_one {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    (hna : IsNonarchimedean v) {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (hna x (-y)).trans (max_le hx (by rwa [v.map_neg]))

private theorem nonarch_add_le_one {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    (hna : IsNonarchimedean v) {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (x + y) ≤ 1 :=
  (hna x y).trans (max_le hx hy)

private theorem nonarch_mul_le_one {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {x y : E} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    v (x * y) ≤ 1 := by
  rw [v.map_mul]
  have hnn := v.nonneg y
  nlinarith

private theorem nonarch_natCast_le_one {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    (hna : IsNonarchimedean v) (N : ℕ) :
    v (N : E) ≤ 1 :=
  hna.apply_natCast_le_one (by simp) v.map_one

theorem weierstrass_laurent_tate_nonarch_le {E : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v)
    {f₂ f₃ : E⸨X⸩} {b₁ b₂ b₃ b₄ b₆ : E}
    (hf₂_ord : f₂.order = -2) (hf₂_lc : f₂.leadingCoeff = 1)
    (hf₂_le : ∀ n : ℤ, v (f₂.coeff n) ≤ 1)
    (hf₃_ord : f₃.order = -3) (hf₃_lc : f₃.leadingCoeff = 1)
    (hf₃_le : ∀ n : ℤ, v (f₃.coeff n) ≤ 1)
    (hW : f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
      f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
        algebraMap E E⸨X⸩ b₆) :
    v (tateC₄ b₁ b₂ b₃ b₄ ^ 3) ≤ 1 ∧ v (tateDisc b₁ b₂ b₃ b₄ b₆) ≤ 1 := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₆⟩ :=
    isolate_tate_coeffs hf₂_ord hf₂_lc hf₃_ord hf₃_lc hW
  have hf₂₂ : ∀ n : ℤ, v ((f₂ ^ 2).coeff n) ≤ 1 := by
    rw [pow_two]; exact nonarchimedean_laurent_mul_coeff_le_one v hna hf₂_le hf₂_le
  have hf₂_cub : ∀ n : ℤ, v ((f₂ ^ 3).coeff n) ≤ 1 := by
    have : f₂ ^ 3 = f₂ ^ 2 * f₂ := by ring
    rw [this]; exact nonarchimedean_laurent_mul_coeff_le_one v hna hf₂₂ hf₂_le
  have hf₃₂ : ∀ n : ℤ, v ((f₃ ^ 2).coeff n) ≤ 1 := by
    rw [pow_two]; exact nonarchimedean_laurent_mul_coeff_le_one v hna hf₃_le hf₃_le
  have hf₂₃ : ∀ n : ℤ, v ((f₂ * f₃).coeff n) ≤ 1 :=
    nonarchimedean_laurent_mul_coeff_le_one v hna hf₂_le hf₃_le
  have hc2 : v (2 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 2
  have hc4 : v (4 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 4
  have hc8 : v (8 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 8
  have hc9 : v (9 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 9
  have hc24 : v (24 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 24
  have hc27 : v (27 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 27
  have h1 : v b₁ ≤ 1 := by
    rw [hb₁]; exact nonarch_sub_le_one v hna (hf₂_cub (-5)) (hf₃₂ (-5))
  have h2 : v b₂ ≤ 1 := by
    rw [hb₂]
    exact nonarch_sub_le_one v hna
      (nonarch_add_le_one v hna (hf₃₂ (-4)) (nonarch_mul_le_one v h1 (hf₂₃ (-4))))
      (hf₂_cub (-4))
  have h3 : v b₃ ≤ 1 := by
    rw [hb₃]
    exact nonarch_sub_le_one v hna
      (nonarch_sub_le_one v hna
        (nonarch_add_le_one v hna (hf₂_cub (-3)) (nonarch_mul_le_one v h2 (hf₂₂ (-3))))
        (hf₃₂ (-3)))
      (nonarch_mul_le_one v h1 (hf₂₃ (-3)))
  have h4 : v b₄ ≤ 1 := by
    rw [hb₄]
    exact nonarch_sub_le_one v hna
      (nonarch_sub_le_one v hna
        (nonarch_add_le_one v hna
          (nonarch_add_le_one v hna (hf₃₂ (-2)) (nonarch_mul_le_one v h1 (hf₂₃ (-2))))
          (nonarch_mul_le_one v h3 (hf₃_le (-2))))
        (hf₂_cub (-2)))
      (nonarch_mul_le_one v h2 (hf₂₂ (-2)))
  have h6 : v b₆ ≤ 1 := by
    rw [hb₆]
    exact nonarch_sub_le_one v hna
      (nonarch_sub_le_one v hna
        (nonarch_sub_le_one v hna
          (nonarch_add_le_one v hna
            (nonarch_add_le_one v hna (hf₃₂ 0) (nonarch_mul_le_one v h1 (hf₂₃ 0)))
            (nonarch_mul_le_one v h3 (hf₃_le 0)))
          (hf₂_cub 0))
        (nonarch_mul_le_one v h2 (hf₂₂ 0)))
      (nonarch_mul_le_one v h4 (hf₂_le 0))
  have hB₂ : v (tateB₂ b₁ b₂) ≤ 1 := by
    unfold tateB₂
    exact nonarch_add_le_one v hna (by rw [pow_two]; exact nonarch_mul_le_one v h1 h1)
      (nonarch_mul_le_one v hc4 h2)
  have hB₄ : v (tateB₄ b₁ b₃ b₄) ≤ 1 := by
    unfold tateB₄
    exact nonarch_add_le_one v hna (nonarch_mul_le_one v hc2 h4)
      (nonarch_mul_le_one v h1 h3)
  have hB₆ : v (tateB₆ b₃ b₆) ≤ 1 := by
    unfold tateB₆
    exact nonarch_add_le_one v hna (by rw [pow_two]; exact nonarch_mul_le_one v h3 h3)
      (nonarch_mul_le_one v hc4 h6)
  have hB₈ : v (tateB₈ b₁ b₂ b₃ b₄ b₆) ≤ 1 := by
    unfold tateB₈
    have h11 : v (b₁ ^ 2) ≤ 1 := by rw [pow_two]; exact nonarch_mul_le_one v h1 h1
    have h33 : v (b₃ ^ 2) ≤ 1 := by rw [pow_two]; exact nonarch_mul_le_one v h3 h3
    have h44 : v (b₄ ^ 2) ≤ 1 := by rw [pow_two]; exact nonarch_mul_le_one v h4 h4
    exact nonarch_sub_le_one v hna
      (nonarch_add_le_one v hna
        (nonarch_sub_le_one v hna
          (nonarch_add_le_one v hna
            (nonarch_mul_le_one v h11 h6)
            (nonarch_mul_le_one v (nonarch_mul_le_one v hc4 h2) h6))
          (nonarch_mul_le_one v (nonarch_mul_le_one v h1 h3) h4))
        (nonarch_mul_le_one v h2 h33))
      h44
  have hC₄ : v (tateC₄ b₁ b₂ b₃ b₄) ≤ 1 := by
    unfold tateC₄
    exact nonarch_sub_le_one v hna
      (by rw [pow_two]; exact nonarch_mul_le_one v hB₂ hB₂)
      (nonarch_mul_le_one v hc24 hB₄)
  refine ⟨?_, ?_⟩
  · rw [map_pow]
    exact pow_le_one₀ (v.nonneg _) hC₄
  · unfold tateDisc
    have hB₂_sq : v (tateB₂ b₁ b₂ ^ 2) ≤ 1 := by
      rw [pow_two]; exact nonarch_mul_le_one v hB₂ hB₂
    have hB₄_cub : v (tateB₄ b₁ b₃ b₄ ^ 3) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hB₄
    have hB₆_sq : v (tateB₆ b₃ b₆ ^ 2) ≤ 1 := by
      rw [pow_two]; exact nonarch_mul_le_one v hB₆ hB₆
    have ht1 : v (-(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆) ≤ 1 := by
      rw [neg_mul, v.map_neg]; exact nonarch_mul_le_one v hB₂_sq hB₈
    exact nonarch_add_le_one v hna
      (nonarch_sub_le_one v hna
        (nonarch_sub_le_one v hna ht1 (nonarch_mul_le_one v hc8 hB₄_cub))
        (nonarch_mul_le_one v hc27 hB₆_sq))
      (nonarch_mul_le_one v
        (nonarch_mul_le_one v (nonarch_mul_le_one v hc9 hB₂) hB₄) hB₆)

private theorem mul3_le {a b c A B C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hc hc0
    (mul_nonneg (ha0.trans ha) (hb0.trans hb))

theorem weierstrass_laurent_tate_arch_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {f₂ f₃ : E⸨X⸩} {b₁ b₂ b₃ b₄ b₆ : E}
    (hf₂_ord : f₂.order = -2) (hf₂_lc : f₂.leadingCoeff = 1)
    (hf₂_le : ∀ n : ℤ, v (f₂.coeff n) ≤ 1)
    (hf₃_ord : f₃.order = -3) (hf₃_lc : f₃.leadingCoeff = 1)
    (hf₃_le : ∀ n : ℤ, v (f₃.coeff n) ≤ 1)
    (hW : f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
      f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
        algebraMap E E⸨X⸩ b₆) :
    v (tateC₄ b₁ b₂ b₃ b₄ ^ 3) ≤ ellipticArchCap ∧
      v (tateDisc b₁ b₂ b₃ b₄ b₆) ≤ ellipticArchCap := by
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₆⟩ :=
    isolate_tate_coeffs hf₂_ord hf₂_lc hf₃_ord hf₃_lc hW
  have hf₂_ge : -((2 : ℕ) : ℤ) ≤ f₂.order := by rw [hf₂_ord]; norm_num
  have hf₃_ge : -((3 : ℕ) : ℤ) ≤ f₃.order := by rw [hf₃_ord]; norm_num
  have hf₂₂_ord : -((4 : ℕ) : ℤ) ≤ (f₂ ^ 2).order := by
    rw [pow_two, HahnSeries.order_mul_of_ne_zero (by rw [hf₂_lc, mul_one]; exact one_ne_zero),
      hf₂_ord]
    norm_num
  have hf₂₂_le0 : ∀ m : ℤ, m ≤ 0 → v ((f₂ ^ 2).coeff m) ≤ 5 := by
    intro m hm
    rw [pow_two]
    have h := abv_laurent_mul_coeff_le v hf₂_ge hf₂_ge zero_le_one zero_le_one hf₂_le hf₂_le m
    have hto : ((m + (2 : ℕ) + (2 : ℕ) + 1).toNat : ℝ) ≤ 5 := by
      exact_mod_cast (show (m + (2 : ℕ) + (2 : ℕ) + 1).toNat ≤ 5 by omega)
    linarith
  have hf₃₂_le0 : ∀ m : ℤ, m ≤ 0 → v ((f₃ ^ 2).coeff m) ≤ 7 := by
    intro m hm
    rw [pow_two]
    have h := abv_laurent_mul_coeff_le v hf₃_ge hf₃_ge zero_le_one zero_le_one hf₃_le hf₃_le m
    have hto : ((m + (3 : ℕ) + (3 : ℕ) + 1).toNat : ℝ) ≤ 7 := by
      exact_mod_cast (show (m + (3 : ℕ) + (3 : ℕ) + 1).toNat ≤ 7 by omega)
    linarith
  have hf₂₃_le0 : ∀ m : ℤ, m ≤ 0 → v ((f₂ * f₃).coeff m) ≤ 6 := by
    intro m hm
    have h := abv_laurent_mul_coeff_le v hf₂_ge hf₃_ge zero_le_one zero_le_one hf₂_le hf₃_le m
    have hto : ((m + (2 : ℕ) + (3 : ℕ) + 1).toNat : ℝ) ≤ 6 := by
      exact_mod_cast (show (m + (2 : ℕ) + (3 : ℕ) + 1).toNat ≤ 6 by omega)
    linarith
  have hf₂_cub_le0 : ∀ m : ℤ, m ≤ 0 → v ((f₂ ^ 3).coeff m) ≤ 49 := by
    intro m hm
    have hsplit : f₂ ^ 3 = (f₂ ^ 2) * f₂ := by ring
    rw [hsplit]
    have hf₂₂_all : ∀ n : ℤ, v ((f₂ ^ 2).coeff n) ≤ ((n + 5).toNat : ℝ) := by
      intro n
      rw [pow_two]
      have h := abv_laurent_mul_coeff_le v hf₂_ge hf₂_ge zero_le_one zero_le_one hf₂_le hf₂_le n
      have heq : n + (2 : ℕ) + (2 : ℕ) + 1 = n + 5 := by omega
      rw [heq, mul_one, mul_one] at h
      exact h
    classical
    rw [HahnSeries.coeff_mul]
    let S := Finset.antidiagonal (f₂ ^ 2).isPWO_support f₂.isPWO_support m
    let I : Finset ℤ := Finset.Icc (-4 : ℤ) 2
    have hcard : S.card ≤ I.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun ij hij => ?_) (fun p hp q hq hfst => ?_)
      · rw [Finset.mem_coe, Finset.mem_Icc]
        rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij
        have h1 : (-4 : ℤ) ≤ ij.1 := by
          by_contra hlt
          push Not at hlt
          have hne : (f₂ ^ 2).coeff ij.1 ≠ 0 := by simpa using hij.1
          exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt hf₂₂_ord))
        have h2 : (-2 : ℤ) ≤ ij.2 := by
          by_contra hlt
          push Not at hlt
          have hne : f₂.coeff ij.2 ≠ 0 := by simpa using hij.2.1
          exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt hf₂_ge))
        have hsum := hij.2.2
        omega
      · rw [Finset.mem_coe, Finset.mem_antidiagonal] at hp hq
        ext
        · exact hfst
        · have hp2 := hp.2.2
          have hq2 := hq.2.2
          omega
    have hterm : ∀ ij ∈ S, v ((f₂ ^ 2).coeff ij.1 * f₂.coeff ij.2) ≤ 7 := by
      intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      have h2 : (-2 : ℤ) ≤ ij.2 := by
        by_contra hlt
        push Not at hlt
        have hne : f₂.coeff ij.2 ≠ 0 := by simpa using hij.2.1
        exact hne (HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hlt hf₂_ge))
      have hij1 : ij.1 ≤ 2 := by have := hij.2.2; omega
      have hc1 : v ((f₂ ^ 2).coeff ij.1) ≤ 7 := by
        refine (hf₂₂_all ij.1).trans ?_
        exact_mod_cast (show (ij.1 + 5).toNat ≤ 7 by omega)
      rw [v.map_mul]
      have hc2 := hf₂_le ij.2
      have hnn := v.nonneg (f₂.coeff ij.2)
      nlinarith
    have hI7 : (I.card : ℝ) = 7 := by
      dsimp [I]; rw [Int.card_Icc]; norm_num
    calc
      v (∑ ij ∈ S, (f₂ ^ 2).coeff ij.1 * f₂.coeff ij.2)
          ≤ ∑ ij ∈ S, v ((f₂ ^ 2).coeff ij.1 * f₂.coeff ij.2) := v.sum_le _ _
      _ ≤ ∑ _ij ∈ S, (7 : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * 7 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 49 := by
            have : (S.card : ℝ) ≤ 7 := by rw [← hI7]; exact_mod_cast hcard
            linarith
  have h1 : v b₁ ≤ 56 := by
    rw [hb₁]
    have := abv_sub_le v ((f₂ ^ 3).coeff (-5)) ((f₃ ^ 2).coeff (-5))
    linarith [hf₂_cub_le0 (-5) (by norm_num), hf₃₂_le0 (-5) (by norm_num)]
  have h2 : v b₂ ≤ 392 := by
    rw [hb₂]
    have hs1 := abv_sub_le v ((f₃ ^ 2).coeff (-4) + b₁ * (f₂ * f₃).coeff (-4)) ((f₂ ^ 3).coeff (-4))
    have ha1 := v.add_le ((f₃ ^ 2).coeff (-4)) (b₁ * (f₂ * f₃).coeff (-4))
    rw [v.map_mul] at ha1
    nlinarith [hf₃₂_le0 (-4) (by norm_num), hf₂₃_le0 (-4) (by norm_num),
      hf₂_cub_le0 (-4) (by norm_num), v.nonneg b₁, v.nonneg ((f₂ * f₃).coeff (-4))]
  have h3 : v b₃ ≤ 2352 := by
    rw [hb₃]
    have hs1 := abv_sub_le v
      ((f₂ ^ 3).coeff (-3) + b₂ * (f₂ ^ 2).coeff (-3) - (f₃ ^ 2).coeff (-3))
      (b₁ * (f₂ * f₃).coeff (-3))
    have hs2 := abv_sub_le v
      ((f₂ ^ 3).coeff (-3) + b₂ * (f₂ ^ 2).coeff (-3)) ((f₃ ^ 2).coeff (-3))
    have ha1 := v.add_le ((f₂ ^ 3).coeff (-3)) (b₂ * (f₂ ^ 2).coeff (-3))
    rw [v.map_mul] at hs1 ha1
    nlinarith [hf₂_cub_le0 (-3) (by norm_num), hf₂₂_le0 (-3) (by norm_num),
      hf₃₂_le0 (-3) (by norm_num), hf₂₃_le0 (-3) (by norm_num),
      v.nonneg b₂, v.nonneg ((f₂ ^ 2).coeff (-3)), v.nonneg b₁, v.nonneg ((f₂ * f₃).coeff (-3))]
  have h4 : v b₄ ≤ 4704 := by
    rw [hb₄]
    have hs1 := abv_sub_le v
      ((f₃ ^ 2).coeff (-2) + b₁ * (f₂ * f₃).coeff (-2) + b₃ * f₃.coeff (-2) - (f₂ ^ 3).coeff (-2))
      (b₂ * (f₂ ^ 2).coeff (-2))
    have hs2 := abv_sub_le v
      ((f₃ ^ 2).coeff (-2) + b₁ * (f₂ * f₃).coeff (-2) + b₃ * f₃.coeff (-2))
      ((f₂ ^ 3).coeff (-2))
    have ha1 := v.add_le
      ((f₃ ^ 2).coeff (-2) + b₁ * (f₂ * f₃).coeff (-2)) (b₃ * f₃.coeff (-2))
    have ha2 := v.add_le ((f₃ ^ 2).coeff (-2)) (b₁ * (f₂ * f₃).coeff (-2))
    rw [v.map_mul] at hs1 ha1 ha2
    nlinarith [hf₃₂_le0 (-2) (by norm_num), hf₂₃_le0 (-2) (by norm_num), hf₃_le (-2),
      hf₂_cub_le0 (-2) (by norm_num), hf₂₂_le0 (-2) (by norm_num),
      v.nonneg ((f₂ * f₃).coeff (-2)), v.nonneg (f₃.coeff (-2)), v.nonneg ((f₂ ^ 2).coeff (-2))]
  have h6 : v b₆ ≤ 9408 := by
    rw [hb₆]
    have hs1 := abv_sub_le v
      ((f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0 + b₃ * f₃.coeff 0 -
        (f₂ ^ 3).coeff 0 - b₂ * (f₂ ^ 2).coeff 0)
      (b₄ * f₂.coeff 0)
    have hs2 := abv_sub_le v
      ((f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0 + b₃ * f₃.coeff 0 - (f₂ ^ 3).coeff 0)
      (b₂ * (f₂ ^ 2).coeff 0)
    have hs3 := abv_sub_le v
      ((f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0 + b₃ * f₃.coeff 0) ((f₂ ^ 3).coeff 0)
    have ha1 := v.add_le ((f₃ ^ 2).coeff 0 + b₁ * (f₂ * f₃).coeff 0) (b₃ * f₃.coeff 0)
    have ha2 := v.add_le ((f₃ ^ 2).coeff 0) (b₁ * (f₂ * f₃).coeff 0)
    rw [v.map_mul] at hs1 hs2 ha1 ha2
    nlinarith [hf₃₂_le0 0 (by norm_num), hf₂₃_le0 0 (by norm_num), hf₃_le 0,
      hf₂_cub_le0 0 (by norm_num), hf₂₂_le0 0 (by norm_num), hf₂_le 0,
      v.nonneg ((f₂ * f₃).coeff 0), v.nonneg (f₃.coeff 0), v.nonneg ((f₂ ^ 2).coeff 0),
      v.nonneg (f₂.coeff 0)]
  have h2n : v (2 : E) ≤ 2 := by simpa using abv_natCast_le v 2
  have h4n : v (4 : E) ≤ 4 := by simpa using abv_natCast_le v 4
  have h8n : v (8 : E) ≤ 8 := by simpa using abv_natCast_le v 8
  have h9n : v (9 : E) ≤ 9 := by simpa using abv_natCast_le v 9
  have h24n : v (24 : E) ≤ 24 := by simpa using abv_natCast_le v 24
  have h27n : v (27 : E) ≤ 27 := by simpa using abv_natCast_le v 27
  have hB₂ : v (tateB₂ b₁ b₂) ≤ 4704 := by
    unfold tateB₂
    have ha := v.add_le (b₁ ^ 2) (4 * b₂)
    rw [map_pow, v.map_mul] at ha
    nlinarith [v.nonneg b₁, v.nonneg b₂]
  have hB₄ : v (tateB₄ b₁ b₃ b₄) ≤ 141120 := by
    unfold tateB₄
    have ha := v.add_le (2 * b₄) (b₁ * b₃)
    rw [v.map_mul, v.map_mul] at ha
    nlinarith [v.nonneg b₄, v.nonneg b₃]
  have hB₆ : v (tateB₆ b₃ b₆) ≤ 5569536 := by
    unfold tateB₆
    have ha := v.add_le (b₃ ^ 2) (4 * b₆)
    rw [map_pow, v.map_mul] at ha
    nlinarith [v.nonneg b₃, v.nonneg b₆]
  have hB₈ : v (tateB₈ b₁ b₂ b₃ b₄ b₆) ≤ 3000000000 := by
    unfold tateB₈
    have hs1 := abv_sub_le v
      (b₁ ^ 2 * b₆ + 4 * b₂ * b₆ - b₁ * b₃ * b₄ + b₂ * b₃ ^ 2) (b₄ ^ 2)
    have ha1 := v.add_le
      (b₁ ^ 2 * b₆ + 4 * b₂ * b₆ - b₁ * b₃ * b₄) (b₂ * b₃ ^ 2)
    have hs2 := abv_sub_le v (b₁ ^ 2 * b₆ + 4 * b₂ * b₆) (b₁ * b₃ * b₄)
    have ha2 := v.add_le (b₁ ^ 2 * b₆) (4 * b₂ * b₆)
    simp only [v.map_mul, map_pow] at hs1 ha1 hs2 ha2
    have ht1 : v b₁ ^ 2 * v b₆ ≤ 56 ^ 2 * 9408 :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h1 2) h6 (v.nonneg _) (by positivity)
    have ht2 : v (4 : E) * v b₂ * v b₆ ≤ 4 * 392 * 9408 :=
      mul3_le (v.nonneg _) (v.nonneg _) (v.nonneg _) h4n h2 h6
    have ht3 : v b₁ * v b₃ * v b₄ ≤ 56 * 2352 * 4704 :=
      mul3_le (v.nonneg _) (v.nonneg _) (v.nonneg _) h1 h3 h4
    have ht4 : v b₂ * v b₃ ^ 2 ≤ 392 * 2352 ^ 2 :=
      mul_le_mul h2 (pow_le_pow_left₀ (v.nonneg _) h3 2) (by positivity) (by positivity)
    have ht5 : v b₄ ^ 2 ≤ 4704 ^ 2 := pow_le_pow_left₀ (v.nonneg _) h4 2
    linarith
  have hC₄ : v (tateC₄ b₁ b₂ b₃ b₄) ≤ 26000000 := by
    unfold tateC₄
    have hs := abv_sub_le v (tateB₂ b₁ b₂ ^ 2) (24 * tateB₄ b₁ b₃ b₄)
    rw [map_pow, v.map_mul] at hs
    nlinarith [v.nonneg (tateB₂ b₁ b₂), v.nonneg (tateB₄ b₁ b₃ b₄)]
  refine ⟨?_, ?_⟩
  · rw [map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) hC₄ 3).trans (by unfold ellipticArchCap; norm_num)
  · unfold tateDisc ellipticArchCap
    have ha1 := v.add_le
      (-(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆ - 8 * (tateB₄ b₁ b₃ b₄) ^ 3 -
        27 * (tateB₆ b₃ b₆) ^ 2)
      (9 * tateB₂ b₁ b₂ * tateB₄ b₁ b₃ b₄ * tateB₆ b₃ b₆)
    have hs1 := abv_sub_le v
      (-(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆ - 8 * (tateB₄ b₁ b₃ b₄) ^ 3)
      (27 * (tateB₆ b₃ b₆) ^ 2)
    have hs2 := abv_sub_le v
      (-(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆)
      (8 * (tateB₄ b₁ b₃ b₄) ^ 3)
    have hneg_t1 : v (-(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆) =
        v (tateB₂ b₁ b₂) ^ 2 * v (tateB₈ b₁ b₂ b₃ b₄ b₆) := by
      rw [neg_mul, v.map_neg, v.map_mul, map_pow]
    rw [hneg_t1, v.map_mul, map_pow] at hs2
    simp only [v.map_mul, map_pow] at ha1 hs1
    have hd1 : v (tateB₂ b₁ b₂) ^ 2 * v (tateB₈ b₁ b₂ b₃ b₄ b₆) ≤ 4704 ^ 2 * 3000000000 :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) hB₂ 2) hB₈ (v.nonneg _) (by positivity)
    have hd2 : v (8 : E) * v (tateB₄ b₁ b₃ b₄) ^ 3 ≤ 8 * 141120 ^ 3 :=
      mul_le_mul h8n (pow_le_pow_left₀ (v.nonneg _) hB₄ 3) (by positivity) (by positivity)
    have hd3 : v (27 : E) * v (tateB₆ b₃ b₆) ^ 2 ≤ 27 * 5569536 ^ 2 :=
      mul_le_mul h27n (pow_le_pow_left₀ (v.nonneg _) hB₆ 2) (by positivity) (by positivity)
    have hd4 : v (9 : E) * v (tateB₂ b₁ b₂) * v (tateB₄ b₁ b₃ b₄) * v (tateB₆ b₃ b₆) ≤
        (9 * 4704 * 141120) * 5569536 :=
      mul_le_mul (mul3_le (v.nonneg _) (v.nonneg _) (v.nonneg _) h9n hB₂ hB₄)
        hB₆ (v.nonneg _) (by positivity)
    linarith

/-! ## 3. Picard construction of `ellipticSubalgebra a₄ a₆ ⊂ F⸨X⸩` and coordinate-free span extraction -/

section EllipticPicard

variable {F : Type*} [Field F]

noncomputable def ellStep (a₄ a₆ : F) (S : PowerSeries F) : PowerSeries F :=
  PowerSeries.X ^ 2 *
    (1 + algebraMap F (PowerSeries F) a₄ * S ^ 2 + algebraMap F (PowerSeries F) a₆ * S ^ 3)

noncomputable def ellIter (a₄ a₆ : F) : ℕ → PowerSeries F
  | 0 => 0
  | k + 1 => ellStep a₄ a₆ (ellIter a₄ a₆ k)

private theorem coeff_mul_congr_le {A B A' B' : PowerSeries F} {N : ℕ}
    (hA : ∀ i ≤ N, PowerSeries.coeff i A = PowerSeries.coeff i A')
    (hB : ∀ i ≤ N, PowerSeries.coeff i B = PowerSeries.coeff i B') :
    ∀ i ≤ N, PowerSeries.coeff i (A * B) = PowerSeries.coeff i (A' * B') := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_eq : p.1 + p.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private theorem ellStep_congr_lt (a₄ a₆ : F) {A B : PowerSeries F} {N : ℕ}
    (h : ∀ i ≤ N, PowerSeries.coeff i A = PowerSeries.coeff i B) :
    ∀ d ≤ N + 2, PowerSeries.coeff d (ellStep a₄ a₆ A) = PowerSeries.coeff d (ellStep a₄ a₆ B) := by
  intro d hd
  unfold ellStep
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with h2
  · have hsub : d - 2 ≤ N := by omega
    have h2eq := coeff_mul_congr_le h h (d - 2) hsub
    have h3eq := coeff_mul_congr_le (coeff_mul_congr_le h h) h (d - 2) hsub
    simp only [map_add, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul]
    rw [pow_two, pow_two, h2eq, pow_three, pow_three, ← mul_assoc, ← mul_assoc, h3eq]
  · rfl

private theorem ellIter_stabilize (a₄ a₆ : F) :
    ∀ (k m d : ℕ), d ≤ k →
      PowerSeries.coeff d (ellIter a₄ a₆ (k + m)) = PowerSeries.coeff d (ellIter a₄ a₆ k)
  | 0, 0, _, _ => rfl
  | 0, m + 1, d, hd => by
      have hd0 : d = 0 := by omega
      subst hd0
      unfold ellIter ellStep
      rw [PowerSeries.coeff_X_pow_mul', map_zero]
      simp
  | k + 1, m, d, hd => by
      have ih : ∀ i ≤ k,
          PowerSeries.coeff i (ellIter a₄ a₆ (k + m)) = PowerSeries.coeff i (ellIter a₄ a₆ k) :=
        fun i hi => ellIter_stabilize a₄ a₆ k m i hi
      have hstep := ellStep_congr_lt a₄ a₆ ih d (by omega)
      simpa [ellIter, Nat.succ_add] using hstep

noncomputable def ellInvXPowerSeries (a₄ a₆ : F) : PowerSeries F :=
  PowerSeries.mk fun d => PowerSeries.coeff d (ellIter a₄ a₆ (d + 1))

theorem ellInvXPowerSeries_fixedPoint (a₄ a₆ : F) :
    ellInvXPowerSeries a₄ a₆ = ellStep a₄ a₆ (ellInvXPowerSeries a₄ a₆) := by
  ext d
  have hmk : ∀ i, PowerSeries.coeff i (ellInvXPowerSeries a₄ a₆) =
      PowerSeries.coeff i (ellIter a₄ a₆ (i + 1)) :=
    fun i => PowerSeries.coeff_mk i _
  rw [hmk d]
  have hag : ∀ i ≤ d,
      PowerSeries.coeff i (ellInvXPowerSeries a₄ a₆) =
        PowerSeries.coeff i (ellIter a₄ a₆ (d + 1)) := by
    intro i hi
    rw [hmk i]
    have h := ellIter_stabilize a₄ a₆ (i + 1) (d - i) i (by omega)
    have hadd : i + 1 + (d - i) = d + 1 := by omega
    rw [hadd] at h
    exact h.symm
  have hstep := ellStep_congr_lt a₄ a₆ hag d (by omega)
  rw [hstep]
  have hstab := ellIter_stabilize a₄ a₆ (d + 1) 1 d (by omega)
  simpa [ellIter] using hstab.symm

/-- Formal Laurent parameter `t = X ∈ F⸨X⸩`. -/
noncomputable def ellUniformizer (F : Type*) [Field F] : F⸨X⸩ :=
  HahnSeries.single 1 (1 : F)

/-- Formal Laurent series `s = x_ell⁻¹ ∈ F⸨X⸩` solving `s = t^2 (1 + a₄ s^2 + a₆ s^3)`. -/
noncomputable def ellInvX (a₄ a₆ : F) : F⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ F (ellInvXPowerSeries a₄ a₆)

theorem ellInvX_fixedPoint (a₄ a₆ : F) :
    ellInvX a₄ a₆ =
      (ellUniformizer F) ^ 2 *
        (1 + algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆) ^ 2 +
          algebraMap F F⸨X⸩ a₆ * (ellInvX a₄ a₆) ^ 3) := by
  have hfp := congrArg (HahnSeries.ofPowerSeries ℤ F) (ellInvXPowerSeries_fixedPoint a₄ a₆)
  unfold ellInvX ellUniformizer
  have hX : HahnSeries.ofPowerSeries ℤ F PowerSeries.X = HahnSeries.single 1 (1 : F) :=
    HahnSeries.ofPowerSeries_X
  have hC : ∀ c : F,
      HahnSeries.ofPowerSeries ℤ F (algebraMap F (PowerSeries F) c) = algebraMap F F⸨X⸩ c :=
    fun _ => rfl
  unfold ellStep at hfp
  simpa only [map_mul, map_add, map_one, map_pow, hX, hC] using hfp

theorem ellInvX_order_and_leadingCoeff (a₄ a₆ : F) :
    ellInvX a₄ a₆ ≠ 0 ∧ (ellInvX a₄ a₆).order = 2 ∧ (ellInvX a₄ a₆).leadingCoeff = 1 := by
  -- Use ellInvX = t^2 * (1 + ...) where 1 + ... = ofPowerSeries (1 + a₄ s^2 + a₆ s^3)!
  let uPS : PowerSeries F :=
    1 + algebraMap F (PowerSeries F) a₄ * (ellInvXPowerSeries a₄ a₆) ^ 2 +
      algebraMap F (PowerSeries F) a₆ * (ellInvXPowerSeries a₄ a₆) ^ 3
  have hs_c0 : PowerSeries.constantCoeff (ellInvXPowerSeries a₄ a₆) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ellInvXPowerSeries_fixedPoint]
    unfold ellStep
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have hu_c0 : PowerSeries.constantCoeff uPS = 1 := by
    dsimp [uPS]
    simp [map_add, map_mul, map_pow, hs_c0]
  let uL : F⸨X⸩ := HahnSeries.ofPowerSeries ℤ F uPS
  have huL_eq : ellInvX a₄ a₆ = (ellUniformizer F) ^ 2 * uL := by
    have hfp := ellInvX_fixedPoint a₄ a₆
    have hmap : uL = 1 + algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆) ^ 2 +
        algebraMap F F⸨X⸩ a₆ * (ellInvX a₄ a₆) ^ 3 := by
      dsimp [uL, uPS, ellInvX]
      simp only [map_add, map_mul, map_one, map_pow]
      rw [show HahnSeries.ofPowerSeries ℤ F (PowerSeries.C a₄) = algebraMap F F⸨X⸩ a₄ from rfl,
        show HahnSeries.ofPowerSeries ℤ F (PowerSeries.C a₆) = algebraMap F F⸨X⸩ a₆ from rfl]
    rwa [← hmap] at hfp
  have huL_c0 : uL.coeff 0 = 1 := by
    change (HahnSeries.ofPowerSeries ℤ F uPS).coeff ((0 : ℕ) : ℤ) = 1
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, hu_c0]
  have huL_neg : ∀ n < (0 : ℤ), uL.coeff n = 0 := by
    intro n hn
    dsimp [uL, HahnSeries.ofPowerSeries]
    exact HahnSeries.embDomain_of_notMem_range (by
      rintro ⟨k, hk⟩
      have : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
      change (k : ℤ) = n at hk
      omega)
  have huL_ord : uL.order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (huL_c0 ▸ one_ne_zero)
    · by_contra hlt
      push Not at hlt
      have hc := huL_neg _ hlt
      have huL_ne : uL ≠ 0 := fun h0 => one_ne_zero (by rw [← huL_c0, h0]; rfl)
      exact huL_ne (HahnSeries.coeff_order_eq_zero.mp hc)
  have huL_lc : uL.leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, huL_ord, huL_c0]
  have ht2_eq : (ellUniformizer F) ^ 2 = HahnSeries.single 2 (1 : F) := by
    unfold ellUniformizer
    rw [pow_two, HahnSeries.single_mul_single, one_mul]
    norm_num
  have ht2_ord : ((ellUniformizer F) ^ 2).order = 2 := by
    rw [ht2_eq, HahnSeries.order_single one_ne_zero]
  have ht2_lc : ((ellUniformizer F) ^ 2).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ht2_ord, ht2_eq, HahnSeries.coeff_single_same]
  rw [huL_eq]
  have hlc : ((ellUniformizer F) ^ 2 * uL).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_mul, ht2_lc, huL_lc, mul_one]
  refine ⟨HahnSeries.leadingCoeff_ne_zero.mp (by rw [hlc]; exact one_ne_zero), ?_, hlc⟩
  rw [HahnSeries.order_mul_of_ne_zero (by rw [ht2_lc, huL_lc, mul_one]; exact one_ne_zero),
    ht2_ord, huL_ord, add_zero]

/-- Weierstrass formal-disc coordinate `x_ell = s⁻¹ ∈ F⸨X⸩` (`order = -2`, `leadingCoeff = 1`). -/
noncomputable def ellipticX (a₄ a₆ : F) : F⸨X⸩ := (ellInvX a₄ a₆)⁻¹

/-- Weierstrass formal-disc coordinate `y_ell = t⁻¹ s⁻¹ ∈ F⸨X⸩` (`order = -3`, `leadingCoeff = 1`). -/
noncomputable def ellipticY (a₄ a₆ : F) : F⸨X⸩ := (ellUniformizer F)⁻¹ * (ellInvX a₄ a₆)⁻¹

theorem ellipticX_order_and_leadingCoeff (a₄ a₆ : F) :
    ellipticX a₄ a₆ ≠ 0 ∧ (ellipticX a₄ a₆).order = -2 ∧ (ellipticX a₄ a₆).leadingCoeff = 1 := by
  obtain ⟨hs_ne, hs_ord, hs_lc⟩ := ellInvX_order_and_leadingCoeff a₄ a₆
  have hx_ne : ellipticX a₄ a₆ ≠ 0 := inv_ne_zero hs_ne
  have hmul : ellInvX a₄ a₆ * ellipticX a₄ a₆ = 1 := mul_inv_cancel₀ hs_ne
  have hlc : (ellipticX a₄ a₆).leadingCoeff = 1 := by
    have h1 := congrArg HahnSeries.leadingCoeff hmul
    rw [HahnSeries.leadingCoeff_mul, hs_lc, one_mul, HahnSeries.leadingCoeff_one] at h1
    exact h1
  have hord : (ellipticX a₄ a₆).order = -2 := by
    have h1 := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul_of_ne_zero (by rw [hs_lc, hlc, mul_one]; exact one_ne_zero),
      hs_ord, HahnSeries.order_one] at h1
    omega
  exact ⟨hx_ne, hord, hlc⟩

theorem ellipticY_order_and_leadingCoeff (a₄ a₆ : F) :
    ellipticY a₄ a₆ ≠ 0 ∧ (ellipticY a₄ a₆).order = -3 ∧ (ellipticY a₄ a₆).leadingCoeff = 1 := by
  obtain ⟨hx_ne, hx_ord, hx_lc⟩ := ellipticX_order_and_leadingCoeff a₄ a₆
  have ht_ne : ellUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have ht_ord : (ellUniformizer F).order = 1 := HahnSeries.order_single one_ne_zero
  have ht_lc : (ellUniformizer F).leadingCoeff = 1 := by
    rw [HahnSeries.leadingCoeff_eq, ht_ord]
    exact HahnSeries.coeff_single_same 1 (1 : F)
  have hti_ne : (ellUniformizer F)⁻¹ ≠ 0 := inv_ne_zero ht_ne
  have htmul : ellUniformizer F * (ellUniformizer F)⁻¹ = 1 := mul_inv_cancel₀ ht_ne
  have hti_lc : ((ellUniformizer F)⁻¹).leadingCoeff = 1 := by
    have h1 := congrArg HahnSeries.leadingCoeff htmul
    rw [HahnSeries.leadingCoeff_mul, ht_lc, one_mul, HahnSeries.leadingCoeff_one] at h1
    exact h1
  have hti_ord : ((ellUniformizer F)⁻¹).order = -1 := by
    have h1 := congrArg HahnSeries.order htmul
    rw [HahnSeries.order_mul_of_ne_zero (by rw [ht_lc, hti_lc, mul_one]; exact one_ne_zero),
      ht_ord, HahnSeries.order_one] at h1
    omega
  have hy_eq : ellipticY a₄ a₆ = (ellUniformizer F)⁻¹ * ellipticX a₄ a₆ := rfl
  rw [hy_eq]
  refine ⟨mul_ne_zero hti_ne hx_ne, ?_, ?_⟩
  · rw [HahnSeries.order_mul_of_ne_zero (by rw [hti_lc, hx_lc, mul_one]; exact one_ne_zero),
      hti_ord, hx_ord]
    norm_num
  · rw [HahnSeries.leadingCoeff_mul, hti_lc, hx_lc, mul_one]

/-- `(ellipticX a₄ a₆, ellipticY a₄ a₆)` satisfies the exact short Weierstrass equation in `F⸨X⸩`. -/
theorem ellipticY_sq_eq (a₄ a₆ : F) :
    (ellipticY a₄ a₆) ^ 2 =
      (ellipticX a₄ a₆) ^ 3 + algebraMap F F⸨X⸩ a₄ * ellipticX a₄ a₆ + algebraMap F F⸨X⸩ a₆ := by
  obtain ⟨hs_ne, _, _⟩ := ellInvX_order_and_leadingCoeff a₄ a₆
  have ht_ne : ellUniformizer F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hfp := ellInvX_fixedPoint a₄ a₆
  unfold ellipticY ellipticX
  have hmul : (ellUniformizer F) ^ 2 * (ellInvX a₄ a₆) ^ 3 *
      (((ellUniformizer F)⁻¹ * (ellInvX a₄ a₆)⁻¹) ^ 2 -
        (((ellInvX a₄ a₆)⁻¹) ^ 3 + algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆)⁻¹ +
          algebraMap F F⸨X⸩ a₆)) = 0 := by
    have hts : ellUniformizer F * (ellUniformizer F)⁻¹ = 1 := mul_inv_cancel₀ ht_ne
    have hss : ellInvX a₄ a₆ * (ellInvX a₄ a₆)⁻¹ = 1 := mul_inv_cancel₀ hs_ne
    calc
      (ellUniformizer F) ^ 2 * (ellInvX a₄ a₆) ^ 3 *
          (((ellUniformizer F)⁻¹ * (ellInvX a₄ a₆)⁻¹) ^ 2 -
            (((ellInvX a₄ a₆)⁻¹) ^ 3 + algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆)⁻¹ +
              algebraMap F F⸨X⸩ a₆))
          = (ellUniformizer F * (ellUniformizer F)⁻¹) ^ 2 *
              (ellInvX a₄ a₆ * (ellInvX a₄ a₆)⁻¹) ^ 2 * ellInvX a₄ a₆ -
            (ellUniformizer F) ^ 2 *
              ((ellInvX a₄ a₆ * (ellInvX a₄ a₆)⁻¹) ^ 3 +
                algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆ * (ellInvX a₄ a₆)⁻¹) * (ellInvX a₄ a₆) ^ 2 +
                algebraMap F F⸨X⸩ a₆ * (ellInvX a₄ a₆) ^ 3) := by ring
      _ = ellInvX a₄ a₆ -
            (ellUniformizer F) ^ 2 *
              (1 + algebraMap F F⸨X⸩ a₄ * (ellInvX a₄ a₆) ^ 2 +
                algebraMap F F⸨X⸩ a₆ * (ellInvX a₄ a₆) ^ 3) := by
            rw [hts, hss]; ring
      _ = 0 := sub_eq_zero.mpr hfp
  have hfac_ne : (ellUniformizer F) ^ 2 * (ellInvX a₄ a₆) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ht_ne) (pow_ne_zero 3 hs_ne)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac_ne)

/-- The formal-disc Weierstrass elliptic subalgebra
`A_{a₄, a₆} = {P(x_ell) + Q(x_ell) y_ell | P, Q ∈ F[X]} ⊂ F⸨X⸩`. -/
noncomputable def ellipticSubalgebra (a₄ a₆ : F) : Subalgebra F F⸨X⸩ where
  carrier := {f : F⸨X⸩ | ∃ P Q : F[X],
    f = Polynomial.aeval (ellipticX a₄ a₆) P +
      Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆}
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    obtain ⟨P₁, Q₁, rfl⟩ := hf₁
    obtain ⟨P₂, Q₂, rfl⟩ := hf₂
    refine ⟨P₁ * P₂ + Q₁ * Q₂ * (Polynomial.X ^ 3 + Polynomial.C a₄ * Polynomial.X + Polynomial.C a₆),
      P₁ * Q₂ + Q₁ * P₂, ?_⟩
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have hy := ellipticY_sq_eq a₄ a₆
    have hstep :
        (Polynomial.aeval (ellipticX a₄ a₆) P₁ +
          Polynomial.aeval (ellipticX a₄ a₆) Q₁ * ellipticY a₄ a₆) *
        (Polynomial.aeval (ellipticX a₄ a₆) P₂ +
          Polynomial.aeval (ellipticX a₄ a₆) Q₂ * ellipticY a₄ a₆) =
        Polynomial.aeval (ellipticX a₄ a₆) P₁ * Polynomial.aeval (ellipticX a₄ a₆) P₂ +
          Polynomial.aeval (ellipticX a₄ a₆) Q₁ * Polynomial.aeval (ellipticX a₄ a₆) Q₂ *
            (ellipticY a₄ a₆) ^ 2 +
          (Polynomial.aeval (ellipticX a₄ a₆) P₁ * Polynomial.aeval (ellipticX a₄ a₆) Q₂ +
            Polynomial.aeval (ellipticX a₄ a₆) Q₁ * Polynomial.aeval (ellipticX a₄ a₆) P₂) *
            ellipticY a₄ a₆ := by ring
    rw [hstep, hy]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    obtain ⟨P₁, Q₁, rfl⟩ := hf₁
    obtain ⟨P₂, Q₂, rfl⟩ := hf₂
    refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
    simp only [map_add]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  algebraMap_mem' r := ⟨Polynomial.C r, 0, by simp⟩

theorem ellipticX_mem_ellipticSubalgebra (a₄ a₆ : F) :
    ellipticX a₄ a₆ ∈ ellipticSubalgebra a₄ a₆ :=
  ⟨Polynomial.X, 0, by simp⟩

theorem ellipticY_mem_ellipticSubalgebra (a₄ a₆ : F) :
    ellipticY a₄ a₆ ∈ ellipticSubalgebra a₄ a₆ :=
  ⟨0, 1, by simp⟩

private theorem order_add_of_order_lt {K : Type*} [Field K] {u w : K⸨X⸩}
    (hu : u ≠ 0) (hlt : u.order < w.order) :
    u + w ≠ 0 ∧ (u + w).order = u.order ∧ (u + w).leadingCoeff = u.leadingCoeff := by
  have hu_c : u.coeff u.order ≠ 0 := fun h0 => hu (HahnSeries.coeff_order_eq_zero.mp h0)
  have hw_c : w.coeff u.order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hlt
  have hsum_c : (u + w).coeff u.order = u.coeff u.order := by
    rw [HahnSeries.coeff_add, hw_c, add_zero]
  have hsum_ne : u + w ≠ 0 := by
    rintro h0
    rw [h0] at hsum_c
    exact hu_c hsum_c.symm
  have hord : (u + w).order = u.order := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero (hsum_c ▸ hu_c)
    · by_contra hgt
      push Not at hgt
      have h1 : u.coeff (u + w).order = 0 := HahnSeries.coeff_eq_zero_of_lt_order hgt
      have h2 : w.coeff (u + w).order = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (lt_trans hgt hlt)
      have h3 : (u + w).coeff (u + w).order = 0 := by
        rw [HahnSeries.coeff_add, h1, h2, add_zero]
      exact hsum_ne (HahnSeries.coeff_order_eq_zero.mp h3)
  refine ⟨hsum_ne, hord, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, hord, hsum_c, ← HahnSeries.leadingCoeff_eq]

private theorem aeval_order_neg_two {E : Type*} [Field E] {X₁ : E⸨X⸩}
    (hX_ord : X₁.order = -2) {P : E[X]} (hP : P ≠ 0) :
    Polynomial.aeval X₁ P ≠ 0 ∧
      (Polynomial.aeval X₁ P).order = -(2 * (P.natDegree : ℤ)) ∧
      (Polynomial.aeval X₁ P).leadingCoeff = P.leadingCoeff * X₁.leadingCoeff ^ P.natDegree := by
  have hX_lc : X₁.leadingCoeff ≠ 0 := by
    have hX_ne : X₁ ≠ 0 := by rintro rfl; simp at hX_ord
    exact HahnSeries.leadingCoeff_ne_zero.mpr hX_ne
  have hpow : ∀ d : ℕ,
      (X₁ ^ d).order = -(2 * (d : ℤ)) ∧ (X₁ ^ d).leadingCoeff = X₁.leadingCoeff ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [pow_succ, pow_succ]
        refine ⟨?_, ?_⟩
        · rw [HahnSeries.order_mul_of_ne_zero (by rw [ih.2]; exact mul_ne_zero (pow_ne_zero d hX_lc) hX_lc),
            ih.1, hX_ord]
          push_cast; ring
        · rw [HahnSeries.leadingCoeff_mul, ih.2]
  have hmain : ∀ n : ℕ, ∀ Q : E[X], Q.natDegree ≤ n → Q ≠ 0 →
      Polynomial.aeval X₁ Q ≠ 0 ∧
        (Polynomial.aeval X₁ Q).order = -(2 * (Q.natDegree : ℤ)) ∧
        (Polynomial.aeval X₁ Q).leadingCoeff =
          Q.leadingCoeff * X₁.leadingCoeff ^ Q.natDegree := by
    intro n
    induction n with
    | zero =>
        intro Q hQdeg hQne
        have hd0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQdeg
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
        have hc : c ≠ 0 := fun h0 => hQne (by simp [h0])
        have hCa_eq : algebraMap E E⸨X⸩ c = HahnSeries.single 0 c := by
          ext k; rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]; split_ifs <;> rfl
        have hCa_ord : (algebraMap E E⸨X⸩ c).order = 0 := by
          rw [hCa_eq, HahnSeries.order_single hc]
        have hCa_lc : (algebraMap E E⸨X⸩ c).leadingCoeff = c := by
          rw [HahnSeries.leadingCoeff_eq, hCa_ord, hCa_eq, HahnSeries.coeff_single_same]
        simp only [Polynomial.aeval_C, Polynomial.natDegree_C, Nat.cast_zero, mul_zero,
          neg_zero, pow_zero, mul_one, Polynomial.leadingCoeff_C]
        exact ⟨HahnSeries.leadingCoeff_ne_zero.mp (by rw [hCa_lc]; exact hc), hCa_ord, hCa_lc⟩
    | succ n ih =>
        intro Q hQdeg hQne
        by_cases hle : Q.natDegree ≤ n
        · exact ih Q hle hQne
        · have hd : Q.natDegree = n + 1 := by omega
          let a := Q.leadingCoeff
          have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
          let M : E[X] := Polynomial.C a * Polynomial.X ^ (n + 1)
          let R : E[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (Q.coeff i) * Polynomial.X ^ i
          have hQ_split : Q = M + R := by
            have hsum := Q.as_sum_range_C_mul_X_pow' (by omega : Q.natDegree < n + 2)
            rw [Finset.sum_range_succ] at hsum
            have hcd : Q.coeff (n + 1) = a := by dsimp [a]; rw [← hd, Polynomial.coeff_natDegree]
            rw [hcd] at hsum
            dsimp [M, R]
            rw [add_comm]
            exact hsum
          have hR_deg : R.natDegree ≤ n := by
            dsimp [R]
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            refine ⟨Nat.zero_le n, fun i hi => ?_⟩
            rw [Finset.mem_range] at hi
            exact (Polynomial.natDegree_C_mul_X_pow_le (Q.coeff i) i).trans (by omega)
          have hCa_eq : algebraMap E E⸨X⸩ a = HahnSeries.single 0 a := by
            ext k; rw [algebraMap_laurent_self_coeff, HahnSeries.coeff_single]; split_ifs <;> rfl
          have hCa_ord : (algebraMap E E⸨X⸩ a).order = 0 := by
            rw [hCa_eq, HahnSeries.order_single ha]
          have hCa_lc : (algebraMap E E⸨X⸩ a).leadingCoeff = a := by
            rw [HahnSeries.leadingCoeff_eq, hCa_ord, hCa_eq, HahnSeries.coeff_single_same]
          have hM_eval : Polynomial.aeval X₁ M = algebraMap E E⸨X⸩ a * X₁ ^ (n + 1) := by
            dsimp [M]; simp [map_mul, map_pow]
          have hM_ord : (Polynomial.aeval X₁ M).order = -(2 * ((n + 1 : ℕ) : ℤ)) := by
            rw [hM_eval,
              HahnSeries.order_mul_of_ne_zero
                (by rw [hCa_lc, (hpow (n + 1)).2]; exact mul_ne_zero ha (pow_ne_zero (n + 1) hX_lc)),
              hCa_ord, (hpow (n + 1)).1, zero_add]
          have hM_lc : (Polynomial.aeval X₁ M).leadingCoeff = a * X₁.leadingCoeff ^ (n + 1) := by
            rw [hM_eval, HahnSeries.leadingCoeff_mul, hCa_lc, (hpow (n + 1)).2]
          have hM_ne : Polynomial.aeval X₁ M ≠ 0 :=
            HahnSeries.leadingCoeff_ne_zero.mp
              (by rw [hM_lc]; exact mul_ne_zero ha (pow_ne_zero (n + 1) hX_lc))
          by_cases hR : R = 0
          · have hQM : Polynomial.aeval X₁ Q = Polynomial.aeval X₁ M := by
              rw [hQ_split, hR, add_zero]
            rw [hQM, hd]
            exact ⟨hM_ne, hM_ord, hM_lc⟩
          · obtain ⟨_, hR_ord, _⟩ := ih R hR_deg hR
            have hlt_ord : (Polynomial.aeval X₁ M).order < (Polynomial.aeval X₁ R).order := by
              rw [hM_ord, hR_ord]
              omega
            obtain ⟨hsum_ne, hsum_ord, hsum_lc⟩ := order_add_of_order_lt hM_ne hlt_ord
            have hQ_eval : Polynomial.aeval X₁ Q =
                Polynomial.aeval X₁ M + Polynomial.aeval X₁ R := by
              rw [hQ_split, map_add]
            rw [hQ_eval, hd]
            exact ⟨hsum_ne, hsum_ord.trans hM_ord, hsum_lc.trans hM_lc⟩
  exact hmain P.natDegree P le_rfl hP

theorem weierstrassGapSet_ellipticSubalgebra (a₄ a₆ : F) :
    weierstrassGapSet (ellipticSubalgebra a₄ a₆) = {1} := by
  obtain ⟨_, hx_ord, _⟩ := ellipticX_order_and_leadingCoeff a₄ a₆
  obtain ⟨_, hy_ord, hy_lc⟩ := ellipticY_order_and_leadingCoeff a₄ a₆
  ext k
  simp only [weierstrassGapSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hgap
    by_contra hk1
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · let f : F⸨X⸩ := (ellipticX a₄ a₆) ^ m
      have hf_mem : f ∈ ellipticSubalgebra a₄ a₆ :=
        (ellipticSubalgebra a₄ a₆).pow_mem (ellipticX_mem_ellipticSubalgebra a₄ a₆) m
      have hXm_ne : (Polynomial.X : F[X]) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
      have hf_ord : f.order = -((m + m : ℕ) : ℤ) := by
        have h := (aeval_order_neg_two hx_ord hXm_ne).2.1
        simp only [map_pow, Polynomial.aeval_X, Polynomial.natDegree_X_pow] at h
        dsimp [f]
        omega
      exact hgap f hf_mem hf_ord
    · have hm_pos : 1 ≤ m := by omega
      let d := m - 1
      let f : F⸨X⸩ := (ellipticX a₄ a₆) ^ d * ellipticY a₄ a₆
      have hf_mem : f ∈ ellipticSubalgebra a₄ a₆ :=
        (ellipticSubalgebra a₄ a₆).mul_mem
          ((ellipticSubalgebra a₄ a₆).pow_mem (ellipticX_mem_ellipticSubalgebra a₄ a₆) d)
          (ellipticY_mem_ellipticSubalgebra a₄ a₆)
      have hXd_ne : (Polynomial.X : F[X]) ^ d ≠ 0 := pow_ne_zero d Polynomial.X_ne_zero
      have hpow := aeval_order_neg_two hx_ord hXd_ne
      simp only [map_pow, Polynomial.aeval_X, Polynomial.natDegree_X_pow] at hpow
      have hf_ord : f.order = -((2 * m + 1 : ℕ) : ℤ) := by
        dsimp [f]
        rw [HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hpow.1) (by rw [hy_lc]; exact one_ne_zero)),
          hpow.2.1, hy_ord]
        omega
      exact hgap f hf_mem hf_ord
  · rintro rfl f ⟨P, Q, rfl⟩ hord
    by_cases hP : P = 0
    · by_cases hQ : Q = 0
      · simp [hP, hQ] at hord
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        rw [hP, map_zero, zero_add,
          HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne) (by rw [hy_lc]; exact one_ne_zero)),
          hQe_ord, hy_ord] at hord
        omega
    · obtain ⟨hPe_ne, hPe_ord, _⟩ := aeval_order_neg_two hx_ord hP
      by_cases hQ : Q = 0
      · rw [hQ, map_zero, zero_mul, add_zero, hPe_ord] at hord
        omega
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        have hQy_ord : (Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆).order =
            -(2 * (Q.natDegree : ℤ)) - 3 := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne) (by rw [hy_lc]; exact one_ne_zero)),
            hQe_ord, hy_ord]
          ring
        have hQy_ne : Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆ ≠ 0 :=
          mul_ne_zero hQe_ne (by rintro h0; rw [h0] at hy_ord; norm_num at hy_ord)
        rcases lt_trichotomy (Polynomial.aeval (ellipticX a₄ a₆) P).order
            (Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆).order with hlt | heq | hgt
        · have h := (order_add_of_order_lt hPe_ne hlt).2.1
          rw [h, hPe_ord] at hord
          omega
        · rw [hPe_ord, hQy_ord] at heq
          omega
        · rw [add_comm] at hord
          have h := (order_add_of_order_lt hQy_ne hgt).2.1
          rw [h, hQy_ord] at hord
          omega

/-- For every `a₄, a₆ ∈ F`, `ellipticSubalgebra a₄ a₆` satisfies `IsWeierstrassPointedSubalgebra 1`. -/
theorem ellipticSubalgebra_isWeierstrassPointedSubalgebra (a₄ a₆ : F) :
    IsWeierstrassPointedSubalgebra 1 (ellipticSubalgebra a₄ a₆) := by
  obtain ⟨_, hx_ord, _⟩ := ellipticX_order_and_leadingCoeff a₄ a₆
  obtain ⟨hy_ne, hy_ord, hy_lc⟩ := ellipticY_order_and_leadingCoeff a₄ a₆
  refine ⟨?_, ?_⟩
  · rintro f ⟨P, Q, rfl⟩
    by_cases hP : P = 0
    · by_cases hQ : Q = 0
      · simp [hP, hQ]
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        rw [hP, map_zero, zero_add,
          HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne) (by rw [hy_lc]; exact one_ne_zero)),
          hQe_ord, hy_ord]
        omega
    · obtain ⟨hPe_ne, hPe_ord, _⟩ := aeval_order_neg_two hx_ord hP
      by_cases hQ : Q = 0
      · rw [hQ, map_zero, zero_mul, add_zero, hPe_ord]
        omega
      · obtain ⟨hQe_ne, hQe_ord, _⟩ := aeval_order_neg_two hx_ord hQ
        have hQy_ord : (Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆).order =
            -(2 * (Q.natDegree : ℤ)) - 3 := by
          rw [HahnSeries.order_mul_of_ne_zero
              (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQe_ne) (by rw [hy_lc]; exact one_ne_zero)),
            hQe_ord, hy_ord]
          ring
        have hQy_ne : Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆ ≠ 0 :=
          mul_ne_zero hQe_ne hy_ne
        rcases lt_trichotomy (Polynomial.aeval (ellipticX a₄ a₆) P).order
            (Polynomial.aeval (ellipticX a₄ a₆) Q * ellipticY a₄ a₆).order with hlt | heq | hgt
        · rw [(order_add_of_order_lt hPe_ne hlt).2.1, hPe_ord]; omega
        · rw [hPe_ord, hQy_ord] at heq; omega
        · rw [add_comm, (order_add_of_order_lt hQy_ne hgt).2.1, hQy_ord]; omega
  · rw [weierstrassGapSet_ellipticSubalgebra]
    simp

private theorem span_range_elliptic_form {E : Type*} [Field E] [Algebra F E]
    (a₄ a₆ : F) (ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩)
    {f : E⸨X⸩} (hf : f ∈ Submodule.span E (Set.range ι)) :
    let xA : ellipticSubalgebra a₄ a₆ := ⟨ellipticX a₄ a₆, ellipticX_mem_ellipticSubalgebra a₄ a₆⟩
    let yA : ellipticSubalgebra a₄ a₆ := ⟨ellipticY a₄ a₆, ellipticY_mem_ellipticSubalgebra a₄ a₆⟩
    ∃ P Q : E[X], f = Polynomial.aeval (ι xA) P + Polynomial.aeval (ι xA) Q * ι yA := by
  let xA : ellipticSubalgebra a₄ a₆ := ⟨ellipticX a₄ a₆, ellipticX_mem_ellipticSubalgebra a₄ a₆⟩
  let yA : ellipticSubalgebra a₄ a₆ := ⟨ellipticY a₄ a₆, ellipticY_mem_ellipticSubalgebra a₄ a₆⟩
  change ∃ P Q : E[X], f = Polynomial.aeval (ι xA) P + Polynomial.aeval (ι xA) Q * ι yA
  have halg_comm : ∀ c : F, algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
    intro c
    ext k
    rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
  have hpoly_map : ∀ p : F[X],
      ι ⟨Polynomial.aeval (ellipticX a₄ a₆) p, ⟨p, 0, by simp⟩⟩ =
        Polynomial.aeval (ι xA) (p.map (algebraMap F E)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        have hsub : (⟨Polynomial.aeval (ellipticX a₄ a₆) (p₁ + p₂), ⟨p₁ + p₂, 0, by simp⟩⟩ :
            ellipticSubalgebra a₄ a₆) =
          ⟨Polynomial.aeval (ellipticX a₄ a₆) p₁, ⟨p₁, 0, by simp⟩⟩ +
            ⟨Polynomial.aeval (ellipticX a₄ a₆) p₂, ⟨p₂, 0, by simp⟩⟩ :=
          Subtype.ext (map_add _ p₁ p₂)
        rw [hsub, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
    | monomial n c =>
        have hsub : (⟨Polynomial.aeval (ellipticX a₄ a₆) (Polynomial.monomial n c),
            ⟨Polynomial.monomial n c, 0, by simp⟩⟩ : ellipticSubalgebra a₄ a₆) =
          algebraMap F (ellipticSubalgebra a₄ a₆) c * xA ^ n :=
          Subtype.ext (by simp [xA, Polynomial.aeval_monomial])
        rw [hsub, map_mul, map_pow, AlgHom.commutes, Polynomial.map_monomial,
          Polynomial.aeval_monomial, halg_comm]
  induction hf using Submodule.span_induction with
  | mem z hz =>
      rcases hz with ⟨a, rfl⟩
      obtain ⟨P, Q, ha_eq⟩ := a.2
      have ha_sub : a = ⟨Polynomial.aeval (ellipticX a₄ a₆) P, ⟨P, 0, by simp⟩⟩ +
          ⟨Polynomial.aeval (ellipticX a₄ a₆) Q, ⟨Q, 0, by simp⟩⟩ * yA :=
        Subtype.ext ha_eq
      refine ⟨P.map (algebraMap F E), Q.map (algebraMap F E), ?_⟩
      rw [ha_sub, map_add, map_mul, hpoly_map P, hpoly_map Q]
  | zero =>
      exact ⟨0, 0, by simp⟩
  | add z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, Q₁, rfl⟩ := ih₁
      obtain ⟨P₂, Q₂, rfl⟩ := ih₂
      refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
      simp only [map_add]; ring
  | smul c z _ ih =>
      obtain ⟨P, Q, rfl⟩ := ih
      refine ⟨Polynomial.C c * P, Polynomial.C c * Q, ?_⟩
      simp only [map_mul, Polynomial.aeval_C]
      rw [laurent_smul_eq_algebraMap_mul]
      ring

/-- **Coordinate-Free Local `c₄ / Δ` Bound for `FormalIsDisc 1` on `ellipticSubalgebra a₄ a₆`**:
under *any* formal coordinate-change embedding `ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩` satisfying
`FormalIsDisc 1 v ι μ`, both `v (shortC₄ a₄ ^ 3) * v μ ^ 12` and `v (shortDisc a₄ a₆) * v μ ^ 12`
are bounded above by `ellipticArchCap` (and by `1` whenever `v` is nonarchimedean). -/
theorem formalIsDisc_one_elliptic_invariant_bounds {E : Type*} [Field E] [Algebra F E]
    (a₄ a₆ : F) (v : AbsoluteValue E ℝ)
    {ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩} {μ : E}
    (hdisc : FormalIsDisc 1 v ι μ) :
    (v (algebraMap F E (shortC₄ a₄) ^ 3) * (v μ) ^ 12 ≤ ellipticArchCap ∧
      v (algebraMap F E (shortDisc a₄ a₆)) * (v μ) ^ 12 ≤ ellipticArchCap) ∧
    (IsNonarchimedean v →
      v (algebraMap F E (shortC₄ a₄) ^ 3) * (v μ) ^ 12 ≤ 1 ∧
        v (algebraMap F E (shortDisc a₄ a₆)) * (v μ) ^ 12 ≤ 1) := by
  have hμ : μ ≠ 0 := hdisc.1
  let xA : ellipticSubalgebra a₄ a₆ := ⟨ellipticX a₄ a₆, ellipticX_mem_ellipticSubalgebra a₄ a₆⟩
  let yA : ellipticSubalgebra a₄ a₆ := ⟨ellipticY a₄ a₆, ellipticY_mem_ellipticSubalgebra a₄ a₆⟩
  obtain ⟨_, hx_ord, hx_lc⟩ := ellipticX_order_and_leadingCoeff a₄ a₆
  obtain ⟨_, hy_ord, hy_lc⟩ := ellipticY_order_and_leadingCoeff a₄ a₆
  have hX₁_ord : (ι xA).order = -2 := (hdisc.2.1 xA).1.trans hx_ord
  have hX₁_lc : (ι xA).leadingCoeff = (μ ^ 2)⁻¹ := by
    rw [(hdisc.2.1 xA).2, hx_ord, hx_lc, map_one, mul_one]
    change μ ^ (-(2 : ℕ) : ℤ) = (μ ^ 2)⁻¹
    rw [zpow_neg, zpow_natCast]
  have hY₁_ord : (ι yA).order = -3 := (hdisc.2.1 yA).1.trans hy_ord
  have hY₁_lc : (ι yA).leadingCoeff = (μ ^ 3)⁻¹ := by
    rw [(hdisc.2.1 yA).2, hy_ord, hy_lc, map_one, mul_one]
    change μ ^ (-(3 : ℕ) : ℤ) = (μ ^ 3)⁻¹
    rw [zpow_neg, zpow_natCast]
  have hY₁_ne : ι yA ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mp (by rw [hY₁_lc]; exact inv_ne_zero (pow_ne_zero 3 hμ))
  have hY₁_eq : (ι yA) ^ 2 =
      (ι xA) ^ 3 + algebraMap E E⸨X⸩ (algebraMap F E a₄) * ι xA +
        algebraMap E E⸨X⸩ (algebraMap F E a₆) := by
    have hsub : yA ^ 2 =
        xA ^ 3 + algebraMap F (ellipticSubalgebra a₄ a₆) a₄ * xA +
          algebraMap F (ellipticSubalgebra a₄ a₆) a₆ :=
      Subtype.ext (ellipticY_sq_eq a₄ a₆)
    have hmap := congrArg ι hsub
    have hcomm : ∀ c : F,
        ι (algebraMap F (ellipticSubalgebra a₄ a₆) c) = algebraMap E E⸨X⸩ (algebraMap F E c) := by
      intro c
      rw [AlgHom.commutes]
      ext n
      rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
    simpa only [map_pow, map_add, map_mul, hcomm] using hmap
  obtain ⟨f₂, hf₂_span, hf₂_ord, hf₂_lc, hf₂_le⟩ := hdisc.2.2 2 ⟨by omega, by omega⟩
  obtain ⟨f₃, hf₃_span, hf₃_ord, hf₃_lc, hf₃_le⟩ := hdisc.2.2 3 ⟨by omega, by omega⟩
  obtain ⟨P₂, Q₂, hf₂_PQ⟩ := span_range_elliptic_form a₄ a₆ ι hf₂_span
  have hQ₂_zero : Q₂ = 0 := by
    by_contra hQ₂
    obtain ⟨hQ₂e_ne, hQ₂e_ord, _⟩ := aeval_order_neg_two hX₁_ord hQ₂
    have hQy_ord : (Polynomial.aeval (ι xA) Q₂ * ι yA).order = -(2 * (Q₂.natDegree : ℤ)) - 3 := by
      rw [HahnSeries.order_mul_of_ne_zero
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQ₂e_ne)
            (HahnSeries.leadingCoeff_ne_zero.mpr hY₁_ne)),
        hQ₂e_ord, hY₁_ord]
      ring
    have hQy_ne : Polynomial.aeval (ι xA) Q₂ * ι yA ≠ 0 := mul_ne_zero hQ₂e_ne hY₁_ne
    by_cases hP₂ : P₂ = 0
    · rw [hf₂_PQ, hP₂, map_zero, zero_add, hQy_ord] at hf₂_ord
      omega
    · obtain ⟨hP₂e_ne, hP₂e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₂
      rcases lt_trichotomy (Polynomial.aeval (ι xA) P₂).order
          (Polynomial.aeval (ι xA) Q₂ * ι yA).order with hlt | heq | hgt
      · have hsum_ord := (order_add_of_order_lt hP₂e_ne hlt).2.1
        rw [hf₂_PQ] at hf₂_ord
        rw [hsum_ord, hP₂e_ord] at hf₂_ord
        rw [hP₂e_ord, hQy_ord] at hlt
        omega
      · rw [hP₂e_ord, hQy_ord] at heq; omega
      · have hsum_ord := (order_add_of_order_lt hQy_ne hgt).2.1
        rw [hf₂_PQ, add_comm, hsum_ord, hQy_ord] at hf₂_ord
        omega
  have hP₂_ne : P₂ ≠ 0 := by
    rintro rfl
    simp [hf₂_PQ, hQ₂_zero] at hf₂_ord
  obtain ⟨_, hP₂e_ord, hP₂e_lc⟩ := aeval_order_neg_two hX₁_ord hP₂_ne
  have hP₂_deg : P₂.natDegree = 1 := by
    rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero] at hf₂_ord
    rw [hf₂_ord] at hP₂e_ord
    omega
  have hP₂_c1 : P₂.coeff 1 = μ ^ 2 := by
    have hlc_eq : (Polynomial.aeval (ι xA) P₂).leadingCoeff = 1 := by
      rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero] at hf₂_lc
      exact hf₂_lc
    rw [hP₂e_lc, hP₂_deg, pow_one, hX₁_lc, Polynomial.leadingCoeff, hP₂_deg] at hlc_eq
    exact (mul_inv_eq_one₀ (pow_ne_zero 2 hμ)).mp hlc_eq
  let r₀ : E := P₂.coeff 0
  have hf₂_form : f₂ = algebraMap E E⸨X⸩ (μ ^ 2) * ι xA + algebraMap E E⸨X⸩ r₀ := by
    have hP₂_sum := P₂.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (le_of_eq hP₂_deg))
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hP₂_c1] at hP₂_sum
    rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero, hP₂_sum]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    dsimp [r₀]
    ring
  obtain ⟨P₃, Q₃, hf₃_PQ⟩ := span_range_elliptic_form a₄ a₆ ι hf₃_span
  have hQ₃_ne : Q₃ ≠ 0 := by
    rintro rfl
    rw [hf₃_PQ, map_zero, zero_mul, add_zero] at hf₃_ord
    by_cases hP₃ : P₃ = 0
    · simp [hP₃] at hf₃_ord
    · obtain ⟨_, hP₃e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₃
      rw [hf₃_ord] at hP₃e_ord
      omega
  obtain ⟨hQ₃e_ne, hQ₃e_ord, hQ₃e_lc⟩ := aeval_order_neg_two hX₁_ord hQ₃_ne
  have hQy₃_ord : (Polynomial.aeval (ι xA) Q₃ * ι yA).order = -(2 * (Q₃.natDegree : ℤ)) - 3 := by
    rw [HahnSeries.order_mul_of_ne_zero
        (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hQ₃e_ne)
          (HahnSeries.leadingCoeff_ne_zero.mpr hY₁_ne)),
      hQ₃e_ord, hY₁_ord]
    ring
  have hQy₃_ne : Polynomial.aeval (ι xA) Q₃ * ι yA ≠ 0 := mul_ne_zero hQ₃e_ne hY₁_ne
  have hP₃_deg_le : P₃.natDegree ≤ 1 ∧ Q₃.natDegree = 0 := by
    by_cases hP₃ : P₃ = 0
    · simp only [hP₃, Polynomial.natDegree_zero, zero_le, true_and]
      rw [hf₃_PQ, hP₃, map_zero, zero_add, hQy₃_ord] at hf₃_ord
      omega
    · obtain ⟨hP₃e_ne, hP₃e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₃
      rcases lt_trichotomy (Polynomial.aeval (ι xA) P₃).order
          (Polynomial.aeval (ι xA) Q₃ * ι yA).order with hlt | heq | hgt
      · have hsum_ord := (order_add_of_order_lt hP₃e_ne hlt).2.1
        rw [hf₃_PQ, hsum_ord, hP₃e_ord] at hf₃_ord
        omega
      · rw [hP₃e_ord, hQy₃_ord] at heq; omega
      · have hsum_ord := (order_add_of_order_lt hQy₃_ne hgt).2.1
        rw [hf₃_PQ, add_comm, hsum_ord, hQy₃_ord] at hf₃_ord
        rw [hP₃e_ord, hQy₃_ord] at hgt
        omega
  have hQ₃_c0 : Q₃.coeff 0 = μ ^ 3 := by
    have hQy_lc : (Polynomial.aeval (ι xA) Q₃ * ι yA).leadingCoeff = 1 := by
      by_cases hP₃ : P₃ = 0
      · simpa [hf₃_PQ, hP₃] using hf₃_lc
      · obtain ⟨_, hP₃e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₃
        have hgt : (Polynomial.aeval (ι xA) Q₃ * ι yA).order <
            (Polynomial.aeval (ι xA) P₃).order := by
          rw [hQy₃_ord, hP₃e_ord, hP₃_deg_le.2]; have := hP₃_deg_le.1; omega
        have hlc := (order_add_of_order_lt hQy₃_ne hgt).2.2
        rw [add_comm] at hlc
        rw [← hlc, ← hf₃_PQ, hf₃_lc]
    rw [HahnSeries.leadingCoeff_mul, hQ₃e_lc, hP₃_deg_le.2, pow_zero, mul_one,
      Polynomial.leadingCoeff, hP₃_deg_le.2, hY₁_lc] at hQy_lc
    exact (mul_inv_eq_one₀ (pow_ne_zero 3 hμ)).mp hQy_lc
  let s₁ : E := P₃.coeff 1 * (μ ^ 2)⁻¹
  let t₀ : E := P₃.coeff 0 - s₁ * r₀
  have hf₃_form : f₃ =
      algebraMap E E⸨X⸩ (μ ^ 3) * ι yA + algebraMap E E⸨X⸩ s₁ * f₂ + algebraMap E E⸨X⸩ t₀ := by
    have hP₃_sum := P₃.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP₃_deg_le.1)
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hP₃_sum
    have hQ₃_sum := Q₃.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (le_of_eq hP₃_deg_le.2))
    rw [Finset.sum_range_one, pow_zero, mul_one, hQ₃_c0] at hQ₃_sum
    have hs₁_mul : s₁ * μ ^ 2 = P₃.coeff 1 := by
      dsimp [s₁]; exact inv_mul_cancel_right₀ (pow_ne_zero 2 hμ) (P₃.coeff 1)
    have ht₀_add : s₁ * r₀ + t₀ = P₃.coeff 0 := by dsimp [t₀]; ring
    rw [hf₃_PQ, hP₃_sum, hQ₃_sum, hf₂_form]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    calc
      algebraMap E E⸨X⸩ (P₃.coeff 0) + algebraMap E E⸨X⸩ (P₃.coeff 1) * ι xA +
          algebraMap E E⸨X⸩ (μ ^ 3) * ι yA
          = algebraMap E E⸨X⸩ (μ ^ 3) * ι yA +
            algebraMap E E⸨X⸩ (s₁ * μ ^ 2) * ι xA +
            algebraMap E E⸨X⸩ (s₁ * r₀ + t₀) := by
            rw [hs₁_mul, ht₀_add]; ring
      _ = algebraMap E E⸨X⸩ (μ ^ 3) * ι yA +
            algebraMap E E⸨X⸩ s₁ * (algebraMap E E⸨X⸩ (μ ^ 2) * ι xA + algebraMap E E⸨X⸩ r₀) +
            algebraMap E E⸨X⸩ t₀ := by
            simp only [map_add, map_mul]; ring
  let a₄E : E := algebraMap F E a₄
  let a₆E : E := algebraMap F E a₆
  let b₁ : E := -2 * s₁
  let b₂ : E := -3 * r₀ - s₁ ^ 2
  let b₃ : E := -2 * t₀
  let b₄ : E := 3 * r₀ ^ 2 + a₄E * μ ^ 4 - 2 * s₁ * t₀
  let b₆ : E := -r₀ ^ 3 - a₄E * μ ^ 4 * r₀ + a₆E * μ ^ 6 - t₀ ^ 2
  have hW_eq :
      f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
        f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
          algebraMap E E⸨X⸩ b₆ := by
    have hshift := weierstrass_shifted_equation
      (X₁ := ι xA) (Y₁ := ι yA) (f₂ := f₂) (f₃ := f₃)
      (μ := algebraMap E E⸨X⸩ μ)
      (a₄ := algebraMap E E⸨X⸩ a₄E) (a₆ := algebraMap E E⸨X⸩ a₆E)
      (r := algebraMap E E⸨X⸩ r₀) (s₁ := algebraMap E E⸨X⸩ s₁) (t₀ := algebraMap E E⸨X⸩ t₀)
      (by simpa [map_pow] using hf₂_form)
      (by simpa [map_pow] using hf₃_form)
      hY₁_eq
    dsimp [b₁, b₂, b₃, b₄, b₆]
    simpa only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat] using hshift
  have hc4_id : tateC₄ b₁ b₂ b₃ b₄ ^ 3 = algebraMap F E (shortC₄ a₄) ^ 3 * μ ^ 12 := by
    dsimp [b₁, b₂, b₃, b₄]
    rw [tateC₄_shifted a₄E μ r₀ s₁ t₀]
    have hmap_c4 : shortC₄ a₄E = algebraMap F E (shortC₄ a₄) := by
      unfold shortC₄; dsimp [a₄E]; simp [map_mul, map_neg, map_ofNat]
    rw [hmap_c4]
    ring
  have hdisc_id : tateDisc b₁ b₂ b₃ b₄ b₆ = algebraMap F E (shortDisc a₄ a₆) * μ ^ 12 := by
    dsimp [b₁, b₂, b₃, b₄, b₆]
    rw [tateDisc_shifted a₄E a₆E μ r₀ s₁ t₀]
    have hmap_d : shortDisc a₄E a₆E = algebraMap F E (shortDisc a₄ a₆) := by
      unfold shortDisc; dsimp [a₄E, a₆E]; simp [map_mul, map_add, map_neg, map_pow, map_ofNat]
    rw [hmap_d]
  have harch := weierstrass_laurent_tate_arch_le v hf₂_ord hf₂_lc hf₂_le hf₃_ord hf₃_lc hf₃_le hW_eq
  rw [hc4_id, hdisc_id, v.map_mul, v.map_mul, map_pow v μ 12] at harch
  refine ⟨harch, fun hna => ?_⟩
  have hna_le :=
    weierstrass_laurent_tate_nonarch_le v hna hf₂_ord hf₂_lc hf₂_le hf₃_ord hf₃_lc hf₃_le hW_eq
  rwa [hc4_id, hdisc_id, v.map_mul, v.map_mul, map_pow v μ 12] at hna_le

end EllipticPicard

/-! ## 4. Global $j$-invariant height lower bound, smooth-vs-cuspidal phase transition, and Frey–Hellegouarch reduction -/

private theorem posLog_eq_log_max_one {x : ℝ} (hx : 0 ≤ x) :
    Real.posLog x = Real.log (max 1 x) := by
  rw [Real.posLog_def]
  change max (0 : ℝ) (Real.log x) = Real.log (max 1 x)
  by_cases hx1 : 1 ≤ x
  · rw [max_eq_right hx1, max_eq_right (Real.log_nonneg hx1)]
  · push Not at hx1
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [max_eq_left (le_of_lt hx1), Real.log_one, max_eq_left (le_of_lt (Real.log_neg hpos hx1))]

private theorem sum_infinitePlace_add_finsum_finitePlace_log_eq_zero
    {K : Type*} [Field K] [NumberField K] {x : K} (hx : x ≠ 0) :
    (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) +
      (∑ᶠ w : FinitePlace K, Real.log (w x)) = 0 := by
  have hprod :
      (∏ v : InfinitePlace K, (v x) ^ v.mult) * (∏ᶠ w : FinitePlace K, w x) = 1 :=
    NumberField.prod_abs_eq_one hx
  have hinf_pos : ∀ v : InfinitePlace K, 0 < (v x) ^ v.mult :=
    fun v => pow_pos (InfinitePlace.pos_iff.mpr hx) _
  have hinf_prod_pos : 0 < ∏ v : InfinitePlace K, (v x) ^ v.mult :=
    Finset.prod_pos fun v _ => hinf_pos v
  have hfin_supp : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have hfin_pos : 0 < ∏ᶠ w : FinitePlace K, w x := by
    rw [finprod_eq_prod _ hfin_supp]
    exact Finset.prod_pos fun w _ => (w.1.pos hx)
  have hlog := congrArg Real.log hprod
  rw [Real.log_one, Real.log_mul (ne_of_gt hinf_prod_pos) (ne_of_gt hfin_pos),
    Real.log_prod (fun v _ => ne_of_gt (hinf_pos v))] at hlog
  simp_rw [Real.log_pow] at hlog
  have hfin_log :
      Real.log (∏ᶠ w : FinitePlace K, w x) = ∑ᶠ w : FinitePlace K, Real.log (w x) := by
    rw [finprod_eq_prod _ hfin_supp,
      Real.log_prod (fun w _ => ne_of_gt (w.1.pos hx)),
      finsum_eq_sum_of_support_subset _ (s := hfin_supp.toFinset)]
    intro w hw
    rw [Function.mem_support] at hw
    have hwx_ne1 : w x ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
    exact (hfin_supp.mem_toFinset).mpr (Function.mem_mulSupport.mpr hwx_ne1)
  rwa [hfin_log] at hlog

private theorem elliptic_formalHeightLe_witness_bound
    {F : Type} [Field F] [NumberField F]
    {a₄ a₆ : F} (hΔ : shortDisc a₄ a₆ ≠ 0)
    (E : Type) [Field E] [NumberField E] [Algebra F E]
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E)
    (harch : ∀ v : InfinitePlace E, ∃ ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsDisc 1 v.1 ι (μ v))
    (hnonarch : ∀ w : FinitePlace E, ∃ ι : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsDisc 1 w.1 ι (ν w))
    (hfin_ν : {w : FinitePlace E | w (ν w) ≠ 1}.Finite)
    {h : ℝ}
    (hsum_le : -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h) :
    Height.logHeight₁ (algebraMap F E (shortJInvariant a₄ a₆)) /
        (12 * (Module.finrank ℚ E : ℝ)) -
      Real.log ellipticArchCap / 12 ≤
      h / (Module.finrank ℚ F : ℝ) ∧
    -(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h := by
  let ΔE : E := algebraMap F E (shortDisc a₄ a₆)
  let c4_cubE : E := algebraMap F E (shortC₄ a₄) ^ 3
  let jE : E := algebraMap F E (shortJInvariant a₄ a₆)
  have hΔE : ΔE ≠ 0 := by
    dsimp [ΔE]; exact fun h0 => hΔ ((RingHom.injective (algebraMap F E)) (by simpa using h0))
  have hjE_eq : jE = c4_cubE / ΔE := by
    dsimp [jE, c4_cubE, ΔE]; unfold shortJInvariant; simp [map_div₀, map_pow]
  have harch_pt : ∀ v : InfinitePlace E,
      Real.posLog (v jE) + Real.log (v ΔE) + 12 * Real.log (v (μ v)) ≤ Real.log ellipticArchCap := by
    intro v
    obtain ⟨ι, hdisc⟩ := harch v
    obtain ⟨⟨hc4_le, hΔ_le⟩, _⟩ := formalIsDisc_one_elliptic_invariant_bounds a₄ a₆ v.1 hdisc
    have hvμ_pos : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hdisc.1
    have hvΔ_pos : 0 < v ΔE := InfinitePlace.pos_iff.mpr hΔE
    have hmax_le : max (v ΔE) (v c4_cubE) * (v (μ v)) ^ 12 ≤ ellipticArchCap := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg (le_of_lt hvμ_pos) 12)]
      exact max_le hΔ_le hc4_le
    have hprod_eq : max (v ΔE) (v c4_cubE) = v ΔE * max 1 (v jE) := by
      rw [hjE_eq, map_div₀, mul_max_of_nonneg _ _ (le_of_lt hvΔ_pos), mul_one,
        mul_div_cancel₀ _ (ne_of_gt hvΔ_pos)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (v jE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hvΔ_pos hmax1_pos) (pow_pos hvμ_pos 12)) hmax_le
    have hpos_v : Real.posLog (v jE) = Real.log (max 1 (v jE)) :=
      posLog_eq_log_max_one (v.1.nonneg jE)
    rw [Real.log_mul (ne_of_gt (mul_pos hvΔ_pos hmax1_pos)) (ne_of_gt (pow_pos hvμ_pos 12)),
      Real.log_mul (ne_of_gt hvΔ_pos) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_v] at hlog
    push_cast at hlog
    linarith
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.posLog (w jE) + Real.log (w ΔE) + 12 * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hdisc⟩ := hnonarch w
    obtain ⟨_, hna_fn⟩ := formalIsDisc_one_elliptic_invariant_bounds a₄ a₆ w.1 hdisc
    obtain ⟨hc4_le, hΔ_le⟩ := hna_fn (FinitePlace.add_le w)
    have hwν_pos : 0 < w (ν w) := w.1.pos hdisc.1
    have hwΔ_pos : 0 < w ΔE := w.1.pos hΔE
    have hmax_le : max (w ΔE) (w c4_cubE) * (w (ν w)) ^ 12 ≤ 1 := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg (le_of_lt hwν_pos) 12)]
      exact max_le hΔ_le hc4_le
    have hprod_eq : max (w ΔE) (w c4_cubE) = w ΔE * max 1 (w jE) := by
      rw [hjE_eq, map_div₀, mul_max_of_nonneg _ _ (le_of_lt hwΔ_pos), mul_one,
        mul_div_cancel₀ _ (ne_of_gt hwΔ_pos)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (w jE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hwΔ_pos hmax1_pos) (pow_pos hwν_pos 12)) hmax_le
    have hpos_w : Real.posLog (w jE) = Real.log (max 1 (w jE)) :=
      posLog_eq_log_max_one (w.1.nonneg jE)
    rw [Real.log_one,
      Real.log_mul (ne_of_gt (mul_pos hwΔ_pos hmax1_pos)) (ne_of_gt (pow_pos hwν_pos 12)),
      Real.log_mul (ne_of_gt hwΔ_pos) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_w] at hlog
    push_cast at hlog
    linarith
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v jE)) +
        (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v ΔE)) +
        12 * (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace E) _ =>
      mul_le_mul_of_nonneg_left (harch_pt v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_add, mul_left_comm _ (12 : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hmult] at hsum
    exact hsum
  classical
  have hsupp_j : (Function.support fun w : FinitePlace E => Real.posLog (w jE)).Finite := by
    by_cases hj0 : jE = 0
    · simp [hj0]
    · refine (FinitePlace.hasFiniteMulSupport hj0).subset fun w hw => ?_
      rw [Function.mem_support] at hw
      rw [Function.mem_mulSupport]
      exact fun h1 => hw (by rw [h1, Real.posLog_one])
  have hsupp_Δ : (Function.support fun w : FinitePlace E => Real.log (w ΔE)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hΔE).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  have hsupp_ν : (Function.support fun w : FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin_ν.subset fun w hw => ?_
    rw [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    intro h1
    apply hw
    rw [h1, Real.log_one]
  let U : Finset (FinitePlace E) :=
    hsupp_j.toFinset ∪ hsupp_Δ.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_j : (∑ᶠ w : FinitePlace E, Real.posLog (w jE)) =
      ∑ w ∈ U, Real.posLog (w jE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inl ((hsupp_j.mem_toFinset).mpr hw))
  have hfinsum_Δ : (∑ᶠ w : FinitePlace E, Real.log (w ΔE)) =
      ∑ w ∈ U, Real.log (w ΔE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inr ((hsupp_Δ.mem_toFinset).mpr hw))
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) =
      ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.posLog (w jE)) +
        (∑ᶠ w : FinitePlace E, Real.log (w ΔE)) +
        12 * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_j, hfinsum_Δ, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_Δ := sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hΔE
  have hj_height : Height.logHeight₁ jE =
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v jE)) +
        (∑ᶠ w : FinitePlace E, Real.posLog (w jE)) := by
    simpa using NumberField.logHeight₁_eq jE
  have htot :
      Height.logHeight₁ jE - (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap ≤
        12 * ((Module.finrank F E : ℝ) * h) := by
    linarith
  have hdegF_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
    have : 0 < Module.finrank ℚ F := Module.finrank_pos
    exact_mod_cast this
  have hdegE_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    exact_mod_cast this
  have hdegFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast this
  have htower : (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  have hmain_ineq :
      Height.logHeight₁ jE / (12 * (Module.finrank ℚ E : ℝ)) -
        Real.log ellipticArchCap / 12 ≤
        h / (Module.finrank ℚ F : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right htot (by positivity : (0 : ℝ) ≤ 12 * (Module.finrank ℚ E : ℝ))
    have hL : (Height.logHeight₁ jE - (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap) /
        (12 * (Module.finrank ℚ E : ℝ)) =
        Height.logHeight₁ jE / (12 * (Module.finrank ℚ E : ℝ)) - Real.log ellipticArchCap / 12 := by
      field_simp [ne_of_gt hdegE_pos]
    have hR : 12 * ((Module.finrank F E : ℝ) * h) / (12 * (Module.finrank ℚ E : ℝ)) =
        h / (Module.finrank ℚ F : ℝ) := by
      rw [← htower]
      field_simp [ne_of_gt hdegF_pos, ne_of_gt hdegFE_pos]
    rwa [hL, hR] at hdiv
  have hj_nonneg : 0 ≤ Height.logHeight₁ jE := Height.zero_le_logHeight₁ jE
  refine ⟨hmain_ineq, ?_⟩
  have h0_tot : -((Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap) ≤
      12 * ((Module.finrank F E : ℝ) * h) := by linarith
  rw [← htower] at h0_tot
  have hcancel_FE : -(Module.finrank ℚ F : ℝ) * Real.log ellipticArchCap ≤ 12 * h := by
    nlinarith
  linarith

/-- **Global Coordinate-Free $j$-Invariant & Curve-Uniform Height Lower Bound on `FormalHeightLe 1`**:
for every number field `F` and every smooth Weierstrass elliptic curve `y^2 = x^3 + a₄ x + a₆`
(`shortDisc a₄ a₆ ≠ 0`), every witness allowed by `FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h`
(across **all** finite extensions `E / F` and **all** independently chosen place-by-place embeddings
`ι_v : ellipticSubalgebra a₄ a₆ →ₐ[F] E⸨X⸩`) satisfies
`Height.logHeight₁ (algebraMap F E (shortJInvariant a₄ a₆)) / (12 * [E : ℚ]) - Real.log ellipticArchCap / 12 ≤ h / [F : ℚ]`
and the curve-uniform bound `-(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h`. -/
theorem elliptic_formalHeightLe_one_lower_bound {F : Type} [Field F] [NumberField F]
    {a₄ a₆ : F} (hΔ : shortDisc a₄ a₆ ≠ 0) {h : ℝ}
    (hH : FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h) :
    (∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E),
      Height.logHeight₁ (algebraMap F E (shortJInvariant a₄ a₆)) /
          (12 * (Module.finrank ℚ E : ℝ)) -
        Real.log ellipticArchCap / 12 ≤
        h / (Module.finrank ℚ F : ℝ)) ∧
    -(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12) ≤ h := by
  rcases hH with ⟨E, hFE, hNFE, hAlgFE, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  obtain ⟨h1, h2⟩ := @elliptic_formalHeightLe_witness_bound F _ _ a₄ a₆ hΔ
    E hFE hNFE hAlgFE μ ν harch hnonarch hfin_ν h hsum_le
  exact ⟨⟨E, hFE, hNFE, hAlgFE, h1⟩, h2⟩

/-- **Smooth Positive-Genus Arakelov Boundedness Below (`BddBelow`)**:
whenever `shortDisc a₄ a₆ ≠ 0`, `{h : ℝ | FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h}`
is bounded below over every number field `F`, establishing the sharp dichotomy with the singular
cusp `cuspSubalgebra F 1`. -/
theorem elliptic_bddBelow_formalHeightLe_one {F : Type} [Field F] [NumberField F]
    {a₄ a₆ : F} (hΔ : shortDisc a₄ a₆ ≠ 0) :
    BddBelow {h : ℝ | FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h} :=
  ⟨-(Module.finrank ℚ F : ℝ) * (Real.log ellipticArchCap / 12),
    fun _ hH => (elliptic_formalHeightLe_one_lower_bound hΔ hH).2⟩

/-! ### Exact rational base-change height formula and Frey–Hellegouarch $abc$ reduction -/

/-- Exact Bézout-ultrametric base-change formula: for **every** number field `E` and **every**
rational number `q : ℚ`, `Height.logHeight₁ (q : E) = [E : ℚ] * Real.log (max q.num.natAbs q.den)`. -/
theorem logHeight₁_ratCast_eq_finrank_mul (E : Type*) [Field E] [NumberField E] (q : ℚ) :
    Height.logHeight₁ (q : E) =
      (Module.finrank ℚ E : ℝ) * Real.log (max q.num.natAbs q.den : ℕ) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · let a : ℤ := q.num
    let b : ℕ := q.den
    have hb_pos : 0 < b := q.den_pos
    have hb_ne : (b : E) ≠ 0 := by exact_mod_cast (ne_of_gt hb_pos)
    have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hq0
    have hq_cast : (q : E) = (a : E) / (b : E) := by
      rw [← Rat.num_div_den q]
      push_cast
      rfl
    have hcop : Int.gcd a (b : ℤ) = 1 := q.reduced
    have hbez : ((Int.gcdA a (b : ℤ)) * a + (Int.gcdB a (b : ℤ)) * (b : ℤ) : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab a (b : ℤ)
      rw [hcop] at h
      linear_combination -h
    have hint_le : ∀ (w : FinitePlace E) (z : ℤ), w (z : E) ≤ 1 := by
      intro w z
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
      · exact_mod_cast hna.apply_natCast_le_one (by simp) w.1.map_one
      · push_cast
        change w.1 (-(n : E)) ≤ 1
        rw [w.1.map_neg]
        exact hna.apply_natCast_le_one (by simp) w.1.map_one
    have hfin_pt : ∀ w : FinitePlace E, Real.posLog (w (q : E)) = -Real.log (w (b : E)) := by
      intro w
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      have hwb_pos : 0 < w (b : E) := w.1.pos hb_ne
      have hb_int : w (b : E) ≤ 1 := by simpa using hint_le w (b : ℤ)
      have hmax1 : max (w (a : E)) (w (b : E)) = 1 := by
        apply le_antisymm (max_le (hint_le w a) hb_int)
        have h1 : (1 : E) = (Int.gcdA a (b : ℤ) : E) * (a : E) +
            (Int.gcdB a (b : ℤ) : E) * (b : E) := by
          exact_mod_cast hbez.symm
        calc
          (1 : ℝ) = w (1 : E) := w.1.map_one.symm
          _ = w ((Int.gcdA a (b : ℤ) : E) * (a : E) +
                (Int.gcdB a (b : ℤ) : E) * (b : E)) := by rw [← h1]
          _ ≤ max (w ((Int.gcdA a (b : ℤ) : E) * (a : E)))
                (w ((Int.gcdB a (b : ℤ) : E) * (b : E))) := hna _ _
          _ ≤ max (w (a : E)) (w (b : E)) := by
                rw [map_mul w, map_mul w]
                refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
                · exact mul_le_of_le_one_left (apply_nonneg w (a : E)) (hint_le w (Int.gcdA a (b : ℤ)))
                · exact mul_le_of_le_one_left (apply_nonneg w (b : E)) (hint_le w (Int.gcdB a (b : ℤ)))
      have hdiv_nn : 0 ≤ w (a : E) / w (b : E) :=
        div_nonneg (w.1.nonneg (a : E)) (le_of_lt hwb_pos)
      rw [hq_cast, map_div₀, posLog_eq_log_max_one hdiv_nn]
      have hmax_div : max 1 (w (a : E) / w (b : E)) = (w (b : E))⁻¹ := by
        calc
          max 1 (w (a : E) / w (b : E))
              = max (w (b : E) / w (b : E)) (w (a : E) / w (b : E)) := by
                rw [div_self (ne_of_gt hwb_pos)]
          _ = max (w (b : E)) (w (a : E)) / w (b : E) :=
                max_div_div_right (le_of_lt hwb_pos) _ _
          _ = (w (b : E))⁻¹ := by rw [max_comm, hmax1, one_div]
      rw [hmax_div, Real.log_inv]
    have hinf_pt : ∀ v : InfinitePlace E,
        Real.posLog (v (q : E)) =
          Real.log (max a.natAbs b : ℕ) - Real.log (v (b : E)) := by
      intro v
      have hvb : v (b : E) = (b : ℝ) := by
        rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hva : v (a : E) = (a.natAbs : ℝ) := by
        rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
        have h1 := congrArg (Int.cast (R := ℝ)) (Int.abs_eq_natAbs a)
        simpa only [Int.cast_abs, Int.cast_natCast] using h1
      have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by
        exact_mod_cast Int.natAbs_pos.mpr ha_ne
      have hb_rpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      rw [hq_cast, map_div₀, hva, hvb, posLog_eq_log_max_one (by positivity)]
      have hmax_eq : max 1 ((a.natAbs : ℝ) / (b : ℝ)) =
          ((max a.natAbs b : ℕ) : ℝ) / (b : ℝ) := by
        rw [Nat.cast_max]
        calc
          max (1 : ℝ) ((a.natAbs : ℝ) / (b : ℝ))
              = max ((b : ℝ) / (b : ℝ)) ((a.natAbs : ℝ) / (b : ℝ)) := by
                rw [div_self (ne_of_gt hb_rpos)]
          _ = max (b : ℝ) (a.natAbs : ℝ) / (b : ℝ) :=
                max_div_div_right (le_of_lt hb_rpos) _ _
          _ = max (a.natAbs : ℝ) (b : ℝ) / (b : ℝ) := by rw [max_comm]
      have hmax_pos : (0 : ℝ) < ((max a.natAbs b : ℕ) : ℝ) := by
        rw [Nat.cast_max]; exact lt_of_lt_of_le ha_pos (le_max_left _ _)
      rw [hmax_eq, Real.log_div (ne_of_gt hmax_pos) (ne_of_gt hb_rpos)]
    have hpf_b := sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hb_ne
    have hfinsum_neg : (∑ᶠ w : FinitePlace E, -Real.log (w (b : E))) =
        -(∑ᶠ w : FinitePlace E, Real.log (w (b : E))) := by
      classical
      have hsupp : (Function.support fun w : FinitePlace E => Real.log (w (b : E))).Finite := by
        refine (FinitePlace.hasFiniteMulSupport hb_ne).subset fun w hw => ?_
        rw [Function.mem_support] at hw
        rw [Function.mem_mulSupport]
        exact fun h1 => hw (by rw [h1, Real.log_one])
      let S := hsupp.toFinset
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun w hw => (hsupp.mem_toFinset).mpr (by simpa using hw)),
        finsum_eq_sum_of_support_subset _ (s := S) (fun w hw => (hsupp.mem_toFinset).mpr hw),
        Finset.sum_neg_distrib]
    rw [NumberField.logHeight₁_eq]
    simp_rw [hinf_pt, hfin_pt]
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hfinsum_neg]
    dsimp [a, b]
    linarith

private theorem elliptic_rat_witness_jInvariant_bound
    {a₄ a₆ : ℚ}
    (E : Type) [Field E] [NumberField E] (f : ℚ →+* E) {h : ℝ}
    (hineq : Height.logHeight₁ (f (shortJInvariant a₄ a₆)) /
        (12 * (Module.finrank ℚ E : ℝ)) -
      Real.log ellipticArchCap / 12 ≤
      h / (Module.finrank ℚ ℚ : ℝ)) :
    Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h := by
  have hmap_rat : f (shortJInvariant a₄ a₆) = ((shortJInvariant a₄ a₆ : ℚ) : E) :=
    map_ratCast f (shortJInvariant a₄ a₆)
  have hdegQ : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  have hdegE_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    exact_mod_cast this
  rw [hmap_rat, logHeight₁_ratCast_eq_finrank_mul E (shortJInvariant a₄ a₆),
    ← Rat.logHeight₁_eq_log_max (shortJInvariant a₄ a₆), hdegQ, div_one] at hineq
  have hcancel : (Module.finrank ℚ E : ℝ) * Height.logHeight₁ (shortJInvariant a₄ a₆) /
      (12 * (Module.finrank ℚ E : ℝ)) = Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 := by
    field_simp [ne_of_gt hdegE_pos]
  rwa [hcancel] at hineq

/-- **Unconditional Rational Elliptic $j$-Invariant Lower Bound on `FormalHeightLe 1`**:
for every smooth elliptic curve `y^2 = x^3 + a₄ x + a₆` over `ℚ` (`shortDisc a₄ a₆ ≠ 0`),
every `h : ℝ` satisfying `FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h` (across **all** finite
number-field extensions `E / ℚ` and **all** independently chosen place-by-place embeddings `ι_v`)
satisfies `Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h`. -/
theorem elliptic_rat_formalHeightLe_one_ge_jInvariant_height
    {a₄ a₆ : ℚ} (hΔ : shortDisc a₄ a₆ ≠ 0) {h : ℝ}
    (hH : FormalHeightLe 1 (ellipticSubalgebra a₄ a₆) h) :
    Height.logHeight₁ (shortJInvariant a₄ a₆) / 12 - Real.log ellipticArchCap / 12 ≤ h := by
  obtain ⟨⟨E, hFE, hNFE, hAlgQE, hineq⟩, _⟩ := elliptic_formalHeightLe_one_lower_bound hΔ hH
  exact @elliptic_rat_witness_jInvariant_bound a₄ a₆ E hFE hNFE (@algebraMap ℚ E _ _ hAlgQE) h hineq

/-! ### Non-weakening Frey–Hellegouarch formal-disc reduction to rational $abc$ height -/

def freyA₄ (a b : ℤ) : ℚ := (-3 * (a ^ 2 + a * b + b ^ 2) : ℤ)
def freyA₆ (a b : ℤ) : ℚ := ((a - b) * (2 * a + b) * (a + 2 * b) : ℤ)

theorem frey_shortDisc_eq (a b : ℤ) :
    shortDisc (freyA₄ a b) (freyA₆ a b) = (11664 * a ^ 2 * b ^ 2 * (a + b) ^ 2 : ℤ) := by
  unfold shortDisc freyA₄ freyA₆
  push_cast
  ring

theorem frey_shortC₄_eq (a b : ℤ) :
    shortC₄ (freyA₄ a b) = (144 * (a ^ 2 + a * b + b ^ 2) : ℤ) := by
  unfold shortC₄ freyA₄
  push_cast
  ring

theorem frey_shortDisc_ne_zero {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    shortDisc (freyA₄ a b) (freyA₆ a b) ≠ 0 := by
  rw [frey_shortDisc_eq]
  exact_mod_cast mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb))
    (pow_ne_zero 2 hab)

theorem frey_coprime_cubic_denom {a b : ℤ} (hcop : Int.gcd a b = 1) :
    Int.gcd ((a ^ 2 + a * b + b ^ 2) ^ 3) (a ^ 2 * b ^ 2 * (a + b) ^ 2) = 1 := by
  have h1 : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hca : IsCoprime (a ^ 2 + a * b + b ^ 2) a := by
    have hpow : IsCoprime (b ^ 2) a := (h1.symm).pow_left
    rcases hpow with ⟨u, v, huv⟩
    exact ⟨u, v - (a + b) * u, by linear_combination huv⟩
  have hcb : IsCoprime (a ^ 2 + a * b + b ^ 2) b := by
    have hpow : IsCoprime (a ^ 2) b := h1.pow_left
    rcases hpow with ⟨u, v, huv⟩
    exact ⟨u, v - (a + b) * u, by linear_combination huv⟩
  have hcab : IsCoprime (a ^ 2 + a * b + b ^ 2) (a + b) := by
    rcases h1 with ⟨u, v, huv⟩
    have ha_ab : IsCoprime a (a + b) := ⟨u - v, v, by linear_combination huv⟩
    have hb_ab : IsCoprime b (a + b) := ⟨v - u, u, by linear_combination huv⟩
    have hneg_ab : IsCoprime (-(a * b)) (a + b) := (ha_ab.mul_left hb_ab).neg_left
    rcases hneg_ab with ⟨u', v', huv'⟩
    exact ⟨u', v' - u' * (a + b), by linear_combination huv'⟩
  have htot : IsCoprime ((a ^ 2 + a * b + b ^ 2) ^ 3) (a ^ 2 * b ^ 2 * (a + b) ^ 2) :=
    ((hca.pow_right.mul_right hcb.pow_right).mul_right hcab.pow_right).pow_left
  exact Int.isCoprime_iff_gcd_eq_one.mp htot

/-- **Non-Weakening Frey–Hellegouarch Formal-Disc Lower Bound**:
for any coprime nonzero integers `a, b ∈ ℤ` with `a + b ≠ 0`, any `h : ℝ` satisfying
`FormalHeightLe 1 (ellipticSubalgebra (freyA₄ a b) (freyA₆ a b)) h` satisfies
`(1 / 2 : ℝ) * Real.log (max a.natAbs (max b.natAbs (a + b).natAbs) : ℕ) - (Real.log ellipticArchCap + Real.log 27) / 12 ≤ h`. -/
theorem freyElliptic_formalHeightLe_one_ge_abc_height
    {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (hcop : Int.gcd a b = 1)
    {h : ℝ} (hH : FormalHeightLe 1 (ellipticSubalgebra (freyA₄ a b) (freyA₆ a b)) h) :
    (1 / 2 : ℝ) * Real.log (max a.natAbs (max b.natAbs (a + b).natAbs) : ℕ) -
      (Real.log ellipticArchCap + Real.log 27) / 12 ≤ h := by
  have hΔ := frey_shortDisc_ne_zero ha hb hab
  have hj_le := elliptic_rat_formalHeightLe_one_ge_jInvariant_height hΔ hH
  let N : ℤ := 256 * (a ^ 2 + a * b + b ^ 2) ^ 3
  let D : ℤ := a ^ 2 * b ^ 2 * (a + b) ^ 2
  have hD_pos : 0 < D := by
    dsimp [D]
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hc2 : 0 < (a + b) ^ 2 := sq_pos_of_ne_zero hab
    positivity
  let M_max : ℕ := max a.natAbs (max b.natAbs (a + b).natAbs)
  have hM_pos : (1 : ℝ) ≤ (M_max : ℝ) := by
    have h1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
    have h2 : 1 ≤ M_max := le_trans h1 (le_max_left _ _)
    exact_mod_cast h2
  have hquad_ge : 3 * (M_max : ℝ) ^ 2 ≤ 4 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
    have hcast_a : (a.natAbs : ℝ) ^ 2 = (a : ℝ) ^ 2 := by simp
    have hcast_b : (b.natAbs : ℝ) ^ 2 = (b : ℝ) ^ 2 := by simp
    have hcast_c : ((a + b).natAbs : ℝ) ^ 2 = ((a : ℝ) + (b : ℝ)) ^ 2 := by simp
    have hm_cases : M_max = a.natAbs ∨ M_max = b.natAbs ∨ M_max = (a + b).natAbs := by
      dsimp [M_max]
      rcases max_choice a.natAbs (max b.natAbs (a + b).natAbs) with h1 | h1
      · exact Or.inl h1
      · rw [h1]
        rcases max_choice b.natAbs (a + b).natAbs with h2 | h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
    rcases hm_cases with hm | hm | hm
    · rw [hm, hcast_a]
      have : 0 ≤ ((a : ℝ) + 2 * (b : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · rw [hm, hcast_b]
      have : 0 ≤ (2 * (a : ℝ) + (b : ℝ)) ^ 2 := sq_nonneg _
      linarith
    · rw [hm, hcast_c]
      have : 0 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := sq_nonneg _
      linarith
  have hquad_pos : 0 < a ^ 2 + a * b + b ^ 2 := by
    have hr : (0 : ℝ) < (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by nlinarith
    have hcast : ((a ^ 2 + a * b + b ^ 2 : ℤ) : ℝ) =
        (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by push_cast; ring
    rw [← hcast] at hr
    exact_mod_cast hr
  let jQ : ℚ := shortJInvariant (freyA₄ a b) (freyA₆ a b)
  have hjQ_eq : jQ = (N : ℚ) / (D : ℚ) := by
    dsimp [jQ, N, D]
    unfold shortJInvariant
    rw [frey_shortC₄_eq, frey_shortDisc_eq]
    push_cast
    field_simp [show ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 * ((a : ℚ) + (b : ℚ)) ^ 2) ≠ 0 by
      exact_mod_cast ne_of_gt hD_pos]
    ring
  have hgcd_ND : Int.gcd N D ≤ 256 := by
    dsimp [N, D]
    rcases Int.isCoprime_iff_gcd_eq_one.mpr (frey_coprime_cubic_denom hcop) with ⟨u, v, huv⟩
    let gZ : ℤ := (Int.gcd (256 * (a ^ 2 + a * b + b ^ 2) ^ 3) (a ^ 2 * b ^ 2 * (a + b) ^ 2) : ℤ)
    have hd1 : gZ ∣ 256 * (a ^ 2 + a * b + b ^ 2) ^ 3 := Int.gcd_dvd_left _ _
    have hd2 : gZ ∣ a ^ 2 * b ^ 2 * (a + b) ^ 2 := Int.gcd_dvd_right _ _
    rcases hd1 with ⟨k₁, hk₁⟩
    rcases hd2 with ⟨k₂, hk₂⟩
    have hdvd : gZ ∣ 256 := ⟨u * k₁ + 256 * v * k₂, by
      calc
        (256 : ℤ) = 256 * (u * (a ^ 2 + a * b + b ^ 2) ^ 3 + v * (a ^ 2 * b ^ 2 * (a + b) ^ 2)) := by
              rw [huv, mul_one]
        _ = u * (256 * (a ^ 2 + a * b + b ^ 2) ^ 3) + 256 * v * (a ^ 2 * b ^ 2 * (a + b) ^ 2) := by ring
        _ = gZ * (u * k₁ + 256 * v * k₂) := by rw [hk₁, hk₂]; ring⟩
    have hle_z : gZ ≤ (256 : ℕ) := Int.le_of_dvd (by norm_num) hdvd
    exact Int.ofNat_le.mp hle_z
  have hcross : N * (jQ.den : ℤ) = jQ.num * D := by
    have h1 : (N : ℚ) / (D : ℚ) = (jQ.num : ℚ) / (jQ.den : ℚ) := by
      rw [← hjQ_eq, Rat.num_div_den]
    have hD_qne : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD_pos
    have hden_qne : ((jQ.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt jQ.den_pos
    have hq_cross := (div_eq_div_iff hD_qne hden_qne).mp h1
    exact_mod_cast hq_cross
  have hnum_dvd : jQ.num ∣ N := by
    have hcop_j : IsCoprime jQ.num (jQ.den : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr jQ.reduced
    have hdvd_prod : jQ.num ∣ N * (jQ.den : ℤ) := ⟨D, by rw [hcross]⟩
    exact hcop_j.dvd_of_dvd_mul_right hdvd_prod
  obtain ⟨g₀, hg₀⟩ := hnum_dvd
  have hD_eq : D = g₀ * (jQ.den : ℤ) := by
    have hN_ne : N ≠ 0 := by dsimp [N]; positivity
    have hjnum_ne : jQ.num ≠ 0 := by
      rintro h0; rw [h0, zero_mul] at hg₀; exact hN_ne hg₀
    apply mul_left_cancel₀ hjnum_ne
    calc
      jQ.num * D = N * (jQ.den : ℤ) := hcross.symm
      _ = (jQ.num * g₀) * (jQ.den : ℤ) := by rw [hg₀]
      _ = jQ.num * (g₀ * (jQ.den : ℤ)) := by ring
  have hg₀_pos : 0 < g₀ := by
    have hden_pos : (0 : ℤ) < (jQ.den : ℤ) := by exact_mod_cast jQ.den_pos
    nlinarith
  have hg₀_dvd_gcd : g₀ ∣ (Int.gcd N D : ℤ) :=
    Int.dvd_coe_gcd ⟨jQ.num, by rw [hg₀]; ring⟩ ⟨(jQ.den : ℤ), hD_eq⟩
  have hg₀_le : g₀ ≤ 256 := by
    have hgcd_pos : (0 : ℤ) < (Int.gcd N D : ℤ) :=
      Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Int.gcd_ne_zero_right (ne_of_gt hD_pos)))
    exact le_trans (Int.le_of_dvd hgcd_pos hg₀_dvd_gcd) (by exact_mod_cast hgcd_ND)
  have hnum_ge : (27 : ℝ)⁻¹ * (M_max : ℝ) ^ 6 ≤ (jQ.num.natAbs : ℝ) := by
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hjnum_pos : 0 < jQ.num := by nlinarith
    have hnat_j : (jQ.num.natAbs : ℝ) = (jQ.num : ℝ) := by
      have hj_eq := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (le_of_lt hjnum_pos))
      simpa using hj_eq
    have hg₀_r : (jQ.num : ℝ) * (g₀ : ℝ) = (N : ℝ) := by exact_mod_cast hg₀.symm
    have hg₀_rle : (g₀ : ℝ) ≤ 256 := by exact_mod_cast hg₀_le
    have hN_ge : (108 : ℝ) * (M_max : ℝ) ^ 6 ≤ (N : ℝ) := by
      have hN_cast : (N : ℝ) = 256 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ^ 3 := by
        dsimp [N]; push_cast; ring
      rw [hN_cast]
      have hq : (3 / 4 : ℝ) * (M_max : ℝ) ^ 2 ≤
          (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by linarith
      have hpow := pow_le_pow_left₀ (by positivity) hq 3
      linarith
    rw [hnat_j]
    have hjnum_rpos : (0 : ℝ) < (jQ.num : ℝ) := by exact_mod_cast hjnum_pos
    have hprod_le : (jQ.num : ℝ) * (g₀ : ℝ) ≤ (jQ.num : ℝ) * 256 := by nlinarith
    have hM6_pos : (0 : ℝ) < (M_max : ℝ) ^ 6 := pow_pos (lt_of_lt_of_le zero_lt_one hM_pos) 6
    linarith
  have hmax_ge : (27 : ℝ)⁻¹ * (M_max : ℝ) ^ 6 ≤ ((max jQ.num.natAbs jQ.den : ℕ) : ℝ) := by
    have hle_nat : (jQ.num.natAbs : ℝ) ≤ ((max jQ.num.natAbs jQ.den : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_max_left jQ.num.natAbs jQ.den
    exact le_trans hnum_ge hle_nat
  have hj_height_ge : 6 * Real.log (M_max : ℝ) - Real.log 27 ≤ Height.logHeight₁ jQ := by
    rw [Rat.logHeight₁_eq_log_max]
    have hlhs_pos : 0 < (27 : ℝ)⁻¹ * (M_max : ℝ) ^ 6 := by positivity
    have hlog := Real.log_le_log hlhs_pos hmax_ge
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow,
      Nat.cast_ofNat] at hlog
    linarith
  dsimp [jQ, M_max] at hj_height_ge hj_le
  linarith

end TruthMines.WeierstrassGapFormalDiscHeights
