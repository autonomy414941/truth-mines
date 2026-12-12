/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.NumberTheory.Height.NumberField
import TruthMines.DivisorDiscWeilHyperelliptic.DivisorDiscMordellAndHyperelliptic

/-!
# Positive-Genus `WeilOfDiscs` Point-Height Bounds, Smooth-Point Restoration on the Cuspidal Cubic, and Northcott Finiteness

Building on `DivisorDiscMordellAndHyperelliptic.lean`, this module analyzes the positive-genus
divisor formal-disc height `FormalDivisorHeightLe 1` (`MilnorWood.DivisorHeightLe 1`, invoked by
Clause 2 of `SmoothCurve.Pair.DiscLe` in Alpöge's `SharpMordellConjecture.lean` lines 188–193 and
638–651) on the odd-degree Weierstrass elliptic model
`ellipticModel a₄ a₆ := hyperellipticSubalgebra 1 ![a₆, a₄, 0]` (`y^2 = x^3 + a₄ x + a₆`):

1. **Coordinate-free simultaneous Laurent / point-character extraction
   (`formalIsMarkedDisc_one_elliptic_point_and_disc_bounds`)**:
   Under **any** field extension `E / F`, **any** absolute value `v` on `E`, **any** `μ ∈ E^\times`,
   and **any** `F`-algebra formal-disc embedding `ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩` satisfying
   `FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] v ι μ` at an `F`-rational affine point
   `(x₀, y₀)`, every finitely supported combination `c : ellipticModel a₄ a₆ →₀ E` lifts to a single
   polynomial pair `(P_c, Q_c) ∈ E[X] × E[X]` that simultaneously represents
   `c.sum (fun a e => e • ι a)` at `(ι x_ell, ι y_ell)` in `E⸨X⸩` and
   `c.sum (fun a e => e * algebraMap F E (φ a))` at `(x_{0,E}, y_{0,E})` in `E`. Even/odd pole-order
   uniqueness forces the `k = 2` witness `(c₂, f₂)` to satisfy `f₂ = μ^2 ι(x_ell) + r₀` and
   `v (μ^2 x_{0,E} + r₀) ≤ 1`, which combines with the shifted generalized Weierstrass coefficients
   `b₁ = -2 s₁`, `b₂ = -3 r₀ - s₁^2` via the exact ring identity
   `12 x_{0,E} μ^2 = 12 (μ^2 x_{0,E} + r₀) + 4 b₂ + b₁^2` to bound
   `v (algebraMap F E (12 * x₀)) * (v μ)^2` by `1` at every nonarchimedean place (including `2`-adic
   and `3`-adic places) and by `4716` at every place.
2. **Smooth-point Arakelov restoration on the singular cuspidal cubic `y^2 = x^3`
   (`elliptic_nonzeroX_formalDivisorHeightLe_one_lower_bound`, `cuspElliptic_smoothPoint_bddBelow`)**:
   Without assuming `shortDisc a₄ a₆ ≠ 0`, whenever `x₀ ≠ 0` — covering **every** non-singular
   affine point `(x₀, y₀)` on the singular cuspidal cubic `y^2 = x^3` (`(a₄, a₆) = (0, 0)`) —
   cancelling `12 x₀ ≠ 0` via the Number-Field Product Formula proves
   `-(Module.finrank ℚ F : ℝ) * (Real.log 4716 / 2) ≤ h` (`BddBelow`), establishing a sharp
   point-by-point contrast on the **same** singular curve `y^2 = x^3` against the singular origin
   `(0, 0)` where `FormalDivisorHeightLe 1` holds for all `h : ℝ` (`¬ BddBelow`).
3. **Unconditional positive-genus `WeilOfDiscs` point-height lower bound & Northcott finiteness
   (`elliptic_formalDivisorHeightLe_one_weilOfDiscs_numberField`,
   `elliptic_rat_formalDivisorHeightLe_one_weilOfDiscs`,
   `elliptic_rat_finite_points_of_formalDivisorHeightLe_le`)**:
   On every smooth elliptic curve (`shortDisc a₄ a₆ ≠ 0`), combining `4716^6 ≤ 10^24` with the
   Tate discriminant bound `|Δ_E|_v |μ_v|^{12} ≤ 1` (nonarchimedean) / `≤ 10^{24}` (archimedean)
   and cancelling `Δ_E ≠ 0` yields the explicit `WeilOfDiscs` inequality over every number field `F`
   and, completely free of the witness extension `E / ℚ`, over `ℚ`:
   `(1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤ h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 + Real.log ellipticArchCap / 12 + Real.log 12 / 2`,
   from which Northcott's theorem immediately proves finiteness of rational points of bounded
   `FormalDivisorHeightLe 1`.
-/

set_option autoImplicit false

namespace TruthMines.DivisorDiscWeilHyperelliptic

open scoped BigOperators LaurentSeries Matrix NumberField Polynomial
open Height Module NumberField

/-! ## 1. Tate generalized Weierstrass invariants and upper-triangular `(b₁, b₂, Δ)` bounds -/

def tateB₂ {R : Type*} [CommRing R] (b₁ b₂ : R) : R := b₁ ^ 2 + 4 * b₂
def tateB₄ {R : Type*} [CommRing R] (b₁ b₃ b₄ : R) : R := 2 * b₄ + b₁ * b₃
def tateB₆ {R : Type*} [CommRing R] (b₃ b₆ : R) : R := b₃ ^ 2 + 4 * b₆
def tateB₈ {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ b₆ : R) : R :=
  b₁ ^ 2 * b₆ + 4 * b₂ * b₆ - b₁ * b₃ * b₄ + b₂ * b₃ ^ 2 - b₄ ^ 2

def tateDisc {R : Type*} [CommRing R] (b₁ b₂ b₃ b₄ b₆ : R) : R :=
  -(tateB₂ b₁ b₂) ^ 2 * tateB₈ b₁ b₂ b₃ b₄ b₆ - 8 * (tateB₄ b₁ b₃ b₄) ^ 3 -
    27 * (tateB₆ b₃ b₆) ^ 2 + 9 * tateB₂ b₁ b₂ * tateB₄ b₁ b₃ b₄ * tateB₆ b₃ b₆

def shortDisc {R : Type*} [CommRing R] (a₄ a₆ : R) : R := -16 * (4 * a₄ ^ 3 + 27 * a₆ ^ 2)

/-- Explicit curve-uniform archimedean cap `10^24` dominating both `|(12 x₀)^6|` (since
`4716^6 < 10^24`) and `|tateDisc|` for every unit-coeff monic-polar generalized Weierstrass pair. -/
def ellipticArchCap : ℝ := (10 : ℝ) ^ 24

/-- Explicit smooth-point archimedean cap `12 + 4 * 392 + 56^2 = 4716` bounding `|12 x₀| |μ|^2`. -/
def ellipticPointArchCap : ℝ := 4716

theorem ellipticArchCap_pos : 0 < ellipticArchCap := by
  unfold ellipticArchCap; norm_num

theorem ellipticPointArchCap_pos : 0 < ellipticPointArchCap := by
  unfold ellipticPointArchCap; norm_num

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

theorem tateDisc_shifted {R : Type*} [CommRing R] (a₄ a₆ μ r s₁ t₀ : R) :
    tateDisc (-2 * s₁) (-3 * r - s₁ ^ 2) (-2 * t₀)
      (3 * r ^ 2 + a₄ * μ ^ 4 - 2 * s₁ * t₀)
      (-r ^ 3 - a₄ * μ ^ 4 * r + a₆ * μ ^ 6 - t₀ ^ 2) =
      shortDisc a₄ a₆ * μ ^ 12 := by
  unfold tateDisc tateB₂ tateB₄ tateB₆ tateB₈ shortDisc
  ring

/-- Exact shift-elimination ring identity cancelling both `r₀` and `s₁` in `12 x₀ μ^2`. -/
theorem twelve_point_shift_identity {R : Type*} [CommRing R] (μ x₀ r₀ s₁ : R) :
    12 * x₀ * μ ^ 2 =
      12 * (μ ^ 2 * x₀ + r₀) + 4 * (-3 * r₀ - s₁ ^ 2) + (-2 * s₁) ^ 2 := by
  ring

private theorem nonarchimedean_finset_sum_le_one {E ι : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v) (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, v (f i) ≤ 1) :
    v (∑ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, v.map_zero]
      exact zero_le_one
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem nonarchimedean_laurent_mul_coeff_le_one {E : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v) {u w : E⸨X⸩}
    (hu : ∀ n : ℤ, v (u.coeff n) ≤ 1) (hw : ∀ n : ℤ, v (w.coeff n) ≤ 1) (n : ℤ) :
    v ((u * w).coeff n) ≤ 1 := by
  rw [HahnSeries.coeff_mul]
  refine nonarchimedean_finset_sum_le_one v hna _ _ fun ij _ => ?_
  rw [v.map_mul]
  have h1 := hu ij.1
  have h2 := hw ij.2
  have hnn := v.nonneg (w.coeff ij.2)
  nlinarith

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
    _ = (S.card : ℝ) * (Ba * Bb) := by rw [Finset.sum_const, nsmul_eq_mul]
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

theorem weierstrass_laurent_b1_b2_disc_nonarch_le {E : Type*} [Field E]
    (v : AbsoluteValue E ℝ) (hna : IsNonarchimedean v)
    {f₂ f₃ : E⸨X⸩} {b₁ b₂ b₃ b₄ b₆ : E}
    (hf₂_ord : f₂.order = -2) (hf₂_lc : f₂.leadingCoeff = 1)
    (hf₂_le : ∀ n : ℤ, v (f₂.coeff n) ≤ 1)
    (hf₃_ord : f₃.order = -3) (hf₃_lc : f₃.leadingCoeff = 1)
    (hf₃_le : ∀ n : ℤ, v (f₃.coeff n) ≤ 1)
    (hW : f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
      f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
        algebraMap E E⸨X⸩ b₆) :
    v b₁ ≤ 1 ∧ v b₂ ≤ 1 ∧ v (tateDisc b₁ b₂ b₃ b₄ b₆) ≤ 1 := by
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
  refine ⟨h1, h2, ?_⟩
  unfold tateDisc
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

theorem weierstrass_laurent_b1_b2_disc_arch_le {E : Type*} [Field E] (v : AbsoluteValue E ℝ)
    {f₂ f₃ : E⸨X⸩} {b₁ b₂ b₃ b₄ b₆ : E}
    (hf₂_ord : f₂.order = -2) (hf₂_lc : f₂.leadingCoeff = 1)
    (hf₂_le : ∀ n : ℤ, v (f₂.coeff n) ≤ 1)
    (hf₃_ord : f₃.order = -3) (hf₃_lc : f₃.leadingCoeff = 1)
    (hf₃_le : ∀ n : ℤ, v (f₃.coeff n) ≤ 1)
    (hW : f₃ ^ 2 + (algebraMap E E⸨X⸩ b₁) * (f₂ * f₃) + (algebraMap E E⸨X⸩ b₃) * f₃ =
      f₂ ^ 3 + (algebraMap E E⸨X⸩ b₂) * (f₂ ^ 2) + (algebraMap E E⸨X⸩ b₄) * f₂ +
        algebraMap E E⸨X⸩ b₆) :
    v b₁ ≤ 56 ∧ v b₂ ≤ 392 ∧ v (tateDisc b₁ b₂ b₃ b₄ b₆) ≤ ellipticArchCap := by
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
  refine ⟨h1, h2, ?_⟩
  unfold tateDisc ellipticArchCap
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

/-! ## 2. Odd-degree Weierstrass elliptic model `ellipticModel a₄ a₆` and simultaneous Laurent/point lift -/

/-- Coefficient tuple `![a₆, a₄, 0] : Fin 3 → F` realizing `X^3 + a₄ X + a₆` as
`hyperellipticPoly 1`. -/
def ellipticCoeffs {F : Type*} [Field F] (a₄ a₆ : F) : Fin (2 * 1 + 1) → F :=
  ![a₆, a₄, 0]

/-- Short-Weierstrass elliptic formal-disc subalgebra `y^2 = x^3 + a₄ x + a₆` realized directly as
the `g = 1` specialization of `hyperellipticSubalgebra`. -/
noncomputable def ellipticModel {F : Type*} [Field F] (a₄ a₆ : F) : Subalgebra F F⸨X⸩ :=
  hyperellipticSubalgebra 1 (ellipticCoeffs a₄ a₆)

theorem ellipticCoeffs_poly_eq {F : Type*} [Field F] (a₄ a₆ : F) :
    hyperellipticPoly 1 (ellipticCoeffs a₄ a₆) =
      Polynomial.X ^ 3 + Polynomial.C a₄ * Polynomial.X + Polynomial.C a₆ := by
  unfold hyperellipticPoly ellipticCoeffs
  change Polynomial.X ^ 3 +
    ∑ j : Fin 3, Polynomial.C (![a₆, a₄, (0 : F)] j) * Polynomial.X ^ (j : ℕ) = _
  rw [Fin.sum_univ_three]
  change Polynomial.X ^ 3 +
    (Polynomial.C a₆ * Polynomial.X ^ 0 +
      Polynomial.C a₄ * Polynomial.X ^ 1 +
      Polynomial.C (0 : F) * Polynomial.X ^ 2) = _
  simp only [pow_zero, pow_one, map_zero, zero_mul]
  ring

theorem ellipticModel_weierstrassGapSet {F : Type*} [Field F] (a₄ a₆ : F) :
    weierstrassGapSet (ellipticModel a₄ a₆) = {1} := by
  unfold ellipticModel
  rw [weierstrassGapSet_hyperellipticSubalgebra]
  ext k
  simp only [Set.image_univ, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.2
    omega
  · rintro rfl
    exact ⟨⟨0, by omega⟩, by norm_num⟩

theorem ellipticModel_isWeierstrassPointedSubalgebra {F : Type*} [Field F] (a₄ a₆ : F) :
    IsWeierstrassPointedSubalgebra 1 (ellipticModel a₄ a₆) :=
  hyperellipticSubalgebra_isWeierstrassPointedSubalgebra 1 (ellipticCoeffs a₄ a₆)

theorem ellipticModel_nonconst {F : Type*} [Field F] (a₄ a₆ : F) :
    ∃ u ∈ ellipticModel a₄ a₆, u.order < 0 := by
  refine ⟨hyperellipticX 1 (ellipticCoeffs a₄ a₆),
    hyperellipticX_mem 1 (ellipticCoeffs a₄ a₆), ?_⟩
  rw [(hyperellipticX_order_and_leadingCoeff 1 (ellipticCoeffs a₄ a₆)).2.1]
  norm_num

theorem ellipticModel_Y_sq_eq {F : Type*} [Field F] (a₄ a₆ : F) :
    (hyperellipticY 1 (ellipticCoeffs a₄ a₆)) ^ 2 =
      (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) ^ 3 +
        algebraMap F F⸨X⸩ a₄ * hyperellipticX 1 (ellipticCoeffs a₄ a₆) +
        algebraMap F F⸨X⸩ a₆ := by
  rw [hyperellipticY_sq_eq 1 (ellipticCoeffs a₄ a₆), ellipticCoeffs_poly_eq]
  simp [map_add, map_mul, map_pow]

theorem ellipticPoint_aeval {F : Type*} [Field F] {a₄ a₆ x₀ y₀ : F}
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) :
    y₀ ^ 2 = Polynomial.aeval x₀ (hyperellipticPoly 1 (ellipticCoeffs a₄ a₆)) := by
  rw [ellipticCoeffs_poly_eq]
  simpa [map_add, map_mul, map_pow] using hpt

/-- `F`-algebra evaluation character `ellipticModel a₄ a₆ →ₐ[F] F` at an affine point
`(x₀, y₀)` satisfying `y₀^2 = x₀^3 + a₄ x₀ + a₆`. -/
noncomputable def ellipticPointAlgHom {F : Type*} [Field F] {a₄ a₆ x₀ y₀ : F}
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) :
    ellipticModel a₄ a₆ →ₐ[F] F :=
  hyperellipticPointAlgHom (ellipticPoint_aeval hpt)

/-- Non-zero radical codimension-1 point ideal `ker (ellipticPointAlgHom hpt) ⊂ ellipticModel a₄ a₆`. -/
noncomputable def ellipticPointIdeal {F : Type*} [Field F] {a₄ a₆ x₀ y₀ : F}
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) :
    Ideal (ellipticModel a₄ a₆) :=
  characterIdeal (ellipticPointAlgHom hpt)

theorem ellipticPointIdeal_ne_bot_isRadical_finrank_one {F : Type*} [Field F]
    {a₄ a₆ x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) :
    ellipticPointIdeal hpt ≠ ⊥ ∧
      (ellipticPointIdeal hpt).IsRadical ∧
      Module.finrank F (ellipticModel a₄ a₆ ⧸ ellipticPointIdeal hpt) = 1 :=
  characterIdeal_ne_bot_isRadical_finrank_one (ellipticPointAlgHom hpt)
    (ellipticModel_nonconst a₄ a₆)

private theorem algebraMap_aeval_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x₀ : F) (p : F[X]) :
    algebraMap F E (Polynomial.aeval x₀ p) =
      Polynomial.aeval (algebraMap F E x₀) (p.map (algebraMap F E)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
      simp [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow]

/-- **Simultaneous Laurent / Point-Character Polynomial Lift**:
every finitely supported `E`-linear combination `c : ellipticModel a₄ a₆ →₀ E` lifts to a single
pair `(P, Q) ∈ E[X] × E[X]` evaluating to `c.sum (fun a e => e • ι a)` at `(ι x_ell, ι y_ell)` in
`E⸨X⸩` and simultaneously to `c.sum (fun a e => e * algebraMap F E (φ a))` at `(x_{0,E}, y_{0,E})`
in `E`. -/
private theorem finsupp_elliptic_laurent_and_point_eval
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a₄ a₆ x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆)
    (ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩) (c : ellipticModel a₄ a₆ →₀ E) :
    let xA : ellipticModel a₄ a₆ :=
      ⟨hyperellipticX 1 (ellipticCoeffs a₄ a₆), hyperellipticX_mem 1 (ellipticCoeffs a₄ a₆)⟩
    let yA : ellipticModel a₄ a₆ :=
      ⟨hyperellipticY 1 (ellipticCoeffs a₄ a₆), hyperellipticY_mem 1 (ellipticCoeffs a₄ a₆)⟩
    ∃ P Q : E[X],
      (c.sum fun a e => e • ι a) =
        Polynomial.aeval (ι xA) P + Polynomial.aeval (ι xA) Q * ι yA ∧
      (c.sum fun a e => e * algebraMap F E (ellipticPointAlgHom hpt a)) =
        Polynomial.aeval (algebraMap F E x₀) P +
          Polynomial.aeval (algebraMap F E x₀) Q * algebraMap F E y₀ := by
  let xA : ellipticModel a₄ a₆ :=
    ⟨hyperellipticX 1 (ellipticCoeffs a₄ a₆), hyperellipticX_mem 1 (ellipticCoeffs a₄ a₆)⟩
  let yA : ellipticModel a₄ a₆ :=
    ⟨hyperellipticY 1 (ellipticCoeffs a₄ a₆), hyperellipticY_mem 1 (ellipticCoeffs a₄ a₆)⟩
  change ∃ P Q : E[X],
    (c.sum fun a e => e • ι a) =
      Polynomial.aeval (ι xA) P + Polynomial.aeval (ι xA) Q * ι yA ∧
    (c.sum fun a e => e * algebraMap F E (ellipticPointAlgHom hpt a)) =
      Polynomial.aeval (algebraMap F E x₀) P +
        Polynomial.aeval (algebraMap F E x₀) Q * algebraMap F E y₀
  have halg_comm : ∀ r : F, algebraMap F E⸨X⸩ r = algebraMap E E⸨X⸩ (algebraMap F E r) := by
    intro r
    ext k
    rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
  have hpoly_map : ∀ p : F[X],
      ι ⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) p, ⟨p, 0, by simp⟩⟩ =
        Polynomial.aeval (ι xA) (p.map (algebraMap F E)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        have hsub :
            (⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) (p₁ + p₂),
              ⟨p₁ + p₂, 0, by simp⟩⟩ : ellipticModel a₄ a₆) =
            ⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) p₁, ⟨p₁, 0, by simp⟩⟩ +
              ⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) p₂, ⟨p₂, 0, by simp⟩⟩ :=
          Subtype.ext (map_add _ p₁ p₂)
        rw [hsub, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
    | monomial n r =>
        have hsub :
            (⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) (Polynomial.monomial n r),
              ⟨Polynomial.monomial n r, 0, by simp⟩⟩ : ellipticModel a₄ a₆) =
            algebraMap F (ellipticModel a₄ a₆) r * xA ^ n :=
          Subtype.ext (by simp [xA, Polynomial.aeval_monomial])
        rw [hsub, map_mul, map_pow, AlgHom.commutes, Polynomial.map_monomial,
          Polynomial.aeval_monomial, halg_comm]
  have hsingle : ∀ a : ellipticModel a₄ a₆,
      ∃ Pa Qa : E[X],
        ι a = Polynomial.aeval (ι xA) Pa + Polynomial.aeval (ι xA) Qa * ι yA ∧
        algebraMap F E (ellipticPointAlgHom hpt a) =
          Polynomial.aeval (algebraMap F E x₀) Pa +
            Polynomial.aeval (algebraMap F E x₀) Qa * algebraMap F E y₀ := by
    intro a
    obtain ⟨P, Q, ha_eq⟩ := a.2
    refine ⟨P.map (algebraMap F E), Q.map (algebraMap F E), ?_, ?_⟩
    · have ha_sub : a =
          ⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) P, ⟨P, 0, by simp⟩⟩ +
          ⟨Polynomial.aeval (hyperellipticX 1 (ellipticCoeffs a₄ a₆)) Q, ⟨Q, 0, by simp⟩⟩ * yA :=
        Subtype.ext ha_eq
      rw [ha_sub, map_add, map_mul, hpoly_map P, hpoly_map Q]
    · have hφ_eq : ellipticPointAlgHom hpt a =
          Polynomial.aeval x₀ P + Polynomial.aeval x₀ Q * y₀ :=
        hyperellipticPointAlgHom_apply_aeval (ellipticPoint_aeval hpt) P Q a ha_eq
      rw [hφ_eq, map_add, map_mul, algebraMap_aeval_eq, algebraMap_aeval_eq]
  rw [Finsupp.sum, Finsupp.sum]
  suffices hfin : ∀ s : Finset (ellipticModel a₄ a₆),
      ∃ P Q : E[X],
        (∑ a ∈ s, c a • ι a) =
          Polynomial.aeval (ι xA) P + Polynomial.aeval (ι xA) Q * ι yA ∧
        (∑ a ∈ s, c a * algebraMap F E (ellipticPointAlgHom hpt a)) =
          Polynomial.aeval (algebraMap F E x₀) P +
            Polynomial.aeval (algebraMap F E x₀) Q * algebraMap F E y₀ from
    hfin c.support
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨0, 0, by simp, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨Pa, Qa, haL, haE⟩ := hsingle a
      obtain ⟨Ps, Qs, hsL, hsE⟩ := ih
      refine ⟨Polynomial.C (c a) * Pa + Ps, Polynomial.C (c a) * Qa + Qs, ?_, ?_⟩
      · rw [Finset.sum_insert ha, hsL, laurent_smul_eq_algebraMap_mul, haL]
        simp only [map_add, map_mul, Polynomial.aeval_C]
        ring
      · rw [Finset.sum_insert ha, hsE, haE]
        simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_self_apply]
        ring

/-- **Coordinate-Free Local Point & Discriminant Bounds for `FormalIsMarkedDisc 1`**:
under **any** `F`-algebra formal-disc embedding `ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩` satisfying
`FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] v ι μ`, both `|12 x₀|_v |μ|_v^2` and
`|Δ_{a₄, a₆}|_v |μ|_v^{12}` (as well as `|(12 x₀)^6|_v |μ|_v^{12}`) are bounded above by `1`
whenever `v` is nonarchimedean (including `2`-adic and `3`-adic places!) and by `4716` (resp.
`ellipticArchCap = 10^{24}`) at **every** place. -/
theorem formalIsMarkedDisc_one_elliptic_point_and_disc_bounds
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a₄ a₆ x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆)
    (v : AbsoluteValue E ℝ)
    {ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩} {μ : E}
    (hM : FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] v ι μ) :
    (v (algebraMap F E (12 * x₀)) * (v μ) ^ 2 ≤ ellipticPointArchCap ∧
      v (algebraMap F E ((12 * x₀) ^ 6)) * (v μ) ^ 12 ≤ ellipticArchCap ∧
      v (algebraMap F E (shortDisc a₄ a₆)) * (v μ) ^ 12 ≤ ellipticArchCap) ∧
    (IsNonarchimedean v →
      v (algebraMap F E (12 * x₀)) * (v μ) ^ 2 ≤ 1 ∧
        v (algebraMap F E ((12 * x₀) ^ 6)) * (v μ) ^ 12 ≤ 1 ∧
        v (algebraMap F E (shortDisc a₄ a₆)) * (v μ) ^ 12 ≤ 1) := by
  have hμ : μ ≠ 0 := hM.1
  let xA : ellipticModel a₄ a₆ :=
    ⟨hyperellipticX 1 (ellipticCoeffs a₄ a₆), hyperellipticX_mem 1 (ellipticCoeffs a₄ a₆)⟩
  let yA : ellipticModel a₄ a₆ :=
    ⟨hyperellipticY 1 (ellipticCoeffs a₄ a₆), hyperellipticY_mem 1 (ellipticCoeffs a₄ a₆)⟩
  obtain ⟨_, hx_ord, hx_lc⟩ := hyperellipticX_order_and_leadingCoeff 1 (ellipticCoeffs a₄ a₆)
  obtain ⟨_, hy_ord_raw, hy_lc⟩ := hyperellipticY_order_and_leadingCoeff 1 (ellipticCoeffs a₄ a₆)
  have hy_ord : (hyperellipticY 1 (ellipticCoeffs a₄ a₆)).order = -3 := by
    simpa using hy_ord_raw
  have hX₁_ord : (ι xA).order = -2 := (hM.2.1 xA).1.trans hx_ord
  have hX₁_lc : (ι xA).leadingCoeff = (μ ^ 2)⁻¹ := by
    rw [(hM.2.1 xA).2, hx_ord, hx_lc, map_one, mul_one]
    change μ ^ (-(2 : ℕ) : ℤ) = (μ ^ 2)⁻¹
    rw [zpow_neg, zpow_natCast]
  have hY₁_ord : (ι yA).order = -3 := (hM.2.1 yA).1.trans hy_ord
  have hY₁_lc : (ι yA).leadingCoeff = (μ ^ 3)⁻¹ := by
    rw [(hM.2.1 yA).2, hy_ord, hy_lc, map_one, mul_one]
    change μ ^ (-(3 : ℕ) : ℤ) = (μ ^ 3)⁻¹
    rw [zpow_neg, zpow_natCast]
  have hY₁_ne : ι yA ≠ 0 :=
    HahnSeries.leadingCoeff_ne_zero.mp (by rw [hY₁_lc]; exact inv_ne_zero (pow_ne_zero 3 hμ))
  have hY₁_eq : (ι yA) ^ 2 =
      (ι xA) ^ 3 + algebraMap E E⸨X⸩ (algebraMap F E a₄) * ι xA +
        algebraMap E E⸨X⸩ (algebraMap F E a₆) := by
    have hsub : yA ^ 2 =
        xA ^ 3 + algebraMap F (ellipticModel a₄ a₆) a₄ * xA +
          algebraMap F (ellipticModel a₄ a₆) a₆ :=
      Subtype.ext (ellipticModel_Y_sq_eq a₄ a₆)
    have hmap := congrArg ι hsub
    have hcomm : ∀ r : F,
        ι (algebraMap F (ellipticModel a₄ a₆) r) = algebraMap E E⸨X⸩ (algebraMap F E r) := by
      intro r
      rw [AlgHom.commutes]
      ext n
      rw [algebraMap_laurent_coeff, algebraMap_laurent_self_coeff]
    simpa only [map_pow, map_add, map_mul, hcomm] using hmap
  obtain ⟨c₂, f₂, hf₂_sum, hf₂_ord, hf₂_lc, hf₂_le, heval₂⟩ := hM.2.2 2 ⟨by omega, by omega⟩
  obtain ⟨c₃, f₃, hf₃_sum, hf₃_ord, hf₃_lc, hf₃_le, _⟩ := hM.2.2 3 ⟨by omega, by omega⟩
  obtain ⟨P₂, Q₂, hc₂_L, hc₂_E⟩ := finsupp_elliptic_laurent_and_point_eval hpt ι c₂
  have hf₂_PQ : f₂ = Polynomial.aeval (ι xA) P₂ + Polynomial.aeval (ι xA) Q₂ * ι yA :=
    hf₂_sum.trans hc₂_L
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
    · rw [hf₂_PQ, hP₂, map_zero, zero_add, hQy_ord] at hf₂_ord; omega
    · obtain ⟨hP₂e_ne, hP₂e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₂
      rcases lt_trichotomy (Polynomial.aeval (ι xA) P₂).order
          (Polynomial.aeval (ι xA) Q₂ * ι yA).order with hlt | heq | hgt
      · have hsum_ord := (order_add_of_order_lt hP₂e_ne hlt).2.1
        rw [hf₂_PQ, hsum_ord, hP₂e_ord] at hf₂_ord
        rw [hP₂e_ord, hQy_ord] at hlt; omega
      · rw [hP₂e_ord, hQy_ord] at heq; omega
      · have hsum_ord := (order_add_of_order_lt hQy_ne hgt).2.1
        rw [hf₂_PQ, add_comm, hsum_ord, hQy_ord] at hf₂_ord; omega
  have hP₂_ne : P₂ ≠ 0 := by
    rintro rfl; simp [hf₂_PQ, hQ₂_zero] at hf₂_ord
  obtain ⟨_, hP₂e_ord, hP₂e_lc⟩ := aeval_order_neg_two hX₁_ord hP₂_ne
  have hP₂_deg : P₂.natDegree = 1 := by
    rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero] at hf₂_ord
    rw [hf₂_ord] at hP₂e_ord; omega
  have hP₂_c1 : P₂.coeff 1 = μ ^ 2 := by
    have hlc_eq : (Polynomial.aeval (ι xA) P₂).leadingCoeff = 1 := by
      rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero] at hf₂_lc
      exact hf₂_lc
    rw [hP₂e_lc, hP₂_deg, pow_one, hX₁_lc, Polynomial.leadingCoeff, hP₂_deg] at hlc_eq
    exact (mul_inv_eq_one₀ (pow_ne_zero 2 hμ)).mp hlc_eq
  let r₀ : E := P₂.coeff 0
  have hP₂_sum : P₂ = Polynomial.C r₀ + Polynomial.C (μ ^ 2) * Polynomial.X := by
    have hs := P₂.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (le_of_eq hP₂_deg))
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hP₂_c1] at hs
    exact hs
  have hf₂_form : f₂ = algebraMap E E⸨X⸩ (μ ^ 2) * ι xA + algebraMap E E⸨X⸩ r₀ := by
    rw [hf₂_PQ, hQ₂_zero, map_zero, zero_mul, add_zero, hP₂_sum]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    ring
  let x₀E : E := algebraMap F E x₀
  have hpt_eval_eq :
      (c₂.sum fun a e => e * algebraMap F E (ellipticPointAlgHom hpt a)) =
        μ ^ 2 * x₀E + r₀ := by
    rw [hc₂_E, hQ₂_zero, map_zero, zero_mul, add_zero, hP₂_sum]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self_apply]
    dsimp [x₀E]
    ring
  have hv_eval : v (μ ^ 2 * x₀E + r₀) ≤ 1 := by
    have h0 := heval₂ 0
    change v (c₂.sum fun a e => e * algebraMap F E (ellipticPointAlgHom hpt a)) ≤ 1 at h0
    rwa [hpt_eval_eq] at h0
  obtain ⟨P₃, Q₃, hc₃_L, _⟩ := finsupp_elliptic_laurent_and_point_eval hpt ι c₃
  have hf₃_PQ : f₃ = Polynomial.aeval (ι xA) P₃ + Polynomial.aeval (ι xA) Q₃ * ι yA :=
    hf₃_sum.trans hc₃_L
  have hQ₃_ne : Q₃ ≠ 0 := by
    rintro rfl
    rw [hf₃_PQ, map_zero, zero_mul, add_zero] at hf₃_ord
    by_cases hP₃ : P₃ = 0
    · simp [hP₃] at hf₃_ord
    · obtain ⟨_, hP₃e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₃
      rw [hf₃_ord] at hP₃e_ord; omega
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
      rw [hf₃_PQ, hP₃, map_zero, zero_add, hQy₃_ord] at hf₃_ord; omega
    · obtain ⟨hP₃e_ne, hP₃e_ord, _⟩ := aeval_order_neg_two hX₁_ord hP₃
      rcases lt_trichotomy (Polynomial.aeval (ι xA) P₃).order
          (Polynomial.aeval (ι xA) Q₃ * ι yA).order with hlt | heq | hgt
      · have hsum_ord := (order_add_of_order_lt hP₃e_ne hlt).2.1
        rw [hf₃_PQ, hsum_ord, hP₃e_ord] at hf₃_ord; omega
      · rw [hP₃e_ord, hQy₃_ord] at heq; omega
      · have hsum_ord := (order_add_of_order_lt hQy₃_ne hgt).2.1
        rw [hf₃_PQ, add_comm, hsum_ord, hQy₃_ord] at hf₃_ord
        rw [hP₃e_ord, hQy₃_ord] at hgt; omega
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
  have hdisc_id : tateDisc b₁ b₂ b₃ b₄ b₆ = algebraMap F E (shortDisc a₄ a₆) * μ ^ 12 := by
    dsimp [b₁, b₂, b₃, b₄, b₆]
    rw [tateDisc_shifted a₄E a₆E μ r₀ s₁ t₀]
    have hmap_d : shortDisc a₄E a₆E = algebraMap F E (shortDisc a₄ a₆) := by
      unfold shortDisc; dsimp [a₄E, a₆E]; simp [map_mul, map_add, map_neg, map_pow, map_ofNat]
    rw [hmap_d]
  have h12_id : algebraMap F E (12 * x₀) * μ ^ 2 =
      (12 : E) * (μ ^ 2 * x₀E + r₀) + (4 : E) * b₂ + b₁ ^ 2 := by
    have hm : algebraMap F E (12 * x₀) = (12 : E) * x₀E := by
      dsimp [x₀E]; simp [map_mul, map_ofNat]
    rw [hm]
    exact twelve_point_shift_identity μ x₀E r₀ s₁
  have hpow6_id :
      v (algebraMap F E ((12 * x₀) ^ 6)) * (v μ) ^ 12 =
        (v (algebraMap F E (12 * x₀)) * (v μ) ^ 2) ^ 6 := by
    rw [map_pow (algebraMap F E), map_pow v, mul_pow, ← pow_mul]
  obtain ⟨hb₁_arch, hb₂_arch, hΔ_arch⟩ :=
    weierstrass_laurent_b1_b2_disc_arch_le v hf₂_ord hf₂_lc hf₂_le hf₃_ord hf₃_lc hf₃_le hW_eq
  rw [hdisc_id, v.map_mul, map_pow v μ 12] at hΔ_arch
  have hpt_arch : v (algebraMap F E (12 * x₀)) * (v μ) ^ 2 ≤ ellipticPointArchCap := by
    have hv12 : v (12 : E) ≤ 12 := by simpa using abv_natCast_le v 12
    have hv4 : v (4 : E) ≤ 4 := by simpa using abv_natCast_le v 4
    have h_eq := congrArg v h12_id
    rw [v.map_mul, map_pow v μ 2] at h_eq
    have ha1 := v.add_le ((12 : E) * (μ ^ 2 * x₀E + r₀) + (4 : E) * b₂) (b₁ ^ 2)
    have ha2 := v.add_le ((12 : E) * (μ ^ 2 * x₀E + r₀)) ((4 : E) * b₂)
    rw [v.map_mul, v.map_mul] at ha2
    rw [map_pow] at ha1
    unfold ellipticPointArchCap
    nlinarith [v.nonneg (μ ^ 2 * x₀E + r₀), v.nonneg b₂, v.nonneg b₁]
  have hpt6_arch : v (algebraMap F E ((12 * x₀) ^ 6)) * (v μ) ^ 12 ≤ ellipticArchCap := by
    rw [hpow6_id]
    have hnn : 0 ≤ v (algebraMap F E (12 * x₀)) * (v μ) ^ 2 :=
      mul_nonneg (v.nonneg _) (pow_nonneg (v.nonneg _) 2)
    exact (pow_le_pow_left₀ hnn hpt_arch 6).trans
      (by unfold ellipticPointArchCap ellipticArchCap; norm_num)
  refine ⟨⟨hpt_arch, hpt6_arch, hΔ_arch⟩, fun hna => ?_⟩
  obtain ⟨hb₁_na, hb₂_na, hΔ_na⟩ :=
    weierstrass_laurent_b1_b2_disc_nonarch_le v hna hf₂_ord hf₂_lc hf₂_le hf₃_ord hf₃_lc hf₃_le
      hW_eq
  rw [hdisc_id, v.map_mul, map_pow v μ 12] at hΔ_na
  have hpt_na : v (algebraMap F E (12 * x₀)) * (v μ) ^ 2 ≤ 1 := by
    have hc12 : v (12 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 12
    have hc4 : v (4 : E) ≤ 1 := by simpa using nonarch_natCast_le_one v hna 4
    have h_eq := congrArg v h12_id
    rw [v.map_mul, map_pow v μ 2] at h_eq
    rw [h_eq]
    exact nonarch_add_le_one v hna
      (nonarch_add_le_one v hna
        (nonarch_mul_le_one v hc12 hv_eval)
        (nonarch_mul_le_one v hc4 hb₂_na))
      (by rw [pow_two]; exact nonarch_mul_le_one v hb₁_na hb₁_na)
  have hpt6_na : v (algebraMap F E ((12 * x₀) ^ 6)) * (v μ) ^ 12 ≤ 1 := by
    rw [hpow6_id]
    exact pow_le_one₀ (mul_nonneg (v.nonneg _) (pow_nonneg (v.nonneg _) 2)) hpt_na
  exact ⟨hpt_na, hpt6_na, hΔ_na⟩

/-! ## 3. Global Product-Formula cancellation: smooth-point restoration on `y^2 = x^3` and `WeilOfDiscs` -/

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

private theorem elliptic_nonzeroX_marked_witness_bound
    {F : Type} [Field F] [NumberField F]
    {a₄ a₆ x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) (hx₀ : x₀ ≠ 0)
    (E : Type) [Field E] [NumberField E] [Algebra F E]
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E)
    (harch : ∀ v : InfinitePlace E, ∃ ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] v.1 ι (μ v))
    (hnonarch : ∀ w : FinitePlace E, ∃ ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] w.1 ι (ν w))
    (hfin_ν : {w : FinitePlace E | w (ν w) ≠ 1}.Finite)
    {h : ℝ}
    (hsum_le : -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h) :
    -(Module.finrank ℚ F : ℝ) * (Real.log ellipticPointArchCap / 2) ≤ h := by
  have h12F : (12 : F) ≠ 0 := by norm_num
  have hzF : 12 * x₀ ≠ 0 := mul_ne_zero h12F hx₀
  let zE : E := algebraMap F E (12 * x₀)
  have hzE : zE ≠ 0 :=
    fun h0 => hzF ((RingHom.injective (algebraMap F E)) (by simpa [zE] using h0))
  have harch_pt : ∀ v : InfinitePlace E,
      Real.log (v zE) + 2 * Real.log (v (μ v)) ≤ Real.log ellipticPointArchCap := by
    intro v
    obtain ⟨ι, hM⟩ := harch v
    obtain ⟨⟨hpt_le, _, _⟩, _⟩ :=
      formalIsMarkedDisc_one_elliptic_point_and_disc_bounds hpt v.1 hM
    have hvμ_pos : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hM.1
    have hvz_pos : 0 < v zE := InfinitePlace.pos_iff.mpr hzE
    have hlog := Real.log_le_log (mul_pos hvz_pos (pow_pos hvμ_pos 2)) hpt_le
    rw [Real.log_mul (ne_of_gt hvz_pos) (ne_of_gt (pow_pos hvμ_pos 2)), Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.log (w zE) + 2 * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hM⟩ := hnonarch w
    obtain ⟨_, hna_fn⟩ :=
      formalIsMarkedDisc_one_elliptic_point_and_disc_bounds hpt w.1 hM
    obtain ⟨hpt_le, _, _⟩ := hna_fn (FinitePlace.add_le w)
    have hwν_pos : 0 < w (ν w) := w.1.pos hM.1
    have hwz_pos : 0 < w zE := w.1.pos hzE
    have hlog := Real.log_le_log (mul_pos hwz_pos (pow_pos hwν_pos 2)) hpt_le
    rw [Real.log_one,
      Real.log_mul (ne_of_gt hwz_pos) (ne_of_gt (pow_pos hwν_pos 2)),
      Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v zE)) +
        2 * (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log ellipticPointArchCap := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (v : InfinitePlace E) _ =>
      mul_le_mul_of_nonneg_left (harch_pt v) (Nat.cast_nonneg v.mult)
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_add, mul_left_comm _ (2 : ℝ), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hmult] at hsum
    exact hsum
  classical
  have hsupp_z : (Function.support fun w : FinitePlace E => Real.log (w zE)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hzE).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  have hsupp_ν : (Function.support fun w : FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin_ν.subset fun w hw => ?_
    rw [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    exact fun h1 => hw (by rw [h1, Real.log_one])
  let U : Finset (FinitePlace E) := hsupp_z.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_z : (∑ᶠ w : FinitePlace E, Real.log (w zE)) = ∑ w ∈ U, Real.log (w zE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl ((hsupp_z.mem_toFinset).mpr hw)
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) = ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.log (w zE)) +
        2 * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_z, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_z := sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hzE
  have htot :
      -((Module.finrank ℚ E : ℝ) * Real.log ellipticPointArchCap) ≤
        2 * ((Module.finrank F E : ℝ) * h) := by
    linarith
  have hdegFE_pos : (0 : ℝ) < (Module.finrank F E : ℝ) := by
    have : 0 < Module.finrank F E := Module.finrank_pos
    exact_mod_cast this
  have htower :
      (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  rw [← htower] at htot
  have hcancel_FE : -(Module.finrank ℚ F : ℝ) * Real.log ellipticPointArchCap ≤ 2 * h := by
    nlinarith
  linarith

/-- **Smooth-Point Arakelov Lower Bound Without `shortDisc ≠ 0`**:
on **any** Weierstrass curve `y^2 = x^3 + a₄ x + a₆` over a number field `F` — including singular
models with `shortDisc a₄ a₆ = 0` — at any affine point `(x₀, y₀)` with `x₀ ≠ 0`, every `h : ℝ`
satisfying `FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h` obeys the point-independent bound
`-(Module.finrank ℚ F : ℝ) * (Real.log 4716 / 2) ≤ h`. -/
theorem elliptic_nonzeroX_formalDivisorHeightLe_one_lower_bound
    {F : Type} [Field F] [NumberField F]
    {a₄ a₆ x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) (hx₀ : x₀ ≠ 0) {h : ℝ}
    (hD : FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h) :
    -(Module.finrank ℚ F : ℝ) * (Real.log ellipticPointArchCap / 2) ≤ h := by
  have hM : FormalMarkedHeightLe 1 ![ellipticPointAlgHom hpt] h :=
    (formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe 1
      (ellipticPointAlgHom hpt) (ellipticModel_nonconst a₄ a₆) h).mp hD
  rcases hM with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  exact @elliptic_nonzeroX_marked_witness_bound F _ _ a₄ a₆ x₀ y₀ hpt hx₀
    E hFE hNFE hAlg μ ν harch hnonarch hfin_ν h hsum_le

/-- **Smooth-Point vs. Singular-Origin Dichotomy on the Cuspidal Cubic `y^2 = x^3`**:
on the singular cuspidal cubic `ellipticModel 0 0` (`y^2 = x^3`), while `FormalDivisorHeightLe 1`
at the singular origin `(0, 0)` is `¬ BddBelow` (`hyperellipticZero_singularOrigin_not_bddBelow`),
at **every** non-singular affine point `(x₀, y₀)` (`x₀ ≠ 0`) on the **same** singular curve,
`{h : ℝ | FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h}` is `BddBelow`. -/
theorem cuspElliptic_smoothPoint_bddBelow
    {F : Type} [Field F] [NumberField F]
    {x₀ y₀ : F} (hpt : y₀ ^ 2 = x₀ ^ 3 + (0 : F) * x₀ + (0 : F)) (hx₀ : x₀ ≠ 0) :
    BddBelow {h : ℝ | FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h} :=
  ⟨-(Module.finrank ℚ F : ℝ) * (Real.log ellipticPointArchCap / 2),
    fun _ hD => elliptic_nonzeroX_formalDivisorHeightLe_one_lower_bound hpt hx₀ hD⟩

/-! ## 4. Exact rational base-change height formula, positive-genus `WeilOfDiscs`, and Northcott finiteness -/

/-- Exact Bézout-ultrametric base-change formula: for **every** number field `E` and **every**
rational number `q : ℚ`, `Height.logHeight₁ (q : E) = [E : ℚ] * Real.log (max q.num.natAbs q.den)`. -/
theorem logHeight₁_ratCast_eq_finrank_mul (E : Type*) [Field E] [NumberField E] (q : ℚ) :
    Height.logHeight₁ (q : E) =
      (Module.finrank ℚ E : ℝ) * Real.log (max q.num.natAbs q.den : ℕ) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · let a : ℤ := q.num
    let b : ℕ := q.den
    have hb_pos : 0 < b := q.den_pos
    have hb_ne : (b : E) ≠ 0 := by exact_mod_cast (ne_of_gt hb_pos)
    have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hq0
    have hq_cast : (q : E) = (a : E) / (b : E) := by
      rw [← Rat.num_div_den q]; push_cast; rfl
    have hcop : Int.gcd a (b : ℤ) = 1 := q.reduced
    have hbez : ((Int.gcdA a (b : ℤ)) * a + (Int.gcdB a (b : ℤ)) * (b : ℤ) : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab a (b : ℤ); rw [hcop] at h; linear_combination -h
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
            (Int.gcdB a (b : ℤ) : E) * (b : E) := by exact_mod_cast hbez.symm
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
      have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha_ne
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
      rw [finsum_eq_sum_of_support_subset _ (s := S)
          (fun w hw => (hsupp.mem_toFinset).mpr (by simpa using hw)),
        finsum_eq_sum_of_support_subset _ (s := S) (fun w hw => (hsupp.mem_toFinset).mpr hw),
        Finset.sum_neg_distrib]
    rw [NumberField.logHeight₁_eq]
    simp_rw [hinf_pt, hfin_pt]
    have hmult : (∑ v : InfinitePlace E, (v.mult : ℝ)) = (Module.finrank ℚ E : ℝ) := by
      exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := E)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hfinsum_neg]
    dsimp [a, b]
    linarith

private theorem elliptic_weilOfDiscs_witness_bound
    {F : Type} [Field F] [NumberField F]
    {a₄ a₆ x₀ y₀ : F} (hΔ : shortDisc a₄ a₆ ≠ 0)
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆)
    (E : Type) [Field E] [NumberField E] [Algebra F E]
    (μ : InfinitePlace E → E) (ν : FinitePlace E → E)
    (harch : ∀ v : InfinitePlace E, ∃ ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] v.1 ι (μ v))
    (hnonarch : ∀ w : FinitePlace E, ∃ ι : ellipticModel a₄ a₆ →ₐ[F] E⸨X⸩,
      FormalIsMarkedDisc 1 ![ellipticPointAlgHom hpt] w.1 ι (ν w))
    (hfin_ν : {w : FinitePlace E | w (ν w) ≠ 1}.Finite)
    {h : ℝ}
    (hsum_le : -(∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ (Module.finrank F E : ℝ) * h) :
    Height.logHeight₁ (algebraMap F E x₀) / (2 * (Module.finrank ℚ E : ℝ)) ≤
      h / (Module.finrank ℚ F : ℝ) +
        Height.logHeight₁ (algebraMap F E (shortDisc a₄ a₆)) /
          (12 * (Module.finrank ℚ E : ℝ)) +
        Real.log ellipticArchCap / 12 +
        Real.log 12 / 2 := by
  let ΔE : E := algebraMap F E (shortDisc a₄ a₆)
  let x₀E : E := algebraMap F E x₀
  let u6E : E := algebraMap F E ((12 * x₀) ^ 6)
  let qE : E := u6E / ΔE
  have hΔE : ΔE ≠ 0 :=
    fun h0 => hΔ ((RingHom.injective (algebraMap F E)) (by simpa [ΔE] using h0))
  have hqE_eq : qE = u6E / ΔE := rfl
  have harch_pt : ∀ v : InfinitePlace E,
      Real.posLog (v qE) + Real.log (v ΔE) + 12 * Real.log (v (μ v)) ≤
        Real.log ellipticArchCap := by
    intro v
    obtain ⟨ι, hM⟩ := harch v
    obtain ⟨⟨_, hu6_le, hΔ_le⟩, _⟩ :=
      formalIsMarkedDisc_one_elliptic_point_and_disc_bounds hpt v.1 hM
    have hvμ_pos : 0 < v (μ v) := InfinitePlace.pos_iff.mpr hM.1
    have hvΔ_pos : 0 < v ΔE := InfinitePlace.pos_iff.mpr hΔE
    have hmax_le : max (v ΔE) (v u6E) * (v (μ v)) ^ 12 ≤ ellipticArchCap := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg (le_of_lt hvμ_pos) 12)]
      exact max_le hΔ_le hu6_le
    have hprod_eq : max (v ΔE) (v u6E) = v ΔE * max 1 (v qE) := by
      rw [hqE_eq, map_div₀, mul_max_of_nonneg _ _ (le_of_lt hvΔ_pos), mul_one,
        mul_div_cancel₀ _ (ne_of_gt hvΔ_pos)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (v qE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hvΔ_pos hmax1_pos) (pow_pos hvμ_pos 12)) hmax_le
    have hpos_v : Real.posLog (v qE) = Real.log (max 1 (v qE)) :=
      posLog_eq_log_max_one (v.1.nonneg qE)
    rw [Real.log_mul (ne_of_gt (mul_pos hvΔ_pos hmax1_pos)) (ne_of_gt (pow_pos hvμ_pos 12)),
      Real.log_mul (ne_of_gt hvΔ_pos) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_v] at hlog
    push_cast at hlog
    linarith
  have hnonarch_pt : ∀ w : FinitePlace E,
      Real.posLog (w qE) + Real.log (w ΔE) + 12 * Real.log (w (ν w)) ≤ 0 := by
    intro w
    obtain ⟨ι, hM⟩ := hnonarch w
    obtain ⟨_, hna_fn⟩ :=
      formalIsMarkedDisc_one_elliptic_point_and_disc_bounds hpt w.1 hM
    obtain ⟨_, hu6_le, hΔ_le⟩ := hna_fn (FinitePlace.add_le w)
    have hwν_pos : 0 < w (ν w) := w.1.pos hM.1
    have hwΔ_pos : 0 < w ΔE := w.1.pos hΔE
    have hmax_le : max (w ΔE) (w u6E) * (w (ν w)) ^ 12 ≤ 1 := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg (le_of_lt hwν_pos) 12)]
      exact max_le hΔ_le hu6_le
    have hprod_eq : max (w ΔE) (w u6E) = w ΔE * max 1 (w qE) := by
      rw [hqE_eq, map_div₀, mul_max_of_nonneg _ _ (le_of_lt hwΔ_pos), mul_one,
        mul_div_cancel₀ _ (ne_of_gt hwΔ_pos)]
    rw [hprod_eq] at hmax_le
    have hmax1_pos : 0 < max 1 (w qE) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlog := Real.log_le_log
      (mul_pos (mul_pos hwΔ_pos hmax1_pos) (pow_pos hwν_pos 12)) hmax_le
    have hpos_w : Real.posLog (w qE) = Real.log (max 1 (w qE)) :=
      posLog_eq_log_max_one (w.1.nonneg qE)
    rw [Real.log_one,
      Real.log_mul (ne_of_gt (mul_pos hwΔ_pos hmax1_pos)) (ne_of_gt (pow_pos hwν_pos 12)),
      Real.log_mul (ne_of_gt hwΔ_pos) (ne_of_gt hmax1_pos),
      Real.log_pow, ← hpos_w] at hlog
    push_cast at hlog
    linarith
  have harch_sum :
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v qE)) +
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
  have hsupp_q : (Function.support fun w : FinitePlace E => Real.posLog (w qE)).Finite := by
    by_cases hq0 : qE = 0
    · simp [hq0]
    · refine (FinitePlace.hasFiniteMulSupport hq0).subset fun w hw => ?_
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
    exact fun h1 => hw (by rw [h1, Real.log_one])
  let U : Finset (FinitePlace E) :=
    hsupp_q.toFinset ∪ hsupp_Δ.toFinset ∪ hsupp_ν.toFinset
  have hfinsum_q : (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) = ∑ w ∈ U, Real.posLog (w qE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inl ((hsupp_q.mem_toFinset).mpr hw))
  have hfinsum_Δ : (∑ᶠ w : FinitePlace E, Real.log (w ΔE)) = ∑ w ∈ U, Real.log (w ΔE) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inl (Or.inr ((hsupp_Δ.mem_toFinset).mpr hw))
  have hfinsum_ν : (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) = ∑ w ∈ U, Real.log (w (ν w)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by
      simp only [U, Finset.coe_union, Set.mem_union]
      exact Or.inr ((hsupp_ν.mem_toFinset).mpr hw)
  have hnonarch_sum :
      (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) +
        (∑ᶠ w : FinitePlace E, Real.log (w ΔE)) +
        12 * (∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ 0 := by
    rw [hfinsum_q, hfinsum_Δ, hfinsum_ν, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun w _ => hnonarch_pt w
  have hpf_Δ := sum_infinitePlace_add_finsum_finitePlace_log_eq_zero hΔE
  have hq_height : Height.logHeight₁ qE =
      (∑ v : InfinitePlace E, (v.mult : ℝ) * Real.posLog (v qE)) +
        (∑ᶠ w : FinitePlace E, Real.posLog (w qE)) := by
    simpa using NumberField.logHeight₁_eq qE
  have htot :
      Height.logHeight₁ qE - (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap ≤
        12 * ((Module.finrank F E : ℝ) * h) := by
    linarith
  have h12E : (12 : E) ≠ 0 := by norm_num
  have hx6_eq : x₀E ^ 6 = (qE * ΔE) * ((12 : E)⁻¹) ^ 6 := by
    have hqΔ : qE * ΔE = ((12 : E) * x₀E) ^ 6 := by
      dsimp [qE, u6E, x₀E]
      rw [div_mul_cancel₀ _ hΔE]
      simp [map_pow, map_mul, map_ofNat]
    rw [hqΔ, ← mul_pow]
    congr 1
    calc
      x₀E = ((12 : E) * (12 : E)⁻¹) * x₀E := by rw [mul_inv_cancel₀ h12E, one_mul]
      _ = (12 : E) * x₀E * (12 : E)⁻¹ := by ring
  have hh_x6 : 6 * Height.logHeight₁ x₀E = Height.logHeight₁ (x₀E ^ 6) := by
    simpa using (Height.logHeight₁_pow x₀E 6).symm
  have hh_step1 : Height.logHeight₁ (x₀E ^ 6) ≤
      Height.logHeight₁ (qE * ΔE) + Height.logHeight₁ (((12 : E)⁻¹) ^ 6) := by
    rw [hx6_eq]; exact Height.logHeight₁_mul_le _ _
  have hh_step2 : Height.logHeight₁ (qE * ΔE) ≤
      Height.logHeight₁ qE + Height.logHeight₁ ΔE :=
    Height.logHeight₁_mul_le qE ΔE
  have hh_12 : Height.logHeight₁ (((12 : E)⁻¹) ^ 6) =
      6 * ((Module.finrank ℚ E : ℝ) * Real.log 12) := by
    rw [Height.logHeight₁_pow, Height.logHeight₁_inv]
    have hcast : ((12 : ℚ) : E) = (12 : E) := by norm_cast
    rw [← hcast, logHeight₁_ratCast_eq_finrank_mul E (12 : ℚ)]
    have hmax12 : (max (12 : ℚ).num.natAbs (12 : ℚ).den : ℕ) = 12 := by decide
    rw [hmax12]
    push_cast
    ring
  have h6_bound :
      6 * Height.logHeight₁ x₀E ≤
        12 * ((Module.finrank F E : ℝ) * h) +
          Height.logHeight₁ ΔE +
          (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap +
          6 * ((Module.finrank ℚ E : ℝ) * Real.log 12) := by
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
  have htower :
      (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) = (Module.finrank ℚ E : ℝ) := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F E
  have hdiv := div_le_div_of_nonneg_right h6_bound
    (by positivity : (0 : ℝ) ≤ 12 * (Module.finrank ℚ E : ℝ))
  have hL : 6 * Height.logHeight₁ x₀E / (12 * (Module.finrank ℚ E : ℝ)) =
      Height.logHeight₁ x₀E / (2 * (Module.finrank ℚ E : ℝ)) := by
    field_simp [ne_of_gt hdegE_pos]
    ring
  have hR :
      (12 * ((Module.finrank F E : ℝ) * h) +
          Height.logHeight₁ ΔE +
          (Module.finrank ℚ E : ℝ) * Real.log ellipticArchCap +
          6 * ((Module.finrank ℚ E : ℝ) * Real.log 12)) /
        (12 * (Module.finrank ℚ E : ℝ)) =
      h / (Module.finrank ℚ F : ℝ) +
        Height.logHeight₁ ΔE / (12 * (Module.finrank ℚ E : ℝ)) +
        Real.log ellipticArchCap / 12 +
        Real.log 12 / 2 := by
    rw [← htower]
    field_simp [ne_of_gt hdegF_pos, ne_of_gt hdegFE_pos]
    ring
  rwa [hL, hR] at hdiv

/-- **Positive-Genus `WeilOfDiscs` Point-Height Inequality over Arbitrary Number Fields `F`**:
for every smooth Weierstrass elliptic curve `y^2 = x^3 + a₄ x + a₆` (`shortDisc a₄ a₆ ≠ 0`) over
any number field `F` and every `F`-rational affine point `(x₀, y₀)` on the curve, every `h : ℝ`
satisfying `FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h` bounds the normalized Weil height of
`x₀` in terms of `h` and `shortDisc a₄ a₆`. -/
theorem elliptic_formalDivisorHeightLe_one_weilOfDiscs_numberField
    {F : Type} [Field F] [NumberField F]
    {a₄ a₆ x₀ y₀ : F} (hΔ : shortDisc a₄ a₆ ≠ 0)
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) {h : ℝ}
    (hD : FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E),
      Height.logHeight₁ (algebraMap F E x₀) / (2 * (Module.finrank ℚ E : ℝ)) ≤
        h / (Module.finrank ℚ F : ℝ) +
          Height.logHeight₁ (algebraMap F E (shortDisc a₄ a₆)) /
            (12 * (Module.finrank ℚ E : ℝ)) +
          Real.log ellipticArchCap / 12 +
          Real.log 12 / 2 := by
  have hM : FormalMarkedHeightLe 1 ![ellipticPointAlgHom hpt] h :=
    (formalDivisorHeightLe_characterIdeal_iff_formalMarkedHeightLe 1
      (ellipticPointAlgHom hpt) (ellipticModel_nonconst a₄ a₆) h).mp hD
  rcases hM with ⟨E, hFE, hNFE, hAlg, μ, ν, harch, hnonarch, hfin_ν, hsum_le⟩
  exact ⟨E, hFE, hNFE, hAlg,
    @elliptic_weilOfDiscs_witness_bound F _ _ a₄ a₆ x₀ y₀ hΔ hpt
      E hFE hNFE hAlg μ ν harch hnonarch hfin_ν h hsum_le⟩

private theorem elliptic_rat_weilOfDiscs_cancel_extension
    {a₄ a₆ x₀ : ℚ}
    (E : Type) [Field E] [NumberField E] (f : ℚ →+* E) {h : ℝ}
    (hineq : Height.logHeight₁ (f x₀) / (2 * (Module.finrank ℚ E : ℝ)) ≤
      h / (Module.finrank ℚ ℚ : ℝ) +
        Height.logHeight₁ (f (shortDisc a₄ a₆)) / (12 * (Module.finrank ℚ E : ℝ)) +
        Real.log ellipticArchCap / 12 +
        Real.log 12 / 2) :
    (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤
      h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 +
        Real.log ellipticArchCap / 12 + Real.log 12 / 2 := by
  have hmap_x : f x₀ = ((x₀ : ℚ) : E) := map_ratCast f x₀
  have hmap_d : f (shortDisc a₄ a₆) = ((shortDisc a₄ a₆ : ℚ) : E) :=
    map_ratCast f (shortDisc a₄ a₆)
  have hdegQ : (Module.finrank ℚ ℚ : ℝ) = 1 := by simp
  have hdegE_pos : (0 : ℝ) < (Module.finrank ℚ E : ℝ) := by
    have : 0 < Module.finrank ℚ E := Module.finrank_pos
    exact_mod_cast this
  rw [hmap_x, hmap_d,
    logHeight₁_ratCast_eq_finrank_mul E x₀,
    logHeight₁_ratCast_eq_finrank_mul E (shortDisc a₄ a₆),
    ← Rat.logHeight₁_eq_log_max x₀,
    ← Rat.logHeight₁_eq_log_max (shortDisc a₄ a₆),
    hdegQ, div_one] at hineq
  have hcx : (Module.finrank ℚ E : ℝ) * Height.logHeight₁ x₀ /
      (2 * (Module.finrank ℚ E : ℝ)) = (1 / 2 : ℝ) * Height.logHeight₁ x₀ := by
    field_simp [ne_of_gt hdegE_pos]
  have hcd : (Module.finrank ℚ E : ℝ) * Height.logHeight₁ (shortDisc a₄ a₆) /
      (12 * (Module.finrank ℚ E : ℝ)) = Height.logHeight₁ (shortDisc a₄ a₆) / 12 := by
    field_simp [ne_of_gt hdegE_pos]
  rwa [hcx, hcd] at hineq

/-- **Unconditional Extension-Free Rational `WeilOfDiscs` Point-Height Inequality**:
for every smooth rational elliptic curve `y^2 = x^3 + a₄ x + a₆` (`shortDisc a₄ a₆ ≠ 0`), every
rational affine point `(x₀, y₀)` on the curve, and every `h : ℝ` satisfying
`FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h` (across **all** finite number-field extensions
`E / ℚ` and **all** place-by-place formal-disc embeddings `ι_v`),
`(1 / 2) * Height.logHeight₁ x₀ ≤ h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 + Real.log (10^24) / 12 + Real.log 12 / 2`. -/
theorem elliptic_rat_formalDivisorHeightLe_one_weilOfDiscs
    {a₄ a₆ x₀ y₀ : ℚ} (hΔ : shortDisc a₄ a₆ ≠ 0)
    (hpt : y₀ ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆) {h : ℝ}
    (hD : FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) h) :
    (1 / 2 : ℝ) * Height.logHeight₁ x₀ ≤
      h + Height.logHeight₁ (shortDisc a₄ a₆) / 12 +
        Real.log ellipticArchCap / 12 + Real.log 12 / 2 := by
  obtain ⟨E, hFE, hNFE, hAlgQE, hineq⟩ :=
    elliptic_formalDivisorHeightLe_one_weilOfDiscs_numberField hΔ hpt hD
  exact @elliptic_rat_weilOfDiscs_cancel_extension a₄ a₆ x₀
    E hFE hNFE (@algebraMap ℚ E _ _ hAlgQE) h hineq

/-- **Northcott Finiteness of Rational Points of Bounded Divisor Formal-Disc Height**:
for every smooth rational elliptic curve `y^2 = x^3 + a₄ x + a₆` (`shortDisc a₄ a₆ ≠ 0`) and every
height budget `H : ℝ`, the set of rational affine points `(x₀, y₀) ∈ ℚ × ℚ` satisfying
`FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) H` is finite. -/
theorem elliptic_rat_finite_points_of_formalDivisorHeightLe_le
    {a₄ a₆ : ℚ} (hΔ : shortDisc a₄ a₆ ≠ 0) (H : ℝ) :
    {p : ℚ × ℚ | ∃ hpt : p.2 ^ 2 = p.1 ^ 3 + a₄ * p.1 + a₆,
      FormalDivisorHeightLe 1 (ellipticPointIdeal hpt) H}.Finite := by
  let B : ℝ :=
    2 * (H + Height.logHeight₁ (shortDisc a₄ a₆) / 12 +
      Real.log ellipticArchCap / 12 + Real.log 12 / 2)
  let X_fin : Set ℚ := {x : ℚ | Height.logHeight₁ x ≤ B}
  have hX_fin : X_fin.Finite := NumberField.finite_setOfPred_logHeight₁_le ℚ B
  classical
  let yChoice : ℚ → ℚ := fun x =>
    if hex : ∃ y : ℚ, y ^ 2 = x ^ 3 + a₄ * x + a₆ then Classical.choose hex else 0
  refine (((hX_fin.image fun x : ℚ => (x, yChoice x)).union
    (hX_fin.image fun x : ℚ => (x, -yChoice x)))).subset ?_
  rintro ⟨x₀, y₀⟩ ⟨hpt, hD⟩
  have hweil := elliptic_rat_formalDivisorHeightLe_one_weilOfDiscs hΔ hpt hD
  have hx_mem : x₀ ∈ X_fin := by
    dsimp [X_fin, B]
    linarith
  have hex : ∃ y : ℚ, y ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆ := ⟨y₀, hpt⟩
  have hy_sq : (yChoice x₀) ^ 2 = x₀ ^ 3 + a₄ * x₀ + a₆ := by
    dsimp [yChoice]
    split_ifs
    exact Classical.choose_spec hex
  have hmul_zero : (y₀ - yChoice x₀) * (y₀ + yChoice x₀) = 0 := by
    linear_combination hpt.trans hy_sq.symm
  rcases mul_eq_zero.mp hmul_zero with hsub | hadd
  · exact Or.inl ⟨x₀, hx_mem, Prod.ext rfl (sub_eq_zero.mp hsub).symm⟩
  · exact Or.inr ⟨x₀, hx_mem, Prod.ext rfl (eq_neg_of_add_eq_zero_left hadd).symm⟩

end TruthMines.DivisorDiscWeilHyperelliptic
