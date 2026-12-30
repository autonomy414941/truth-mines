module

public import TruthMines.Results.FiniteDimensionalRotationStability.Statement
public import TruthMines.Results.FiniteDimensionalRotationStability.RieszThorin
public import TruthMines.Results.FiniteDimensionalRotationStability.LpBanachMazur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 2 (Part 1): Weighted rotation lemma and exact unit-vector transport in `ℓ_p^n`

Proves:
- `exists_coord_to_unit_transport`: for `1 ≤ p < ∞`, any coordinate `i₀ : Fin s`, and any unit
  vector `v ∈ ℓ_p^s`, there is an automorphism `A : ℓ_p^s ≃L[𝕂] ℓ_p^s` with `A e_{i₀} = v` and
  `max ‖A‖ ‖A⁻¹‖ ≤ (3 * √2) ^ |1 - 2 / p|`.
- `lpSpace_unitVector_transport_proof`: composing two such maps sends any unit vector `x` to any
  unit vector `y` with `max ‖T‖ ‖T⁻¹‖ ≤ 18 ^ |1 - 2 / p|` (and `1` when `p = 2`).
-/

open scoped ENNReal BigOperators

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

section WeightedRotation

variable {S : Type*} [Fintype S]

/-- Weighted rotation operator `U_σ` on `Option S → ℂ` with real parameters `α, β, σ`
and probability weights `w_tail : S → ℝ`. -/
private noncomputable def weightedRotComplex (w_tail : S → ℝ) (α β σ : ℝ) :
    (Option S → ℂ) →ₗ[ℂ] (Option S → ℂ) where
  toFun f := fun
    | none => (α : ℂ) * f none - ((σ * β : ℝ) : ℂ) * (∑ j : S, (w_tail j : ℂ) * f (some j))
    | some j => f (some j) + ((σ * β : ℝ) : ℂ) * f none +
        ((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))
  map_add' f g := by
    ext x; cases x with
    | none => simp [mul_add, Finset.sum_add_distrib]; ring
    | some j => simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext x; cases x with
    | none =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ j : S, (w_tail j : ℂ) * (c * f (some j)) =
          c * ∑ j : S, (w_tail j : ℂ) * f (some j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs]; ring
    | some j =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ k : S, (w_tail k : ℂ) * (c * f (some k)) =
          c * ∑ k : S, (w_tail k : ℂ) * f (some k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hs]; ring

/-- Weight function on `Option S`: `1` at `none`, `w_tail j` at `some j`. -/
private def optWeight (w_tail : S → ℝ) : Option S → ℝ
  | none => 1
  | some j => w_tail j

private lemma weightedRotComplex_comp_neg {w_tail : S → ℝ} (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hrot : α ^ 2 + β ^ 2 = 1) (hσ : σ ^ 2 = 1) (f : Option S → ℂ) :
    weightedRotComplex w_tail α β (-σ) (weightedRotComplex w_tail α β σ f) = f := by
  set E : ℂ := ∑ k : S, (w_tail k : ℂ) * f (some k)
  have hsumC : ∑ k : S, (w_tail k : ℂ) = 1 := by exact_mod_cast hsum
  have hE_img : ∑ k : S, (w_tail k : ℂ) * (weightedRotComplex w_tail α β σ f) (some k) =
      ((σ * β : ℝ) : ℂ) * f none + (α : ℂ) * E := by
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∀ k : S, (w_tail k : ℂ) *
        (f (some k) + ((σ * β : ℝ) : ℂ) * f none + ((α - 1 : ℝ) : ℂ) * E) =
        (w_tail k : ℂ) * f (some k) +
        (w_tail k : ℂ) * (((σ * β : ℝ) : ℂ) * f none + ((α - 1 : ℝ) : ℂ) * E) :=
      fun k => by ring
    change ∑ k : S, (w_tail k : ℂ) * (f (some k) + ((σ * β : ℝ) : ℂ) * f none + ((α - 1 : ℝ) : ℂ) * E) = _
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsumC, one_mul]
    push_cast
    ring
  have hrotC : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by exact_mod_cast hrot
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  ext x; cases x with
  | none =>
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    change (α : ℂ) * ((α : ℂ) * f none - ((σ * β : ℝ) : ℂ) * E) -
      (((-σ) * β : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * (weightedRotComplex w_tail α β σ f) (some k)) =
      f none
    rw [hE_img]
    push_cast
    linear_combination f none * hrotC + (β : ℂ) ^ 2 * f none * hσC
  | some j =>
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    change (f (some j) + ((σ * β : ℝ) : ℂ) * f none + ((α - 1 : ℝ) : ℂ) * E) +
      (((-σ) * β : ℝ) : ℂ) * ((α : ℂ) * f none - ((σ * β : ℝ) : ℂ) * E) +
      ((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * (weightedRotComplex w_tail α β σ f) (some k)) =
      f (some j)
    rw [hE_img]
    push_cast
    linear_combination E * hrotC + (β : ℂ) ^ 2 * E * hσC

/-- `weightedRotComplex` is an exact isometry in weighted `L_2`. -/
private lemma weightedRotComplex_l2_eq {w_tail : S → ℝ}
    (hw : ∀ j, 0 < w_tail j) (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hrot : α ^ 2 + β ^ 2 = 1) (hσ : σ ^ 2 = 1) (f : Option S → ℂ) :
    weightedLpNorm (optWeight w_tail) 2 (weightedRotComplex w_tail α β σ f) =
      weightedLpNorm (optWeight w_tail) 2 f := by
  have hw_nn : ∀ x : Option S, 0 ≤ optWeight w_tail x := fun x => by
    cases x with
    | none => exact zero_le_one
    | some j => exact (hw j).le
  have hsq : ∑ x : Option S, optWeight w_tail x * ‖weightedRotComplex w_tail α β σ f x‖ ^ 2 =
      ∑ x : Option S, optWeight w_tail x * ‖f x‖ ^ 2 := by
    rw [Fintype.sum_option, Fintype.sum_option]
    set E : ℂ := ∑ k : S, (w_tail k : ℂ) * f (some k)
    set c : ℂ := ((σ * β : ℝ) : ℂ) * f none + ((α - 1 : ℝ) : ℂ) * E
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have htail : ∑ j : S, w_tail j * ‖f (some j) + c‖ ^ 2 =
        (∑ j : S, w_tail j * ‖f (some j)‖ ^ 2) +
        2 * (c.re * E.re + c.im * E.im) + (c.re ^ 2 + c.im ^ 2) := by
      have hterm : ∀ j : S, w_tail j * ‖f (some j) + c‖ ^ 2 =
          w_tail j * ‖f (some j)‖ ^ 2 +
          2 * (c.re * (w_tail j * (f (some j)).re) + c.im * (w_tail j * (f (some j)).im)) +
          w_tail j * (c.re ^ 2 + c.im ^ 2) := fun j => by
        rw [hnorm_sq, hnorm_sq, Complex.add_re, Complex.add_im]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      have hE_re : E.re = ∑ j : S, w_tail j * (f (some j)).re := by
        simp [E, Complex.mul_re]
      have hE_im : E.im = ∑ j : S, w_tail j * (f (some j)).im := by
        simp [E, Complex.mul_im]
      rw [hE_re, hE_im]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [optWeight, one_mul]
    have hU_tail : ∑ j : S, w_tail j * ‖weightedRotComplex w_tail α β σ f (some j)‖ ^ 2 =
        ∑ j : S, w_tail j * ‖f (some j) + c‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; simp [weightedRotComplex, c, E, add_assoc]
    rw [hU_tail, htail]
    have hU_none : ‖weightedRotComplex w_tail α β σ f none‖ ^ 2 =
        (α * (f none).re - σ * β * E.re) ^ 2 + (α * (f none).im - σ * β * E.im) ^ 2 := by
      rw [hnorm_sq]
      simp [weightedRotComplex, E, Complex.mul_re, Complex.mul_im]
    have hc_re : c.re = σ * β * (f none).re + (α - 1) * E.re := by
      simp [c, Complex.mul_re]
    have hc_im : c.im = σ * β * (f none).im + (α - 1) * E.im := by
      simp [c, Complex.mul_im]
    rw [hU_none, hc_re, hc_im, hnorm_sq (f none)]
    linear_combination
      ((f none).re ^ 2 + (f none).im ^ 2 + E.re ^ 2 + E.im ^ 2) * hrot +
      β ^ 2 * ((f none).re ^ 2 + (f none).im ^ 2 + E.re ^ 2 + E.im ^ 2) * hσ
  unfold weightedLpNorm
  congr 1
  simpa only [Real.rpow_ofNat] using hsq

/-- `weightedRotComplex` has `L_∞` norm at most `3`. -/
private lemma weightedRotComplex_linf_le {w_tail : S → ℝ}
    (hw : ∀ j, 0 < w_tail j) (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hσ : |σ| = 1)
    (f : Option S → ℂ) :
    weightedLinfNorm (weightedRotComplex w_tail α β σ f) ≤ 3 * weightedLinfNorm f := by
  set M := weightedLinfNorm f
  have hM_nn : 0 ≤ M := weightedLinfNorm_nonneg f
  have hE : ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ ≤ M := by
    calc ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖
        ≤ ∑ k : S, ‖(w_tail k : ℂ) * f (some k)‖ := norm_sum_le _ _
      _ = ∑ k : S, w_tail k * ‖f (some k)‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k).le]
      _ ≤ ∑ k : S, w_tail k * M := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (norm_le_weightedLinfNorm f (some k)) (hw k).le
      _ = M := by rw [← Finset.sum_mul, hsum, one_mul]
  have hf0 : ‖f none‖ ≤ M := norm_le_weightedLinfNorm f none
  have hσβ : ‖((σ * β : ℝ) : ℂ)‖ = β := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hβ0]
  rw [weightedLinfNorm_le_iff (by positivity)]
  intro x; cases x with
  | none =>
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖(α : ℂ) * f none - ((σ * β : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖
        ≤ ‖(α : ℂ) * f none‖ + ‖((σ * β : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ :=
          norm_sub_le _ _
      _ = α * ‖f none‖ + β * ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0, hσβ]
      _ ≤ α * M + β * M := add_le_add
          (mul_le_mul_of_nonneg_left hf0 hα0) (mul_le_mul_of_nonneg_left hE hβ0)
      _ ≤ 3 * M := by nlinarith
  | some j =>
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    have hfj : ‖f (some j)‖ ≤ M := norm_le_weightedLinfNorm f (some j)
    have hαm1 : ‖((α - 1 : ℝ) : ℂ)‖ = 1 - α := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    calc ‖f (some j) + ((σ * β : ℝ) : ℂ) * f none +
          ((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖
        ≤ ‖f (some j) + ((σ * β : ℝ) : ℂ) * f none‖ +
          ‖((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ := norm_add_le _ _
      _ ≤ (‖f (some j)‖ + ‖((σ * β : ℝ) : ℂ) * f none‖) +
          ‖((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ :=
          by linarith [norm_add_le (f (some j)) (((σ * β : ℝ) : ℂ) * f none)]
      _ = ‖f (some j)‖ + β * ‖f none‖ + (1 - α) * ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ := by
          rw [norm_mul, norm_mul, hσβ, hαm1]
      _ ≤ M + β * M + (1 - α) * M := by
          nlinarith [mul_le_mul_of_nonneg_left hf0 hβ0,
            mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 1 - α)]
      _ ≤ 3 * M := by nlinarith

/-- `weightedRotComplex` has weighted `L_1` norm at most `3`. -/
private lemma weightedRotComplex_l1_le {w_tail : S → ℝ}
    (hw : ∀ j, 0 < w_tail j) (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hσ : |σ| = 1)
    (f : Option S → ℂ) :
    weightedLpNorm (optWeight w_tail) 1 (weightedRotComplex w_tail α β σ f) ≤
      3 * weightedLpNorm (optWeight w_tail) 1 f := by
  have hL1 : ∀ g : Option S → ℂ,
      weightedLpNorm (optWeight w_tail) 1 g = ‖g none‖ + ∑ j : S, w_tail j * ‖g (some j)‖ := by
    intro g
    unfold weightedLpNorm
    simp only [Real.rpow_one, div_one, Fintype.sum_option, optWeight, one_mul]
  rw [hL1, hL1]
  set T : ℝ := ∑ j : S, w_tail j * ‖f (some j)‖
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (norm_nonneg _)
  have hE : ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ ≤ T := by
    calc ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖
        ≤ ∑ k : S, ‖(w_tail k : ℂ) * f (some k)‖ := norm_sum_le _ _
      _ = T := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k).le]
  have hσβ : ‖((σ * β : ℝ) : ℂ)‖ = β := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hβ0]
  have hαm1 : ‖((α - 1 : ℝ) : ℂ)‖ = 1 - α := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have h0 : ‖weightedRotComplex w_tail α β σ f none‖ ≤ α * ‖f none‖ + β * T := by
    simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖(α : ℂ) * f none - ((σ * β : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖
        ≤ ‖(α : ℂ) * f none‖ + ‖((σ * β : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ :=
          norm_sub_le _ _
      _ = α * ‖f none‖ + β * ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0, hσβ]
      _ ≤ α * ‖f none‖ + β * T := by linarith [mul_le_mul_of_nonneg_left hE hβ0]
  have htail : ∑ j : S, w_tail j * ‖weightedRotComplex w_tail α β σ f (some j)‖ ≤
      T + β * ‖f none‖ + (1 - α) * T := by
    have hterm : ∀ j : S, w_tail j * ‖weightedRotComplex w_tail α β σ f (some j)‖ ≤
        w_tail j * ‖f (some j)‖ + w_tail j * (β * ‖f none‖ + (1 - α) * T) := by
      intro j
      simp only [weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖f (some j) + ((σ * β : ℝ) : ℂ) * f none +
            ((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ ≤
          ‖f (some j)‖ + (β * ‖f none‖ + (1 - α) * T) := by
        calc _ ≤ ‖f (some j) + ((σ * β : ℝ) : ℂ) * f none‖ +
                ‖((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ := norm_add_le _ _
          _ ≤ (‖f (some j)‖ + ‖((σ * β : ℝ) : ℂ) * f none‖) +
                ‖((α - 1 : ℝ) : ℂ) * (∑ k : S, (w_tail k : ℂ) * f (some k))‖ :=
              by linarith [norm_add_le (f (some j)) (((σ * β : ℝ) : ℂ) * f none)]
          _ = ‖f (some j)‖ + β * ‖f none‖ + (1 - α) * ‖∑ k : S, (w_tail k : ℂ) * f (some k)‖ := by
              rw [norm_mul, norm_mul, hσβ, hαm1]
          _ ≤ ‖f (some j)‖ + (β * ‖f none‖ + (1 - α) * T) := by
              nlinarith [mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ 1 - α)]
      have h2 := mul_le_mul_of_nonneg_left h1 (hw j).le
      linarith
    calc ∑ j : S, w_tail j * ‖weightedRotComplex w_tail α β σ f (some j)‖
        ≤ ∑ j : S, (w_tail j * ‖f (some j)‖ + w_tail j * (β * ‖f none‖ + (1 - α) * T)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = T + (∑ j : S, w_tail j) * (β * ‖f none‖ + (1 - α) * T) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ = T + β * ‖f none‖ + (1 - α) * T := by rw [hsum, one_mul]; ring
  nlinarith [norm_nonneg (f none)]

/-- Interpolated `L_p` bound for `weightedRotComplex`: `‖U_σ f‖_{p, w} ≤ 3^|1 - 2/p| ‖f‖_{p, w}`. -/
private lemma weightedRotComplex_lp_le {w_tail : S → ℝ}
    (hw : ∀ j, 0 < w_tail j) (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hrot : α ^ 2 + β ^ 2 = 1) (hσ : |σ| = 1)
    {p : ℝ} (hp : 1 ≤ p) (f : Option S → ℂ) :
    weightedLpNorm (optWeight w_tail) p (weightedRotComplex w_tail α β σ f) ≤
      (3 : ℝ) ^ |1 - 2 / p| * weightedLpNorm (optWeight w_tail) p f := by
  have hw_pos : ∀ x : Option S, 0 < optWeight w_tail x := fun x => by
    cases x with
    | none => exact zero_lt_one
    | some j => exact hw j
  have hσ_sq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  exact riesz_thorin_weighted_complex_all_p hw_pos (weightedRotComplex w_tail α β σ)
    (by norm_num : (0 : ℝ) < 3)
    (fun g => (weightedRotComplex_l2_eq hw hsum hrot hσ_sq g).le)
    (weightedRotComplex_l1_le hw hsum hα0 hα1 hβ0 hβ1 hσ)
    (weightedRotComplex_linf_le hw hsum hα0 hα1 hβ0 hβ1 hσ)
    hp f

/-- Two-coordinate norm comparison: if `a, b ≥ 0`, `a^p + b^p = 1` (`1 ≤ p`), and
`h = √(a^2 + b^2)`, then `max h h⁻¹ ≤ (√2) ^ |1 - 2 / p|`. -/
private lemma two_coord_scale_bound {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ p + b ^ p = 1) :
    max (Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ ≤
      (Real.sqrt 2) ^ |1 - 2 / p| := by
  have hp_pos : 0 < p := by linarith
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ pE) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hpE_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let x : Fin 2 → ℝ := ![a, b]
  have hx_l2 : ‖WithLp.toLp 2 x‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Fin.sum_univ_two,
      Real.sqrt_eq_rpow]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs]
  have hx_lp : ‖WithLp.toLp pE x‖ = 1 := by
    rw [PiLp.norm_eq_sum (by rw [hpE_toReal]; exact hp_pos), hpE_toReal, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, hab, Real.one_rpow]
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) := by
    apply Real.sqrt_pos.mpr
    by_contra h0
    push Not at h0
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    rw [ha0, hb0, Real.zero_rpow hp_pos.ne', add_zero] at hab
    norm_num at hab
  have hrhs_ge1 : 1 ≤ (Real.sqrt 2) ^ |1 - 2 / p| :=
    Real.one_le_rpow (by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num) (abs_nonneg _)
  have hrhs_eq : (2 : ℝ) ^ (|1 - 2 / p| / 2) = (Real.sqrt 2) ^ |1 - 2 / p| := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rcases le_total p 2 with hp2 | hp2
  · have hpE2 : pE ≤ 2 := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp2
    have h1 := lp_norm_two_le_of_le_two (𝕂 := ℝ) hpE2 x
    have h2 := lp_norm_le_two_mul_of_le_two (𝕂 := ℝ) hpE2 x
    rw [hx_l2, hx_lp] at h1 h2
    rw [hpE_toReal] at h2
    have habs : |1 - 2 / p| / 2 = 1 / p - 1 / 2 := by
      have hneg : 1 - 2 / p ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hp_pos]; linarith
      rw [abs_of_nonpos hneg]; ring
    rw [max_le_iff]
    refine ⟨h1.trans hrhs_ge1, ?_⟩
    rw [inv_le_iff_one_le_mul₀ hsqrt_pos, ← hrhs_eq, habs]
    simpa [Nat.cast_ofNat] using h2
  · have hpE2 : 2 ≤ pE := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp2
    have h1 := lp_norm_two_le_of_two_le (𝕂 := ℝ) hpE2 hpE_top x
    have h2 := lp_norm_le_two_of_two_le (𝕂 := ℝ) hpE2 hpE_top x
    rw [hx_l2, hx_lp, mul_one] at h1
    rw [hx_l2, hx_lp] at h2
    rw [hpE_toReal] at h1
    have habs : |1 - 2 / p| / 2 = 1 / 2 - 1 / p := by
      have hpos : 0 ≤ 1 - 2 / p := by rw [sub_nonneg, div_le_one hp_pos]; exact hp2
      rw [abs_of_nonneg hpos]; ring
    rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← hrhs_eq, habs]
      simpa [Nat.cast_ofNat] using h1
    · exact (inv_le_one_of_one_le₀ h2).trans hrhs_ge1

/-- Isometric `ℝ`-linear embedding `𝕂 → ℂ` for any `RCLike 𝕂`. -/
private def rclikeToComplex {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) : ℂ :=
  ⟨RCLike.re c, RCLike.im c⟩

private lemma rclikeToComplex_norm {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) :
    ‖rclikeToComplex c‖ = ‖c‖ := by
  have h1 : ‖rclikeToComplex c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, RCLike.norm_sq_eq_def]
    simp [rclikeToComplex]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

private lemma rclikeToComplex_add {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) :
    rclikeToComplex (a + b) = rclikeToComplex a + rclikeToComplex b := by
  apply Complex.ext <;> simp [rclikeToComplex]

private lemma rclikeToComplex_sub {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) :
    rclikeToComplex (a - b) = rclikeToComplex a - rclikeToComplex b := by
  apply Complex.ext <;> simp [rclikeToComplex]

private lemma rclikeToComplex_real_mul {𝕂 : Type*} [RCLike 𝕂] (r : ℝ) (a : 𝕂) :
    rclikeToComplex ((r : 𝕂) * a) = (r : ℂ) * rclikeToComplex a := by
  apply Complex.ext <;> simp [rclikeToComplex, Complex.mul_re, Complex.mul_im]

private lemma rclikeToComplex_sum {𝕂 ι : Type*} [RCLike 𝕂] (s : Finset ι) (f : ι → 𝕂) :
    rclikeToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, rclikeToComplex (f i) := by
  apply Complex.ext <;> simp [rclikeToComplex]

/-- Weighted rotation operator `U_σ` over `𝕂 ∈ {ℝ, ℂ}`. -/
private noncomputable def weightedRotK {𝕂 : Type*} [RCLike 𝕂] (w_tail : S → ℝ) (α β σ : ℝ) :
    (Option S → 𝕂) →ₗ[𝕂] (Option S → 𝕂) where
  toFun f := fun
    | none => (α : 𝕂) * f none - ((σ * β : ℝ) : 𝕂) * (∑ j : S, (w_tail j : 𝕂) * f (some j))
    | some j => f (some j) + ((σ * β : ℝ) : 𝕂) * f none +
        ((α - 1 : ℝ) : 𝕂) * (∑ k : S, (w_tail k : 𝕂) * f (some k))
  map_add' f g := by
    ext x; cases x with
    | none => simp [mul_add, Finset.sum_add_distrib]; ring
    | some j => simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext x; cases x with
    | none =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ j : S, (w_tail j : 𝕂) * (c * f (some j)) =
          c * ∑ j : S, (w_tail j : 𝕂) * f (some j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs]; ring
    | some j =>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hs : ∑ k : S, (w_tail k : 𝕂) * (c * f (some k)) =
          c * ∑ k : S, (w_tail k : 𝕂) * f (some k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hs]; ring

private lemma weightedRotK_comp_neg {𝕂 : Type*} [RCLike 𝕂] {w_tail : S → ℝ}
    (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hrot : α ^ 2 + β ^ 2 = 1) (hσ : σ ^ 2 = 1) (f : Option S → 𝕂) :
    weightedRotK w_tail α β (-σ) (weightedRotK w_tail α β σ f) = f := by
  set E : 𝕂 := ∑ k : S, (w_tail k : 𝕂) * f (some k)
  have hsumK : ∑ k : S, (w_tail k : 𝕂) = 1 := by exact_mod_cast hsum
  have hE_img : ∑ k : S, (w_tail k : 𝕂) * (weightedRotK w_tail α β σ f) (some k) =
      ((σ * β : ℝ) : 𝕂) * f none + (α : 𝕂) * E := by
    simp only [weightedRotK, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : ∀ k : S, (w_tail k : 𝕂) *
        (f (some k) + ((σ * β : ℝ) : 𝕂) * f none + ((α - 1 : ℝ) : 𝕂) * E) =
        (w_tail k : 𝕂) * f (some k) +
        (w_tail k : 𝕂) * (((σ * β : ℝ) : 𝕂) * f none + ((α - 1 : ℝ) : 𝕂) * E) :=
      fun k => by ring
    change ∑ k : S, (w_tail k : 𝕂) * (f (some k) + ((σ * β : ℝ) : 𝕂) * f none + ((α - 1 : ℝ) : 𝕂) * E) = _
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsumK, one_mul]
    push_cast; ring
  have hrotK : (α : 𝕂) ^ 2 + (β : 𝕂) ^ 2 = 1 := by exact_mod_cast hrot
  have hσK : (σ : 𝕂) ^ 2 = 1 := by exact_mod_cast hσ
  ext x; cases x with
  | none =>
    simp only [weightedRotK, LinearMap.coe_mk, AddHom.coe_mk]
    change (α : 𝕂) * ((α : 𝕂) * f none - ((σ * β : ℝ) : 𝕂) * E) -
      (((-σ) * β : ℝ) : 𝕂) * (∑ k : S, (w_tail k : 𝕂) * (weightedRotK w_tail α β σ f) (some k)) =
      f none
    rw [hE_img]; push_cast
    linear_combination f none * hrotK + (β : 𝕂) ^ 2 * f none * hσK
  | some j =>
    simp only [weightedRotK, LinearMap.coe_mk, AddHom.coe_mk]
    change (f (some j) + ((σ * β : ℝ) : 𝕂) * f none + ((α - 1 : ℝ) : 𝕂) * E) +
      (((-σ) * β : ℝ) : 𝕂) * ((α : 𝕂) * f none - ((σ * β : ℝ) : 𝕂) * E) +
      ((α - 1 : ℝ) : 𝕂) * (∑ k : S, (w_tail k : 𝕂) * (weightedRotK w_tail α β σ f) (some k)) =
      f (some j)
    rw [hE_img]; push_cast
    linear_combination E * hrotK + (β : 𝕂) ^ 2 * E * hσK

private lemma weightedRotK_lp_sum_le {𝕂 : Type*} [RCLike 𝕂] {w_tail : S → ℝ}
    (hw : ∀ j, 0 < w_tail j) (hsum : ∑ j : S, w_tail j = 1)
    {α β σ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hrot : α ^ 2 + β ^ 2 = 1) (hσ : |σ| = 1)
    {p : ℝ} (hp : 1 ≤ p) (f : Option S → 𝕂) :
    ∑ x : Option S, optWeight w_tail x * ‖weightedRotK w_tail α β σ f x‖ ^ p ≤
      ((3 : ℝ) ^ |1 - 2 / p|) ^ p * ∑ x : Option S, optWeight w_tail x * ‖f x‖ ^ p := by
  have hp_pos : 0 < p := by linarith
  let fC : Option S → ℂ := fun x => rclikeToComplex (f x)
  have hcomm : ∀ x : Option S,
      rclikeToComplex (weightedRotK w_tail α β σ f x) =
        weightedRotComplex w_tail α β σ fC x := by
    intro x; cases x with
    | none =>
      simp only [weightedRotK, weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk,
        rclikeToComplex_sub, rclikeToComplex_real_mul, rclikeToComplex_sum, fC]
    | some j =>
      simp only [weightedRotK, weightedRotComplex, LinearMap.coe_mk, AddHom.coe_mk,
        rclikeToComplex_add, rclikeToComplex_real_mul, rclikeToComplex_sum, fC]
  have hbound := weightedRotComplex_lp_le hw hsum hα0 hα1 hβ0 hβ1 hrot hσ hp fC
  have hw_nn : ∀ x : Option S, 0 ≤ optWeight w_tail x := fun x => by
    cases x with
    | none => exact zero_le_one
    | some j => exact (hw j).le
  have hpow := Real.rpow_le_rpow (weightedLpNorm_nonneg hw_nn p _) hbound hp_pos.le
  rw [Real.mul_rpow (by positivity) (weightedLpNorm_nonneg hw_nn p _),
    weightedLpNorm_rpow hw_nn hp_pos, weightedLpNorm_rpow hw_nn hp_pos] at hpow
  have h1 : ∀ x : Option S, ‖weightedRotK w_tail α β σ f x‖ =
      ‖weightedRotComplex w_tail α β σ fC x‖ := fun x => by
    rw [← rclikeToComplex_norm, hcomm]
  have h2 : ∀ x : Option S, ‖f x‖ = ‖fC x‖ := fun x => (rclikeToComplex_norm (f x)).symm
  simpa only [h1, h2] using hpow

/-- **Weighted Rotation Lemma**: for `1 ≤ p < ∞`, any coordinate `i₀ : Fin s`, and any unit
vector `v ∈ ℓ_p^s` over `𝕂 ∈ {ℝ, ℂ}`, there is an automorphism `A : ℓ_p^s ≃L[𝕂] ℓ_p^s` with
`A e_{i₀} = v` and `max ‖A‖ ‖A⁻¹‖ ≤ (3 * √2) ^ |1 - 2 / p|`. -/
theorem exists_coord_to_unit_transport {𝕂 : Type*} [RCLike 𝕂] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hptop : p ≠ ∞) {s : ℕ} (i₀ : Fin s) (v : LpSpace 𝕂 p s) (hv : ‖v‖ = 1) :
    ∃ A : LpSpace 𝕂 p s ≃L[𝕂] LpSpace 𝕂 p s,
      A (WithLp.toLp p (Pi.single i₀ (1 : 𝕂))) = v ∧
      max ‖(A : LpSpace 𝕂 p s →L[𝕂] LpSpace 𝕂 p s)‖
          ‖(A.symm : LpSpace 𝕂 p s →L[𝕂] LpSpace 𝕂 p s)‖ ≤
        (3 * Real.sqrt 2) ^ (lpExponentGap p) := by
  classical
  have hp0 : p ≠ 0 := by intro h0; have := hp.out; rw [h0] at this; norm_num at this
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hp1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp.out; simpa using this
  have hr_eq : lpExponentGap p = |1 - 2 / p.toReal| := by simp [lpExponentGap, hptop]
  have hC_ge1 : 1 ≤ (3 * Real.sqrt 2) ^ lpExponentGap p := by
    rw [hr_eq]
    apply Real.one_le_rpow _ (abs_nonneg _)
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    linarith
  -- Step 1: Phase normalization `D : v_abs ↦ v`
  let ω : Fin s → 𝕂 := fun j => if v j = 0 then 1 else v j / ((‖v j‖ : ℝ) : 𝕂)
  have hω_norm : ∀ j, ‖ω j‖ = 1 := fun j => by
    dsimp only [ω]; split_ifs with h0
    · simp
    · rw [norm_div, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr h0),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hω_mul : ∀ j, ω j * ((‖v j‖ : ℝ) : 𝕂) = v j := fun j => by
    dsimp only [ω]; split_ifs with h0
    · simp [h0]
    · rw [div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h0))]
  let D : LpSpace 𝕂 p s ≃ₗᵢ[𝕂] LpSpace 𝕂 p s :=
    { toFun := fun x => WithLp.toLp p (fun j => ω j * x j)
      invFun := fun x => WithLp.toLp p (fun j => (ω j)⁻¹ * x j)
      left_inv := fun x => by
        ext j; exact inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hω_norm j]; norm_num)) (x j)
      right_inv := fun x => by
        ext j; exact mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hω_norm j]; norm_num)) (x j)
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp [mul_left_comm]
      norm_map' := fun x => by
        rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        simp [norm_mul, hω_norm] }
  let vr : Fin s → ℝ := fun j => ‖v j‖
  have hvr_nn : ∀ j, 0 ≤ vr j := fun j => norm_nonneg _
  have hvr_sum : ∑ j : Fin s, vr j ^ p.toReal = 1 := by
    have h1 := hv
    rw [PiLp.norm_eq_sum hp_pos] at h1
    have hS : 0 ≤ ∑ j : Fin s, vr j ^ p.toReal := Finset.sum_nonneg fun _ _ => by positivity
    have h2 := congrArg (· ^ p.toReal) h1
    rw [← Real.rpow_mul hS, one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.one_rpow] at h2
    exact h2
  -- Step 2: Active tail support `S`
  let S : Finset (Fin s) := Finset.univ.filter (fun j => j ≠ i₀ ∧ 0 < vr j)
  by_cases hS : S.Nonempty
  · -- Active tail is nonempty
    set a : ℝ := vr i₀
    set b_pow : ℝ := ∑ j ∈ S, vr j ^ p.toReal
    have hb_pow_pos : 0 < b_pow := by
      obtain ⟨j₀, hj₀⟩ := hS
      have hj₀_pos : 0 < vr j₀ := (Finset.mem_filter.mp hj₀).2.2
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hj₀_pos _)
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hvr_nn j) _) hj₀)
    set b : ℝ := b_pow ^ (1 / p.toReal)
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hb_pow_pos _
    have hb_p : b ^ p.toReal = b_pow := by
      dsimp only [b]; rw [← Real.rpow_mul hb_pow_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hab : a ^ p.toReal + b ^ p.toReal = 1 := by
      rw [hb_p, ← hvr_sum]
      have hsplit : ∑ j : Fin s, vr j ^ p.toReal =
          vr i₀ ^ p.toReal + ∑ j ∈ Finset.univ.erase i₀, vr j ^ p.toReal :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      rw [hsplit]
      congr 1
      refine Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.1, Finset.mem_univ j⟩)
        fun j hj hnot => ?_
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hj0 : vr j = 0 := by
        by_contra hne
        have hpos : 0 < vr j := lt_of_le_of_ne (hvr_nn j) (Ne.symm hne)
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne, hpos⟩)
      rw [hj0, Real.zero_rpow hp_pos.ne']
    let w_tail : S → ℝ := fun j => (vr j.1 / b) ^ p.toReal
    have hw_pos : ∀ j : S, 0 < w_tail j := fun j =>
      Real.rpow_pos_of_pos (div_pos (Finset.mem_filter.mp j.2).2.2 hb_pos) _
    have hw_sum : ∑ j : S, w_tail j = 1 := by
      dsimp only [w_tail]
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun j => (vr j / b) ^ p.toReal)]
      have hterm : ∀ j ∈ S, (vr j / b) ^ p.toReal = vr j ^ p.toReal / b_pow := fun j _ => by
        rw [Real.div_rpow (hvr_nn j) hb_pos.le, hb_p]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hb_pow_pos.ne']
    set h : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
    set α : ℝ := a / h
    set β : ℝ := b / h
    have hα0 : 0 ≤ α := div_nonneg (hvr_nn i₀) hh_pos.le
    have hβ0 : 0 ≤ β := div_nonneg hb_pos.le hh_pos.le
    have hrot : α ^ 2 + β ^ 2 = 1 := by
      dsimp only [α, β, h]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self (by positivity)]
    have hα1 : α ≤ 1 := by nlinarith
    have hβ1 : β ≤ 1 := by nlinarith
    have hh_bound := two_coord_scale_bound hp1 (hvr_nn i₀) hb_pos.le hab
    -- Coordinate map Φ : ℓ_p^s → (Option S → 𝕂) and its inverse Ψ on active coords
    let Φ : LpSpace 𝕂 p s →ₗ[𝕂] (Option S → 𝕂) :=
      { toFun := fun x => fun
          | none => x i₀
          | some j => x j.1 / ((vr j.1 / b : ℝ) : 𝕂)
        map_add' := fun x y => by ext k; cases k <;> simp [add_div]
        map_smul' := fun c x => by ext k; cases k <;> simp [mul_div_assoc] }
    let buildOp : ℝ → ℝ → LpSpace 𝕂 p s →ₗ[𝕂] LpSpace 𝕂 p s := fun sc σ =>
      { toFun := fun x => WithLp.toLp p fun j =>
          if j = i₀ then ((sc : ℝ) : 𝕂) * weightedRotK w_tail α β σ (Φ x) none
          else if hj : j ∈ S then
            ((sc * (vr j / b) : ℝ) : 𝕂) * weightedRotK w_tail α β σ (Φ x) (some ⟨j, hj⟩)
          else x j
        map_add' := fun x y => by
          ext j; simp only [PiLp.add_apply, map_add, Pi.add_apply]
          split_ifs <;> ring
        map_smul' := fun c x => by
          ext j; simp only [PiLp.smul_apply, smul_eq_mul, map_smul, Pi.smul_apply, RingHom.id_apply]
          split_ifs <;> ring }
    have hΦ_build : ∀ (sc σ : ℝ) (x : LpSpace 𝕂 p s),
        Φ (buildOp sc σ x) = ((sc : ℝ) : 𝕂) • weightedRotK w_tail α β σ (Φ x) := by
      intro sc σ x
      ext k; cases k with
      | none => simp [Φ, buildOp]
      | some j =>
        have hne : j.1 ≠ i₀ := (Finset.mem_filter.mp j.2).2.1
        have hpos : (vr j.1 / b : ℝ) ≠ 0 := (div_pos (Finset.mem_filter.mp j.2).2.2 hb_pos).ne'
        simp only [Φ, buildOp, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, hne, ↓reduceIte, j.2, ↓reduceDIte]
        rw [RCLike.ofReal_mul, mul_assoc, mul_comm ((vr j.1 / b : ℝ) : 𝕂), ← mul_assoc,
          mul_div_cancel_right₀ _ (by exact_mod_cast hpos)]
    have hleft : ∀ x : LpSpace 𝕂 p s, buildOp h⁻¹ (-1) (buildOp h 1 x) = x := by
      intro x
      ext j
      have hcomp : weightedRotK w_tail α β (-1) (Φ (buildOp h 1 x)) = ((h : ℝ) : 𝕂) • Φ x := by
        rw [hΦ_build, map_smul, weightedRotK_comp_neg hw_sum hrot (by norm_num)]
      change (if j = i₀ then ((h⁻¹ : ℝ) : 𝕂) * weightedRotK w_tail α β (-1) (Φ (buildOp h 1 x)) none
        else if hj : j ∈ S then
          ((h⁻¹ * (vr j / b) : ℝ) : 𝕂) * weightedRotK w_tail α β (-1) (Φ (buildOp h 1 x)) (some ⟨j, hj⟩)
        else (buildOp h 1 x) j) = x j
      split_ifs with hj0 hjS
      · subst hj0
        rw [hcomp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hh_pos.ne', RCLike.ofReal_one, one_mul]
        rfl
      · rw [hcomp, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul, mul_assoc,
          mul_comm ((vr j / b : ℝ) : 𝕂), ← mul_assoc, ← mul_assoc, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hh_pos.ne', RCLike.ofReal_one, one_mul]
        have hpos : (vr j / b : ℝ) ≠ 0 := (div_pos (Finset.mem_filter.mp hjS).2.2 hb_pos).ne'
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        exact div_mul_cancel₀ _ (by exact_mod_cast hpos : ((vr j / b : ℝ) : 𝕂) ≠ 0)
      · change (if j = i₀ then _ else if hj : j ∈ S then _ else x j) = x j
        simp [hj0, hjS]
    have hright : ∀ x : LpSpace 𝕂 p s, buildOp h 1 (buildOp h⁻¹ (-1) x) = x := by
      intro x
      ext j
      have hcomp : weightedRotK w_tail α β 1 (Φ (buildOp h⁻¹ (-1) x)) = ((h⁻¹ : ℝ) : 𝕂) • Φ x := by
        rw [hΦ_build, map_smul]
        have hrot_inv : weightedRotK w_tail α β 1 (weightedRotK w_tail α β (-1) (Φ x)) = Φ x := by
          simpa using weightedRotK_comp_neg hw_sum hrot (σ := -1) (by norm_num) (Φ x)
        rw [hrot_inv]
      change (if j = i₀ then ((h : ℝ) : 𝕂) * weightedRotK w_tail α β 1 (Φ (buildOp h⁻¹ (-1) x)) none
        else if hj : j ∈ S then
          ((h * (vr j / b) : ℝ) : 𝕂) * weightedRotK w_tail α β 1 (Φ (buildOp h⁻¹ (-1) x)) (some ⟨j, hj⟩)
        else (buildOp h⁻¹ (-1) x) j) = x j
      split_ifs with hj0 hjS
      · subst hj0
        rw [hcomp, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hh_pos.ne', RCLike.ofReal_one, one_mul]
        rfl
      · rw [hcomp, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul, mul_assoc,
          mul_comm ((vr j / b : ℝ) : 𝕂), ← mul_assoc, ← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ hh_pos.ne', RCLike.ofReal_one, one_mul]
        have hpos : (vr j / b : ℝ) ≠ 0 := (div_pos (Finset.mem_filter.mp hjS).2.2 hb_pos).ne'
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        exact div_mul_cancel₀ _ (by exact_mod_cast hpos : ((vr j / b : ℝ) : 𝕂) ≠ 0)
      · change (if j = i₀ then _ else if hj : j ∈ S then _ else x j) = x j
        simp [hj0, hjS]
    have hnorm_build : ∀ (sc σ : ℝ), 0 < sc → sc ≤ (Real.sqrt 2) ^ |1 - 2 / p.toReal| →
        |σ| = 1 → ∀ x : LpSpace 𝕂 p s,
          ‖buildOp sc σ x‖ ≤ (3 * Real.sqrt 2) ^ lpExponentGap p * ‖x‖ := by
      intro sc σ hsc_pos hsc_le hσ x
      set C : ℝ := (3 * Real.sqrt 2) ^ lpExponentGap p
      have hsc3 : sc * (3 : ℝ) ^ |1 - 2 / p.toReal| ≤ C := by
        dsimp only [C]; rw [hr_eq, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg 2), mul_comm]
        exact mul_le_mul_of_nonneg_left hsc_le (by positivity)
      have hC_ge_one : 1 ≤ C := hC_ge1
      -- Compare p-th powers via active / inactive coordinate split
      have hΦ_sum : ∑ k : Option S, optWeight w_tail k * ‖Φ x k‖ ^ p.toReal =
          ‖x i₀‖ ^ p.toReal + ∑ j ∈ S, ‖x j‖ ^ p.toReal := by
        rw [Fintype.sum_option]
        simp only [optWeight, one_mul, Φ, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        rw [Finset.univ_eq_attach, ← Finset.sum_attach S (fun j => ‖x j‖ ^ p.toReal)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos : 0 < vr j.1 / b := div_pos (Finset.mem_filter.mp j.2).2.2 hb_pos
        rw [norm_div, RCLike.norm_ofReal, abs_of_pos hpos, Real.div_rpow (norm_nonneg _) hpos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hpos _).ne']
      have hact_img : ‖buildOp sc σ x i₀‖ ^ p.toReal + ∑ j ∈ S, ‖buildOp sc σ x j‖ ^ p.toReal =
          sc ^ p.toReal * ∑ k : Option S, optWeight w_tail k * ‖weightedRotK w_tail α β σ (Φ x) k‖ ^ p.toReal := by
        rw [Fintype.sum_option, mul_add]
        congr 1
        · simp only [buildOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, ↓reduceIte,
            optWeight, one_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hsc_pos,
            Real.mul_rpow hsc_pos.le (norm_nonneg _)]
        · rw [Finset.mul_sum, Finset.univ_eq_attach,
            ← Finset.sum_attach S (fun j => ‖buildOp sc σ x j‖ ^ p.toReal)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hne : j.1 ≠ i₀ := (Finset.mem_filter.mp j.2).2.1
          have hpos : 0 < vr j.1 / b := div_pos (Finset.mem_filter.mp j.2).2.2 hb_pos
          simp only [buildOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hne, ↓reduceIte,
            j.2, ↓reduceDIte, optWeight, w_tail, norm_mul, RCLike.norm_ofReal,
            abs_of_pos (mul_pos hsc_pos hpos)]
          rw [Real.mul_rpow (mul_pos hsc_pos hpos).le (norm_nonneg _),
            Real.mul_rpow hsc_pos.le hpos.le]
          ring
      have hU_le := weightedRotK_lp_sum_le hw_pos hw_sum hα0 hα1 hβ0 hβ1 hrot hσ hp1 (Φ x)
      have hact_le : ‖buildOp sc σ x i₀‖ ^ p.toReal + ∑ j ∈ S, ‖buildOp sc σ x j‖ ^ p.toReal ≤
          C ^ p.toReal * (‖x i₀‖ ^ p.toReal + ∑ j ∈ S, ‖x j‖ ^ p.toReal) := by
        rw [hact_img, ← hΦ_sum]
        calc sc ^ p.toReal * ∑ k : Option S, optWeight w_tail k * ‖weightedRotK w_tail α β σ (Φ x) k‖ ^ p.toReal
            ≤ sc ^ p.toReal * (((3 : ℝ) ^ |1 - 2 / p.toReal|) ^ p.toReal *
                ∑ k : Option S, optWeight w_tail k * ‖Φ x k‖ ^ p.toReal) :=
              mul_le_mul_of_nonneg_left hU_le (by positivity)
          _ = (sc * (3 : ℝ) ^ |1 - 2 / p.toReal|) ^ p.toReal *
                ∑ k : Option S, optWeight w_tail k * ‖Φ x k‖ ^ p.toReal := by
              rw [Real.mul_rpow hsc_pos.le (by positivity), mul_assoc]
          _ ≤ C ^ p.toReal * ∑ k : Option S, optWeight w_tail k * ‖Φ x k‖ ^ p.toReal :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by positivity) hsc3 hp_pos.le)
                (Finset.sum_nonneg fun k _ => mul_nonneg (by cases k <;> [exact zero_le_one; exact (hw_pos _).le]) (by positivity))
      let Aset : Finset (Fin s) := insert i₀ S
      have hi₀_not_S : i₀ ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hsplit_sum : ∀ y : LpSpace 𝕂 p s,
          ∑ j : Fin s, ‖y j‖ ^ p.toReal =
            (‖y i₀‖ ^ p.toReal + ∑ j ∈ S, ‖y j‖ ^ p.toReal) +
            ∑ j ∈ Finset.univ \ Aset, ‖y j‖ ^ p.toReal := by
        intro y
        rw [← Finset.sum_sdiff (Finset.subset_univ Aset), add_comm,
          Finset.sum_insert hi₀_not_S]
      have hinact_eq : ∑ j ∈ Finset.univ \ Aset, ‖buildOp sc σ x j‖ ^ p.toReal =
          ∑ j ∈ Finset.univ \ Aset, ‖x j‖ ^ p.toReal := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hnotA : j ∉ Aset := (Finset.mem_sdiff.mp hj).2
        have hj0 : j ≠ i₀ := fun h => hnotA (by rw [h]; exact Finset.mem_insert_self i₀ S)
        have hjS : j ∉ S := fun h => hnotA (Finset.mem_insert_of_mem h)
        simp [buildOp, hj0, hjS]
      have hsum_le : ∑ j : Fin s, ‖buildOp sc σ x j‖ ^ p.toReal ≤
          C ^ p.toReal * ∑ j : Fin s, ‖x j‖ ^ p.toReal := by
        rw [hsplit_sum (buildOp sc σ x), hsplit_sum x, hinact_eq, mul_add]
        have hCp1 : 1 ≤ C ^ p.toReal := Real.one_le_rpow hC_ge_one hp_pos.le
        have hinact_nn : 0 ≤ ∑ j ∈ Finset.univ \ Aset, ‖x j‖ ^ p.toReal :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith [le_mul_of_one_le_left hinact_nn hCp1]
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      calc (∑ j : Fin s, ‖buildOp sc σ x j‖ ^ p.toReal) ^ (1 / p.toReal)
          ≤ (C ^ p.toReal * ∑ j : Fin s, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum_le (by positivity)
        _ = C * (∑ j : Fin s, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
              ← Real.rpow_mul (by linarith), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    let B_lin : LpSpace 𝕂 p s ≃ₗ[𝕂] LpSpace 𝕂 p s :=
      LinearEquiv.ofLinearMap (buildOp h 1) (buildOp h⁻¹ (-1))
        (LinearMap.ext hright) (LinearMap.ext hleft)
    let B : LpSpace 𝕂 p s ≃L[𝕂] LpSpace 𝕂 p s := B_lin.toContinuousLinearEquiv
    let A : LpSpace 𝕂 p s ≃L[𝕂] LpSpace 𝕂 p s := B.trans D.toContinuousLinearEquiv
    refine ⟨A, ?_, ?_⟩
    · ext j
      have hΦe : Φ (WithLp.toLp p (Pi.single i₀ (1 : 𝕂))) = fun k =>
          match k with | none => 1 | some _ => 0 := by
        ext k; cases k with
        | none => simp [Φ]
        | some j' =>
          have hne : j'.1 ≠ i₀ := (Finset.mem_filter.mp j'.2).2.1
          simp [Φ, hne]
      have hBe : buildOp h 1 (WithLp.toLp p (Pi.single i₀ (1 : 𝕂))) =
          WithLp.toLp p (fun j => ((vr j : ℝ) : 𝕂)) := by
        ext j
        simp only [buildOp, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, hΦe,
          weightedRotK, mul_zero, Finset.sum_const_zero, mul_one, sub_zero, zero_add, add_zero]
        split_ifs with hj0 hjS
        · subst hj0
          rw [← RCLike.ofReal_mul]
          congr 1; dsimp only [α]; exact mul_div_cancel₀ a hh_pos.ne'
        · rw [← RCLike.ofReal_mul]
          congr 1; dsimp only [β]
          have : h * (vr j / b) * (1 * (b / h)) = vr j := by
            field_simp [hh_pos.ne', hb_pos.ne']
          exact this
        · have hj0_vr : vr j = 0 := by
            by_contra hne
            have hpos : 0 < vr j := lt_of_le_of_ne (hvr_nn j) (Ne.symm hne)
            exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hpos⟩)
          simp [Pi.single_eq_of_ne hj0, hj0_vr]
      change D (buildOp h 1 (WithLp.toLp p (Pi.single i₀ (1 : 𝕂)))) j = v j
      rw [hBe]
      exact hω_mul j
    · rw [max_le_iff]
      constructor
      · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
        change ‖D (buildOp h 1 x)‖ ≤ _
        rw [D.norm_map]
        exact hnorm_build h 1 hh_pos (le_trans (le_max_left _ _) hh_bound) (by norm_num) x
      · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
        change ‖buildOp h⁻¹ (-1) (D.symm x)‖ ≤ _
        calc ‖buildOp h⁻¹ (-1) (D.symm x)‖
            ≤ (3 * Real.sqrt 2) ^ lpExponentGap p * ‖D.symm x‖ :=
              hnorm_build h⁻¹ (-1) (inv_pos.mpr hh_pos) (le_trans (le_max_right _ _) hh_bound)
                (by norm_num) (D.symm x)
          _ = (3 * Real.sqrt 2) ^ lpExponentGap p * ‖x‖ := by rw [D.symm.norm_map]
  · -- Tail support is empty: `v` is supported solely at `i₀`
    have hv_zero : ∀ j : Fin s, j ≠ i₀ → vr j = 0 := by
      intro j hj
      by_contra hne
      have hpos : 0 < vr j := lt_of_le_of_ne (hvr_nn j) (Ne.symm hne)
      exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hpos⟩⟩
    have hv_i0 : vr i₀ = 1 := by
      rw [Finset.sum_eq_single i₀] at hvr_sum
      · have h1 := congrArg (· ^ (1 / p.toReal)) hvr_sum
        rw [← Real.rpow_mul (hvr_nn i₀), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.one_rpow] at h1
        exact h1
      · intro j _ hj; rw [hv_zero j hj, Real.zero_rpow hp_pos.ne']
      · intro h; exact absurd (Finset.mem_univ i₀) h
    refine ⟨D.toContinuousLinearEquiv, ?_, ?_⟩
    · ext j
      change ω j * (Pi.single i₀ (1 : 𝕂) : Fin s → 𝕂) j = v j
      by_cases hj : j = i₀
      · subst hj; have hvj_n : ‖v j‖ = 1 := hv_i0; simpa [hvj_n] using hω_mul j
      · have hvj : v j = 0 := norm_eq_zero.mp (hv_zero j hj)
        simp [Pi.single_eq_of_ne hj, hvj]
    · rw [max_le_iff]
      constructor
      · exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          rw [one_mul]; exact (D.norm_map x).le).trans hC_ge1
      · exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          rw [one_mul]; exact (D.symm.norm_map x).le).trans hC_ge1

/-- **Theorem 2 (unit-vector transport)**: for `1 ≤ p < ∞`, any two unit vectors in `ℓ_p^n`
are sent to each other by an automorphism with forward and inverse norms `≤ 18 ^ |1 - 2 / p|`
(and `1` when `p = 2`). -/
theorem lpSpace_unitVector_transport_proof : Claim.lpSpace_unitVector_transport := by
  intro 𝕂 _ p _ hptop n x y hx hy
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, norm_zero] at hx1
    norm_num at hx1
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨Ax, hAx_eq, hAx_norm⟩ := exists_coord_to_unit_transport hptop i₀ x hx1
  obtain ⟨Ay, hAy_eq, hAy_norm⟩ := exists_coord_to_unit_transport hptop i₀ y hy1
  let T : LpSpace 𝕂 p n ≃L[𝕂] LpSpace 𝕂 p n := Ax.symm.trans Ay
  have h18 : (3 * Real.sqrt 2) ^ lpExponentGap p * (3 * Real.sqrt 2) ^ lpExponentGap p =
      (18 : ℝ) ^ lpExponentGap p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  refine ⟨T, ?_, ?_⟩
  · simp only [T, ContinuousLinearEquiv.trans_apply]
    rw [← hAx_eq, Ax.symm_apply_apply, hAy_eq]
  · rw [max_le_iff]
    have hAx_inv : ‖Ax.symm.toContinuousLinearMap‖ ≤
        (3 * Real.sqrt 2) ^ lpExponentGap p := (max_le_iff.mp hAx_norm).2
    have hAx_fwd : ‖Ax.toContinuousLinearMap‖ ≤
        (3 * Real.sqrt 2) ^ lpExponentGap p := (max_le_iff.mp hAx_norm).1
    have hAy_fwd : ‖Ay.toContinuousLinearMap‖ ≤
        (3 * Real.sqrt 2) ^ lpExponentGap p := (max_le_iff.mp hAy_norm).1
    have hAy_inv : ‖Ay.symm.toContinuousLinearMap‖ ≤
        (3 * Real.sqrt 2) ^ lpExponentGap p := (max_le_iff.mp hAy_norm).2
    constructor
    · have hT_eq : T.toContinuousLinearMap = Ay.toContinuousLinearMap.comp Ax.symm.toContinuousLinearMap := by
        ext z; rfl
      calc ‖T.toContinuousLinearMap‖
          = ‖Ay.toContinuousLinearMap.comp Ax.symm.toContinuousLinearMap‖ := by rw [hT_eq]
        _ ≤ ‖Ay.toContinuousLinearMap‖ * ‖Ax.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (3 * Real.sqrt 2) ^ lpExponentGap p * (3 * Real.sqrt 2) ^ lpExponentGap p :=
            mul_le_mul hAy_fwd hAx_inv (norm_nonneg _) (by positivity)
        _ = (18 : ℝ) ^ lpExponentGap p := h18
    · have hTs_eq : T.symm.toContinuousLinearMap = Ax.toContinuousLinearMap.comp Ay.symm.toContinuousLinearMap := by
        ext z; rfl
      calc ‖T.symm.toContinuousLinearMap‖
          = ‖Ax.toContinuousLinearMap.comp Ay.symm.toContinuousLinearMap‖ := by rw [hTs_eq]
        _ ≤ ‖Ax.toContinuousLinearMap‖ * ‖Ay.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (3 * Real.sqrt 2) ^ lpExponentGap p * (3 * Real.sqrt 2) ^ lpExponentGap p :=
            mul_le_mul hAx_fwd hAy_inv (norm_nonneg _) (by positivity)
        _ = (18 : ℝ) ^ lpExponentGap p := h18

end WeightedRotation

end TruthMines.Results.FiniteDimensionalRotationStability
