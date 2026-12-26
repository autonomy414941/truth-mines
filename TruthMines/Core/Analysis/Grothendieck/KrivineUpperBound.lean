module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import TruthMines.Core.Analysis.Grothendieck.SheppardHyperplane

/-!
# Krivine's Theorem and the Classical Real Grothendieck Inequality

This module proves pointwise-limit closure `isSignRealizableKernel_of_tendsto` for sign-realizable
correlation kernels on `[-1, 1]`, combines it with Sheppard's hyperplane correlation theorem
`isSignRealizableKernel_two_div_pi_mul_arcsin` and the odd polynomial preprocessors approximating
`t ↦ sin (log (1 + √2) · t)`, and establishes **Krivine's Theorem** (1977, 1979) and the classical
**Real Grothendieck Inequality** (Grothendieck 1953; Pisier 2012, Theorem 1.1) unconditionally:

* `isSignRealizableKernel_of_tendsto`: pointwise limits on `[-1, 1]` of sign-realizable kernels
  remain sign-realizable;
* `isRealGrothendieckBound_of_linearSignRealizable`: if `t ↦ α · t` (`α > 0`) is sign-realizable,
  then `α⁻¹` is a universal real Grothendieck bound;
* `isRealGrothendieckBound_krivine` and `realGrothendieckConstant_le_krivine`:
  `realGrothendieckConstant ≤ π / (2 * Real.log (1 + √2))`;
* `realGrothendieckConstant_lt_1782214`:
  `realGrothendieckConstant < 1782214 / 1000000`;
* `isRealGrothendieckBound_realGrothendieckConstant`, `sqrt_two_le_realGrothendieckConstant`,
  `div_le_realGrothendieckConstant'`, `real_grothendieck_inequality`,
  `real_grothendieck_inequality_of_bilin_bound`, and
  `real_grothendieck_inequality_krivine_of_bilin_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Analysis.Grothendieck

open Filter Finset
open scoped Real InnerProductSpace

noncomputable section

/-! ## Pointwise Limit Closure and Linear Kernel Transfer -/

/-- Pointwise limits on `[-1, 1]` of sign-realizable correlation kernels are sign-realizable. -/
theorem isSignRealizableKernel_of_tendsto
    (Kseq : ℕ → ℝ → ℝ) (K : ℝ → ℝ)
    (hseq : ∀ N : ℕ, IsSignRealizableKernel (Kseq N))
    (htend : ∀ t : ℝ, |t| ≤ 1 → Tendsto (fun N : ℕ => Kseq N t) atTop (nhds (K t))) :
    IsSignRealizableKernel K := by
  intro m n M ι _ x y hx hy
  have hinner : ∀ i j, |inner ℝ (x i) (y j)| ≤ 1 := by
    intro i j
    calc
      |inner ℝ (x i) (y j)| ≤ ‖x i‖ * ‖y j‖ := abs_real_inner_le_norm (x i) (y j)
      _ = 1 := by rw [hx i, hy j, mul_one]
  have hsum_tend :
      Tendsto (fun N : ℕ => |∑ i : Fin m, ∑ j : Fin n, M i j * Kseq N (inner ℝ (x i) (y j))|)
        atTop
        (nhds (|∑ i : Fin m, ∑ j : Fin n, M i j * K (inner ℝ (x i) (y j))|)) := by
    refine Continuous.tendsto continuous_abs _ |>.comp ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (htend _ (hinner i j)).const_mul (M i j)
  exact le_of_tendsto' hsum_tend fun N => hseq N m n M ι x y hx hy

/-- If the linear kernel `t ↦ α * t` with `0 < α` is sign-realizable, then `α⁻¹` is a universal
real Grothendieck bound and `realGrothendieckConstant ≤ α⁻¹`. -/
theorem isRealGrothendieckBound_of_linearSignRealizable
    {α : ℝ} (hα : 0 < α) (hlin : IsSignRealizableKernel (fun t => α * t)) :
    IsRealGrothendieckBound α⁻¹ := by
  intro m n M
  refine csSup_le (vectorValues_nonempty M) ?_
  rintro r ⟨ι, hfin, x, y, hx, hy, rfl⟩
  let _ : Fintype ι := hfin
  have hraw := hlin m n M ι x y hx hy
  have hfactor :
      (∑ i : Fin m, ∑ j : Fin n, M i j * (α * inner ℝ (x i) (y j))) =
        α * ∑ i : Fin m, ∑ j : Fin n, M i j * inner ℝ (x i) (y j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfactor, abs_mul, abs_of_pos hα] at hraw
  calc
    |∑ i : Fin m, ∑ j : Fin n, M i j * inner ℝ (x i) (y j)|
        = α⁻¹ * (α * |∑ i : Fin m, ∑ j : Fin n, M i j * inner ℝ (x i) (y j)|) := by
          field_simp [ne_of_gt hα]
    _ ≤ α⁻¹ * signOpt M :=
          mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr (le_of_lt hα))

/-! ## Krivine's Constant `c = log (1 + √2)` and `sinh c = 1` -/

/-- Krivine's inverse-sinh parameter `log (1 + √2)`. -/
def krivineLogParam : ℝ :=
  Real.log (1 + √2)

theorem krivineLogParam_pos : 0 < krivineLogParam := by
  unfold krivineLogParam
  apply Real.log_pos
  have hsq : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem sinh_krivineLogParam : Real.sinh krivineLogParam = 1 := by
  unfold krivineLogParam
  have h1 : 0 < 1 + √2 := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log h1]
  have hprod : (1 + √2) * (√2 - 1) = 1 := by
    have hsq : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hinv : (1 + √2)⁻¹ = √2 - 1 := by
    apply inv_eq_of_mul_eq_one_right hprod
  rw [hinv]
  ring

theorem krivineLogParam_le_pi_div_two : krivineLogParam ≤ π / 2 := by
  unfold krivineLogParam
  have h1 : 0 < 1 + √2 := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [← Real.exp_le_exp, Real.exp_log h1]
  have hsqrt_le : √2 ≤ (3 / 2 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hexp_ge : 1 + π / 2 ≤ Real.exp (π / 2) := Real.add_one_le_exp (π / 2) |> fun h => by linarith
  have hpi_gt : (3.14 : ℝ) < π := lt_trans (by norm_num) Real.pi_gt_d20
  linarith

/-! ## Sign Realizability of Krivine's Linear Kernel `(2 * log(1 + √2) / π) * t` -/

/-- For any `c ≥ 0` with `Real.sinh c ≤ 1` and `c ≤ π / 2`, the linear correlation kernel
`t ↦ (2 * c / π) * t` is sign-realizable, obtained as the pointwise limit of Sheppard's hyperplane
kernel composed with the finite odd Taylor polynomials of `sin (c * t)`. -/
theorem isSignRealizableKernel_linear_of_sinh_le_one
    {c : ℝ} (hc0 : 0 ≤ c) (hsinh : Real.sinh c ≤ 1) (hc_pi : c ≤ π / 2) :
    IsSignRealizableKernel (fun t => (2 * c / π) * t) := by
  let deg : ∀ N : ℕ, Fin N → ℕ := fun _ k => 2 * k.1 + 1
  let coeff : ∀ N : ℕ, Fin N → ℝ :=
    fun _ k => (-1 : ℝ) ^ k.1 * c ^ (2 * k.1 + 1) / ((2 * k.1 + 1).factorial : ℝ)
  let Kseq : ℕ → ℝ → ℝ := fun N t =>
    (2 / π) * Real.arcsin (∑ k : Fin N, coeff N k * t ^ deg N k)
  have hseq : ∀ N : ℕ, IsSignRealizableKernel (Kseq N) := by
    intro N
    refine isSignRealizableKernel_comp_preprocessor
      isSignRealizableKernel_two_div_pi_mul_arcsin (deg N) (coeff N) ?_
    have habs_eq :
        (∑ k : Fin N, |coeff N k|) =
          ∑ n ∈ Finset.range N, c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      have h1 : (∑ k : Fin N, |coeff N k|) =
          ∑ n ∈ Finset.range N,
            |(-1 : ℝ) ^ n * c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)| :=
        Fin.sum_univ_eq_sum_range
          (fun n : ℕ => |(-1 : ℝ) ^ n * c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)|) N
      rw [h1]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg hc0, Nat.abs_cast]
    rw [habs_eq]
    have hsinh_has := Real.hasSum_sinh c
    have hnn : ∀ n : ℕ, 0 ≤ c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
      fun n => div_nonneg (pow_nonneg hc0 _) (Nat.cast_nonneg _)
    calc
      (∑ n ∈ Finset.range N, c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
          ≤ ∑' n : ℕ, c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
            hsinh_has.summable.sum_le_tsum (Finset.range N) (fun n _ => hnn n)
      _ = Real.sinh c := hsinh_has.tsum_eq
      _ ≤ 1 := hsinh
  refine isSignRealizableKernel_of_tendsto Kseq _ hseq ?_
  intro t ht
  have hct_abs : |c * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc
      c * |t| ≤ c * 1 := mul_le_mul_of_nonneg_left ht hc0
      _ = c := mul_one c
      _ ≤ π / 2 := hc_pi
  have hct_bounds := abs_le.mp hct_abs
  have hsin_has := (Real.hasSum_sin (c * t)).tendsto_sum_nat
  have hpoly_eq : ∀ N : ℕ,
      (∑ k : Fin N, coeff N k * t ^ deg N k) =
        ∑ n ∈ Finset.range N,
          (-1 : ℝ) ^ n * (c * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    intro N
    have h1 : (∑ k : Fin N, coeff N k * t ^ deg N k) =
        ∑ n ∈ Finset.range N,
          ((-1 : ℝ) ^ n * c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * t ^ (2 * n + 1) :=
      Fin.sum_univ_eq_sum_range
        (fun n : ℕ =>
          ((-1 : ℝ) ^ n * c ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * t ^ (2 * n + 1)) N
    rw [h1]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_pow]
    ring
  have harcsin_tend :
      Tendsto (fun N : ℕ => (2 / π) * Real.arcsin (∑ k : Fin N, coeff N k * t ^ deg N k))
        atTop (nhds ((2 / π) * Real.arcsin (Real.sin (c * t)))) := by
    simp only [hpoly_eq]
    exact (Real.continuous_arcsin.tendsto _ |>.comp hsin_has).const_mul (2 / π)
  rw [Real.arcsin_sin hct_bounds.1 hct_bounds.2] at harcsin_tend
  have htarget : (2 / π) * (c * t) = (2 * c / π) * t := by ring
  rwa [htarget] at harcsin_tend

/-- Krivine's linear correlation kernel `t ↦ (2 * log(1 + √2) / π) * t` is sign-realizable. -/
theorem isSignRealizableKernel_krivine :
    IsSignRealizableKernel (fun t => (2 * krivineLogParam / π) * t) :=
  isSignRealizableKernel_linear_of_sinh_le_one
    (le_of_lt krivineLogParam_pos)
    (le_of_eq sinh_krivineLogParam)
    krivineLogParam_le_pi_div_two

/-- **Krivine's Upper Bound (Predicate Form)**: `π / (2 * log (1 + √2))` is a universal real
Grothendieck bound. -/
theorem isRealGrothendieckBound_krivine :
    IsRealGrothendieckBound (π / (2 * krivineLogParam)) := by
  have hα : 0 < 2 * krivineLogParam / π :=
    div_pos (mul_pos (by norm_num) krivineLogParam_pos) Real.pi_pos
  have hbound := isRealGrothendieckBound_of_linearSignRealizable hα isSignRealizableKernel_krivine
  have hinv : (2 * krivineLogParam / π)⁻¹ = π / (2 * krivineLogParam) := by
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt krivineLogParam_pos]
  rwa [hinv] at hbound

/-- **Krivine's Theorem (1977, 1979)**:
`realGrothendieckConstant ≤ π / (2 * Real.log (1 + √2))`. -/
theorem realGrothendieckConstant_le_krivine :
    realGrothendieckConstant ≤ π / (2 * Real.log (1 + √2)) :=
  realGrothendieckConstant_le_of_isBound isRealGrothendieckBound_krivine

/-! ## Explicit Rational Corollary `realGrothendieckConstant < 1782214 / 1000000` -/

/-- Explicit rational lower bound `88137358 / 100000000 ≤ Real.log (1 + √2)`, proved via the
degree-11 Taylor remainder bound `Real.exp_bound` and rational comparison against `1 + √2`. -/
theorem rat_le_krivineLogParam : (88137358 / 100000000 : ℝ) ≤ Real.log (1 + √2) := by
  have h1 : 0 < 1 + √2 := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [← Real.exp_le_exp, Real.exp_log h1]
  set q : ℝ := 88137358 / 100000000
  have hq_abs : |q| ≤ 1 := by
    dsimp [q]; norm_num
  have hexp := Real.exp_bound hq_abs (n := 11) (by decide)
  set rem : ℝ := |q| ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * ((11 : ℕ) : ℝ)))
  have hupper : Real.exp q ≤ (∑ m ∈ Finset.range 11, q ^ m / (m.factorial : ℝ)) + rem := by
    have habs : Real.exp q - ∑ m ∈ Finset.range 11, q ^ m / (m.factorial : ℝ) ≤ rem :=
      (abs_le.mp hexp).2
    linarith
  have hpoly_le :
      (∑ m ∈ Finset.range 11, q ^ m / (m.factorial : ℝ)) + rem ≤
        (241421356 / 100000000 : ℝ) := by
    dsimp [q, rem]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsqrt_ge : (141421356 / 100000000 : ℝ) ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  calc
    Real.exp q ≤ (241421356 / 100000000 : ℝ) := hupper.trans hpoly_le
    _ = 1 + (141421356 / 100000000 : ℝ) := by norm_num
    _ ≤ 1 + √2 := by rw [add_comm (1 : ℝ), add_comm (1 : ℝ) √2]; exact add_le_add_left hsqrt_ge 1

/-- Unconditional rational corollary of Krivine's theorem:
`realGrothendieckConstant < 1782214 / 1000000`. -/
theorem realGrothendieckConstant_lt_1782214 :
    realGrothendieckConstant < (1782214 / 1000000 : ℝ) := by
  have hkriv := realGrothendieckConstant_le_krivine
  have hlog_ge := rat_le_krivineLogParam
  have hlog_pos : 0 < Real.log (1 + √2) := krivineLogParam_pos
  have h2log_pos : 0 < 2 * Real.log (1 + √2) := by linarith
  have hpi_lt : π < (314159266 / 100000000 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  calc
    realGrothendieckConstant
        ≤ π / (2 * Real.log (1 + √2)) := hkriv
    _ ≤ π / (2 * (88137358 / 100000000 : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by linarith)
    _ < (314159266 / 100000000 : ℝ) / (2 * (88137358 / 100000000 : ℝ)) :=
          (div_lt_div_iff_of_pos_right (by norm_num)).mpr hpi_lt
    _ < (1782214 / 1000000 : ℝ) := by norm_num

/-! ## Classical Real Grothendieck Inequality and Sharp Constant Theorems -/

/-- The set of universal real Grothendieck bounds is nonempty (witnessed by Krivine's bound). -/
theorem realGrothendieckBounds_nonempty :
    ({K : ℝ | IsRealGrothendieckBound K}).Nonempty :=
  ⟨π / (2 * krivineLogParam), isRealGrothendieckBound_krivine⟩

/-- `realGrothendieckConstant` is itself attained as the least universal real Grothendieck
bound: `vectorOpt M ≤ realGrothendieckConstant * signOpt M` for every finite real matrix `M`. -/
theorem isRealGrothendieckBound_realGrothendieckConstant :
    IsRealGrothendieckBound realGrothendieckConstant := by
  intro m n M
  rcases eq_or_lt_of_le (signOpt_nonneg M) with hS0 | hSpos
  · have hV0 : vectorOpt M ≤ 0 := by
      have h := isRealGrothendieckBound_krivine m n M
      rw [← hS0, mul_zero] at h
      exact h
    rw [← hS0, mul_zero]
    exact hV0
  · rw [← div_le_iff₀ hSpos]
    refine le_csInf realGrothendieckBounds_nonempty fun K hK => ?_
    exact (div_le_iff₀ hSpos).mpr (hK m n M)

/-- The `2 × 2` CHSH witness bounds the real Grothendieck constant from below by `√2`. -/
theorem sqrt_two_le_realGrothendieckConstant :
    Real.sqrt 2 ≤ realGrothendieckConstant :=
  sqrt_two_le_of_isRealGrothendieckBound isRealGrothendieckBound_realGrothendieckConstant

/-- Unconditional ratio form: for any finite real matrix `M` with `0 < signOpt M`,
`vectorOpt M / signOpt M ≤ realGrothendieckConstant`. -/
theorem div_le_realGrothendieckConstant' {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (hS : 0 < signOpt M) :
    vectorOpt M / signOpt M ≤ realGrothendieckConstant :=
  div_le_realGrothendieckConstant M hS le_rfl le_rfl realGrothendieckBounds_nonempty

universe u

/-- **Real Grothendieck Inequality (Grothendieck 1953)**: for any real inner product space `H`
(in any universe `u`), any finite real matrix `M : Fin m → Fin n → ℝ`, and closed-unit-ball
vectors `x : Fin m → H`, `y : Fin n → H` (`‖x i‖ ≤ 1`, `‖y j‖ ≤ 1`),
`|∑ i, ∑ j, M i j * ⟪x i, y j⟫_ℝ| ≤ realGrothendieckConstant * signOpt M`. -/
theorem real_grothendieck_inequality {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin m → H) (y : Fin n → H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)| ≤ realGrothendieckConstant * signOpt M :=
  (abs_sum_inner_le_vectorOpt_of_norm_le_one M x y hx hy).trans
    (isRealGrothendieckBound_realGrothendieckConstant m n M)

/-- **Real Grothendieck Inequality (Pisier 2012, Theorem 1.1)**: if `M : Fin m → Fin n → ℝ`
satisfies `|∑_{i,j} M_{ij} s_i t_j| ≤ C` for all scalars `|s_i|, |t_j| ≤ 1`, then for any real
inner product space `H` and vectors `x_i, y_j ∈ H` with `‖x_i‖, ‖y_j‖ ≤ 1`,
`|∑_{i,j} M_{ij} ⟪x_i, y_j⟫_ℝ| ≤ realGrothendieckConstant * C`. -/
theorem real_grothendieck_inequality_of_bilin_bound {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m n : ℕ} (M : Fin m → Fin n → ℝ) {C : ℝ}
    (hC : ∀ (s : Fin m → ℝ) (t : Fin n → ℝ),
      (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
        |∑ i, ∑ j, M i j * (s i * t j)| ≤ C)
    (x : Fin m → H) (y : Fin n → H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)| ≤ realGrothendieckConstant * C := by
  have hS : signOpt M ≤ C := by
    refine csSup_le (signValues_nonempty M) ?_
    rintro r ⟨ε, δ, hε, hδ, rfl⟩
    exact hC ε δ (fun i => le_of_eq (hε i)) (fun j => le_of_eq (hδ j))
  have hK_nn : 0 ≤ realGrothendieckConstant :=
    nonneg_of_isRealGrothendieckBound isRealGrothendieckBound_realGrothendieckConstant
  exact (real_grothendieck_inequality M x y hx hy).trans
    (mul_le_mul_of_nonneg_left hS hK_nn)

/-- **Real Grothendieck Inequality with Krivine's Explicit Constant**: under the hypotheses of
`real_grothendieck_inequality_of_bilin_bound`,
`|∑_{i,j} M_{ij} ⟪x_i, y_j⟫_ℝ| ≤ (π / (2 * Real.log (1 + √2))) * C`. -/
theorem real_grothendieck_inequality_krivine_of_bilin_bound {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m n : ℕ} (M : Fin m → Fin n → ℝ) {C : ℝ}
    (hC : ∀ (s : Fin m → ℝ) (t : Fin n → ℝ),
      (∀ i, |s i| ≤ 1) → (∀ j, |t j| ≤ 1) →
        |∑ i, ∑ j, M i j * (s i * t j)| ≤ C)
    (x : Fin m → H) (y : Fin n → H)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    |∑ i, ∑ j, M i j * inner ℝ (x i) (y j)| ≤
      (π / (2 * Real.log (1 + √2))) * C := by
  have hC_nn : 0 ≤ C := by
    have h0 := hC (fun _ => 1) (fun _ => 1) (fun _ => by simp) (fun _ => by simp)
    exact (abs_nonneg _).trans h0
  exact (real_grothendieck_inequality_of_bilin_bound M hC x y hx hy).trans
    (mul_le_mul_of_nonneg_right realGrothendieckConstant_le_krivine hC_nn)

end

end TruthMines.Core.Analysis.Grothendieck
