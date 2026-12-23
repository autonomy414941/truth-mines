module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.FanoThreefold43Manin.YFiberIntegral
import TruthMines.FanoThreefold43Manin.PolyaVinogradov

/-!
# Continuous `y`-Fiber Variation, Cramer Perturbation & 2D Gauss–Lagrange Sublattice Reduction

This module provides the shared analytic and geometric engine for Step 4 (`XZLatticeCount.lean`)
and Step 5 (`ConeAssembly.lean`):

1. **Continuous `(ξ, η, ζ, E)` `y`-fiber geometry & bounded variation in `E`**:
   Real-vector extensions `contParamYSet`, `contShavedYSet`, `contShavedYArea`, the `E`-independent
   rescaled majorant `omegaZeroSet` / `omegaZeroArea`, support vanishing lemmas, and the two-term
   monotone variation decomposition of `E ↦ contShavedYArea B H E ξ ζ / E`.
2. **Two-step Cramer syzygy & multiplicative perturbation bounds**:
   Derivative-free polynomial sandwiching of `contShavedYArea` under small perturbations of `ζ`
   (at fixed `ξ`) and of `ξ` (at fixed `ζ`) outside thin `sQuadReal` strips.
3. **2D Gauss–Lagrange basis reduction (`exists_gaussReducedBasis`)**:
   Elementary `Nat.find` energy-minimization producing a reduced basis `(u, w)` of any 2D
   determinant-`m` congruence sublattice `{ p ∈ ℤ² : (m : ℤ) ∣ F1Int v p }` (`Int.gcd v₁ v₂ = 1`)
   satisfying `F1Int u w = m`, `‖u‖_∞ ≤ √(2 m)`, `(1/2) ‖u‖_∞ ‖w‖_∞ ≤ m ≤ 2 ‖u‖_∞ ‖w‖_∞` (up to `2`),
   and `‖a u + b w‖_∞ ≥ (1/2) max(|a| ‖u‖_∞, |b| ‖w‖_∞)`.
-/

open scoped BigOperators Classical ENNReal Pointwise Topology
open MeasureTheory

@[expose] public noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ### Section 1: Continuous `y`-Fiber Area, Support Bounds & Bounded Variation in `E` -/

/-- Embedding `ℤ × ℤ → ℝ × ℝ`. -/
def intCast2 (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

@[simp] lemma intCast2_fst (p : ℤ × ℤ) : (intCast2 p).1 = (p.1 : ℝ) := rfl
@[simp] lemma intCast2_snd (p : ℤ × ℤ) : (intCast2 p).2 = (p.2 : ℝ) := rfl

lemma realNorm2_nonneg (p : ℝ × ℝ) : 0 ≤ realNorm2 p :=
  le_trans (abs_nonneg p.1) (le_max_left _ _)

lemma realNorm2_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (p : ℝ × ℝ) :
    realNorm2 (r • p) = r * realNorm2 p := by
  unfold realNorm2
  change max |r * p.1| |r * p.2| = r * max |p.1| |p.2|
  rw [abs_mul, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

lemma realNorm2_intCast2 (p : ℤ × ℤ) :
    realNorm2 (intCast2 p) = (MaxNorm2 p : ℝ) := by
  have haux : ∀ z : ℤ, |(z : ℝ)| = ((z.natAbs : ℕ) : ℝ) := by
    intro z
    rcases Int.natAbs_eq z with h | h
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      rw [Int.cast_natCast] at hr
      rw [hr, abs_of_nonneg (Nat.cast_nonneg z.natAbs)]
    · have hr := congrArg (Int.cast : ℤ → ℝ) h
      rw [Int.cast_neg, Int.cast_natCast] at hr
      rw [hr, abs_neg, abs_of_nonneg (Nat.cast_nonneg z.natAbs)]
  unfold realNorm2 intCast2 MaxNorm2
  dsimp only
  rw [haux p.1, haux p.2, Nat.cast_max]

/-- Real skew-form `F₁(ξ, η) = ξ₁ η₂ - ξ₂ η₁` for `ξ, η ∈ ℝ × ℝ`. -/
def F1RealVec (ξ η : ℝ × ℝ) : ℝ :=
  ξ.1 * η.2 - ξ.2 * η.1

/-- Real trilinear form `F₂(ξ, η, ζ) = ξ₁ η₁ ζ₂ - ξ₂ η₂ ζ₁` for `ξ, ζ, η ∈ ℝ × ℝ`. -/
def F2RealVec (ξ ζ η : ℝ × ℝ) : ℝ :=
  ξ.1 * η.1 * ζ.2 - ξ.2 * η.2 * ζ.1

/-- Real quadratic resultant `s(ζ, ξ) = ζ₂ ξ₁² - ζ₁ ξ₂²` for `ζ, ξ ∈ ℝ × ℝ`. -/
def sQuadReal (ζ ξ : ℝ × ℝ) : ℝ :=
  ζ.2 * ξ.1 ^ 2 - ζ.1 * ξ.2 ^ 2

@[simp] lemma F1RealVec_intCast2 (x : ℤ × ℤ) (η : ℝ × ℝ) :
    F1RealVec (intCast2 x) η = F1Real x η := rfl

@[simp] lemma F2RealVec_intCast2 (x z : ℤ × ℤ) (η : ℝ × ℝ) :
    F2RealVec (intCast2 x) (intCast2 z) η = F2Real x z η := rfl

lemma F1RealVec_both_intCast2 (x y : ℤ × ℤ) :
    F1RealVec (intCast2 x) (intCast2 y) = (F1Int x y : ℝ) := by
  unfold F1RealVec intCast2 F1Int
  push_cast
  ring

lemma sQuadReal_intCast2 (z x : ℤ × ℤ) :
    sQuadReal (intCast2 z) (intCast2 x) = (sQuad z x : ℝ) := by
  unfold sQuadReal intCast2 sQuad
  push_cast
  ring

lemma sQuadReal_eq_F1RealVec_sq (ζ ξ : ℝ × ℝ) :
    sQuadReal ζ ξ = F1RealVec (ξ.1 ^ 2, ξ.2 ^ 2) ζ := by
  unfold sQuadReal F1RealVec
  ring

lemma abs_F1RealVec_le (ξ η : ℝ × ℝ) :
    |F1RealVec ξ η| ≤ 2 * realNorm2 ξ * realNorm2 η := by
  have hξ_nn := realNorm2_nonneg ξ
  have hη_nn := realNorm2_nonneg η
  calc |F1RealVec ξ η|
      = |ξ.1 * η.2 + (-(ξ.2 * η.1))| := by unfold F1RealVec; ring_nf
    _ ≤ |ξ.1 * η.2| + |-(ξ.2 * η.1)| := abs_add_le _ _
    _ = |ξ.1| * |η.2| + |ξ.2| * |η.1| := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ realNorm2 ξ * realNorm2 η + realNorm2 ξ * realNorm2 η :=
        add_le_add
          (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hξ_nn)
          (mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) hξ_nn)
    _ = 2 * realNorm2 ξ * realNorm2 η := by ring

lemma abs_F2RealVec_le (ξ ζ η : ℝ × ℝ) :
    |F2RealVec ξ ζ η| ≤ 2 * realNorm2 ξ * realNorm2 ζ * realNorm2 η := by
  have hξ_nn := realNorm2_nonneg ξ
  have hζ_nn := realNorm2_nonneg ζ
  have hη_nn := realNorm2_nonneg η
  calc |F2RealVec ξ ζ η|
      = |(ξ.1 * ζ.2) * η.1 + (-((ξ.2 * ζ.1) * η.2))| := by unfold F2RealVec; ring_nf
    _ ≤ |(ξ.1 * ζ.2) * η.1| + |-((ξ.2 * ζ.1) * η.2)| := abs_add_le _ _
    _ = (|ξ.1| * |ζ.2|) * |η.1| + (|ξ.2| * |ζ.1|) * |η.2| := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ (realNorm2 ξ * realNorm2 ζ) * realNorm2 η +
          (realNorm2 ξ * realNorm2 ζ) * realNorm2 η :=
        add_le_add
          (mul_le_mul
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hξ_nn)
            (le_max_left _ _) (abs_nonneg _) (mul_nonneg hξ_nn hζ_nn))
          (mul_le_mul
            (mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _) hξ_nn)
            (le_max_right _ _) (abs_nonneg _) (mul_nonneg hξ_nn hζ_nn))
    _ = 2 * realNorm2 ξ * realNorm2 ζ * realNorm2 η := by ring

lemma abs_sQuadReal_le (ζ ξ : ℝ × ℝ) :
    |sQuadReal ζ ξ| ≤ 2 * realNorm2 ζ * (realNorm2 ξ) ^ 2 := by
  have hξ_nn := realNorm2_nonneg ξ
  have hζ_nn := realNorm2_nonneg ζ
  have h1 : |ξ.1| ^ 2 ≤ (realNorm2 ξ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h2 : |ξ.2| ^ 2 ≤ (realNorm2 ξ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  calc |sQuadReal ζ ξ|
      = |ζ.2 * ξ.1 ^ 2 + (-(ζ.1 * ξ.2 ^ 2))| := by unfold sQuadReal; ring_nf
    _ ≤ |ζ.2 * ξ.1 ^ 2| + |-(ζ.1 * ξ.2 ^ 2)| := abs_add_le _ _
    _ = |ζ.2| * |ξ.1| ^ 2 + |ζ.1| * |ξ.2| ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ realNorm2 ζ * (realNorm2 ξ) ^ 2 + realNorm2 ζ * (realNorm2 ξ) ^ 2 :=
        add_le_add
          (mul_le_mul (le_max_right _ _) h1 (sq_nonneg _) hζ_nn)
          (mul_le_mul (le_max_left _ _) h2 (sq_nonneg _) hζ_nn)
    _ = 2 * realNorm2 ζ * (realNorm2 ξ) ^ 2 := by ring

/-- Parameterized continuous shaved `y`-fiber set for arbitrary real vectors `ξ, ζ ∈ ℝ × ℝ` and
real scale parameter `E : ℝ`. -/
def contParamYSet (R_y R_f H E : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { η : ℝ × ℝ |
    R_y < realNorm2 η ∧
    R_f < |F1RealVec ξ η| ∧
    realNorm2 ξ * realNorm2 η * realNorm2 ζ *
      max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| ≤ E * H }

/-- Continuous shaved `y`-fiber set at height `B`, threshold `H`, and real scale `E`. -/
def contShavedYSet (B H E : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  contParamYSet ((K_diag B : ℝ) * realNorm2 ξ) ((K_w B : ℝ) * E) H E ξ ζ

/-- 2D Lebesgue area of `contShavedYSet B H E ξ ζ`. -/
def contShavedYArea (B H E : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  MeasureTheory.volume.real (contShavedYSet B H E ξ ζ)

lemma contParamYSet_intCast2 (R_y R_f H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    contParamYSet R_y R_f H (e : ℝ) (intCast2 x) (intCast2 z) = paramYSet R_y R_f H e x z := by
  ext η
  dsimp only [contParamYSet, paramYSet]
  simp only [realNorm2_intCast2, F1RealVec_intCast2, F2RealVec_intCast2]

lemma contShavedYSet_intCast2 (B H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    contShavedYSet B H (e : ℝ) (intCast2 x) (intCast2 z) = shavedYSet B H e x z := by
  unfold contShavedYSet shavedYSet
  rw [realNorm2_intCast2, contParamYSet_intCast2]

lemma contShavedYArea_intCast2 (B H : ℝ) (e : ℕ) (x z : ℤ × ℤ) :
    contShavedYArea B H (e : ℝ) (intCast2 x) (intCast2 z) = shavedYArea B H e x z := by
  unfold contShavedYArea shavedYArea
  rw [contShavedYSet_intCast2]

lemma contShavedYArea_nonneg (B H E : ℝ) (ξ ζ : ℝ × ℝ) :
    0 ≤ contShavedYArea B H E ξ ζ :=
  MeasureTheory.measureReal_nonneg

private lemma continuous_realNorm2_local : Continuous realNorm2 := by
  unfold realNorm2
  fun_prop

lemma measurableSet_contParamYSet (R_y R_f H E : ℝ) (ξ ζ : ℝ × ℝ) :
    MeasurableSet (contParamYSet R_y R_f H E ξ ζ) := by
  have hc_norm : Continuous realNorm2 := continuous_realNorm2_local
  have hc_f1 : Continuous (fun η : ℝ × ℝ => |F1RealVec ξ η|) := by
    unfold F1RealVec; fun_prop
  have hc_f2 : Continuous (fun η : ℝ × ℝ => |F2RealVec ξ ζ η|) := by
    unfold F2RealVec; fun_prop
  have hc_h : Continuous (fun η : ℝ × ℝ =>
      realNorm2 ξ * realNorm2 η * realNorm2 ζ *
        max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) :=
    (((continuous_const.mul hc_norm).mul continuous_const).mul
      ((hc_f1.mul continuous_const).max hc_f2))
  have heq : contParamYSet R_y R_f H E ξ ζ =
      ({η | R_y < realNorm2 η} ∩ {η | R_f < |F1RealVec ξ η|}) ∩
        {η | realNorm2 ξ * realNorm2 η * realNorm2 ζ *
          max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| ≤ E * H} := by
    ext η; simp [contParamYSet, and_assoc]
  rw [heq]
  exact ((isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => R_y) hc_norm).measurableSet.inter
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ => R_f) hc_f1).measurableSet).inter
    (isClosed_le hc_h (continuous_const : Continuous fun _ : ℝ × ℝ => E * H)).measurableSet

lemma contShavedYSet_eq_empty_of_E_le_zero {B H E : ℝ} (hE : E ≤ 0) (hH : 0 < H)
    (ξ : ℝ × ℝ) {ζ : ℝ × ℝ} (hζ : 0 < realNorm2 ζ) :
    contShavedYSet B H E ξ ζ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro η ⟨h1, h2, h3⟩
  have hξ_nn := realNorm2_nonneg ξ
  have hη_pos : 0 < realNorm2 η :=
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hξ_nn) h1
  have hrhs_le : E * H ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE hH.le
  have hf1_pos : 0 < |F1RealVec ξ η| := by
    rcases eq_or_lt_of_le hE with rfl | hE_neg
    · simpa using h2
    · have hlhs_nn :
          0 ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
            max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
        mul_nonneg (mul_nonneg (mul_nonneg hξ_nn hη_pos.le) hζ.le)
          (le_trans (abs_nonneg _) (le_max_right _ _))
      linarith [mul_neg_of_neg_of_pos hE_neg hH]
  have hξ_pos : 0 < realNorm2 ξ := by
    by_contra hle
    have h0 : realNorm2 ξ = 0 := le_antisymm (le_of_not_gt hle) hξ_nn
    have hle_f1 := abs_F1RealVec_le ξ η
    rw [h0] at hle_f1
    linarith
  have hpos : 0 < realNorm2 ξ * realNorm2 η * realNorm2 ζ *
      (|F1RealVec ξ η| * realNorm2 ζ) :=
    mul_pos (mul_pos (mul_pos hξ_pos hη_pos) hζ) (mul_pos hf1_pos hζ)
  have hle := (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (mul_nonneg (mul_nonneg hξ_nn hη_pos.le) hζ.le)).trans h3
  linarith

private lemma K_w_ge_one_xz {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_w B := by
  unfold K_w
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)

private lemma K_diag_ge_one_xz {B : ℝ} (hB : Real.exp 32 ≤ B) : 1 ≤ K_diag B := by
  unfold K_diag
  refine Nat.floor_pos.mpr ?_
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  exact one_le_pow₀ (by linarith : (1 : ℝ) ≤ Real.log B)

/-- Whenever `B ≥ exp 32`, `0 < H`, `0 < realNorm2 ξ`, `2 ≤ realNorm2 ζ`, and `H ≤ E`,
`contShavedYSet B H E ξ ζ` is empty (since `E < |F₁(ξ, η)| ≤ 2 ‖ξ‖_∞ ‖η‖_∞` while
`‖ξ‖_∞ ‖η‖_∞ ‖ζ‖_∞² |F₁(ξ, η)| ≤ E H` forces `‖ξ‖_∞ ‖η‖_∞ < H / 4`, hence `E < H / 2 < H`). -/
lemma contShavedYSet_eq_empty_of_E_ge_H {B H E : ℝ} (hB : Real.exp 32 ≤ B)
    (hH : 0 < H) (hEH : H ≤ E) {ξ ζ : ℝ × ℝ}
    (hξ : 0 < realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ) :
    contShavedYSet B H E ξ ζ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro η ⟨h1, h2, h3⟩
  have hE_pos : 0 < E := lt_of_lt_of_le hH hEH
  have hKw1 : (1 : ℝ) ≤ (K_w B : ℝ) := by exact_mod_cast K_w_ge_one_xz hB
  have hη_pos : 0 < realNorm2 η :=
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hξ.le) h1
  have hf1_gt_E : E < |F1RealVec ξ η| :=
    lt_of_le_of_lt (le_mul_of_one_le_left hE_pos.le hKw1) h2
  have hζ_pos : 0 < realNorm2 ζ := lt_of_lt_of_le (by norm_num) hζ
  have hprod_le :
      realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * E < E * H := by
    calc realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * E
        = realNorm2 ξ * realNorm2 η * realNorm2 ζ * (E * realNorm2 ζ) := by ring
      _ < realNorm2 ξ * realNorm2 η * realNorm2 ζ * (|F1RealVec ξ η| * realNorm2 ζ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hf1_gt_E hζ_pos)
            (mul_pos (mul_pos hξ hη_pos) hζ_pos)
      _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
            max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (mul_nonneg hξ.le hη_pos.le) hζ_pos.le)
      _ ≤ E * H := h3
  have h4 : (4 : ℝ) ≤ (realNorm2 ζ) ^ 2 := by nlinarith only [hζ]
  have hXH_lt : 4 * (realNorm2 ξ * realNorm2 η) * E < E * H := by
    have h4le :
        4 * (realNorm2 ξ * realNorm2 η) * E ≤
          realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * E := by
      have hXYE_pos : 0 ≤ realNorm2 ξ * realNorm2 η * E :=
        mul_nonneg (mul_nonneg hξ.le hη_pos.le) hE_pos.le
      calc 4 * (realNorm2 ξ * realNorm2 η) * E
          = 4 * (realNorm2 ξ * realNorm2 η * E) := by ring
        _ ≤ (realNorm2 ζ) ^ 2 * (realNorm2 ξ * realNorm2 η * E) :=
            mul_le_mul_of_nonneg_right h4 hXYE_pos
        _ = realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * E := by ring
    exact lt_of_le_of_lt h4le hprod_le
  have hXY_lt : 4 * (realNorm2 ξ * realNorm2 η) < H := by
    have h1' : (4 * (realNorm2 ξ * realNorm2 η)) * E < H * E := by
      linarith only [hXH_lt]
    exact lt_of_mul_lt_mul_right h1' hE_pos.le
  have hf1_le : |F1RealVec ξ η| ≤ 2 * (realNorm2 ξ * realNorm2 η) := by
    have := abs_F1RealVec_le ξ η; linarith
  have hXY_nn : 0 ≤ realNorm2 ξ * realNorm2 η := mul_nonneg hξ.le hη_pos.le
  linarith only [hf1_gt_E, hf1_le, hXY_lt, hEH, hXY_nn]

lemma contShavedYArea_eq_zero_of_E_ge_H {B H E : ℝ} (hB : Real.exp 32 ≤ B)
    (hH : 0 < H) (hEH : H ≤ E) {ξ ζ : ℝ × ℝ}
    (hξ : 0 < realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ) :
    contShavedYArea B H E ξ ζ = 0 := by
  unfold contShavedYArea
  rw [contShavedYSet_eq_empty_of_E_ge_H hB hH hEH hξ hζ]
  simp

lemma shavedYArea_eq_zero_of_gt_floor {B : ℝ} (hB : Real.exp 32 ≤ B)
    {e : ℕ} (he : Nat.floor B < e) {x z : ℤ × ℤ}
    (hx : 1 ≤ MaxNorm2 x) (hz : 2 ≤ MaxNorm2 z) :
    shavedYArea B (Nat.floor B : ℝ) e x z = 0 := by
  rw [← contShavedYArea_intCast2]
  have hB_ge1 : (1 : ℝ) ≤ B :=
    (by norm_num : (1 : ℝ) ≤ 32 + 1).trans ((Real.add_one_le_exp 32).trans hB)
  have hfl_pos : (0 : ℝ) < (Nat.floor B : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr hB_ge1
  have hξ_pos : 0 < realNorm2 (intCast2 x) := by
    rw [realNorm2_intCast2]; exact_mod_cast hx
  have hζ_ge2 : 2 ≤ realNorm2 (intCast2 z) := by
    rw [realNorm2_intCast2]; exact_mod_cast hz
  have hEH : (Nat.floor B : ℝ) ≤ (e : ℝ) := by exact_mod_cast he.le
  exact contShavedYArea_eq_zero_of_E_ge_H hB hfl_pos hEH hξ_pos hζ_ge2

/-- Whenever `B ≥ exp 32`, `0 < E`, `1 ≤ realNorm2 ξ`, `1 ≤ realNorm2 ζ`, and
`H ≤ (realNorm2 ξ)^2 * (realNorm2 ζ)^2`, `contShavedYSet B H E ξ ζ` is empty. -/
lemma contShavedYSet_eq_empty_of_sq_mul_ge_H {B H E : ℝ} (hB : Real.exp 32 ≤ B)
    (hE : 0 < E) {ξ ζ : ℝ × ℝ}
    (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ)
    (hH_le : H ≤ (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :
    contShavedYSet B H E ξ ζ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro η ⟨h1, h2, h3⟩
  have hKd1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by exact_mod_cast K_diag_ge_one_xz hB
  have hKw1 : (1 : ℝ) ≤ (K_w B : ℝ) := by exact_mod_cast K_w_ge_one_xz hB
  have hη_gt : realNorm2 ξ < realNorm2 η :=
    lt_of_le_of_lt (le_mul_of_one_le_left hξ.le hKd1) h1
  have hf1_gt : E < |F1RealVec ξ η| :=
    lt_of_le_of_lt (le_mul_of_one_le_left hE.le hKw1) h2
  have hstrict :
      E * ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) < E * H := by
    calc E * ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)
        = realNorm2 ξ * realNorm2 ξ * realNorm2 ζ * (E * realNorm2 ζ) := by ring
      _ < realNorm2 ξ * realNorm2 η * realNorm2 ζ * (|F1RealVec ξ η| * realNorm2 ζ) :=
          mul_lt_mul
            (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hη_gt hξ) hζ)
            (mul_le_mul_of_nonneg_right hf1_gt.le hζ.le)
            (mul_pos hE hζ)
            (mul_nonneg (mul_nonneg hξ.le (lt_trans hξ hη_gt).le) hζ.le)
      _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
            max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
          mul_le_mul_of_nonneg_left (le_max_left _ _)
            (mul_nonneg (mul_nonneg hξ.le (lt_trans hξ hη_gt).le) hζ.le)
      _ ≤ E * H := h3
  have hEH : E * H ≤ E * ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
    mul_le_mul_of_nonneg_left hH_le hE.le
  linarith only [hstrict, hEH]

private lemma abs_F1RealVec_smul {r : ℝ} (hr : 0 ≤ r) (ξ η : ℝ × ℝ) :
    |F1RealVec ξ (r • η)| = r * |F1RealVec ξ η| := by
  have heq : F1RealVec ξ (r • η) = r * F1RealVec ξ η := by
    unfold F1RealVec; change ξ.1 * (r * η.2) - ξ.2 * (r * η.1) = _; ring
  rw [heq, abs_mul, abs_of_nonneg hr]

private lemma abs_F2RealVec_smul {r : ℝ} (hr : 0 ≤ r) (ξ ζ η : ℝ × ℝ) :
    |F2RealVec ξ ζ (r • η)| = r * |F2RealVec ξ ζ η| := by
  have heq : F2RealVec ξ ζ (r • η) = r * F2RealVec ξ ζ η := by
    unfold F2RealVec; change ξ.1 * (r * η.1) * ζ.2 - ξ.2 * (r * η.2) * ζ.1 = _; ring
  rw [heq, abs_mul, abs_of_nonneg hr]

lemma smul_contParamYSet {r : ℝ} (hr : 0 < r)
    (R_y R_f H E : ℝ) (ξ ζ : ℝ × ℝ) :
    r • contParamYSet R_y R_f H E ξ ζ =
      contParamYSet (r * R_y) (r * R_f) (r ^ 2 * H) E ξ ζ := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  ext ω
  constructor
  · rintro ⟨η, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [realNorm2_smul_nonneg hr.le]
      exact mul_lt_mul_of_pos_left h1 hr
    · rw [abs_F1RealVec_smul hr.le]
      exact mul_lt_mul_of_pos_left h2 hr
    · rw [realNorm2_smul_nonneg hr.le, abs_F1RealVec_smul hr.le, abs_F2RealVec_smul hr.le,
          mul_assoc r, ← mul_max_of_nonneg _ _ hr.le]
      have hlhs :
          realNorm2 ξ * (r * realNorm2 η) * realNorm2 ζ *
            (r * max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) =
          r ^ 2 * (realNorm2 ξ * realNorm2 η * realNorm2 ζ *
            max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) := by ring
      have hrhs : E * (r ^ 2 * H) = r ^ 2 * (E * H) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left h3 hr2.le
  · intro ⟨h1, h2, h3⟩
    refine ⟨r⁻¹ • ω, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ hr.ne' ω⟩
    · rw [realNorm2_smul_nonneg (inv_nonneg.mpr hr.le)]
      exact (lt_inv_mul_iff₀ hr).mpr h1
    · rw [abs_F1RealVec_smul (inv_nonneg.mpr hr.le)]
      exact (lt_inv_mul_iff₀ hr).mpr h2
    · have hω : ω = r • (r⁻¹ • ω) := (smul_inv_smul₀ hr.ne' ω).symm
      rw [hω, realNorm2_smul_nonneg hr.le, abs_F1RealVec_smul hr.le,
          abs_F2RealVec_smul hr.le, mul_assoc r, ← mul_max_of_nonneg _ _ hr.le] at h3
      have hlhs :
          realNorm2 ξ * (r * realNorm2 (r⁻¹ • ω)) * realNorm2 ζ *
            (r * max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) =
          r ^ 2 * (realNorm2 ξ * realNorm2 (r⁻¹ • ω) * realNorm2 ζ *
            max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) := by ring
      have hrhs : E * (r ^ 2 * H) = r ^ 2 * (E * H) := by ring
      rw [hlhs, hrhs] at h3
      exact le_of_mul_le_mul_left h3 hr2

lemma volume_real_contParamYSet_homog {r : ℝ} (hr : 0 < r)
    (R_y R_f H E : ℝ) (ξ ζ : ℝ × ℝ) :
    MeasureTheory.volume.real (contParamYSet (r * R_y) (r * R_f) (r ^ 2 * H) E ξ ζ) =
      r ^ 2 * MeasureTheory.volume.real (contParamYSet R_y R_f H E ξ ζ) := by
  rw [← smul_contParamYSet hr, volume_real_smul_R2]

lemma volume_contParamYSet_ne_top {R_y R_f : ℝ} (hRy : 0 ≤ R_y) (hRf : 0 < R_f)
    (H E : ℝ) {ξ ζ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ) :
    volume (contParamYSet R_y R_f H E ξ ζ) ≠ ⊤ := by
  by_cases hEH : E * H ≤ 0
  · have hemp : contParamYSet R_y R_f H E ξ ζ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro η ⟨h1, h2, h3⟩
      have hη_pos : 0 < realNorm2 η := lt_of_le_of_lt hRy h1
      have hf1_pos : 0 < |F1RealVec ξ η| := lt_trans hRf h2
      have hpos : 0 < realNorm2 ξ * realNorm2 η * realNorm2 ζ *
          (|F1RealVec ξ η| * realNorm2 ζ) :=
        mul_pos (mul_pos (mul_pos hξ hη_pos) hζ) (mul_pos hf1_pos hζ)
      have hle := (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (mul_nonneg (mul_nonneg hξ.le hη_pos.le) hζ.le)).trans h3
      linarith only [hpos, hle, hEH]
    rw [hemp, measure_empty]
    exact ENNReal.zero_ne_top
  · push Not at hEH
    let R : ℝ := (E * H) / (realNorm2 ξ * (realNorm2 ζ) ^ 2 * R_f)
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hsub : contParamYSet R_y R_f H E ξ ζ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      intro η ⟨h1, h2, h3⟩
      have hη_pos : 0 < realNorm2 η := lt_of_le_of_lt hRy h1
      have hη_le : realNorm2 η ≤ R := by
        dsimp [R]
        rw [le_div_iff₀ (by positivity)]
        calc realNorm2 η * (realNorm2 ξ * (realNorm2 ζ) ^ 2 * R_f)
            = realNorm2 ξ * realNorm2 η * realNorm2 ζ * (R_f * realNorm2 ζ) := by ring
          _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ * (|F1RealVec ξ η| * realNorm2 ζ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2.le hζ.le)
                (mul_nonneg (mul_nonneg hξ.le hη_pos.le) hζ.le)
          _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
                max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
              mul_le_mul_of_nonneg_left (le_max_left _ _)
                (mul_nonneg (mul_nonneg hξ.le hη_pos.le) hζ.le)
          _ ≤ E * H := h3
      exact ⟨abs_le.mp ((le_max_left _ _).trans hη_le),
        abs_le.mp ((le_max_right _ _).trans hη_le)⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private lemma nat_log2_add_one_le_eight_log {B : ℝ} (hB : Real.exp 32 ≤ B)
    {M : ℕ} (hM : (M : ℝ) ≤ 7 * B ^ 2) :
    ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ 8 * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  rcases eq_zero_or_pos M with rfl | hM_pos
  · push_cast; simp; linarith
  · let k := Nat.log 2 M
    have hk_pow : ((2 ^ k : ℕ) : ℝ) ≤ (M : ℝ) :=
      by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have hlog2 : Real.log 2 ≥ (1 / 2 : ℝ) := by
      have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have ha : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
        have hp := Real.exp_pos (1 / 2 : ℝ)
        have hm := mul_le_mul_of_nonneg_left ha hp.le
        rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
      rw [ge_iff_le, ← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h7B : 7 * B ^ 2 ≤ B ^ 3 := by
      have hB7 : (7 : ℝ) ≤ B :=
        (by norm_num : (7 : ℝ) ≤ 32 + 1).trans ((Real.add_one_le_exp 32).trans hB)
      nlinarith only [hB7, hB_pos]
    have hlog_le : (k : ℝ) * (1 / 2 : ℝ) ≤ 3 * Real.log B := by
      calc (k : ℝ) * (1 / 2 : ℝ)
          ≤ (k : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
        _ = Real.log (((2 ^ k : ℕ) : ℝ)) := by push_cast; rw [Real.log_pow]
        _ ≤ Real.log (B ^ 3) :=
            Real.log_le_log (by positivity) (hk_pow.trans (hM.trans h7B))
        _ = 3 * Real.log B := by rw [Real.log_pow]; norm_num
    push_cast
    linarith only [hlog_le, hL]

lemma volume_real_contParamYSet_le {B R_y R_f H E : ℝ} (hB : Real.exp 32 ≤ B)
    (hE : 0 < E) {ξ ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 1 ≤ realNorm2 ζ)
    (hRy : realNorm2 ξ ≤ R_y) (hRf : E ≤ R_f)
    (hH_pos : 0 < H) (hH_hi : H ≤ 16 * B) :
    MeasureTheory.volume.real (contParamYSet R_y R_f H E ξ ζ) ≤
      (64 * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hB_ge33 : (33 : ℝ) ≤ B := (by norm_num : (33 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hξ
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hζ
  let M_H := Nat.ceil H + 1
  let K_j := Nat.log 2 M_H + 1
  have hKj_le : ((K_j : ℕ) : ℝ) ≤ 8 * Real.log B := by
    refine nat_log2_add_one_le_eight_log hB ?_
    have hceil : ((Nat.ceil H : ℕ) : ℝ) < H + 1 := Nat.ceil_lt_add_one hH_pos.le
    have hMH : (M_H : ℝ) ≤ 16 * B + 2 := by dsimp [M_H]; push_cast; linarith
    have h2 : 16 * B + 2 ≤ 7 * B ^ 2 := by nlinarith only [hB_ge33]
    exact hMH.trans h2
  let Ω := contParamYSet R_y R_f H E ξ ζ
  let S_sh (j : ℕ) : Set (ℝ × ℝ) :=
    { η ∈ Ω | E * (2 : ℝ) ^ j ≤ |F1RealVec ξ η| ∧
      |F1RealVec ξ η| ≤ E * (2 : ℝ) ^ (j + 1) }
  have hcov : Ω ⊆ ⋃ j ∈ Finset.range K_j, S_sh j := by
    intro η hη
    have h1 := hη.1
    have h2 := hη.2.1
    have h3 := hη.2.2
    have hf1_gt : E < |F1RealVec ξ η| := lt_of_le_of_lt hRf h2
    have hnorm_gt : (1 : ℝ) < realNorm2 η := lt_of_le_of_lt (hξ.trans hRy) h1
    have hf1_hi : |F1RealVec ξ η| ≤ E * H := by
      have hprod : 1 * 1 * 1 * (|F1RealVec ξ η| * 1) ≤
          X * realNorm2 η * Z * (|F1RealVec ξ η| * Z) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul hξ hnorm_gt.le zero_le_one hX_pos.le)
            hζ zero_le_one (by positivity))
          (mul_le_mul le_rfl hζ zero_le_one (by positivity))
          (by positivity) (by positivity)
      have hmax := mul_le_mul_of_nonneg_left (le_max_left (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)
        (by positivity : 0 ≤ X * realNorm2 η * Z)
      linarith [hprod.trans (hmax.trans h3)]
    let q := Nat.floor (|F1RealVec ξ η| / E)
    have hrat_ge1 : (1 : ℝ) ≤ |F1RealVec ξ η| / E := (one_le_div hE).mpr hf1_gt.le
    have hrat_hi : |F1RealVec ξ η| / E ≤ (M_H : ℝ) := by
      have h1' : |F1RealVec ξ η| / E ≤ H := (div_le_iff₀' hE).mpr hf1_hi
      have h2' : H ≤ (M_H : ℝ) := (Nat.le_ceil H).trans (by dsimp [M_H]; push_cast; linarith)
      exact h1'.trans h2'
    have hq1 : 1 ≤ q := Nat.floor_pos.mpr hrat_ge1
    have hqM : q ≤ M_H := Nat.floor_le_of_le hrat_hi
    let j := Nat.log 2 q
    have hj_lt : j < K_j := Nat.lt_succ_of_le (Nat.log_mono_right hqM)
    have hlo_j : E * (2 : ℝ) ^ j ≤ |F1RealVec ξ η| := by
      rw [← le_div_iff₀' hE]
      have h2q : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) :=
        by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : q ≠ 0))
      push_cast at h2q
      exact h2q.trans (Nat.floor_le (le_trans zero_le_one hrat_ge1))
    have hhi_j : |F1RealVec ξ η| ≤ E * (2 : ℝ) ^ (j + 1) := by
      rw [← div_le_iff₀' hE]
      have hlt1 : |F1RealVec ξ η| / E < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq2 : q + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
      have hq2_r : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hq2
      exact hlt1.le.trans hq2_r
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hη, hlo_j, hhi_j⟩
  have hsh_vol : ∀ j ∈ Finset.range K_j,
      volume (S_sh j) ≤
        ENNReal.ofReal ((8 * E * H) / (X ^ 2 * Z ^ 2)) := by
    intro j _
    let W_j : ℝ := E * (2 : ℝ) ^ (j + 1)
    let R_j : ℝ := H / (((2 : ℝ) ^ j) * X * Z ^ 2)
    have hRj_nn : 0 ≤ R_j := by dsimp [R_j]; positivity
    have hnorm_Rj : ∀ η ∈ S_sh j, realNorm2 η ≤ R_j := by
      rintro η ⟨⟨_, _, h3⟩, hlo, _⟩
      dsimp [R_j]
      rw [le_div_iff₀ (by positivity)]
      calc realNorm2 η * ((2 : ℝ) ^ j * X * Z ^ 2)
          = (1 / E) * (X * realNorm2 η * Z * ((E * (2 : ℝ) ^ j) * Z)) := by
            field_simp [hE.ne']
        _ ≤ (1 / E) * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right hlo hZ_pos.le).trans (le_max_left _ _))
                (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) hZ_pos.le))
              (by positivity)
        _ ≤ (1 / E) * (E * H) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = H := by field_simp [hE.ne']
    let Box_j : Set (ℝ × ℝ) := Set.Icc (-W_j) W_j ×ˢ Set.Icc (-R_j) R_j
    have hbox_vol : volume Box_j = ENNReal.ofReal ((8 * E * H) / (X * Z ^ 2)) := by
      have hW2_nn : 0 ≤ W_j - -W_j := by
        have : 0 ≤ W_j := by dsimp [W_j]; positivity
        linarith
      dsimp [Box_j]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul hW2_nn]
      congr 1
      dsimp [W_j, R_j]
      rw [pow_succ]
      have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h2j_ne, hX_pos.ne', hZ_pos.ne']
      ring
    rcases max_choice |ξ.1| |ξ.2| with hdom1 | hdom2
    · have hX_abs : |ξ.1| = X := hdom1.symm
      let L₁ := shearLin (-ξ.2) 1 ξ.1 0
      have hdet1 : |(-ξ.2) * 0 - 1 * ξ.1| = X := by
        rw [show (-ξ.2) * 0 - 1 * ξ.1 = -ξ.1 by ring, abs_neg, hX_abs]
      have hdet1_ne : (-ξ.2) * 0 - 1 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet1; linarith
      have hsub1 : S_sh j ⊆ L₁ ⁻¹' Box_j := by
        intro η hη
        dsimp [L₁, Box_j]
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h1_eq : 1 * η.1 + 0 * η.2 = η.1 := by ring
        rw [hf1_eq, h1_eq]
        exact ⟨abs_le.mp hη.2.2, abs_le.mp ((le_max_left _ _).trans (hnorm_Rj η hη))⟩
      calc volume (S_sh j)
          ≤ volume (L₁ ⁻¹' Box_j) := measure_mono hsub1
        _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal ((8 * E * H) / (X * Z ^ 2)) := by
            rw [volume_preimage_shearLin hdet1_ne, hdet1, hbox_vol]
        _ = ENNReal.ofReal ((8 * E * H) / (X ^ 2 * Z ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    · have hX_abs : |ξ.2| = X := hdom2.symm
      let L₂ := shearLin (-ξ.2) 0 ξ.1 1
      have hdet2 : |(-ξ.2) * 1 - 0 * ξ.1| = X := by
        rw [show (-ξ.2) * 1 - 0 * ξ.1 = -ξ.2 by ring, abs_neg, hX_abs]
      have hdet2_ne : (-ξ.2) * 1 - 0 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet2; linarith
      have hsub2 : S_sh j ⊆ L₂ ⁻¹' Box_j := by
        intro η hη
        dsimp [L₂, Box_j]
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h2_eq : 0 * η.1 + 1 * η.2 = η.2 := by ring
        rw [hf1_eq, h2_eq]
        exact ⟨abs_le.mp hη.2.2, abs_le.mp ((le_max_right _ _).trans (hnorm_Rj η hη))⟩
      calc volume (S_sh j)
          ≤ volume (L₂ ⁻¹' Box_j) := measure_mono hsub2
        _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal ((8 * E * H) / (X * Z ^ 2)) := by
            rw [volume_preimage_shearLin hdet2_ne, hdet2, hbox_vol]
        _ = ENNReal.ofReal ((8 * E * H) / (X ^ 2 * Z ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hvol_le :
      volume Ω ≤ ENNReal.ofReal ((64 * E * H * Real.log B) / (X ^ 2 * Z ^ 2)) := by
    calc volume Ω
        ≤ volume (⋃ j ∈ Finset.range K_j, S_sh j) := measure_mono hcov
      _ ≤ ∑ j ∈ Finset.range K_j, volume (S_sh j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range K_j, ENNReal.ofReal ((8 * E * H) / (X ^ 2 * Z ^ 2)) :=
          Finset.sum_le_sum hsh_vol
      _ = ENNReal.ofReal (((K_j : ℕ) : ℝ) * ((8 * E * H) / (X ^ 2 * Z ^ 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg K_j)]
      _ ≤ ENNReal.ofReal ((64 * E * H * Real.log B) / (X ^ 2 * Z ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ((K_j : ℕ) : ℝ) * ((8 * E * H) / (X ^ 2 * Z ^ 2))
              ≤ (8 * Real.log B) * ((8 * E * H) / (X ^ 2 * Z ^ 2)) :=
                mul_le_mul_of_nonneg_right hKj_le (by positivity)
            _ = (64 * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by ring
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

lemma contParamYSet_mono_H {R_y R_f H₁ H₂ E : ℝ} (hE : 0 ≤ E) (hH : H₁ ≤ H₂)
    (ξ ζ : ℝ × ℝ) :
    contParamYSet R_y R_f H₁ E ξ ζ ⊆ contParamYSet R_y R_f H₂ E ξ ζ :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left hH hE)⟩

lemma volume_real_contParamYSet_diff_le_packing {R_y R_f H₁ H₂ E : ℝ}
    (hRy : 0 ≤ R_y) (hRf : 0 < R_f) (hH₁ : 0 < H₁) (hH : H₁ < H₂)
    (hE : 0 < E) {N : ℕ} (hN : 1 ≤ N) (hpow : (H₂ / H₁) ^ N ≤ 4)
    {ξ ζ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ) :
    MeasureTheory.volume.real (contParamYSet R_y R_f H₂ E ξ ζ) -
        MeasureTheory.volume.real (contParamYSet R_y R_f H₁ E ξ ζ) ≤
      (1 / (N : ℝ)) * MeasureTheory.volume.real (contParamYSet R_y R_f (4 * H₂) E ξ ζ) := by
  let S₁ := contParamYSet R_y R_f H₁ E ξ ζ
  let S₂ := contParamYSet R_y R_f H₂ E ξ ζ
  let S_big := contParamYSet R_y R_f (4 * H₂) E ξ ζ
  let A := S₂ \ S₁
  have hS1_sub : S₁ ⊆ S₂ := contParamYSet_mono_H hE.le hH.le ξ ζ
  have hS1_meas : MeasurableSet S₁ := measurableSet_contParamYSet R_y R_f H₁ E ξ ζ
  have hS2_meas : MeasurableSet S₂ := measurableSet_contParamYSet R_y R_f H₂ E ξ ζ
  have hA_meas : MeasurableSet A := hS2_meas.diff hS1_meas
  have hS2_fin : volume S₂ ≠ ⊤ := volume_contParamYSet_ne_top hRy hRf H₂ E hξ hζ
  have hSbig_fin : volume S_big ≠ ⊤ := volume_contParamYSet_ne_top hRy hRf (4 * H₂) E hξ hζ
  have hdiff_eq : MeasureTheory.volume.real S₂ - MeasureTheory.volume.real S₁ =
      MeasureTheory.volume.real A :=
    (MeasureTheory.measureReal_sdiff hS1_sub hS1_meas hS2_fin).symm
  rw [hdiff_eq]
  let μ := Real.sqrt (H₂ / H₁)
  have hrat_gt1 : 1 < H₂ / H₁ := (one_lt_div hH₁).mpr hH
  have hμ_gt1 : 1 < μ := by
    dsimp [μ]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hrat_gt1
  have hμ_sq : μ ^ 2 = H₂ / H₁ := Real.sq_sqrt (by positivity)
  let heightFn (η : ℝ × ℝ) : ℝ :=
    realNorm2 ξ * realNorm2 η * realNorm2 ζ *
      max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|
  have hheight_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ η : ℝ × ℝ,
      heightFn (r • η) = r ^ 2 * heightFn η := by
    intro r hr η
    dsimp [heightFn]
    rw [realNorm2_smul_nonneg hr, abs_F1RealVec_smul hr, abs_F2RealVec_smul hr,
        mul_assoc r, ← mul_max_of_nonneg _ _ hr]
    ring
  have hA_bounds : ∀ η ∈ A,
      R_y < realNorm2 η ∧ R_f < |F1RealVec ξ η| ∧
        E * H₁ < heightFn η ∧ heightFn η ≤ E * H₂ := by
    intro η ⟨⟨h1, h2, h3⟩, hnot1⟩
    refine ⟨h1, h2, ?_, h3⟩
    by_contra hle
    exact hnot1 ⟨h1, h2, le_of_not_gt hle⟩
  have hsub_big : ∀ j ∈ Finset.range N, ((μ ^ j) • A) ⊆ S_big := by
    intro j hj ω hω
    rcases hω with ⟨η, hη, rfl⟩
    change (μ ^ j) • η ∈ S_big
    have hj_lt : j < N := Finset.mem_range.mp hj
    obtain ⟨h1, h2, _, h4⟩ := hA_bounds η hη
    have hμj_ge1 : 1 ≤ μ ^ j := one_le_pow₀ hμ_gt1.le
    have hμj_pos : 0 < μ ^ j := by positivity
    have hμ2j_le4 : (μ ^ j) ^ 2 ≤ 4 := by
      calc (μ ^ j) ^ 2 = (μ ^ 2) ^ j := by ring
        _ = (H₂ / H₁) ^ j := by rw [hμ_sq]
        _ ≤ (H₂ / H₁) ^ N := pow_le_pow_right₀ hrat_gt1.le hj_lt.le
        _ ≤ 4 := hpow
    refine ⟨?_, ?_, ?_⟩
    · rw [realNorm2_smul_nonneg hμj_pos.le]
      exact lt_of_lt_of_le h1 (le_mul_of_one_le_left (le_trans hRy h1.le) hμj_ge1)
    · rw [abs_F1RealVec_smul hμj_pos.le]
      exact lt_of_lt_of_le h2 (le_mul_of_one_le_left (le_trans hRf.le h2.le) hμj_ge1)
    · change heightFn ((μ ^ j) • η) ≤ E * (4 * H₂)
      rw [hheight_smul hμj_pos.le]
      calc (μ ^ j) ^ 2 * heightFn η
          ≤ 4 * (E * H₂) :=
            mul_le_mul hμ2j_le4 h4 (by linarith [(mul_pos hE hH₁)]) (by norm_num)
        _ = E * (4 * H₂) := by ring
  have hdisj_lt : ∀ {i j : ℕ} {η₁ η₂ : ℝ × ℝ},
      i < j → η₁ ∈ A → η₂ ∈ A → (μ ^ j) • η₂ = (μ ^ i) • η₁ → False := by
    intro i j η₁ η₂ hlt hη₁ hη₂ h_eq
    obtain ⟨_, _, hlo₁, hhi₁⟩ := hA_bounds η₁ hη₁
    obtain ⟨_, _, hlo₂, _⟩ := hA_bounds η₂ hη₂
    have hμi_pos : 0 < μ ^ i := by positivity
    have hμj_pos : 0 < μ ^ j := by positivity
    have h1 := congrArg heightFn h_eq
    rw [hheight_smul hμj_pos.le, hheight_smul hμi_pos.le] at h1
    have hpow_ge : μ ^ 2 ≤ (μ ^ j / μ ^ i) ^ 2 := by
      have hsub_ge1 : 1 ≤ j - i := by omega
      have hdiv : μ ^ j / μ ^ i = μ ^ (j - i) :=
        (pow_sub₀ μ (by positivity) hlt.le).symm
      rw [hdiv]
      calc μ ^ 2 = (μ ^ 1) ^ 2 := by ring
        _ ≤ (μ ^ (j - i)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hμ_gt1.le hsub_ge1) 2
    have h_contra : E * H₂ < heightFn η₁ := by
      have hμ2i_pos : 0 < (μ ^ i) ^ 2 := by positivity
      have hdiv_eq : heightFn η₁ = ((μ ^ j / μ ^ i) ^ 2) * heightFn η₂ := by
        rw [div_pow]; field_simp [hμ2i_pos.ne']; linarith only [h1]
      rw [hdiv_eq]
      calc E * H₂ = (H₂ / H₁) * (E * H₁) := by field_simp [hH₁.ne']
        _ = μ ^ 2 * (E * H₁) := by rw [hμ_sq]
        _ < ((μ ^ j / μ ^ i) ^ 2) * heightFn η₂ :=
            mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpow_ge hlo₂
              (mul_pos hE hH₁).le (lt_of_lt_of_le (sq_pos_of_pos (by positivity)) hpow_ge)
    linarith only [hhi₁, h_contra]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun j => (μ ^ j) • A) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωi hωj
    rcases hωi with ⟨η₁, hη₁, rfl⟩
    rcases hωj with ⟨η₂, hη₂, h_eq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdisj_lt hlt hη₁ hη₂ h_eq
    · exact hdisj_lt hgt hη₂ hη₁ h_eq.symm
  have hmeas_smul : ∀ j ∈ Finset.range N, MeasurableSet ((μ ^ j) • A) := by
    intro j _
    have hμj_pos : 0 < μ ^ j := by positivity
    have hpre : ((μ ^ j) • A) = ((fun p : ℝ × ℝ => (μ ^ j)⁻¹ • p) ⁻¹' A) := by
      ext ω
      simp only [Set.mem_smul_set, Set.mem_preimage]
      constructor
      · rintro ⟨η, hη, rfl⟩; rwa [inv_smul_smul₀ hμj_pos.ne']
      · intro h; exact ⟨(μ ^ j)⁻¹ • ω, h, smul_inv_smul₀ hμj_pos.ne' ω⟩
    rw [hpre]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (μ ^ j)⁻¹ • p).measurable hA_meas
  have hsum_le :
      (N : ℝ) * MeasureTheory.volume.real A ≤ MeasureTheory.volume.real S_big := by
    calc (N : ℝ) * MeasureTheory.volume.real A
        = ∑ _j ∈ Finset.range N, MeasureTheory.volume.real A := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range N, MeasureTheory.volume.real ((μ ^ j) • A) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [volume_real_smul_R2]
            have h1 : (1 : ℝ) ≤ (μ ^ j) ^ 2 := one_le_pow₀ (one_le_pow₀ hμ_gt1.le)
            exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg h1
      _ = MeasureTheory.volume.real (⋃ j ∈ Finset.range N, ((μ ^ j) • A)) := by
            exact (MeasureTheory.measureReal_biUnion_finset hdisj hmeas_smul
              (fun j hj => ne_top_of_le_ne_top hSbig_fin (measure_mono (hsub_big j hj)))).symm
      _ ≤ MeasureTheory.volume.real S_big :=
            MeasureTheory.measureReal_mono (Set.iUnion₂_subset hsub_big) hSbig_fin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos, one_mul, mul_comm]
  exact hsum_le

/-! ### Subsection 1.2: Cramer Syzygy Identities, `Ω₀` Majorant & Bounded Variation in `E` -/

lemma eta1_mul_sQuadReal (ξ ζ η : ℝ × ℝ) :
    η.1 * sQuadReal ζ ξ = ξ.1 * F2RealVec ξ ζ η + ξ.2 * ζ.1 * F1RealVec ξ η := by
  unfold sQuadReal F2RealVec F1RealVec
  ring

lemma eta2_mul_sQuadReal (ξ ζ η : ℝ × ℝ) :
    η.2 * sQuadReal ζ ξ = ξ.2 * F2RealVec ξ ζ η + ξ.1 * ζ.2 * F1RealVec ξ η := by
  unfold sQuadReal F2RealVec F1RealVec
  ring

lemma xi1_mul_F2RealVec (ξ δ η : ℝ × ℝ) :
    ξ.1 * F2RealVec ξ δ η = η.1 * sQuadReal δ ξ - ξ.2 * δ.1 * F1RealVec ξ η := by
  unfold sQuadReal F2RealVec F1RealVec
  ring

lemma xi2_mul_F2RealVec (ξ δ η : ℝ × ℝ) :
    ξ.2 * F2RealVec ξ δ η = η.2 * sQuadReal δ ξ - ξ.1 * δ.2 * F1RealVec ξ η := by
  unfold sQuadReal F2RealVec F1RealVec
  ring

/-- First Cramer syzygy norm inequality:
`realNorm2 η * |sQuadReal ζ ξ| ≤ 2 * realNorm2 ξ * max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|`. -/
lemma realNorm2_mul_abs_sQuadReal_le (ξ ζ η : ℝ × ℝ) :
    realNorm2 η * |sQuadReal ζ ξ| ≤
      2 * realNorm2 ξ * max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| := by
  have hξ_nn := realNorm2_nonneg ξ
  have hζ_nn := realNorm2_nonneg ζ
  let M := max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
  have h1 : |η.1| * |sQuadReal ζ ξ| ≤ 2 * realNorm2 ξ * M := by
    calc |η.1| * |sQuadReal ζ ξ|
        = |η.1 * sQuadReal ζ ξ| := (abs_mul _ _).symm
      _ = |ξ.1 * F2RealVec ξ ζ η + ξ.2 * ζ.1 * F1RealVec ξ η| := by
          rw [eta1_mul_sQuadReal]
      _ ≤ |ξ.1 * F2RealVec ξ ζ η| + |ξ.2 * ζ.1 * F1RealVec ξ η| := abs_add_le _ _
      _ = |ξ.1| * |F2RealVec ξ ζ η| + |ξ.2| * (|F1RealVec ξ η| * |ζ.1|) := by
          rw [abs_mul, abs_mul, abs_mul]; ring
      _ ≤ realNorm2 ξ * M + realNorm2 ξ * M :=
          add_le_add
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _) hξ_nn)
            (mul_le_mul (le_max_right _ _)
              ((mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans
                (le_max_left _ _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hξ_nn)
      _ = 2 * realNorm2 ξ * M := by ring
  have h2 : |η.2| * |sQuadReal ζ ξ| ≤ 2 * realNorm2 ξ * M := by
    calc |η.2| * |sQuadReal ζ ξ|
        = |η.2 * sQuadReal ζ ξ| := (abs_mul _ _).symm
      _ = |ξ.2 * F2RealVec ξ ζ η + ξ.1 * ζ.2 * F1RealVec ξ η| := by
          rw [eta2_mul_sQuadReal]
      _ ≤ |ξ.2 * F2RealVec ξ ζ η| + |ξ.1 * ζ.2 * F1RealVec ξ η| := abs_add_le _ _
      _ = |ξ.2| * |F2RealVec ξ ζ η| + |ξ.1| * (|F1RealVec ξ η| * |ζ.2|) := by
          rw [abs_mul, abs_mul, abs_mul]; ring
      _ ≤ realNorm2 ξ * M + realNorm2 ξ * M :=
          add_le_add
            (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) hξ_nn)
            (mul_le_mul (le_max_left _ _)
              ((mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans
                (le_max_left _ _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hξ_nn)
      _ = 2 * realNorm2 ξ * M := by ring
  unfold realNorm2
  rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
  exact max_le h1 h2

/-- Second Cramer syzygy norm inequality (for `0 < realNorm2 ξ`):
`|F2RealVec ξ δ η| ≤ (realNorm2 η * |sQuadReal δ ξ|) / realNorm2 ξ + realNorm2 δ * |F1RealVec ξ η|`. -/
lemma abs_F2RealVec_le_cramer {ξ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (δ η : ℝ × ℝ) :
    |F2RealVec ξ δ η| ≤
      (realNorm2 η * |sQuadReal δ ξ|) / realNorm2 ξ + realNorm2 δ * |F1RealVec ξ η| := by
  have hmul :
      realNorm2 ξ * |F2RealVec ξ δ η| ≤
        realNorm2 η * |sQuadReal δ ξ| + realNorm2 ξ * realNorm2 δ * |F1RealVec ξ η| := by
    rcases max_choice |ξ.1| |ξ.2| with h1 | h2
    · have hX : realNorm2 ξ = |ξ.1| := h1
      rw [hX]
      calc |ξ.1| * |F2RealVec ξ δ η|
          = |ξ.1 * F2RealVec ξ δ η| := (abs_mul _ _).symm
        _ = |η.1 * sQuadReal δ ξ - ξ.2 * δ.1 * F1RealVec ξ η| := by rw [xi1_mul_F2RealVec]
        _ ≤ |η.1 * sQuadReal δ ξ| + |ξ.2 * δ.1 * F1RealVec ξ η| := abs_sub _ _
        _ = |η.1| * |sQuadReal δ ξ| + |ξ.2| * |δ.1| * |F1RealVec ξ η| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ realNorm2 η * |sQuadReal δ ξ| + |ξ.1| * realNorm2 δ * |F1RealVec ξ η| := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) ?_
            have hξ2 : |ξ.2| ≤ |ξ.1| := by rw [← hX]; exact le_max_right _ _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hξ2 (le_max_left _ _) (abs_nonneg _) (abs_nonneg _))
              (abs_nonneg _)
    · have hX : realNorm2 ξ = |ξ.2| := h2
      rw [hX]
      calc |ξ.2| * |F2RealVec ξ δ η|
          = |ξ.2 * F2RealVec ξ δ η| := (abs_mul _ _).symm
        _ = |η.2 * sQuadReal δ ξ - ξ.1 * δ.2 * F1RealVec ξ η| := by rw [xi2_mul_F2RealVec]
        _ ≤ |η.2 * sQuadReal δ ξ| + |ξ.1 * δ.2 * F1RealVec ξ η| := abs_sub _ _
        _ = |η.2| * |sQuadReal δ ξ| + |ξ.1| * |δ.2| * |F1RealVec ξ η| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ realNorm2 η * |sQuadReal δ ξ| + |ξ.2| * realNorm2 δ * |F1RealVec ξ η| := by
            refine add_le_add
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) ?_
            have hξ1 : |ξ.1| ≤ |ξ.2| := by rw [← hX]; exact le_max_left _ _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hξ1 (le_max_right _ _) (abs_nonneg _) (abs_nonneg _))
              (abs_nonneg _)
  have hdiv := (le_div_iff₀' hξ).mpr hmul
  calc |F2RealVec ξ δ η|
      ≤ (realNorm2 η * |sQuadReal δ ξ| + realNorm2 ξ * realNorm2 δ * |F1RealVec ξ η|) /
          realNorm2 ξ := hdiv
    _ = (realNorm2 η * |sQuadReal δ ξ|) / realNorm2 ξ + realNorm2 δ * |F1RealVec ξ η| := by
        field_simp [hξ.ne']

/-- `E`-independent rescaled height majorant region `Ω₀(H, ξ, ζ) ⊆ ℝ × ℝ`:
under `η = √E • η̃`, `contShavedYSet B H E ξ ζ` maps onto
`omegaZeroSet H ξ ζ ∩ incShavedYFilter B E ξ ∩ decShavedYFilter B E ξ`. -/
def omegaZeroSet (H : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { η : ℝ × ℝ |
    realNorm2 ξ * realNorm2 η * realNorm2 ζ *
      max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| ≤ H }

/-- 2D Lebesgue area of `omegaZeroSet H ξ ζ`. -/
def omegaZeroArea (H : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  MeasureTheory.volume.real (omegaZeroSet H ξ ζ)

lemma measurableSet_omegaZeroSet (H : ℝ) (ξ ζ : ℝ × ℝ) :
    MeasurableSet (omegaZeroSet H ξ ζ) := by
  have hc_norm : Continuous realNorm2 := continuous_realNorm2_local
  have hc_f1 : Continuous (fun η : ℝ × ℝ => |F1RealVec ξ η|) := by
    unfold F1RealVec; fun_prop
  have hc_f2 : Continuous (fun η : ℝ × ℝ => |F2RealVec ξ ζ η|) := by
    unfold F2RealVec; fun_prop
  have hc_h : Continuous (fun η : ℝ × ℝ =>
      realNorm2 ξ * realNorm2 η * realNorm2 ζ *
        max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) :=
    (((continuous_const.mul hc_norm).mul continuous_const).mul
      ((hc_f1.mul continuous_const).max hc_f2))
  exact isClosed_le hc_h continuous_const |>.measurableSet

/-- Whenever `0 < realNorm2 ζ` and `sQuadReal ζ ξ ≠ 0`, `omegaZeroSet H ξ ζ` is bounded and
therefore has finite 2D Lebesgue measure (`volume (omegaZeroSet H ξ ζ) ≠ ⊤`). -/
lemma volume_omegaZeroSet_ne_top (H : ℝ) {ξ ζ : ℝ × ℝ}
    (hζ : 0 < realNorm2 ζ) (hs : sQuadReal ζ ξ ≠ 0) :
    volume (omegaZeroSet H ξ ζ) ≠ ⊤ := by
  have hs_pos : 0 < |sQuadReal ζ ξ| := abs_pos.mpr hs
  let R : ℝ := Real.sqrt ((2 * max H 0) / (realNorm2 ζ * |sQuadReal ζ ξ|))
  have hsub : omegaZeroSet H ξ ζ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    intro η hη
    change realNorm2 ξ * realNorm2 η * realNorm2 ζ *
      max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| ≤ H at hη
    have hη_nn := realNorm2_nonneg η
    have hcram := realNorm2_mul_abs_sQuadReal_le ξ ζ η
    have hsq :
        (realNorm2 η) ^ 2 * (realNorm2 ζ * |sQuadReal ζ ξ|) ≤ 2 * max H 0 := by
      calc (realNorm2 η) ^ 2 * (realNorm2 ζ * |sQuadReal ζ ξ|)
          = (realNorm2 η * realNorm2 ζ) * (realNorm2 η * |sQuadReal ζ ξ|) := by ring
        _ ≤ (realNorm2 η * realNorm2 ζ) *
              (2 * realNorm2 ξ * max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) :=
            mul_le_mul_of_nonneg_left hcram (mul_nonneg hη_nn hζ.le)
        _ = 2 * (realNorm2 ξ * realNorm2 η * realNorm2 ζ *
              max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) := by ring
        _ ≤ 2 * H := mul_le_mul_of_nonneg_left hη (by norm_num)
        _ ≤ 2 * max H 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hsq_div : (realNorm2 η) ^ 2 ≤ R ^ 2 := by
      dsimp [R]
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ (mul_pos hζ hs_pos)]
      exact hsq
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hη_le : realNorm2 η ≤ R := by
      nlinarith only [hsq_div, hη_nn, hR_nn]
    exact ⟨abs_le.mp ((le_max_left _ _).trans hη_le),
      abs_le.mp ((le_max_right _ _).trans hη_le)⟩
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Monotone increasing rescaled shaving filter `K_diag B * ‖ξ‖_∞ / √E < ‖η̃‖_∞`. -/
def incShavedYSet (B H E : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaZeroSet H ξ ζ ∩
    { η : ℝ × ℝ | ((K_diag B : ℝ) * realNorm2 ξ) / Real.sqrt E < realNorm2 η }

/-- Monotone decreasing rescaled shaving filter `K_w B * √E < |F₁(ξ, η̃)|`. -/
def decShavedYSet (B H E : ℝ) (ξ ζ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  omegaZeroSet H ξ ζ ∩
    { η : ℝ × ℝ | (K_w B : ℝ) * Real.sqrt E < |F1RealVec ξ η| }

/-- Monotone increasing component `g_inc(E)` of the variation decomposition of `normShavedYArea`. -/
def incShavedYArea (B H E : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  MeasureTheory.volume.real (incShavedYSet B H E ξ ζ)

/-- Monotone decreasing component `g_dec(E)` of the variation decomposition of `normShavedYArea`. -/
def decShavedYArea (B H E : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  MeasureTheory.volume.real (decShavedYSet B H E ξ ζ)

/-- Normalized continuous `y`-area `f(E) = contShavedYArea B H E ξ ζ / E` for `E > 0` (`0` for `E ≤ 0`). -/
def normShavedYArea (B H E : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  if 0 < E then contShavedYArea B H E ξ ζ / E else 0

private lemma measurableSet_incShavedYSet (B H E : ℝ) (ξ ζ : ℝ × ℝ) :
    MeasurableSet (incShavedYSet B H E ξ ζ) :=
  (measurableSet_omegaZeroSet H ξ ζ).inter
    (isOpen_lt continuous_const continuous_realNorm2_local).measurableSet

private lemma measurableSet_decShavedYSet (B H E : ℝ) (ξ ζ : ℝ × ℝ) :
    MeasurableSet (decShavedYSet B H E ξ ζ) :=
  (measurableSet_omegaZeroSet H ξ ζ).inter
    (isOpen_lt continuous_const (by unfold F1RealVec; fun_prop)).measurableSet

lemma normShavedYArea_eq_volume_real_inter {B H E : ℝ} (hE : 0 < E) (ξ ζ : ℝ × ℝ) :
    normShavedYArea B H E ξ ζ =
      MeasureTheory.volume.real (incShavedYSet B H E ξ ζ ∩ decShavedYSet B H E ξ ζ) := by
  unfold normShavedYArea contShavedYArea
  simp only [hE, ↓reduceIte]
  let r := Real.sqrt E
  have hr : 0 < r := Real.sqrt_pos.mpr hE
  have hr2 : r ^ 2 = E := Real.sq_sqrt hE.le
  let T := incShavedYSet B H E ξ ζ ∩ decShavedYSet B H E ξ ζ
  have hsmul : r • T = contShavedYSet B H E ξ ζ := by
    ext ω
    constructor
    · rintro ⟨η, ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [realNorm2_smul_nonneg hr.le]
        have hlt := mul_lt_mul_of_pos_left h1 hr
        rwa [mul_div_cancel₀ _ hr.ne'] at hlt
      · rw [abs_F1RealVec_smul hr.le]
        have hlt := mul_lt_mul_of_pos_left h2 hr
        have heq : r * ((K_w B : ℝ) * r) = (K_w B : ℝ) * E := by
          calc r * ((K_w B : ℝ) * r) = (K_w B : ℝ) * r ^ 2 := by ring
            _ = (K_w B : ℝ) * E := by rw [hr2]
        rwa [heq] at hlt
      · change realNorm2 ξ * realNorm2 (r • η) * realNorm2 ζ *
          max (|F1RealVec ξ (r • η)| * realNorm2 ζ) |F2RealVec ξ ζ (r • η)| ≤ E * H
        rw [realNorm2_smul_nonneg hr.le, abs_F1RealVec_smul hr.le, abs_F2RealVec_smul hr.le,
            mul_assoc r, ← mul_max_of_nonneg _ _ hr.le]
        have hlhs :
            realNorm2 ξ * (r * realNorm2 η) * realNorm2 ζ *
              (r * max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) =
            E * (realNorm2 ξ * realNorm2 η * realNorm2 ζ *
              max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η|) := by
          rw [← hr2]; ring
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left h0 hE.le
    · intro ⟨h1, h2, h3⟩
      refine ⟨r⁻¹ • ω, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, smul_inv_smul₀ hr.ne' ω⟩
      · change realNorm2 ξ * realNorm2 (r⁻¹ • ω) * realNorm2 ζ *
          max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)| ≤ H
        have hω : ω = r • (r⁻¹ • ω) := (smul_inv_smul₀ hr.ne' ω).symm
        rw [hω, realNorm2_smul_nonneg hr.le, abs_F1RealVec_smul hr.le,
            abs_F2RealVec_smul hr.le, mul_assoc r, ← mul_max_of_nonneg _ _ hr.le] at h3
        have hlhs :
            realNorm2 ξ * (r * realNorm2 (r⁻¹ • ω)) * realNorm2 ζ *
              (r * max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) =
            E * (realNorm2 ξ * realNorm2 (r⁻¹ • ω) * realNorm2 ζ *
              max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) := by
          rw [← hr2]; ring
        rw [hlhs] at h3
        exact le_of_mul_le_mul_left h3 hE
      · change ((K_diag B : ℝ) * realNorm2 ξ) / r < realNorm2 (r⁻¹ • ω)
        rw [realNorm2_smul_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
        exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hr)
      · change realNorm2 ξ * realNorm2 (r⁻¹ • ω) * realNorm2 ζ *
          max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)| ≤ H
        have hω : ω = r • (r⁻¹ • ω) := (smul_inv_smul₀ hr.ne' ω).symm
        rw [hω, realNorm2_smul_nonneg hr.le, abs_F1RealVec_smul hr.le,
            abs_F2RealVec_smul hr.le, mul_assoc r, ← mul_max_of_nonneg _ _ hr.le] at h3
        have hlhs :
            realNorm2 ξ * (r * realNorm2 (r⁻¹ • ω)) * realNorm2 ζ *
              (r * max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) =
            E * (realNorm2 ξ * realNorm2 (r⁻¹ • ω) * realNorm2 ζ *
              max (|F1RealVec ξ (r⁻¹ • ω)| * realNorm2 ζ) |F2RealVec ξ ζ (r⁻¹ • ω)|) := by
          rw [← hr2]; ring
        rw [hlhs] at h3
        exact le_of_mul_le_mul_left h3 hE
      · change (K_w B : ℝ) * r < |F1RealVec ξ (r⁻¹ • ω)|
        rw [abs_F1RealVec_smul (inv_nonneg.mpr hr.le)]
        have hlt := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hr)
        have heq : r⁻¹ * ((K_w B : ℝ) * E) = (K_w B : ℝ) * r := by
          rw [← hr2]; field_simp [hr.ne']
        rwa [heq] at hlt
  rw [← hsmul, volume_real_smul_R2, hr2, mul_div_cancel_left₀ _ hE.ne']

lemma normShavedYArea_nonneg (B H E : ℝ) (ξ ζ : ℝ × ℝ) :
    0 ≤ normShavedYArea B H E ξ ζ := by
  unfold normShavedYArea
  split_ifs with hE
  · exact div_nonneg (contShavedYArea_nonneg B H E ξ ζ) hE.le
  · exact le_rfl

lemma normShavedYArea_le_omegaZeroArea (B H E : ℝ) (ξ ζ : ℝ × ℝ)
    (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    normShavedYArea B H E ξ ζ ≤ omegaZeroArea H ξ ζ := by
  by_cases hE : 0 < E
  · rw [normShavedYArea_eq_volume_real_inter hE]
    exact MeasureTheory.measureReal_mono
      (Set.inter_subset_left.trans Set.inter_subset_left) hfin
  · unfold normShavedYArea
    simp only [hE, ↓reduceIte]
    exact MeasureTheory.measureReal_nonneg

lemma incShavedYSet_mono {B H E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE : E₁ ≤ E₂) (ξ ζ : ℝ × ℝ) :
    incShavedYSet B H E₁ ξ ζ ⊆ incShavedYSet B H E₂ ξ ζ := by
  intro η ⟨h0, h1⟩
  have h1' : ((K_diag B : ℝ) * realNorm2 ξ) / Real.sqrt E₁ < realNorm2 η := h1
  refine ⟨h0, ?_⟩
  change ((K_diag B : ℝ) * realNorm2 ξ) / Real.sqrt E₂ < realNorm2 η
  exact lt_of_le_of_lt
    (div_le_div_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (realNorm2_nonneg ξ))
      (Real.sqrt_pos.mpr hE₁)
      (Real.sqrt_le_sqrt hE)) h1'

lemma decShavedYSet_anti {B H E₁ E₂ : ℝ} (hE : E₁ ≤ E₂) (ξ ζ : ℝ × ℝ) :
    decShavedYSet B H E₂ ξ ζ ⊆ decShavedYSet B H E₁ ξ ζ := by
  intro η ⟨h0, h2⟩
  have h2' : (K_w B : ℝ) * Real.sqrt E₂ < |F1RealVec ξ η| := h2
  refine ⟨h0, ?_⟩
  change (K_w B : ℝ) * Real.sqrt E₁ < |F1RealVec ξ η|
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Nat.cast_nonneg _)) h2'

lemma incShavedYArea_mono {B H E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE : E₁ ≤ E₂)
    (ξ ζ : ℝ × ℝ) (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    incShavedYArea B H E₁ ξ ζ ≤ incShavedYArea B H E₂ ξ ζ :=
  MeasureTheory.measureReal_mono (incShavedYSet_mono hE₁ hE ξ ζ)
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left))

lemma decShavedYArea_anti {B H E₁ E₂ : ℝ} (hE : E₁ ≤ E₂)
    (ξ ζ : ℝ × ℝ) (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    decShavedYArea B H E₂ ξ ζ ≤ decShavedYArea B H E₁ ξ ζ :=
  MeasureTheory.measureReal_mono (decShavedYSet_anti hE ξ ζ)
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left))

lemma incShavedYArea_le_omegaZeroArea (B H E : ℝ) (ξ ζ : ℝ × ℝ)
    (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    incShavedYArea B H E ξ ζ ≤ omegaZeroArea H ξ ζ :=
  MeasureTheory.measureReal_mono Set.inter_subset_left hfin

lemma decShavedYArea_le_omegaZeroArea (B H E : ℝ) (ξ ζ : ℝ × ℝ)
    (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    decShavedYArea B H E ξ ζ ≤ omegaZeroArea H ξ ζ :=
  MeasureTheory.measureReal_mono Set.inter_subset_left hfin

/-- **Two-Term Monotone Variation Bound for `E ↦ contShavedYArea B H E ξ ζ / E`**:
For `0 < E₁ ≤ E₂` with `volume (omegaZeroSet H ξ ζ) ≠ ⊤`,
`|normShavedYArea B H E₂ ξ ζ - normShavedYArea B H E₁ ξ ζ| ≤
  (incShavedYArea B H E₂ ξ ζ - incShavedYArea B H E₁ ξ ζ) +
  (decShavedYArea B H E₁ ξ ζ - decShavedYArea B H E₂ ξ ζ)`. -/
theorem abs_normShavedYArea_sub_le {B H E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hE : E₁ ≤ E₂)
    (ξ ζ : ℝ × ℝ) (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    |normShavedYArea B H E₂ ξ ζ - normShavedYArea B H E₁ ξ ζ| ≤
      (incShavedYArea B H E₂ ξ ζ - incShavedYArea B H E₁ ξ ζ) +
        (decShavedYArea B H E₁ ξ ζ - decShavedYArea B H E₂ ξ ζ) := by
  have hE₂ : 0 < E₂ := lt_of_lt_of_le hE₁ hE
  rw [normShavedYArea_eq_volume_real_inter hE₁, normShavedYArea_eq_volume_real_inter hE₂]
  let U₁ := incShavedYSet B H E₁ ξ ζ
  let U₂ := incShavedYSet B H E₂ ξ ζ
  let V₁ := decShavedYSet B H E₁ ξ ζ
  let V₂ := decShavedYSet B H E₂ ξ ζ
  have hU_sub : U₁ ⊆ U₂ := incShavedYSet_mono hE₁ hE ξ ζ
  have hV_sub : V₂ ⊆ V₁ := decShavedYSet_anti hE ξ ζ
  have hU1_m : MeasurableSet U₁ := measurableSet_incShavedYSet B H E₁ ξ ζ
  have hU2_m : MeasurableSet U₂ := measurableSet_incShavedYSet B H E₂ ξ ζ
  have hV1_m : MeasurableSet V₁ := measurableSet_decShavedYSet B H E₁ ξ ζ
  have hV2_m : MeasurableSet V₂ := measurableSet_decShavedYSet B H E₂ ξ ζ
  have hU2_fin : volume U₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hV1_fin : volume V₁ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hUV1_fin : volume (U₁ ∩ V₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hV1_fin (measure_mono Set.inter_subset_right)
  have hUV2_fin : volume (U₂ ∩ V₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hU2_fin (measure_mono Set.inter_subset_left)
  have hinc_nn : 0 ≤ incShavedYArea B H E₂ ξ ζ - incShavedYArea B H E₁ ξ ζ :=
    sub_nonneg.mpr (incShavedYArea_mono hE₁ hE ξ ζ hfin)
  have hdec_nn : 0 ≤ decShavedYArea B H E₁ ξ ζ - decShavedYArea B H E₂ ξ ζ :=
    sub_nonneg.mpr (decShavedYArea_anti hE ξ ζ hfin)
  have h1 :
      MeasureTheory.volume.real (U₂ ∩ V₂) - MeasureTheory.volume.real (U₁ ∩ V₁) ≤
        incShavedYArea B H E₂ ξ ζ - incShavedYArea B H E₁ ξ ζ := by
    have hcov : U₂ ∩ V₂ ⊆ (U₁ ∩ V₁) ∪ (U₂ \ U₁) := by
      intro η ⟨hu2, hv2⟩
      by_cases hu1 : η ∈ U₁
      · exact Or.inl ⟨hu1, hV_sub hv2⟩
      · exact Or.inr ⟨hu2, hu1⟩
    have hUdiff_fin : volume (U₂ \ U₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hU2_fin (measure_mono Set.sdiff_subset)
    have hfin_u1 : volume ((U₁ ∩ V₁) ∪ (U₂ \ U₁)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hUV1_fin, hUdiff_fin⟩) (measure_union_le _ _)
    have hle_u :
        MeasureTheory.volume.real (U₂ ∩ V₂) ≤
          MeasureTheory.volume.real (U₁ ∩ V₁) + MeasureTheory.volume.real (U₂ \ U₁) :=
      (MeasureTheory.measureReal_mono hcov hfin_u1).trans (MeasureTheory.measureReal_union_le _ _)
    have hsdiff : MeasureTheory.volume.real (U₂ \ U₁) =
        incShavedYArea B H E₂ ξ ζ - incShavedYArea B H E₁ ξ ζ :=
      MeasureTheory.measureReal_sdiff hU_sub hU1_m hU2_fin
    linarith only [hle_u, hsdiff]
  have h2 :
      MeasureTheory.volume.real (U₁ ∩ V₁) - MeasureTheory.volume.real (U₂ ∩ V₂) ≤
        decShavedYArea B H E₁ ξ ζ - decShavedYArea B H E₂ ξ ζ := by
    have hcov : U₁ ∩ V₁ ⊆ (U₂ ∩ V₂) ∪ (V₁ \ V₂) := by
      intro η ⟨hu1, hv1⟩
      by_cases hv2 : η ∈ V₂
      · exact Or.inl ⟨hU_sub hu1, hv2⟩
      · exact Or.inr ⟨hv1, hv2⟩
    have hVdiff_fin : volume (V₁ \ V₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hV1_fin (measure_mono Set.sdiff_subset)
    have hfin_u : volume ((U₂ ∩ V₂) ∪ (V₁ \ V₂)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hUV2_fin, hVdiff_fin⟩) (measure_union_le _ _)
    have hle_v :
        MeasureTheory.volume.real (U₁ ∩ V₁) ≤
          MeasureTheory.volume.real (U₂ ∩ V₂) + MeasureTheory.volume.real (V₁ \ V₂) :=
      (MeasureTheory.measureReal_mono hcov hfin_u).trans (MeasureTheory.measureReal_union_le _ _)
    have hsdiff : MeasureTheory.volume.real (V₁ \ V₂) =
        decShavedYArea B H E₁ ξ ζ - decShavedYArea B H E₂ ξ ζ :=
      MeasureTheory.measureReal_sdiff hV_sub hV2_m hV1_fin
    linarith only [hle_v, hsdiff]
  rw [abs_le]
  exact ⟨by linarith only [h2, hinc_nn], by linarith only [h1, hdec_nn]⟩

/-- Continuous torsor scale `E`-integral at fixed real `(ξ, ζ)`. -/
def yScaleIntegral (B : ℝ) (ξ ζ : ℝ × ℝ) : ℝ :=
  ∫ E in Set.Icc (1 : ℝ) |sQuadReal ζ ξ|,
    contShavedYArea B (Nat.floor B : ℝ) E ξ ζ / E ^ 2

/-- Shaved continuous `(ξ, ζ)` half-plane domain (`ξ₂ > 0`, `ζ₂ > 0`,
`X_cut B < ‖ξ‖_∞ ≤ ⌊B⌋₊`, `Z_cut B < ‖ζ‖_∞ ≤ ⌊B⌋₊`). -/
def shavedXZDomain (B : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  { p | 0 < p.1.2 ∧ 0 < p.2.2 ∧
    (X_cut B : ℝ) < realNorm2 p.1 ∧ realNorm2 p.1 ≤ (Nat.floor B : ℝ) ∧
    (Z_cut B : ℝ) < realNorm2 p.2 ∧ realNorm2 p.2 ≤ (Nat.floor B : ℝ) }

/-- Global shaved continuous cone integral whose product with `eulerProductAdic` matches
`#(openTriplesFinset B)` up to `O(B (log B)² (log log B)²)`. -/
def shavedConeIntegral (B : ℝ) : ℝ :=
  ∫ p in shavedXZDomain B, yScaleIntegral B p.1 p.2


/-! ### Section 2: Derivative-Free Multiplicative Perturbation Bounds for `contShavedYArea` -/

/-- 2D Lebesgue area bound for a thin `|F₁(ξ, η)| ∈ [c₁, c₂]` annulus subject to
`‖ξ‖_∞ ‖η‖_∞ ‖ζ‖_∞² |F₁(ξ, η)| ≤ M_H`:
the area is at most `4 (c₂ - c₁) M_H / (c₁ ‖ξ‖_∞² ‖ζ‖_∞²)` with **zero** `log B` factor. -/
lemma volume_real_F1_annulus_le {c₁ c₂ M_H : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hM : 0 < M_H)
    {ξ ζ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ) :
    MeasureTheory.volume.real
        { η : ℝ × ℝ |
          c₁ ≤ |F1RealVec ξ η| ∧ |F1RealVec ξ η| ≤ c₂ ∧
          realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * |F1RealVec ξ η| ≤ M_H } ≤
      (4 * (c₂ - c₁) * M_H) / (c₁ * (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let R : ℝ := M_H / (X * Z ^ 2 * c₁)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let S := { η : ℝ × ℝ |
    c₁ ≤ |F1RealVec ξ η| ∧ |F1RealVec ξ η| ≤ c₂ ∧
    X * realNorm2 η * Z ^ 2 * |F1RealVec ξ η| ≤ M_H }
  have hnorm_R : ∀ η ∈ S, realNorm2 η ≤ R := by
    rintro η ⟨hlo, _, h3⟩
    dsimp [R]
    rw [le_div_iff₀ (by positivity)]
    calc realNorm2 η * (X * Z ^ 2 * c₁)
        = X * realNorm2 η * Z ^ 2 * c₁ := by ring
      _ ≤ X * realNorm2 η * Z ^ 2 * |F1RealVec ξ η| :=
          mul_le_mul_of_nonneg_left hlo
            (mul_nonneg (mul_nonneg hξ.le (realNorm2_nonneg η)) (sq_nonneg Z))
      _ ≤ M_H := h3
  let B_pos : Set (ℝ × ℝ) := Set.Icc c₁ c₂ ×ˢ Set.Icc (-R) R
  let B_neg : Set (ℝ × ℝ) := Set.Icc (-c₂) (-c₁) ×ˢ Set.Icc (-R) R
  have hvol_B :
      volume (B_pos ∪ B_neg) ≤ ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) := by
    have hdiff_nn : 0 ≤ c₂ - c₁ := sub_nonneg.mpr hc
    have hdiff_neg_nn : 0 ≤ -c₁ - -c₂ := by linarith
    have h1 : volume B_pos = ENNReal.ofReal ((2 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) := by
      dsimp [B_pos]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul hdiff_nn]
      congr 1
      dsimp [R]
      field_simp [hc₁.ne', hξ.ne', hζ.ne']
      ring
    have h2 : volume B_neg = ENNReal.ofReal ((2 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) := by
      dsimp [B_neg]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul hdiff_neg_nn]
      congr 1
      dsimp [R]
      field_simp [hc₁.ne', hξ.ne', hζ.ne']
      ring
    calc volume (B_pos ∪ B_neg)
        ≤ volume B_pos + volume B_neg := measure_union_le _ _
      _ = ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) := by
          rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hvol_S :
      volume S ≤ ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X ^ 2 * Z ^ 2)) := by
    rcases max_choice |ξ.1| |ξ.2| with hdom1 | hdom2
    · have hX_abs : |ξ.1| = X := hdom1.symm
      let L₁ := shearLin (-ξ.2) 1 ξ.1 0
      have hdet1 : |(-ξ.2) * 0 - 1 * ξ.1| = X := by
        rw [show (-ξ.2) * 0 - 1 * ξ.1 = -ξ.1 by ring, abs_neg, hX_abs]
      have hdet1_ne : (-ξ.2) * 0 - 1 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet1; linarith
      have hsub1 : S ⊆ L₁ ⁻¹' (B_pos ∪ B_neg) := by
        intro η hη
        have hlo := hη.1; have hhi := hη.2.1
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h1_eq : 1 * η.1 + 0 * η.2 = η.1 := by ring
        rw [hf1_eq, h1_eq]
        have hη1 : η.1 ∈ Set.Icc (-R) R :=
          abs_le.mp ((le_max_left _ _).trans (hnorm_R η hη))
        rcases le_total 0 (F1RealVec ξ η) with hnn | hnp
        · rw [abs_of_nonneg hnn] at hlo hhi
          exact Or.inl ⟨⟨hlo, hhi⟩, hη1⟩
        · rw [abs_of_nonpos hnp] at hlo hhi
          exact Or.inr ⟨⟨by linarith, by linarith⟩, hη1⟩
      calc volume S
          ≤ volume (L₁ ⁻¹' (B_pos ∪ B_neg)) := measure_mono hsub1
        _ = ENNReal.ofReal (1 / X) * volume (B_pos ∪ B_neg) := by
            rw [volume_preimage_shearLin hdet1_ne, hdet1]
        _ ≤ ENNReal.ofReal (1 / X) *
              ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) :=
            mul_le_mul_right hvol_B _
        _ = ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X ^ 2 * Z ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · have hX_abs : |ξ.2| = X := hdom2.symm
      let L₂ := shearLin (-ξ.2) 0 ξ.1 1
      have hdet2 : |(-ξ.2) * 1 - 0 * ξ.1| = X := by
        rw [show (-ξ.2) * 1 - 0 * ξ.1 = -ξ.2 by ring, abs_neg, hX_abs]
      have hdet2_ne : (-ξ.2) * 1 - 0 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet2; linarith
      have hsub2 : S ⊆ L₂ ⁻¹' (B_pos ∪ B_neg) := by
        intro η hη
        have hlo := hη.1; have hhi := hη.2.1
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h2_eq : 0 * η.1 + 1 * η.2 = η.2 := by ring
        rw [hf1_eq, h2_eq]
        have hη2 : η.2 ∈ Set.Icc (-R) R :=
          abs_le.mp ((le_max_right _ _).trans (hnorm_R η hη))
        rcases le_total 0 (F1RealVec ξ η) with hnn | hnp
        · rw [abs_of_nonneg hnn] at hlo hhi
          exact Or.inl ⟨⟨hlo, hhi⟩, hη2⟩
        · rw [abs_of_nonpos hnp] at hlo hhi
          exact Or.inr ⟨⟨by linarith, by linarith⟩, hη2⟩
      calc volume S
          ≤ volume (L₂ ⁻¹' (B_pos ∪ B_neg)) := measure_mono hsub2
        _ = ENNReal.ofReal (1 / X) * volume (B_pos ∪ B_neg) := by
            rw [volume_preimage_shearLin hdet2_ne, hdet2]
        _ ≤ ENNReal.ofReal (1 / X) *
              ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X * Z ^ 2)) :=
            mul_le_mul_right hvol_B _
        _ = ENNReal.ofReal ((4 * (c₂ - c₁) * M_H) / (c₁ * X ^ 2 * Z ^ 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans
    (by rw [ENNReal.toReal_ofReal (div_nonneg (by nlinarith only [hc, hM]) (by positivity))])

/-- Small-`|F₁(ξ, η)|` cap bound outside a thin `sQuadReal` strip:
whenever `|sQuadReal ζ ξ| ≥ S_min > 0` and `W > 0`, the subset of `η ∈ ℝ × ℝ` satisfying
`|F1RealVec ξ η| ≤ W * realNorm2 η` and the height bound `≤ M_H` has 2D Lebesgue area at most
`8 * W * M_H / (realNorm2 ξ * realNorm2 ζ * S_min)`. -/
lemma volume_real_smallF1_strip_le {W M_H S_min : ℝ}
    (hW : 0 < W) (hM : 0 < M_H) (hS : 0 < S_min)
    {ξ ζ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ)
    (hs_ge : S_min ≤ |sQuadReal ζ ξ|) :
    MeasureTheory.volume.real
        { η : ℝ × ℝ |
          |F1RealVec ξ η| ≤ W * realNorm2 η ∧
          realNorm2 ξ * realNorm2 η * realNorm2 ζ *
            max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| ≤ M_H } ≤
      (8 * W * M_H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let R : ℝ := Real.sqrt ((2 * M_H) / (Z * S_min))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = (2 * M_H) / (Z * S_min) := Real.sq_sqrt (by positivity)
  let S := { η : ℝ × ℝ |
    |F1RealVec ξ η| ≤ W * realNorm2 η ∧
    X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ M_H }
  have hnorm_R : ∀ η ∈ S, realNorm2 η ≤ R := by
    rintro η ⟨_, h3⟩
    have hη_nn := realNorm2_nonneg η
    have hcram := realNorm2_mul_abs_sQuadReal_le ξ ζ η
    have hsq : (realNorm2 η) ^ 2 * (Z * S_min) ≤ 2 * M_H := by
      calc (realNorm2 η) ^ 2 * (Z * S_min)
          ≤ (realNorm2 η) ^ 2 * (Z * |sQuadReal ζ ξ|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hs_ge hζ.le) (sq_nonneg _)
        _ = (realNorm2 η * Z) * (realNorm2 η * |sQuadReal ζ ξ|) := by ring
        _ ≤ (realNorm2 η * Z) *
              (2 * X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) :=
            mul_le_mul_of_nonneg_left hcram (mul_nonneg hη_nn hζ.le)
        _ = 2 * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
        _ ≤ 2 * M_H := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hsq_R : (realNorm2 η) ^ 2 ≤ R ^ 2 := by
      rw [hR_sq, le_div_iff₀ (mul_pos hζ hS)]
      exact hsq
    nlinarith only [hsq_R, hη_nn, hR_pos]
  let Box : Set (ℝ × ℝ) := Set.Icc (-(W * R)) (W * R) ×ˢ Set.Icc (-R) R
  have hvol_Box : volume Box = ENNReal.ofReal ((8 * W * M_H) / (Z * S_min)) := by
    have hWR_nn : 0 ≤ W * R - -(W * R) := by
      have : 0 ≤ W * R := mul_nonneg hW.le hR_pos.le
      linarith
    dsimp [Box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul hWR_nn]
    congr 1
    calc (W * R - -(W * R)) * (R - -R)
        = 4 * W * R ^ 2 := by ring
      _ = 4 * W * ((2 * M_H) / (Z * S_min)) := by rw [hR_sq]
      _ = (8 * W * M_H) / (Z * S_min) := by ring
  have hvol_S : volume S ≤ ENNReal.ofReal ((8 * W * M_H) / (X * Z * S_min)) := by
    rcases max_choice |ξ.1| |ξ.2| with hdom1 | hdom2
    · have hX_abs : |ξ.1| = X := hdom1.symm
      let L₁ := shearLin (-ξ.2) 1 ξ.1 0
      have hdet1 : |(-ξ.2) * 0 - 1 * ξ.1| = X := by
        rw [show (-ξ.2) * 0 - 1 * ξ.1 = -ξ.1 by ring, abs_neg, hX_abs]
      have hdet1_ne : (-ξ.2) * 0 - 1 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet1; linarith
      have hsub1 : S ⊆ L₁ ⁻¹' Box := by
        intro η hη
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h1_eq : 1 * η.1 + 0 * η.2 = η.1 := by ring
        rw [hf1_eq, h1_eq]
        have hηR := hnorm_R η hη
        exact ⟨abs_le.mp (hη.1.trans (mul_le_mul_of_nonneg_left hηR hW.le)),
          abs_le.mp ((le_max_left _ _).trans hηR)⟩
      calc volume S
          ≤ volume (L₁ ⁻¹' Box) := measure_mono hsub1
        _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal ((8 * W * M_H) / (Z * S_min)) := by
            rw [volume_preimage_shearLin hdet1_ne, hdet1, hvol_Box]
        _ = ENNReal.ofReal ((8 * W * M_H) / (X * Z * S_min)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    · have hX_abs : |ξ.2| = X := hdom2.symm
      let L₂ := shearLin (-ξ.2) 0 ξ.1 1
      have hdet2 : |(-ξ.2) * 1 - 0 * ξ.1| = X := by
        rw [show (-ξ.2) * 1 - 0 * ξ.1 = -ξ.2 by ring, abs_neg, hX_abs]
      have hdet2_ne : (-ξ.2) * 1 - 0 * ξ.1 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hdet2; linarith
      have hsub2 : S ⊆ L₂ ⁻¹' Box := by
        intro η hη
        rw [Set.mem_preimage, shearLin_apply]
        have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
        have h2_eq : 0 * η.1 + 1 * η.2 = η.2 := by ring
        rw [hf1_eq, h2_eq]
        have hηR := hnorm_R η hη
        exact ⟨abs_le.mp (hη.1.trans (mul_le_mul_of_nonneg_left hηR hW.le)),
          abs_le.mp ((le_max_right _ _).trans hηR)⟩
      calc volume S
          ≤ volume (L₂ ⁻¹' Box) := measure_mono hsub2
        _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal ((8 * W * M_H) / (Z * S_min)) := by
            rw [volume_preimage_shearLin hdet2_ne, hdet2, hvol_Box]
        _ = ENNReal.ofReal ((8 * W * M_H) / (X * Z * S_min)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  rw [MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_S).trans
    (by rw [ENNReal.toReal_ofReal (by positivity)])

private lemma exp_one_le_four_local : Real.exp 1 ≤ 4 := by
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
    have hp := Real.exp_pos (1 / 2 : ℝ)
    have hm := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_inv_cancel₀ hp.ne'] at hm; linarith
  calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul he_half he_half (Real.exp_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- **Master Parameter-Sandwiching Bound for `contParamYSet`**:
For `B ≥ exp 32`, `1 ≤ ‖ξ‖_∞`, `1 ≤ ‖ζ‖_∞`, `0 < E`, `0 < H ≤ 2 B`, `2 ‖ξ‖_∞ ≤ R_y`, `2 E ≤ R_f`,
and `0 < ε ≤ 1 / 16`:
1. Changing `H` between `(1 - ε) H` and `(1 + ε) H` changes `volume.real` by at most
   `(4000 * ε * E * H * log B) / (‖ξ‖_∞² ‖ζ‖_∞²)`.
2. Changing `R_f` between `(1 - ε) R_f` and `(1 + ε) R_f` changes `volume.real` by at most
   `(16 * ε * E * H) / (‖ξ‖_∞² ‖ζ‖_∞²)`. -/
lemma volume_real_contParamYSet_diff_H_eps_le {B R_y R_f H E ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hE : 0 < E)
    {ξ ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 1 ≤ realNorm2 ζ)
    (hRy : realNorm2 ξ ≤ R_y) (hRf : E ≤ R_f)
    (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16) :
    MeasureTheory.volume.real (contParamYSet R_y R_f ((1 + ε) * H) E ξ ζ) -
        MeasureTheory.volume.real (contParamYSet R_y R_f ((1 - ε) * H) E ξ ζ) ≤
      (4096 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  let H₁ := (1 - ε) * H
  let H₂ := (1 + ε) * H
  have hH₁_pos : 0 < H₁ := mul_pos (by linarith) hH_pos
  have hH₁_lt : H₁ < H₂ := mul_lt_mul_of_pos_right (by linarith) hH_pos
  let N : ℕ := Nat.floor (1 / (3 * ε))
  have h3ε_pos : 0 < 3 * ε := by linarith
  have hinv_ge2 : (2 : ℝ) ≤ 1 / (3 * ε) := by
    rw [le_div_iff₀ h3ε_pos]; linarith
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  have hN_gt : (1 / (6 * ε)) ≤ (N : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (1 / (3 * ε))
    have hsub : (1 / (6 * ε)) ≤ (1 / (3 * ε)) - 1 := by
      have h1 : (1 / (3 * ε)) - (1 / (6 * ε)) = 1 / (6 * ε) := by field_simp [hε_pos.ne']; ring
      have h2 : (1 : ℝ) ≤ 1 / (6 * ε) := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    linarith
  have hinvN_le : 1 / (N : ℝ) ≤ 6 * ε := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [div_le_iff₀ hN_pos]
    have hm := mul_le_mul_of_nonneg_left hN_gt (by linarith : 0 ≤ 6 * ε)
    have h1 : (6 * ε) * (1 / (6 * ε)) = 1 := by field_simp [hε_pos.ne']
    linarith
  have hpow : (H₂ / H₁) ^ N ≤ 4 := by
    have hrat_le : H₂ / H₁ ≤ 1 + 3 * ε := by
      dsimp [H₁, H₂]
      rw [mul_div_mul_right _ _ hH_pos.ne', div_le_iff₀ (by linarith : 0 < 1 - ε)]
      nlinarith only [hε_pos, hε_hi]
    have hrat_nn : 0 ≤ H₂ / H₁ := by positivity
    calc (H₂ / H₁) ^ N
        ≤ (1 + 3 * ε) ^ N := pow_le_pow_left₀ hrat_nn hrat_le N
      _ ≤ (Real.exp (3 * ε)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (3 * ε)]) N
      _ = Real.exp ((N : ℝ) * (3 * ε)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          have hfl : (N : ℝ) ≤ 1 / (3 * ε) := Nat.floor_le (by positivity)
          have hm := mul_le_mul_of_nonneg_right hfl h3ε_pos.le
          rwa [div_mul_cancel₀ _ h3ε_pos.ne'] at hm
      _ ≤ 4 := exp_one_le_four_local
  have hξ_pos : 0 < realNorm2 ξ := lt_of_lt_of_le zero_lt_one hξ
  have hζ_pos : 0 < realNorm2 ζ := lt_of_lt_of_le zero_lt_one hζ
  have hpack := volume_real_contParamYSet_diff_le_packing
    (le_trans hξ_pos.le hRy) (lt_of_lt_of_le hE hRf) hH₁_pos hH₁_lt hE hN1 hpow hξ_pos hζ_pos
  have h4H2_pos : 0 < 4 * H₂ := by dsimp [H₂]; positivity
  have h4H2_hi : 4 * H₂ ≤ 16 * B := by dsimp [H₂]; nlinarith only [hε_hi, hH_hi, hH_pos]
  have hbig := volume_real_contParamYSet_le hB hE hξ hζ hRy hRf h4H2_pos h4H2_hi
  calc MeasureTheory.volume.real (contParamYSet R_y R_f H₂ E ξ ζ) -
          MeasureTheory.volume.real (contParamYSet R_y R_f H₁ E ξ ζ)
      ≤ (1 / (N : ℝ)) * MeasureTheory.volume.real (contParamYSet R_y R_f (4 * H₂) E ξ ζ) := hpack
    _ ≤ (6 * ε) * ((64 * E * (4 * H₂) * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2)) :=
        mul_le_mul hinvN_le hbig MeasureTheory.measureReal_nonneg (by linarith)
    _ ≤ (4096 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
        have h4H2_le : 4 * H₂ ≤ (17 / 4 : ℝ) * H := by dsimp [H₂]; nlinarith only [hε_hi, hH_pos]
        have hL : 0 ≤ Real.log B := by
          have : 32 ≤ Real.log B := by
            rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
          linarith
        have hden_pos : 0 < (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2 := by positivity
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hEH_nn : 0 ≤ ε * E * H * Real.log B := by positivity
        have h1 : (6 * ε) * (64 * E * (4 * H₂) * Real.log B) ≤
            (6 * ε) * (64 * E * ((17 / 4 : ℝ) * H) * Real.log B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4H2_le (by positivity)) hL)
            (by linarith)
        linarith only [h1, hEH_nn]

lemma volume_real_contParamYSet_diff_Rf_le {R_y R_f₁ R_f₂ H E : ℝ}
    (hRy : 0 ≤ R_y) (hRf₁ : 0 < R_f₁) (hRf : R_f₁ ≤ R_f₂)
    (hH : 0 < H) (hE : 0 < E)
    {ξ ζ : ℝ × ℝ} (hξ : 0 < realNorm2 ξ) (hζ : 0 < realNorm2 ζ) :
    MeasureTheory.volume.real (contParamYSet R_y R_f₁ H E ξ ζ) -
        MeasureTheory.volume.real (contParamYSet R_y R_f₂ H E ξ ζ) ≤
      (4 * (R_f₂ - R_f₁) * E * H) / (R_f₁ * (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  let S₁ := contParamYSet R_y R_f₁ H E ξ ζ
  let S₂ := contParamYSet R_y R_f₂ H E ξ ζ
  have hsub : S₂ ⊆ S₁ := fun _ ⟨h1, h2, h3⟩ => ⟨h1, lt_of_le_of_lt hRf h2, h3⟩
  have hS2_m : MeasurableSet S₂ := measurableSet_contParamYSet R_y R_f₂ H E ξ ζ
  have hS1_fin : volume S₁ ≠ ⊤ := volume_contParamYSet_ne_top hRy hRf₁ H E hξ hζ
  rw [← MeasureTheory.measureReal_sdiff hsub hS2_m hS1_fin]
  let Ann := { η : ℝ × ℝ |
    R_f₁ ≤ |F1RealVec ξ η| ∧ |F1RealVec ξ η| ≤ R_f₂ ∧
    realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * |F1RealVec ξ η| ≤ E * H }
  have hsub_ann : S₁ \ S₂ ⊆ Ann := by
    intro η ⟨⟨h1, h2, h3⟩, hnot2⟩
    refine ⟨h2.le, ?_, ?_⟩
    · by_contra hgt
      exact hnot2 ⟨h1, lt_of_not_ge hgt, h3⟩
    · have hη_nn := realNorm2_nonneg η
      calc realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * |F1RealVec ξ η|
          = realNorm2 ξ * realNorm2 η * realNorm2 ζ * (|F1RealVec ξ η| * realNorm2 ζ) := by ring
        _ ≤ realNorm2 ξ * realNorm2 η * realNorm2 ζ *
              max (|F1RealVec ξ η| * realNorm2 ζ) |F2RealVec ξ ζ η| :=
            mul_le_mul_of_nonneg_left (le_max_left _ _)
              (mul_nonneg (mul_nonneg hξ.le hη_nn) hζ.le)
        _ ≤ E * H := h3
  have hann_le := volume_real_F1_annulus_le hRf₁ hRf (mul_pos hE hH) hξ hζ
  have hann_fin : volume Ann ≠ ⊤ := by
    let R : ℝ := (E * H) / (realNorm2 ξ * (realNorm2 ζ) ^ 2 * R_f₁)
    have hsub_box : Ann ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      rintro η ⟨hlo, _, h3⟩
      have hη_le : realNorm2 η ≤ R := by
        dsimp [R]
        rw [le_div_iff₀ (by positivity)]
        calc realNorm2 η * (realNorm2 ξ * (realNorm2 ζ) ^ 2 * R_f₁)
            = realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * R_f₁ := by ring
          _ ≤ realNorm2 ξ * realNorm2 η * (realNorm2 ζ) ^ 2 * |F1RealVec ξ η| :=
              mul_le_mul_of_nonneg_left hlo
                (mul_nonneg (mul_nonneg hξ.le (realNorm2_nonneg η)) (sq_nonneg _))
          _ ≤ E * H := h3
      exact ⟨abs_le.mp ((le_max_left _ _).trans hη_le),
        abs_le.mp ((le_max_right _ _).trans hη_le)⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub_box)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc MeasureTheory.volume.real (S₁ \ S₂)
      ≤ MeasureTheory.volume.real Ann := MeasureTheory.measureReal_mono hsub_ann hann_fin
    _ ≤ (4 * (R_f₂ - R_f₁) * (E * H)) / (R_f₁ * (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := hann_le
    _ = (4 * (R_f₂ - R_f₁) * E * H) / (R_f₁ * (realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by ring

/-- **Perturbation Theorem 2.1 (`(ζ, E)` Perturbation at Fixed `ξ`)**:
Outside the thin `sQuadReal` strip `|sQuadReal ζ ξ| ≥ S_min > 0`, if `‖ζ' - ζ‖_∞ ≤ δ_z` and
`|E' - E| ≤ (ε / 4) * E` with `0 < ε ≤ 1 / 16`, `δ_z ≤ (ε / 16) * ‖ζ‖_∞`, and
`(‖ξ‖_∞² * ‖ζ‖_∞ * δ_z) / S_min ≤ ε / 64`, then
`|contShavedYArea B H E' ξ ζ' - contShavedYArea B H E ξ ζ| ≤
  (5000 * ε * E * H * log B) / (‖ξ‖_∞² * ‖ζ‖_∞²)`. -/
theorem abs_contShavedYArea_sub_of_zeta_perturb {B H E E' δ_z S_min ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    (hE : 1 ≤ E) (hS_pos : 0 < S_min)
    {ξ ζ ζ' : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ)
    (hs_ge : S_min ≤ |sQuadReal ζ ξ|)
    (_hδ_nn : 0 ≤ δ_z) (hζ_diff : realNorm2 (ζ' - ζ) ≤ δ_z)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hδ_z : δ_z ≤ (ε / 16) * realNorm2 ζ)
    (hδ_S : ((realNorm2 ξ) ^ 2 * realNorm2 ζ * δ_z) / S_min ≤ ε / 64)
    (hE_diff : |E' - E| ≤ (ε / 4) * E) :
    |contShavedYArea B H E' ξ ζ' - contShavedYArea B H E ξ ζ| ≤
      (5000 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hKw_ge2 : (2 : ℝ) ≤ (K_w B : ℝ) := by
    unfold K_w
    have hpow : (2 : ℝ) ≤ (Real.log B) ^ 60 := by
      calc (2 : ℝ) ≤ (Real.log B) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (Real.log B) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    exact_mod_cast Nat.le_floor hpow
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by exact_mod_cast K_diag_ge_one_xz hB
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let R_y := (K_diag B : ℝ) * X
  let R_f := (K_w B : ℝ) * E
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hξ
  have hZ_ge1 : 1 ≤ Z := by linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hRy_ge : X ≤ R_y := le_mul_of_one_le_left hX_pos.le hKd_ge1
  have hRf_ge2 : 2 * E ≤ R_f := mul_le_mul_of_nonneg_right hKw_ge2 hE_pos.le
  obtain ⟨hE_lo1, hE_hi1⟩ := abs_le.mp hE_diff
  have hE'_lo : (1 - ε / 4) * E ≤ E' := by linarith
  have hE'_hi : E' ≤ (1 + ε / 4) * E := by linarith
  have hζ'_norm_diff : |realNorm2 ζ' - Z| ≤ (ε / 16) * Z :=
    (abs_realNorm2_sub_le ζ' ζ).trans (hζ_diff.trans hδ_z)
  obtain ⟨hZ_lo1, hZ_hi1⟩ := abs_le.mp hζ'_norm_diff
  have hZ'_lo : (1 - ε / 16) * Z ≤ realNorm2 ζ' := by linarith
  have hZ'_hi : realNorm2 ζ' ≤ (1 + ε / 16) * Z := by linarith
  -- Pointwise height comparison between ζ' and ζ for every η ∈ ℝ × ℝ:
  have hM_cmp : ∀ η : ℝ × ℝ,
      (1 - ε / 4) * (Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) ≤
        realNorm2 ζ' * max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η| ∧
      realNorm2 ζ' * max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η| ≤
        (1 + ε / 4) * (Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by
    intro η
    let M := max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|
    let M' := max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
    have hM'_nn : 0 ≤ M' := le_trans (abs_nonneg _) (le_max_right _ _)
    have hf1_M : |F1RealVec ξ η| * Z ≤ M := le_max_left _ _
    have hf2_M : |F2RealVec ξ ζ η| ≤ M := le_max_right _ _
    have hf1_diff : |(|F1RealVec ξ η| * realNorm2 ζ') - (|F1RealVec ξ η| * Z)| ≤ (ε / 16) * M := by
      calc |(|F1RealVec ξ η| * realNorm2 ζ') - (|F1RealVec ξ η| * Z)|
          = |F1RealVec ξ η| * |realNorm2 ζ' - Z| := by
            rw [← mul_sub, abs_mul, abs_abs]
        _ ≤ |F1RealVec ξ η| * ((ε / 16) * Z) :=
            mul_le_mul_of_nonneg_left hζ'_norm_diff (abs_nonneg _)
        _ = (ε / 16) * (|F1RealVec ξ η| * Z) := by ring
        _ ≤ (ε / 16) * M := mul_le_mul_of_nonneg_left hf1_M (by linarith)
    have hf2_sub : F2RealVec ξ ζ' η - F2RealVec ξ ζ η = F2RealVec ξ (ζ' - ζ) η := by
      unfold F2RealVec; change ξ.1 * η.1 * ζ'.2 - ξ.2 * η.2 * ζ'.1 - _ =
        ξ.1 * η.1 * (ζ'.2 - ζ.2) - ξ.2 * η.2 * (ζ'.1 - ζ.1); ring
    have hf2_diff : |F2RealVec ξ ζ' η - F2RealVec ξ ζ η| ≤ (ε / 8) * M := by
      rw [hf2_sub]
      have hcr := abs_F2RealVec_le_cramer hX_pos (ζ' - ζ) η
      have hsq_δ : |sQuadReal (ζ' - ζ) ξ| ≤ 2 * δ_z * X ^ 2 :=
        (abs_sQuadReal_le (ζ' - ζ) ξ).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ_diff (by norm_num)) (sq_nonneg X))
      have hη_M : realNorm2 η ≤ (2 * X * M) / S_min := by
        rw [le_div_iff₀ hS_pos]
        exact (mul_le_mul_of_nonneg_left hs_ge (realNorm2_nonneg η)).trans
          (realNorm2_mul_abs_sQuadReal_le ξ ζ η)
      have ht1 : (realNorm2 η * |sQuadReal (ζ' - ζ) ξ|) / X ≤ (ε / 16) * M := by
        calc (realNorm2 η * |sQuadReal (ζ' - ζ) ξ|) / X
            ≤ (((2 * X * M) / S_min) * (2 * δ_z * X ^ 2)) / X :=
              div_le_div_of_nonneg_right
                (mul_le_mul hη_M hsq_δ (abs_nonneg _) (by positivity)) hX_pos.le
          _ = (4 * ((X ^ 2 * Z * δ_z) / S_min)) * (M / Z) := by
              field_simp [hX_pos.ne', hZ_pos.ne', hS_pos.ne']; ring
          _ ≤ (4 * (ε / 64)) * M :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hδ_S (by norm_num))
                (div_le_self hM_nn hZ_ge1)
                (div_nonneg hM_nn hZ_pos.le) (by linarith)
          _ = (ε / 16) * M := by ring
      have ht2 : realNorm2 (ζ' - ζ) * |F1RealVec ξ η| ≤ (ε / 16) * M := by
        calc realNorm2 (ζ' - ζ) * |F1RealVec ξ η|
            ≤ ((ε / 16) * Z) * |F1RealVec ξ η| :=
              mul_le_mul_of_nonneg_right (hζ_diff.trans hδ_z) (abs_nonneg _)
          _ = (ε / 16) * (|F1RealVec ξ η| * Z) := by ring
          _ ≤ (ε / 16) * M := mul_le_mul_of_nonneg_left hf1_M (by linarith)
      linarith only [hcr, ht1, ht2]
    have hM'_hi : M' ≤ (1 + ε / 8) * M := by
      refine max_le ?_ ?_
      · have := (abs_le.mp hf1_diff).2; nlinarith only [this, hf1_M, hε_pos, hM_nn]
      · have h1 : |F2RealVec ξ ζ' η| ≤ |F2RealVec ξ ζ η| + (ε / 8) * M := by
          have := abs_sub_abs_le_abs_sub (F2RealVec ξ ζ' η) (F2RealVec ξ ζ η)
          linarith only [this, hf2_diff]
        linarith only [h1, hf2_M]
    have hM'_lo : (1 - ε / 8) * M ≤ M' := by
      rcases max_choice (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| with hm1 | hm2
      · have hM_eq : M = |F1RealVec ξ η| * Z := hm1
        have h1 : (1 - ε / 8) * (|F1RealVec ξ η| * Z) ≤ |F1RealVec ξ η| * realNorm2 ζ' := by
          have := (abs_le.mp hf1_diff).1
          rw [hM_eq] at this
          have hnn : 0 ≤ |F1RealVec ξ η| * Z := mul_nonneg (abs_nonneg _) hZ_pos.le
          nlinarith only [this, hε_pos, hnn]
        rw [hM_eq]
        exact h1.trans (le_max_left _ _)
      · have hM_eq : M = |F2RealVec ξ ζ η| := hm2
        have h1 : (1 - ε / 8) * |F2RealVec ξ ζ η| ≤ |F2RealVec ξ ζ' η| := by
          have hsub := abs_sub_abs_le_abs_sub (F2RealVec ξ ζ η) (F2RealVec ξ ζ' η)
          rw [abs_sub_comm] at hsub
          rw [hM_eq] at hf2_diff
          linarith only [hsub, hf2_diff]
        rw [hM_eq]
        exact h1.trans (le_max_right _ _)
    constructor
    · calc (1 - ε / 4) * (Z * M)
          ≤ ((1 - ε / 16) * (1 - ε / 8)) * (Z * M) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos]) (mul_nonneg hZ_pos.le hM_nn)
        _ = ((1 - ε / 16) * Z) * ((1 - ε / 8) * M) := by ring
        _ ≤ realNorm2 ζ' * M' :=
            mul_le_mul hZ'_lo hM'_lo (by nlinarith only [hε_hi, hM_nn])
              (le_trans (by nlinarith only [hε_hi, hZ_pos]) hZ'_lo)
    · calc realNorm2 ζ' * M'
          ≤ ((1 + ε / 16) * Z) * ((1 + ε / 8) * M) :=
            mul_le_mul hZ'_hi hM'_hi hM'_nn (by positivity)
        _ = ((1 + ε / 16) * (1 + ε / 8)) * (Z * M) := by ring
        _ ≤ (1 + ε / 4) * (Z * M) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos, hε_hi])
              (mul_nonneg hZ_pos.le hM_nn)
  -- Sandwich `contShavedYSet B H E' ξ ζ'` between inner and outer `contParamYSet` at `(E, ξ, ζ)`:
  let Rf_lo := (1 - ε / 4) * R_f
  let Rf_hi := (1 + ε / 4) * R_f
  let H_lo := (1 - ε) * H
  let H_hi := (1 + ε) * H
  have hsub_hi : contShavedYSet B H E' ξ ζ' ⊆ contParamYSet R_y Rf_lo H_hi E ξ ζ := by
    intro η ⟨h1, h2, h3⟩
    have hη_nn := realNorm2_nonneg η
    refine ⟨h1, ?_, ?_⟩
    · have : Rf_lo ≤ (K_w B : ℝ) * E' := by
        dsimp [Rf_lo, R_f]
        calc (1 - ε / 4) * ((K_w B : ℝ) * E) = (K_w B : ℝ) * ((1 - ε / 4) * E) := by ring
          _ ≤ (K_w B : ℝ) * E' := mul_le_mul_of_nonneg_left hE'_lo (Nat.cast_nonneg _)
      exact lt_of_le_of_lt this h2
    · have hcmp1 := (hM_cmp η).1
      have h1m :
          (1 - ε / 4) * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) ≤
            (1 + ε / 4) * (E * H) := by
        calc (1 - ε / 4) * (X * realNorm2 η * Z *
                max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)
            = (X * realNorm2 η) * ((1 - ε / 4) * (Z *
                max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)) := by ring
          _ ≤ (X * realNorm2 η) * (realNorm2 ζ' *
                max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η|) :=
              mul_le_mul_of_nonneg_left hcmp1 (mul_nonneg hX_pos.le hη_nn)
          _ = X * realNorm2 η * realNorm2 ζ' *
                max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η| := by ring
          _ ≤ E' * H := h3
          _ ≤ ((1 + ε / 4) * E) * H := mul_le_mul_of_nonneg_right hE'_hi hH_pos.le
          _ = (1 + ε / 4) * (E * H) := by ring
      have hrat : (1 + ε / 4) ≤ (1 - ε / 4) * (1 + ε) := by nlinarith only [hε_pos, hε_hi]
      have h2m : (1 + ε / 4) * (E * H) ≤ (1 - ε / 4) * (E * H_hi) := by
        dsimp [H_hi]
        calc (1 + ε / 4) * (E * H)
            ≤ ((1 - ε / 4) * (1 + ε)) * (E * H) :=
              mul_le_mul_of_nonneg_right hrat (mul_nonneg hE_pos.le hH_pos.le)
          _ = (1 - ε / 4) * (E * ((1 + ε) * H)) := by ring
      have hpos_fac : 0 < 1 - ε / 4 := by linarith
      exact le_of_mul_le_mul_left (h1m.trans h2m) hpos_fac
  have hsub_lo : contParamYSet R_y Rf_hi H_lo E ξ ζ ⊆ contShavedYSet B H E' ξ ζ' := by
    intro η ⟨h1, h2, h3⟩
    have hη_nn := realNorm2_nonneg η
    refine ⟨h1, ?_, ?_⟩
    · have : (K_w B : ℝ) * E' ≤ Rf_hi := by
        dsimp [Rf_hi, R_f]
        calc (K_w B : ℝ) * E' ≤ (K_w B : ℝ) * ((1 + ε / 4) * E) :=
              mul_le_mul_of_nonneg_left hE'_hi (Nat.cast_nonneg _)
          _ = (1 + ε / 4) * ((K_w B : ℝ) * E) := by ring
      exact lt_of_le_of_lt this h2
    · have hcmp2 := (hM_cmp η).2
      have hrat : (1 + ε / 4) * (1 - ε) ≤ 1 - ε / 4 := by nlinarith only [hε_pos, hε_hi]
      calc X * realNorm2 η * realNorm2 ζ' *
              max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η|
          = (X * realNorm2 η) * (realNorm2 ζ' *
              max (|F1RealVec ξ η| * realNorm2 ζ') |F2RealVec ξ ζ' η|) := by ring
        _ ≤ (X * realNorm2 η) * ((1 + ε / 4) * (Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)) :=
            mul_le_mul_of_nonneg_left hcmp2 (mul_nonneg hX_pos.le hη_nn)
        _ = (1 + ε / 4) * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
        _ ≤ (1 + ε / 4) * (E * H_lo) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = ((1 + ε / 4) * (1 - ε)) * (E * H) := by dsimp [H_lo]; ring
        _ ≤ (1 - ε / 4) * (E * H) :=
            mul_le_mul_of_nonneg_right hrat (mul_nonneg hE_pos.le hH_pos.le)
        _ = ((1 - ε / 4) * E) * H := by ring
        _ ≤ E' * H := mul_le_mul_of_nonneg_right hE'_lo hH_pos.le
  have hRf_lo_ge : E ≤ Rf_lo := by
    dsimp [Rf_lo]
    calc E = (1 / 2 : ℝ) * (2 * E) := by ring
      _ ≤ (1 - ε / 4) * R_f := mul_le_mul (by linarith) hRf_ge2 (by positivity) (by linarith)
  have hRf_lo_pos : 0 < Rf_lo := lt_of_lt_of_le hE_pos hRf_lo_ge
  have hfin_hi : volume (contParamYSet R_y Rf_lo H_hi E ξ ζ) ≠ ⊤ :=
    volume_contParamYSet_ne_top (le_trans hX_pos.le hRy_ge) hRf_lo_pos H_hi E hX_pos hZ_pos
  have hfin_zp : volume (contShavedYSet B H E' ξ ζ') ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_hi (measure_mono hsub_hi)
  have hv_hi : contShavedYArea B H E' ξ ζ' ≤
      MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ) :=
    MeasureTheory.measureReal_mono hsub_hi hfin_hi
  have hv_lo : MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ) ≤
      contShavedYArea B H E' ξ ζ' :=
    MeasureTheory.measureReal_mono hsub_lo hfin_zp
  have hv_mid_hi : contShavedYArea B H E ξ ζ ≤
      MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ) :=
    MeasureTheory.measureReal_mono
      (fun _ ⟨h1, h2, h3⟩ =>
        ⟨h1, lt_of_le_of_lt (by dsimp [Rf_lo]; nlinarith only [hε_pos, hRf_ge2, hE_pos]) h2,
          h3.trans (mul_le_mul_of_nonneg_left (by dsimp [H_hi]; nlinarith only [hε_pos, hH_pos])
            hE_pos.le)⟩)
      hfin_hi
  have hv_mid_lo : MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ) ≤
      contShavedYArea B H E ξ ζ :=
    MeasureTheory.measureReal_mono
      (fun _ ⟨h1, h2, h3⟩ =>
        ⟨h1, lt_of_le_of_lt (by dsimp [Rf_hi]; nlinarith only [hε_pos, hRf_ge2, hE_pos]) h2,
          h3.trans (mul_le_mul_of_nonneg_left (by dsimp [H_lo]; nlinarith only [hε_pos, hH_pos])
            hE_pos.le)⟩)
      (volume_contParamYSet_ne_top (le_trans hX_pos.le hRy_ge)
        (lt_of_lt_of_le hE_pos (by linarith)) H E hX_pos hZ_pos)
  have hdiff_H := volume_real_contParamYSet_diff_H_eps_le
    hB hE_pos hξ hZ_ge1 hRy_ge hRf_lo_ge hH_pos hH_hi hε_pos hε_hi
  have hdiff_Rf := volume_real_contParamYSet_diff_Rf_le
    (le_trans hX_pos.le hRy_ge) hRf_lo_pos
    (by dsimp [Rf_lo, Rf_hi]; nlinarith only [hε_pos, hRf_ge2, hE_pos] : Rf_lo ≤ Rf_hi)
    (mul_pos (by linarith) hH_pos : 0 < H_lo) hE_pos hX_pos hZ_pos
  have hRf_bound :
      (4 * (Rf_hi - Rf_lo) * E * H_lo) / (Rf_lo * X ^ 2 * Z ^ 2) ≤
        (16 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have h1 : Rf_hi - Rf_lo = (ε / 2) * R_f := by dsimp [Rf_hi, Rf_lo]; ring
    have h2 : (1 / 2 : ℝ) * R_f ≤ Rf_lo := by
      dsimp [Rf_lo]; nlinarith only [hε_hi, hRf_ge2, hE_pos]
    have hHlo_le : H_lo ≤ H := by dsimp [H_lo]; nlinarith only [hε_pos, hH_pos]
    rw [h1]
    calc (4 * ((ε / 2) * R_f) * E * H_lo) / (Rf_lo * X ^ 2 * Z ^ 2)
        ≤ (4 * ((ε / 2) * R_f) * E * H) / (((1 / 2 : ℝ) * R_f) * X ^ 2 * Z ^ 2) := by
          exact div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hHlo_le (by positivity))
            (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg X))
              (sq_nonneg Z))
      _ = (((1 / 2 : ℝ) * R_f) * (4 * ε * E * H)) /
            (((1 / 2 : ℝ) * R_f) * (X ^ 2 * Z ^ 2)) := by ring
      _ = (4 * ε * E * H) / (X ^ 2 * Z ^ 2) :=
          mul_div_mul_left _ _
            (mul_ne_zero (by norm_num) (lt_of_lt_of_le (by positivity) hRf_ge2).ne')
      _ ≤ (16 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hEH_pos : 0 < ε * E * H := by positivity
          nlinarith only [hL, hEH_pos]
  have hspan :
      MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ) -
          MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ) ≤
        (5000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have hsum :
        (4096 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
            (16 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) ≤
          (5000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hEH_pos : 0 < ε * E * H * Real.log B := by positivity
      linarith only [hEH_pos]
    linarith only [hdiff_H, hdiff_Rf, hRf_bound, hsum]
  rw [abs_le]
  exact ⟨by linarith only [hv_lo, hv_mid_hi, hspan],
    by linarith only [hv_hi, hv_mid_lo, hspan]⟩

private lemma sq_bounds_of_close_to_one {r ε : ℝ}
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hr_lo : 1 - ε / 16 ≤ r) (hr_hi : r ≤ 1 + ε / 16) :
    1 - ε / 8 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 + ε / 4 := by
  have hr_nn : 0 ≤ r := by linarith
  exact ⟨by nlinarith only [hr_lo, hr_nn, hε_pos, hε_hi],
    by nlinarith only [hr_hi, hr_nn, hε_pos, hε_hi]⟩

/-- **Perturbation Theorem 2.2 (`(ξ, E)` Perturbation at Fixed `ζ`)**:
Outside the thin `sQuadReal` strip `|sQuadReal ζ ξ| ≥ S_min > 0`, if `‖ξ' - ξ‖_∞ ≤ δ_x` and
`|E' - E| ≤ (ε / 8) * E` with `0 < ε ≤ 1 / 16`, `0 < W ≤ ‖ξ‖_∞`, `δ_x ≤ (ε / 16) * W`, and
`(‖ξ‖_∞ * ‖ζ‖_∞² * δ_x) / S_min ≤ ε / 64`, then
`|contShavedYArea B H E' ξ' ζ - contShavedYArea B H E ξ ζ| ≤
  (6000 * ε * E * H * log B) / (‖ξ‖_∞² * ‖ζ‖_∞²) +
  (32 * W * E * H) / (‖ξ‖_∞ * ‖ζ‖_∞ * S_min)`. -/
private lemma xi_perturb_inclusions {B H E E' δ_x W S_min ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H)
    (hE : 1 ≤ E) (hW_pos : 0 < W) (hS_pos : 0 < S_min)
    {ξ ξ' ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ)
    (hW_le : W ≤ realNorm2 ξ) (hs_ge : S_min ≤ |sQuadReal ζ ξ|)
    (hξ_diff : realNorm2 (ξ' - ξ) ≤ δ_x)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hδ_W : δ_x ≤ (ε / 16) * W)
    (hδ_S : (realNorm2 ξ * (realNorm2 ζ) ^ 2 * δ_x) / S_min ≤ ε / 64)
    (hE_diff : |E' - E| ≤ (ε / 8) * E) :
    let X := realNorm2 ξ
    let Z := realNorm2 ζ
    let R_y := (K_diag B : ℝ) * X
    let R_f := (K_w B : ℝ) * E
    let r := realNorm2 ξ' / X
    let S_exc : Set (ℝ × ℝ) :=
      { η : ℝ × ℝ |
        |F1RealVec ξ η| ≤ W * realNorm2 η ∧
        X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ 4 * E * H }
    0 < r ∧ 1 - ε / 16 ≤ r ∧ r ≤ 1 + ε / 16 ∧
    MeasureTheory.volume.real S_exc ≤ (32 * W * E * H) / (X * Z * S_min) ∧
    volume S_exc ≠ ⊤ ∧
    contShavedYSet B H E' ξ' ζ ⊆
      contParamYSet (r * R_y) (r * ((1 - ε / 2) * R_f)) (r ^ 2 * ((1 + ε) * H)) E ξ ζ ∪ S_exc ∧
    contParamYSet (r * R_y) (r * ((1 + ε / 2) * R_f)) (r ^ 2 * ((1 - ε) * H)) E ξ ζ \ S_exc ⊆
      contShavedYSet B H E' ξ' ζ := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hKw_ge2 : (2 : ℝ) ≤ (K_w B : ℝ) := by
    unfold K_w
    have hpow : (2 : ℝ) ≤ (Real.log B) ^ 60 := by
      calc (2 : ℝ) ≤ (Real.log B) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (Real.log B) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    exact_mod_cast Nat.le_floor hpow
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by exact_mod_cast K_diag_ge_one_xz hB
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let R_y := (K_diag B : ℝ) * X
  let R_f := (K_w B : ℝ) * E
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hξ
  have hZ_ge1 : 1 ≤ Z := by linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hRy_ge : X ≤ R_y := le_mul_of_one_le_left hX_pos.le hKd_ge1
  have hRf_ge2 : 2 * E ≤ R_f := mul_le_mul_of_nonneg_right hKw_ge2 hE_pos.le
  have hδ_nn : 0 ≤ δ_x := le_trans (realNorm2_nonneg _) hξ_diff
  have hδ_X : δ_x ≤ (ε / 16) * X := hδ_W.trans (mul_le_mul_of_nonneg_left hW_le (by linarith))
  have hξ'_norm_diff : |realNorm2 ξ' - X| ≤ (ε / 16) * X :=
    (abs_realNorm2_sub_le ξ' ξ).trans (hξ_diff.trans hδ_X)
  obtain ⟨hX_lo1, hX_hi1⟩ := abs_le.mp hξ'_norm_diff
  have hX'_lo : (1 - ε / 16) * X ≤ realNorm2 ξ' := by linarith
  have hX'_hi : realNorm2 ξ' ≤ (1 + ε / 16) * X := by linarith
  have hX'_pos : 0 < realNorm2 ξ' := lt_of_lt_of_le (by nlinarith only [hε_hi, hX_pos]) hX'_lo
  let r : ℝ := realNorm2 ξ' / X
  have hr_pos : 0 < r := div_pos hX'_pos hX_pos
  have hr_lo : 1 - ε / 16 ≤ r := (le_div_iff₀ hX_pos).mpr hX'_lo
  have hr_hi : r ≤ 1 + ε / 16 := (div_le_iff₀ hX_pos).mpr hX'_hi
  obtain ⟨hE_lo1, hE_hi1⟩ := abs_le.mp hE_diff
  have hE'_lo : (1 - ε / 8) * E ≤ E' := by linarith
  have hE'_hi : E' ≤ (1 + ε / 8) * E := by linarith
  -- Lower bound `|sQuadReal ζ ξ'| ≥ S_min / 2`:
  have hs'_ge : S_min / 2 ≤ |sQuadReal ζ ξ'| := by
    have hs_sub : sQuadReal ζ ξ' - sQuadReal ζ ξ =
        ζ.2 * (ξ'.1 - ξ.1) * (ξ'.1 + ξ.1) - ζ.1 * (ξ'.2 - ξ.2) * (ξ'.2 + ξ.2) := by
      unfold sQuadReal; ring
    have hsum_norm : realNorm2 (ξ' + ξ) ≤ 3 * X := by
      have h1 : |ξ'.1 + ξ.1| ≤ realNorm2 ξ' + X :=
        (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      have h2 : |ξ'.2 + ξ.2| ≤ realNorm2 ξ' + X :=
        (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
      have h3 : realNorm2 ξ' + X ≤ 3 * X := by nlinarith only [hX'_hi, hε_hi, hX_pos]
      exact max_le (h1.trans h3) (h2.trans h3)
    have hs_diff : |sQuadReal ζ ξ' - sQuadReal ζ ξ| ≤ 6 * X * Z * δ_x := by
      rw [hs_sub]
      calc |ζ.2 * (ξ'.1 - ξ.1) * (ξ'.1 + ξ.1) - ζ.1 * (ξ'.2 - ξ.2) * (ξ'.2 + ξ.2)|
          ≤ |ζ.2 * (ξ'.1 - ξ.1) * (ξ'.1 + ξ.1)| + |ζ.1 * (ξ'.2 - ξ.2) * (ξ'.2 + ξ.2)| :=
            abs_sub _ _
        _ = |ζ.2| * |(ξ' - ξ).1| * |(ξ' + ξ).1| + |ζ.1| * |(ξ' - ξ).2| * |(ξ' + ξ).2| := by
            simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, abs_mul]
        _ ≤ Z * δ_x * (3 * X) + Z * δ_x * (3 * X) :=
            add_le_add
              (mul_le_mul
                (mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans hξ_diff)
                  (abs_nonneg _) hZ_pos.le)
                ((le_max_left _ _).trans hsum_norm) (abs_nonneg _) (mul_nonneg hZ_pos.le hδ_nn))
              (mul_le_mul
                (mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans hξ_diff)
                  (abs_nonneg _) hZ_pos.le)
                ((le_max_right _ _).trans hsum_norm) (abs_nonneg _) (mul_nonneg hZ_pos.le hδ_nn))
        _ = 6 * X * Z * δ_x := by ring
    have h6_le : 6 * X * Z * δ_x ≤ S_min / 2 := by
      have h1 : (6 * X * Z * δ_x) / S_min ≤ 6 * ((X * Z ^ 2 * δ_x) / S_min) := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hS_pos.le
        have hXZδ_nn : 0 ≤ X * Z * δ_x := by positivity
        nlinarith only [hZ_ge1, hXZδ_nn]
      have h2 : 6 * ((X * Z ^ 2 * δ_x) / S_min) ≤ 1 / 2 := by
        calc 6 * ((X * Z ^ 2 * δ_x) / S_min) ≤ 6 * (ε / 64) :=
              mul_le_mul_of_nonneg_left hδ_S (by norm_num)
          _ ≤ 1 / 2 := by linarith
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hS_pos.le
      rw [div_mul_cancel₀ _ hS_pos.ne'] at h3
      linarith only [h3]
    have htri := abs_sub_abs_le_abs_sub (sQuadReal ζ ξ) (sQuadReal ζ ξ')
    rw [abs_sub_comm] at htri
    linarith only [hs_ge, hs_diff, h6_le, htri]
  -- Define the small-`F₁` exception set:
  let S_exc : Set (ℝ × ℝ) :=
    { η : ℝ × ℝ |
      |F1RealVec ξ η| ≤ W * realNorm2 η ∧
      X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ 4 * E * H }
  have hS_exc_vol :
      MeasureTheory.volume.real S_exc ≤ (32 * W * E * H) / (X * Z * S_min) := by
    have hv := volume_real_smallF1_strip_le hW_pos (by positivity : 0 < 4 * E * H)
      hS_pos hX_pos hZ_pos hs_ge
    calc MeasureTheory.volume.real S_exc
        ≤ (8 * W * (4 * E * H)) / (X * Z * S_min) := hv
      _ = (32 * W * E * H) / (X * Z * S_min) := by ring
  have hS_exc_fin : volume S_exc ≠ ⊤ := by
    let R_e : ℝ := Real.sqrt ((8 * E * H) / (Z * S_min))
    have hsub_e : S_exc ⊆ Set.Icc (-R_e) R_e ×ˢ Set.Icc (-R_e) R_e := by
      rintro η ⟨_, h3⟩
      have hη_nn := realNorm2_nonneg η
      have hsq : (realNorm2 η) ^ 2 * (Z * S_min) ≤ 8 * E * H := by
        calc (realNorm2 η) ^ 2 * (Z * S_min)
            = (realNorm2 η) ^ 2 * Z * S_min := by ring
          _ ≤ (realNorm2 η) ^ 2 * Z * |sQuadReal ζ ξ| :=
              mul_le_mul_of_nonneg_left hs_ge (mul_nonneg (sq_nonneg _) hZ_pos.le)
          _ = (realNorm2 η * Z) * (realNorm2 η * |sQuadReal ζ ξ|) := by ring
          _ ≤ (realNorm2 η * Z) *
                (2 * X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) :=
              mul_le_mul_of_nonneg_left (realNorm2_mul_abs_sQuadReal_le ξ ζ η)
                (mul_nonneg hη_nn hZ_pos.le)
          _ = 2 * (X * realNorm2 η * Z *
                max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
          _ ≤ 8 * E * H := by linarith only [h3]
      have hsq_R : (realNorm2 η) ^ 2 ≤ R_e ^ 2 := by
        dsimp [R_e]
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (mul_pos hZ_pos hS_pos)]
        exact hsq
      have hRe_nn : 0 ≤ R_e := Real.sqrt_nonneg _
      have hη_le : realNorm2 η ≤ R_e := by nlinarith only [hsq_R, hη_nn, hRe_nn]
      exact ⟨abs_le.mp ((le_max_left _ _).trans hη_le),
        abs_le.mp ((le_max_right _ _).trans hη_le)⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub_e)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- On `W * realNorm2 η < |F1RealVec ξ η|`, both `|F₁|` and `M` vary multiplicatively by `1 ± ε/8`:
  have hgood_cmp : ∀ η : ℝ × ℝ, W * realNorm2 η < |F1RealVec ξ η| →
      ((1 - ε / 8) * |F1RealVec ξ η| ≤ |F1RealVec ξ' η| ∧
        |F1RealVec ξ' η| ≤ (1 + ε / 8) * |F1RealVec ξ η|) ∧
      ((1 - ε / 4) * (X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) ≤
        realNorm2 ξ' * max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η| ∧
        realNorm2 ξ' * max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η| ≤
          (1 + ε / 4) * (X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)) := by
    intro η hW_lt
    let M := max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|
    let M' := max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
    have hM'_nn : 0 ≤ M' := le_trans (abs_nonneg _) (le_max_right _ _)
    have hf1_sub : F1RealVec ξ' η - F1RealVec ξ η = F1RealVec (ξ' - ξ) η := by
      unfold F1RealVec; change ξ'.1 * η.2 - ξ'.2 * η.1 - _ =
        (ξ'.1 - ξ.1) * η.2 - (ξ'.2 - ξ.2) * η.1; ring
    have hf1_diff : |F1RealVec ξ' η - F1RealVec ξ η| ≤ (ε / 8) * |F1RealVec ξ η| := by
      rw [hf1_sub]
      calc |F1RealVec (ξ' - ξ) η|
          ≤ 2 * realNorm2 (ξ' - ξ) * realNorm2 η := abs_F1RealVec_le _ _
        _ ≤ 2 * ((ε / 16) * W) * realNorm2 η :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hξ_diff.trans hδ_W) (by norm_num))
              (realNorm2_nonneg η)
        _ = (ε / 8) * (W * realNorm2 η) := by ring
        _ ≤ (ε / 8) * |F1RealVec ξ η| :=
            mul_le_mul_of_nonneg_left hW_lt.le (by linarith)
    have hf1_lo : (1 - ε / 8) * |F1RealVec ξ η| ≤ |F1RealVec ξ' η| := by
      have htri := abs_sub_abs_le_abs_sub (F1RealVec ξ η) (F1RealVec ξ' η)
      rw [abs_sub_comm] at htri
      linarith only [htri, hf1_diff]
    have hf1_hi : |F1RealVec ξ' η| ≤ (1 + ε / 8) * |F1RealVec ξ η| := by
      have htri := abs_sub_abs_le_abs_sub (F1RealVec ξ' η) (F1RealVec ξ η)
      linarith only [htri, hf1_diff]
    have hf2_sub : F2RealVec ξ' ζ η - F2RealVec ξ ζ η = F2RealVec (ξ' - ξ) ζ η := by
      unfold F2RealVec; change ξ'.1 * η.1 * ζ.2 - ξ'.2 * η.2 * ζ.1 - _ =
        (ξ'.1 - ξ.1) * η.1 * ζ.2 - (ξ'.2 - ξ.2) * η.2 * ζ.1; ring
    have hf2_diff : |F2RealVec ξ' ζ η - F2RealVec ξ ζ η| ≤ (ε / 8) * M := by
      rw [hf2_sub]
      have hη_M : realNorm2 η ≤ (2 * X * M) / S_min := by
        rw [le_div_iff₀ hS_pos]
        exact (mul_le_mul_of_nonneg_left hs_ge (realNorm2_nonneg η)).trans
          (realNorm2_mul_abs_sQuadReal_le ξ ζ η)
      calc |F2RealVec (ξ' - ξ) ζ η|
          ≤ 2 * realNorm2 (ξ' - ξ) * Z * realNorm2 η := abs_F2RealVec_le _ _ _
        _ ≤ 2 * δ_x * Z * ((2 * X * M) / S_min) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_diff (by norm_num)) hZ_pos.le)
              hη_M (realNorm2_nonneg η) (by positivity)
        _ = (4 * ((X * Z ^ 2 * δ_x) / S_min)) * (M / Z) := by
            field_simp [hZ_pos.ne', hS_pos.ne']; ring
        _ ≤ (4 * (ε / 64)) * M :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hδ_S (by norm_num))
              (div_le_self hM_nn hZ_ge1)
              (div_nonneg hM_nn hZ_pos.le) (by linarith)
        _ ≤ (ε / 8) * M := by nlinarith only [hε_pos, hM_nn]
    have hM'_hi : M' ≤ (1 + ε / 8) * M := by
      refine max_le ?_ ?_
      · calc |F1RealVec ξ' η| * Z ≤ ((1 + ε / 8) * |F1RealVec ξ η|) * Z :=
              mul_le_mul_of_nonneg_right hf1_hi hZ_pos.le
          _ = (1 + ε / 8) * (|F1RealVec ξ η| * Z) := by ring
          _ ≤ (1 + ε / 8) * M := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      · have htri := abs_sub_abs_le_abs_sub (F2RealVec ξ' ζ η) (F2RealVec ξ ζ η)
        have hle2 : |F2RealVec ξ ζ η| ≤ M := le_max_right _ _
        linarith only [htri, hf2_diff, hle2]
    have hM'_lo : (1 - ε / 8) * M ≤ M' := by
      rcases max_choice (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| with hm1 | hm2
      · have hM_eq : M = |F1RealVec ξ η| * Z := hm1
        calc (1 - ε / 8) * M = ((1 - ε / 8) * |F1RealVec ξ η|) * Z := by rw [hM_eq]; ring
          _ ≤ |F1RealVec ξ' η| * Z := mul_le_mul_of_nonneg_right hf1_lo hZ_pos.le
          _ ≤ M' := le_max_left _ _
      · have htri := abs_sub_abs_le_abs_sub (F2RealVec ξ ζ η) (F2RealVec ξ' ζ η)
        rw [abs_sub_comm] at htri
        have hM_eq : M = |F2RealVec ξ ζ η| := hm2
        rw [hM_eq] at hf2_diff
        have h1 : (1 - ε / 8) * |F2RealVec ξ ζ η| ≤ |F2RealVec ξ' ζ η| := by
          linarith only [htri, hf2_diff]
        rw [hM_eq]; exact h1.trans (le_max_right _ _)
    refine ⟨⟨hf1_lo, hf1_hi⟩, ?_, ?_⟩
    · calc (1 - ε / 4) * (X * M)
          ≤ ((1 - ε / 16) * (1 - ε / 8)) * (X * M) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos]) (mul_nonneg hX_pos.le hM_nn)
        _ = ((1 - ε / 16) * X) * ((1 - ε / 8) * M) := by ring
        _ ≤ realNorm2 ξ' * M' :=
            mul_le_mul hX'_lo hM'_lo (by nlinarith only [hε_hi, hM_nn]) hX'_pos.le
    · calc realNorm2 ξ' * M'
          ≤ ((1 + ε / 16) * X) * ((1 + ε / 8) * M) :=
            mul_le_mul hX'_hi hM'_hi hM'_nn (by positivity)
        _ = ((1 + ε / 16) * (1 + ε / 8)) * (X * M) := by ring
        _ ≤ (1 + ε / 4) * (X * M) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos, hε_hi])
              (mul_nonneg hX_pos.le hM_nn)
  -- Any point of `contShavedYSet B H E' ξ' ζ` with `|F1RealVec ξ η| ≤ W * realNorm2 η` lies in `S_exc`:
  have hexc_mem : ∀ η ∈ contShavedYSet B H E' ξ' ζ,
      |F1RealVec ξ η| ≤ W * realNorm2 η → η ∈ S_exc := by
    rintro η ⟨_, _, h3⟩ hle_W
    refine ⟨hle_W, ?_⟩
    let M' := max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η|
    have hM'_nn : 0 ≤ M' := le_trans (abs_nonneg _) (le_max_right _ _)
    have hη_nn := realNorm2_nonneg η
    have hη_M' : realNorm2 η ≤ (4 * realNorm2 ξ' * M') / S_min := by
      rw [le_div_iff₀ hS_pos]
      have hcr' := realNorm2_mul_abs_sQuadReal_le ξ' ζ η
      have hm := (mul_le_mul_of_nonneg_left hs'_ge hη_nn).trans hcr'
      linarith only [hm]
    have hf1_d : |F1RealVec ξ η - F1RealVec ξ' η| * Z ≤ (1 / 2 : ℝ) * M' := by
      have hf1_s : F1RealVec ξ η - F1RealVec ξ' η = -F1RealVec (ξ' - ξ) η := by
        unfold F1RealVec; change _ - (ξ'.1 * η.2 - ξ'.2 * η.1) =
          -((ξ'.1 - ξ.1) * η.2 - (ξ'.2 - ξ.2) * η.1); ring
      rw [hf1_s, abs_neg]
      calc |F1RealVec (ξ' - ξ) η| * Z
          ≤ (2 * δ_x * realNorm2 η) * Z :=
            mul_le_mul_of_nonneg_right
              ((abs_F1RealVec_le _ _).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_diff (by norm_num)) hη_nn))
              hZ_pos.le
        _ ≤ (2 * δ_x * ((4 * realNorm2 ξ' * M') / S_min)) * Z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη_M' (by positivity)) hZ_pos.le
        _ ≤ (16 * ((X * Z ^ 2 * δ_x) / S_min)) * M' := by
            have hX'_2X : realNorm2 ξ' ≤ 2 * X := by nlinarith only [hX'_hi, hε_hi, hX_pos]
            have h1 : (2 * δ_x * ((4 * realNorm2 ξ' * M') / S_min)) * Z ≤
                (2 * δ_x * ((4 * (2 * X) * M') / S_min)) * (Z ^ 2) := by
              have hZ_Z2 : Z ≤ Z ^ 2 := by nlinarith only [hZ_ge1]
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by linarith) hM'_nn) hS_pos.le)
                  (by positivity))
                hZ_Z2 hZ_pos.le (by positivity)
            calc (2 * δ_x * ((4 * realNorm2 ξ' * M') / S_min)) * Z
                ≤ (2 * δ_x * ((4 * (2 * X) * M') / S_min)) * Z ^ 2 := h1
              _ = (16 * ((X * Z ^ 2 * δ_x) / S_min)) * M' := by
                  field_simp [hS_pos.ne']; ring
        _ ≤ (16 * (ε / 64)) * M' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_S (by norm_num)) hM'_nn
        _ ≤ (1 / 2 : ℝ) * M' := mul_le_mul_of_nonneg_right (by linarith) hM'_nn
    have hf2_d : |F2RealVec ξ ζ η - F2RealVec ξ' ζ η| ≤ (1 / 2 : ℝ) * M' := by
      have hf2_s : F2RealVec ξ ζ η - F2RealVec ξ' ζ η = -F2RealVec (ξ' - ξ) ζ η := by
        unfold F2RealVec; change _ - (ξ'.1 * η.1 * ζ.2 - ξ'.2 * η.2 * ζ.1) =
          -((ξ'.1 - ξ.1) * η.1 * ζ.2 - (ξ'.2 - ξ.2) * η.2 * ζ.1); ring
      rw [hf2_s, abs_neg]
      have hX'_2X : realNorm2 ξ' ≤ 2 * X := by nlinarith only [hX'_hi, hε_hi, hX_pos]
      calc |F2RealVec (ξ' - ξ) ζ η|
          ≤ 2 * δ_x * Z * realNorm2 η :=
            (abs_F2RealVec_le _ _ _).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_diff (by norm_num))
                  hZ_pos.le) hη_nn)
        _ ≤ 2 * δ_x * Z * ((4 * (2 * X) * M') / S_min) :=
            mul_le_mul_of_nonneg_left
              (hη_M'.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) hM'_nn) hS_pos.le))
              (by positivity)
        _ ≤ (16 * ((X * Z ^ 2 * δ_x) / S_min)) * M' := by
            have hZ_Z2 : Z ≤ Z ^ 2 := by nlinarith only [hZ_ge1]
            have h1 : 2 * δ_x * Z * ((4 * (2 * X) * M') / S_min) ≤
                2 * δ_x * Z ^ 2 * ((4 * (2 * X) * M') / S_min) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZ_Z2 (by positivity)) (by positivity)
            calc 2 * δ_x * Z * ((4 * (2 * X) * M') / S_min)
                ≤ 2 * δ_x * Z ^ 2 * ((4 * (2 * X) * M') / S_min) := h1
              _ = (16 * ((X * Z ^ 2 * δ_x) / S_min)) * M' := by field_simp [hS_pos.ne']; ring
        _ ≤ (16 * (ε / 64)) * M' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_S (by norm_num)) hM'_nn
        _ ≤ (1 / 2 : ℝ) * M' := mul_le_mul_of_nonneg_right (by linarith) hM'_nn
    have hM_le_2M' : max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ (3 / 2 : ℝ) * M' := by
      refine max_le ?_ ?_
      · have htri := abs_sub_abs_le_abs_sub (F1RealVec ξ η) (F1RealVec ξ' η)
        have hm := mul_le_mul_of_nonneg_right htri hZ_pos.le
        rw [sub_mul] at hm
        have hm2 : |F1RealVec ξ' η| * Z ≤ M' := le_max_left _ _
        linarith only [hm, hf1_d, hm2]
      · have htri := abs_sub_abs_le_abs_sub (F2RealVec ξ ζ η) (F2RealVec ξ' ζ η)
        have hm2 : |F2RealVec ξ' ζ η| ≤ M' := le_max_right _ _
        linarith only [htri, hf2_d, hm2]
    have hX_le_2X' : X ≤ (4 / 3 : ℝ) * realNorm2 ξ' := by nlinarith only [hX'_lo, hε_hi, hX_pos]
    calc X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|
        ≤ ((4 / 3 : ℝ) * realNorm2 ξ') * realNorm2 η * Z * ((3 / 2 : ℝ) * M') :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX_le_2X' hη_nn) hZ_pos.le)
            hM_le_2M' (le_trans (abs_nonneg _) (le_max_right _ _)) (by positivity)
      _ = 2 * (realNorm2 ξ' * realNorm2 η * Z * M') := by ring
      _ ≤ 2 * (E' * H) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 2 * (((1 + ε / 8) * E) * H) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE'_hi hH_pos.le) (by norm_num)
      _ ≤ 4 * E * H := by
          have hEH_nn : 0 ≤ E * H := mul_nonneg hE_pos.le hH_pos.le
          nlinarith only [hε_hi, hEH_nn]
  -- Rescaled outer/inner sets via `r • contParamYSet R_y ...`:
  let Rf_lo := (1 - ε / 2) * R_f
  let Rf_hi := (1 + ε / 2) * R_f
  let H_lo := (1 - ε) * H
  let H_hi := (1 + ε) * H
  have hRy_r : (K_diag B : ℝ) * realNorm2 ξ' = r * R_y := by
    dsimp [r, R_y]; field_simp [hX_pos.ne']
  have hsub_upper :
      contShavedYSet B H E' ξ' ζ ⊆
        contParamYSet (r * R_y) (r * Rf_lo) (r ^ 2 * H_hi) E ξ ζ ∪ S_exc := by
    intro η hη
    by_cases hW_case : |F1RealVec ξ η| ≤ W * realNorm2 η
    · exact Or.inr (hexc_mem η hη hW_case)
    · push Not at hW_case
      obtain ⟨⟨hf1_lo, hf1_hi⟩, hM_lo, _⟩ := hgood_cmp η hW_case
      obtain ⟨h1, h2, h3⟩ := hη
      refine Or.inl ⟨?_, ?_, ?_⟩
      · rwa [← hRy_r]
      · have hrf : r * Rf_lo * (1 + ε / 8) ≤ (K_w B : ℝ) * E' := by
          dsimp [Rf_lo, R_f]
          have hfac : r * (1 - ε / 2) * (1 + ε / 8) ≤ 1 - ε / 8 := by
            calc r * (1 - ε / 2) * (1 + ε / 8)
                ≤ (1 + ε / 16) * ((1 - ε / 2) * (1 + ε / 8)) := by
                  have h1 : r * ((1 - ε / 2) * (1 + ε / 8)) ≤
                      (1 + ε / 16) * ((1 - ε / 2) * (1 + ε / 8)) :=
                    mul_le_mul_of_nonneg_right hr_hi (by nlinarith only [hε_pos, hε_hi])
                  linarith only [h1]
              _ ≤ (1 + ε / 16) * (1 - ε / 4) :=
                  mul_le_mul_of_nonneg_left (by nlinarith only [hε_pos, hε_hi]) (by linarith)
              _ ≤ 1 - ε / 8 := by nlinarith only [hε_pos, hε_hi]
          calc r * ((1 - ε / 2) * ((K_w B : ℝ) * E)) * (1 + ε / 8)
              = (r * (1 - ε / 2) * (1 + ε / 8)) * ((K_w B : ℝ) * E) := by ring
            _ ≤ (1 - ε / 8) * ((K_w B : ℝ) * E) :=
                mul_le_mul_of_nonneg_right hfac (by positivity)
            _ = (K_w B : ℝ) * ((1 - ε / 8) * E) := by ring
            _ ≤ (K_w B : ℝ) * E' := mul_le_mul_of_nonneg_left hE'_lo (Nat.cast_nonneg _)
        have hlt : r * Rf_lo * (1 + ε / 8) < (1 + ε / 8) * |F1RealVec ξ η| :=
          lt_of_le_of_lt hrf (lt_of_lt_of_le h2 hf1_hi)
        have hpos18 : 0 < 1 + ε / 8 := by linarith
        exact lt_of_mul_lt_mul_left (by linarith only [hlt]) hpos18.le
      · have hη_nn := realNorm2_nonneg η
        have h1m :
            (1 - ε / 4) * (X * realNorm2 η * Z *
                max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) ≤
              (1 + ε / 8) * (E * H) := by
          calc (1 - ε / 4) * (X * realNorm2 η * Z *
                  max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)
              = (realNorm2 η * Z) * ((1 - ε / 4) * (X *
                  max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)) := by ring
            _ ≤ (realNorm2 η * Z) * (realNorm2 ξ' *
                  max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η|) :=
                mul_le_mul_of_nonneg_left hM_lo (mul_nonneg hη_nn hZ_pos.le)
            _ = realNorm2 ξ' * realNorm2 η * Z *
                  max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η| := by ring
            _ ≤ E' * H := h3
            _ ≤ ((1 + ε / 8) * E) * H := mul_le_mul_of_nonneg_right hE'_hi hH_pos.le
            _ = (1 + ε / 8) * (E * H) := by ring
        have hfac : 1 + ε / 8 ≤ (1 - ε / 4) * r ^ 2 * (1 + ε) := by
          have hr2 : 1 - ε / 8 ≤ r ^ 2 := (sq_bounds_of_close_to_one hε_pos hε_hi hr_lo hr_hi).1
          calc 1 + ε / 8
              ≤ (1 - ε / 2) * (1 + ε) := by nlinarith only [hε_pos, hε_hi]
            _ ≤ ((1 - ε / 4) * (1 - ε / 8)) * (1 + ε) :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos, hε_hi]) (by linarith)
            _ ≤ ((1 - ε / 4) * r ^ 2) * (1 + ε) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr2 (by linarith)) (by linarith)
            _ = (1 - ε / 4) * r ^ 2 * (1 + ε) := by ring
        have h2m : (1 + ε / 8) * (E * H) ≤ (1 - ε / 4) * (E * (r ^ 2 * H_hi)) := by
          dsimp [H_hi]
          calc (1 + ε / 8) * (E * H)
              ≤ ((1 - ε / 4) * r ^ 2 * (1 + ε)) * (E * H) :=
                mul_le_mul_of_nonneg_right hfac (by positivity)
            _ = (1 - ε / 4) * (E * (r ^ 2 * ((1 + ε) * H))) := by ring
        exact le_of_mul_le_mul_left (h1m.trans h2m) (by linarith : 0 < 1 - ε / 4)
  have hsub_lower :
      contParamYSet (r * R_y) (r * Rf_hi) (r ^ 2 * H_lo) E ξ ζ \ S_exc ⊆
        contShavedYSet B H E' ξ' ζ := by
    rintro η ⟨⟨h1, h2, h3⟩, hnot_exc⟩
    have hη_nn := realNorm2_nonneg η
    have hW_lt : W * realNorm2 η < |F1RealVec ξ η| := by
      by_contra hle
      refine hnot_exc ⟨le_of_not_gt hle, ?_⟩
      have hr2_le : r ^ 2 * H_lo ≤ 4 * H := by
        have hr2 : r ^ 2 ≤ 2 := (sq_bounds_of_close_to_one hε_pos hε_hi hr_lo hr_hi).2.trans (by linarith)
        have hHlo_le : H_lo ≤ H := by dsimp [H_lo]; nlinarith only [hε_pos, hH_pos]
        have hHlo_nn : 0 ≤ H_lo := by dsimp [H_lo]; nlinarith only [hε_hi, hH_pos]
        calc r ^ 2 * H_lo ≤ 2 * H_lo := mul_le_mul_of_nonneg_right hr2 hHlo_nn
          _ ≤ 2 * H := mul_le_mul_of_nonneg_left hHlo_le (by norm_num)
          _ ≤ 4 * H := by linarith only [hH_pos]
      exact h3.trans (by nlinarith only [hr2_le, hE_pos])
    obtain ⟨⟨hf1_lo, _⟩, _, hM_hi⟩ := hgood_cmp η hW_lt
    refine ⟨?_, ?_, ?_⟩
    · rwa [hRy_r]
    · have hrf : (K_w B : ℝ) * E' ≤ (1 - ε / 8) * (r * Rf_hi) := by
        dsimp [Rf_hi, R_f]
        have hfac : 1 + ε / 8 ≤ (1 - ε / 8) * r * (1 + ε / 2) := by
          calc 1 + ε / 8
              ≤ (1 - ε / 4) * (1 + ε / 2) := by nlinarith only [hε_pos, hε_hi]
            _ ≤ ((1 - ε / 8) * (1 - ε / 16)) * (1 + ε / 2) :=
                mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos]) (by linarith)
            _ ≤ ((1 - ε / 8) * r) * (1 + ε / 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr_lo (by linarith)) (by linarith)
        calc (K_w B : ℝ) * E'
            ≤ (K_w B : ℝ) * ((1 + ε / 8) * E) :=
              mul_le_mul_of_nonneg_left hE'_hi (Nat.cast_nonneg _)
          _ = (1 + ε / 8) * ((K_w B : ℝ) * E) := by ring
          _ ≤ ((1 - ε / 8) * r * (1 + ε / 2)) * ((K_w B : ℝ) * E) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = (1 - ε / 8) * (r * ((1 + ε / 2) * ((K_w B : ℝ) * E))) := by ring
      have hpos18 : 0 < 1 - ε / 8 := by linarith
      exact lt_of_le_of_lt hrf ((mul_lt_mul_of_pos_left h2 hpos18).trans_le hf1_lo)
    · have hfac : (1 + ε / 4) * r ^ 2 * (1 - ε) ≤ 1 - ε / 8 := by
        have hr2 : r ^ 2 ≤ 1 + ε / 4 := (sq_bounds_of_close_to_one hε_pos hε_hi hr_lo hr_hi).2
        calc (1 + ε / 4) * r ^ 2 * (1 - ε)
            ≤ ((1 + ε / 4) * (1 + ε / 4)) * (1 - ε) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hr2 (by linarith)) (by linarith)
          _ ≤ (1 + (5 / 8 : ℝ) * ε) * (1 - ε) :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hε_pos, hε_hi]) (by linarith)
          _ ≤ 1 - ε / 8 := by nlinarith only [hε_pos, hε_hi]
      calc realNorm2 ξ' * realNorm2 η * Z *
              max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η|
          = (realNorm2 η * Z) * (realNorm2 ξ' *
              max (|F1RealVec ξ' η| * Z) |F2RealVec ξ' ζ η|) := by ring
        _ ≤ (realNorm2 η * Z) * ((1 + ε / 4) * (X *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|)) :=
            mul_le_mul_of_nonneg_left hM_hi (mul_nonneg hη_nn hZ_pos.le)
        _ = (1 + ε / 4) * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
        _ ≤ (1 + ε / 4) * (E * (r ^ 2 * H_lo)) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = ((1 + ε / 4) * r ^ 2 * (1 - ε)) * (E * H) := by dsimp [H_lo]; ring
        _ ≤ (1 - ε / 8) * (E * H) := mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = ((1 - ε / 8) * E) * H := by ring
        _ ≤ E' * H := mul_le_mul_of_nonneg_right hE'_lo hH_pos.le
  exact ⟨hr_pos, hr_lo, hr_hi, hS_exc_vol, hS_exc_fin, hsub_upper, hsub_lower⟩

/-- **Perturbation Theorem 2.2 (`(ξ, E)` Perturbation at Fixed `ζ`)**:
Outside the thin `sQuadReal` strip `|sQuadReal ζ ξ| ≥ S_min > 0`, if `‖ξ' - ξ‖_∞ ≤ δ_x` and
`|E' - E| ≤ (ε / 8) * E` with `0 < ε ≤ 1 / 16`, `0 < W ≤ ‖ξ‖_∞`, `δ_x ≤ (ε / 16) * W`, and
`(‖ξ‖_∞ * ‖ζ‖_∞² * δ_x) / S_min ≤ ε / 64`, then
`|contShavedYArea B H E' ξ' ζ - contShavedYArea B H E ξ ζ| ≤
  (6000 * ε * E * H * log B) / (‖ξ‖_∞² * ‖ζ‖_∞²) +
  (32 * W * E * H) / (‖ξ‖_∞ * ‖ζ‖_∞ * S_min)`. -/
theorem abs_contShavedYArea_sub_of_xi_perturb {B H E E' δ_x W S_min ε : ℝ}
    (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H) (hH_hi : H ≤ 2 * B)
    (hE : 1 ≤ E) (hW_pos : 0 < W) (hS_pos : 0 < S_min)
    {ξ ξ' ζ : ℝ × ℝ} (hξ : 1 ≤ realNorm2 ξ) (hζ : 2 ≤ realNorm2 ζ)
    (hW_le : W ≤ realNorm2 ξ) (hs_ge : S_min ≤ |sQuadReal ζ ξ|)
    (hξ_diff : realNorm2 (ξ' - ξ) ≤ δ_x)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 16)
    (hδ_W : δ_x ≤ (ε / 16) * W)
    (hδ_S : (realNorm2 ξ * (realNorm2 ζ) ^ 2 * δ_x) / S_min ≤ ε / 64)
    (hE_diff : |E' - E| ≤ (ε / 8) * E) :
    |contShavedYArea B H E' ξ' ζ - contShavedYArea B H E ξ ζ| ≤
      (6000 * ε * E * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) +
        (32 * W * E * H) / (realNorm2 ξ * realNorm2 ζ * S_min) := by
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hKw_ge2 : (2 : ℝ) ≤ (K_w B : ℝ) := by
    unfold K_w
    have hpow : (2 : ℝ) ≤ (Real.log B) ^ 60 := by
      calc (2 : ℝ) ≤ (Real.log B) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (Real.log B) ^ 60 := pow_le_pow_right₀ (by linarith) (by omega)
    exact_mod_cast Nat.le_floor hpow
  have hKd_ge1 : (1 : ℝ) ≤ (K_diag B : ℝ) := by exact_mod_cast K_diag_ge_one_xz hB
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let R_y := (K_diag B : ℝ) * X
  let R_f := (K_w B : ℝ) * E
  let r : ℝ := realNorm2 ξ' / X
  let S_exc : Set (ℝ × ℝ) :=
    { η : ℝ × ℝ |
      |F1RealVec ξ η| ≤ W * realNorm2 η ∧
      X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ 4 * E * H }
  let Rf_lo := (1 - ε / 2) * R_f
  let Rf_hi := (1 + ε / 2) * R_f
  let H_lo := (1 - ε) * H
  let H_hi := (1 + ε) * H
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hξ
  have hZ_ge1 : 1 ≤ Z := by linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ_ge1
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE
  have hRy_ge : X ≤ R_y := le_mul_of_one_le_left hX_pos.le hKd_ge1
  have hRf_ge2 : 2 * E ≤ R_f := mul_le_mul_of_nonneg_right hKw_ge2 hE_pos.le
  obtain ⟨hr_pos, hr_lo, hr_hi, hS_exc_vol, hS_exc_fin, hsub_upper, hsub_lower⟩ :=
    xi_perturb_inclusions hB hH_pos hE hW_pos hS_pos hξ hζ hW_le hs_ge hξ_diff
      hε_pos hε_hi hδ_W hδ_S hE_diff
  -- Measure bounds from `volume_real_contParamYSet_homog`:
  have hRf_lo_ge : E ≤ Rf_lo := by
    dsimp [Rf_lo]; nlinarith only [hε_hi, hRf_ge2, hE_pos]
  have hRf_lo_pos : 0 < Rf_lo := lt_of_lt_of_le hE_pos hRf_lo_ge
  have hRf_hi_pos : 0 < Rf_hi := by dsimp [Rf_hi]; nlinarith only [hε_pos, hRf_ge2, hE_pos]
  let P_hi := contParamYSet (r * R_y) (r * Rf_lo) (r ^ 2 * H_hi) E ξ ζ
  let P_lo := contParamYSet (r * R_y) (r * Rf_hi) (r ^ 2 * H_lo) E ξ ζ
  have hP_hi_fin : volume P_hi ≠ ⊤ :=
    volume_contParamYSet_ne_top (by positivity) (mul_pos hr_pos hRf_lo_pos) _ E hX_pos hZ_pos
  have hP_lo_fin : volume P_lo ≠ ⊤ :=
    volume_contParamYSet_ne_top (by positivity) (mul_pos hr_pos hRf_hi_pos) _ E hX_pos hZ_pos
  have hxp_fin : volume (contShavedYSet B H E' ξ' ζ) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hP_hi_fin, hS_exc_fin⟩)
      ((measure_mono hsub_upper).trans (measure_union_le _ _))
  have hv_upper :
      contShavedYArea B H E' ξ' ζ ≤
        r ^ 2 * MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ) +
          MeasureTheory.volume.real S_exc := by
    have hu_fin : volume (P_hi ∪ S_exc) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hP_hi_fin, hS_exc_fin⟩) (measure_union_le _ _)
    calc contShavedYArea B H E' ξ' ζ
        ≤ MeasureTheory.volume.real (P_hi ∪ S_exc) :=
          MeasureTheory.measureReal_mono hsub_upper hu_fin
      _ ≤ MeasureTheory.volume.real P_hi + MeasureTheory.volume.real S_exc :=
          MeasureTheory.measureReal_union_le _ _
      _ = r ^ 2 * MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ) +
            MeasureTheory.volume.real S_exc := by
          dsimp [P_hi]; rw [volume_real_contParamYSet_homog hr_pos]
  have hv_lower :
      r ^ 2 * MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ) -
          MeasureTheory.volume.real S_exc ≤
        contShavedYArea B H E' ξ' ζ := by
    have hcov_lo : P_lo ⊆ (P_lo \ S_exc) ∪ S_exc := fun η h =>
      by_cases (fun he : η ∈ S_exc => Or.inr he) (fun he => Or.inl ⟨h, he⟩)
    have hdiff_fin : volume (P_lo \ S_exc) ≠ ⊤ :=
      ne_top_of_le_ne_top hP_lo_fin (measure_mono Set.sdiff_subset)
    have hu_fin : volume ((P_lo \ S_exc) ∪ S_exc) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hdiff_fin, hS_exc_fin⟩) (measure_union_le _ _)
    have h1 : MeasureTheory.volume.real P_lo ≤
        MeasureTheory.volume.real (P_lo \ S_exc) + MeasureTheory.volume.real S_exc :=
      (MeasureTheory.measureReal_mono hcov_lo hu_fin).trans (MeasureTheory.measureReal_union_le _ _)
    have h2 : MeasureTheory.volume.real (P_lo \ S_exc) ≤ contShavedYArea B H E' ξ' ζ :=
      MeasureTheory.measureReal_mono hsub_lower hxp_fin
    have h3 : MeasureTheory.volume.real P_lo =
        r ^ 2 * MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ) := by
      dsimp [P_lo]; exact volume_real_contParamYSet_homog hr_pos _ _ _ _ _ _
    linarith only [h1, h2, h3]
  -- Bound the parameter span at `(E, ξ, ζ)` plus `|r² - 1|`:
  let V_hi := MeasureTheory.volume.real (contParamYSet R_y Rf_lo H_hi E ξ ζ)
  let V_lo := MeasureTheory.volume.real (contParamYSet R_y Rf_hi H_lo E ξ ζ)
  let V_mid := contShavedYArea B H E ξ ζ
  have hV_lo_nn : 0 ≤ V_lo := MeasureTheory.measureReal_nonneg
  have hV_hi_nn : 0 ≤ V_hi := MeasureTheory.measureReal_nonneg
  have hV_hi_le : V_hi ≤ (128 * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have hHhi_2H : H_hi ≤ 2 * H := by dsimp [H_hi]; nlinarith only [hε_hi, hH_pos]
    have h1 : V_hi ≤ (64 * E * H_hi * Real.log B) / (X ^ 2 * Z ^ 2) :=
      volume_real_contParamYSet_le hB hE_pos hξ hZ_ge1 hRy_ge hRf_lo_ge
        (by dsimp [H_hi]; positivity) (by dsimp [H_hi]; nlinarith only [hε_hi, hH_hi, hH_pos])
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    calc 64 * E * H_hi * Real.log B
        ≤ 64 * E * (2 * H) * Real.log B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hHhi_2H (by positivity)) (by linarith)
      _ = 128 * E * H * Real.log B := by ring
  have hmid_le_hi : V_mid ≤ V_hi :=
    MeasureTheory.measureReal_mono
      (fun _ ⟨h1, h2, h3⟩ =>
        ⟨h1, lt_of_le_of_lt (by dsimp [Rf_lo]; nlinarith only [hε_pos, hRf_ge2, hE_pos]) h2,
          h3.trans (mul_le_mul_of_nonneg_left (by dsimp [H_hi]; nlinarith only [hε_pos, hH_pos])
            hE_pos.le)⟩)
      (volume_contParamYSet_ne_top (le_trans hX_pos.le hRy_ge) hRf_lo_pos H_hi E hX_pos hZ_pos)
  have hlo_le_mid : V_lo ≤ V_mid :=
    MeasureTheory.measureReal_mono
      (fun _ ⟨h1, h2, h3⟩ =>
        ⟨h1, lt_of_le_of_lt (by dsimp [Rf_hi]; nlinarith only [hε_pos, hRf_ge2, hE_pos]) h2,
          h3.trans (mul_le_mul_of_nonneg_left (by dsimp [H_lo]; nlinarith only [hε_pos, hH_pos])
            hE_pos.le)⟩)
      (volume_contParamYSet_ne_top (le_trans hX_pos.le hRy_ge)
        (lt_of_lt_of_le hE_pos (by linarith)) H E hX_pos hZ_pos)
  have hdiff_H := volume_real_contParamYSet_diff_H_eps_le
    hB hE_pos hξ hZ_ge1 hRy_ge hRf_lo_ge hH_pos hH_hi hε_pos hε_hi
  have hdiff_Rf := volume_real_contParamYSet_diff_Rf_le
    (le_trans hX_pos.le hRy_ge) hRf_lo_pos
    (by dsimp [Rf_lo, Rf_hi]; nlinarith only [hε_pos, hRf_ge2, hE_pos] : Rf_lo ≤ Rf_hi)
    (mul_pos (by linarith) hH_pos : 0 < H_lo) hE_pos hX_pos hZ_pos
  have hRf_bound :
      (4 * (Rf_hi - Rf_lo) * E * H_lo) / (Rf_lo * X ^ 2 * Z ^ 2) ≤
        (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have h1 : Rf_hi - Rf_lo = ε * R_f := by dsimp [Rf_hi, Rf_lo]; ring
    have h2 : (1 / 2 : ℝ) * R_f ≤ Rf_lo := by
      dsimp [Rf_lo]; nlinarith only [hε_hi, hRf_ge2, hE_pos]
    have hHlo_le : H_lo ≤ H := by dsimp [H_lo]; nlinarith only [hε_pos, hH_pos]
    rw [h1]
    calc (4 * (ε * R_f) * E * H_lo) / (Rf_lo * X ^ 2 * Z ^ 2)
        ≤ (4 * (ε * R_f) * E * H) / (((1 / 2 : ℝ) * R_f) * X ^ 2 * Z ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hHlo_le (by positivity))
            (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg X))
              (sq_nonneg Z))
      _ = (((1 / 2 : ℝ) * R_f) * (8 * ε * E * H)) /
            (((1 / 2 : ℝ) * R_f) * (X ^ 2 * Z ^ 2)) := by ring
      _ = (8 * ε * E * H) / (X ^ 2 * Z ^ 2) :=
          mul_div_mul_left _ _
            (mul_ne_zero (by norm_num) (lt_of_lt_of_le (by positivity) hRf_ge2).ne')
      _ ≤ (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hEH_pos : 0 < ε * E * H := by positivity
          nlinarith only [hL, hEH_pos]
  have hr2_hi : r ^ 2 ≤ 1 + ε / 4 := (sq_bounds_of_close_to_one hε_pos hε_hi hr_lo hr_hi).2
  have hr2_lo : 1 - ε / 4 ≤ r ^ 2 :=
    (by linarith : 1 - ε / 4 ≤ 1 - ε / 8).trans (sq_bounds_of_close_to_one hε_pos hε_hi hr_lo hr_hi).1
  have hup_diff :
      r ^ 2 * V_hi - V_mid ≤ (6000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have h1 : r ^ 2 * V_hi - V_mid ≤ (V_hi - V_lo) + (ε / 4) * V_hi := by
      have hm := mul_le_mul_of_nonneg_right hr2_hi hV_hi_nn
      linarith only [hm, hlo_le_mid]
    have h2 : (V_hi - V_lo) + (ε / 4) * V_hi ≤
        (4096 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
        (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
        (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
      have hrV : (ε / 4) * V_hi ≤ (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
        calc (ε / 4) * V_hi
            ≤ (ε / 4) * ((128 * E * H * Real.log B) / (X ^ 2 * Z ^ 2)) :=
              mul_le_mul_of_nonneg_left hV_hi_le (by linarith)
          _ = (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by ring
      linarith only [hdiff_H, hdiff_Rf, hRf_bound, hrV]
    have h3 :
        (4096 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
        (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
        (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) ≤
          (6000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hEH_pos : 0 < ε * E * H * Real.log B := by positivity
      linarith only [hEH_pos]
    linarith only [h1, h2, h3]
  have hlo_diff :
      V_mid - r ^ 2 * V_lo ≤ (6000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
    have h1 : V_mid - r ^ 2 * V_lo ≤ (V_hi - V_lo) + (ε / 4) * V_hi := by
      have hm := mul_le_mul_of_nonneg_right hr2_lo hV_lo_nn
      have hV_le : V_lo ≤ V_hi := hlo_le_mid.trans hmid_le_hi
      have hm2 : (ε / 4) * V_lo ≤ (ε / 4) * V_hi :=
        mul_le_mul_of_nonneg_left hV_le (by linarith)
      linarith only [hm, hm2, hmid_le_hi]
    have h2 : (V_hi - V_lo) + (ε / 4) * V_hi ≤
        (6000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
      have hrV : (ε / 4) * V_hi ≤ (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
        calc (ε / 4) * V_hi
            ≤ (ε / 4) * ((128 * E * H * Real.log B) / (X ^ 2 * Z ^ 2)) :=
              mul_le_mul_of_nonneg_left hV_hi_le (by linarith)
          _ = (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by ring
      have h3 :
          (4096 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
          (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) +
          (32 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) ≤
            (6000 * ε * E * H * Real.log B) / (X ^ 2 * Z ^ 2) := by
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hEH_pos : 0 < ε * E * H * Real.log B := by positivity
        linarith only [hEH_pos]
      linarith only [hdiff_H, hdiff_Rf, hRf_bound, hrV, h3]
    linarith only [h1, h2]
  rw [abs_le]
  exact ⟨by linarith only [hv_lower, hlo_diff, hS_exc_vol],
    by linarith only [hv_upper, hup_diff, hS_exc_vol]⟩


/-! ### Section 3: 2D Gauss–Lagrange Basis Reduction & Unit Parallelogram Tiling -/

/-- A pair `(u, w) ∈ (ℤ × ℤ)²` is a `ℤ`-basis of the congruence sublattice
`{ p ∈ ℤ × ℤ | (m : ℤ) ∣ F1Int v p }` with skew-determinant `|F1Int u w| = m`. -/
def IsSublatticeBasis (v : ℤ × ℤ) (m : ℕ) (u w : ℤ × ℤ) : Prop :=
  (∀ p : ℤ × ℤ, ((m : ℤ) ∣ F1Int v p) ↔
    ∃ a b : ℤ, p = (a * u.1 + b * w.1, a * u.2 + b * w.2)) ∧
  (F1Int u w).natAbs = m

private def eucEnergy2 (u w : ℤ × ℤ) : ℕ :=
  u.1.natAbs ^ 2 + u.2.natAbs ^ 2 + w.1.natAbs ^ 2 + w.2.natAbs ^ 2

private lemma eucSqReal_eq_natCast (p : ℤ × ℤ) :
    (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
  have h1 : (p.1 : ℝ) ^ 2 = ((p.1.natAbs : ℕ) : ℝ) ^ 2 := by
    rcases Int.natAbs_eq p.1 with h | h
    · have hr := congrArg (Int.cast : ℤ → ℝ) h; rw [Int.cast_natCast] at hr; rw [hr]
    · have hr := congrArg (Int.cast : ℤ → ℝ) h; rw [Int.cast_neg, Int.cast_natCast] at hr
      rw [hr]; ring
  have h2 : (p.2 : ℝ) ^ 2 = ((p.2.natAbs : ℕ) : ℝ) ^ 2 := by
    rcases Int.natAbs_eq p.2 with h | h
    · have hr := congrArg (Int.cast : ℤ → ℝ) h; rw [Int.cast_natCast] at hr; rw [hr]
    · have hr := congrArg (Int.cast : ℤ → ℝ) h; rw [Int.cast_neg, Int.cast_natCast] at hr
      rw [hr]; ring
  push_cast
  rw [h1, h2]

private lemma exists_sublatticeBasis {v : ℤ × ℤ} (hv : Int.gcd v.1 v.2 = 1) (m : ℕ) :
    ∃ u w : ℤ × ℤ, IsSublatticeBasis v m u w := by
  let q₀ := bezoutPartner v
  have hdet0 : F1Int v q₀ = 1 := F1Int_bezoutPartner hv
  let u₀ : ℤ × ℤ := v
  let w₀ : ℤ × ℤ := ((m : ℤ) * q₀.1, (m : ℤ) * q₀.2)
  refine ⟨u₀, w₀, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨b, hb⟩
      set a := F1Int p q₀
      have hsd : p = (F1Int v p * q₀.1 + a * v.1, F1Int v p * q₀.2 + a * v.2) :=
        sl2_decomp_eq hdet0 p
      refine ⟨a, b, ?_⟩
      dsimp [u₀, w₀]
      rw [hb] at hsd
      rw [hsd]
      ext <;> dsimp <;> ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨b, ?_⟩
      dsimp [u₀, w₀]
      calc F1Int v (a * v.1 + b * ((m : ℤ) * q₀.1), a * v.2 + b * ((m : ℤ) * q₀.2))
          = (m : ℤ) * b * F1Int v q₀ := by unfold F1Int; dsimp; ring
        _ = (m : ℤ) * b := by rw [hdet0, mul_one]
  · have hF : F1Int u₀ w₀ = (m : ℤ) := by
      calc F1Int v ((m : ℤ) * q₀.1, (m : ℤ) * q₀.2)
          = (m : ℤ) * F1Int v q₀ := by unfold F1Int; dsimp; ring
        _ = (m : ℤ) := by rw [hdet0, mul_one]
    rw [hF, Int.natAbs_natCast]

private lemma isSublatticeBasis_swap {v u w : ℤ × ℤ} {m : ℕ}
    (h : IsSublatticeBasis v m u w) : IsSublatticeBasis v m w u := by
  refine ⟨fun p => (h.1 p).trans ?_, ?_⟩
  · constructor
    · rintro ⟨a, b, hp⟩; exact ⟨b, a, by rw [hp]; ext <;> dsimp <;> ring⟩
    · rintro ⟨b, a, hp⟩; exact ⟨a, b, by rw [hp]; ext <;> dsimp <;> ring⟩
  · rw [F1Int_swap, Int.natAbs_neg]; exact h.2

private lemma isSublatticeBasis_neg_left {v u w : ℤ × ℤ} {m : ℕ}
    (h : IsSublatticeBasis v m u w) : IsSublatticeBasis v m (-u.1, -u.2) w := by
  refine ⟨fun p => (h.1 p).trans ?_, ?_⟩
  · constructor
    · rintro ⟨a, b, hp⟩; exact ⟨-a, b, by rw [hp]; ext <;> dsimp <;> ring⟩
    · rintro ⟨a, b, hp⟩; exact ⟨-a, b, by rw [hp]; ext <;> dsimp <;> ring⟩
  · have hF : F1Int (-u.1, -u.2) w = -F1Int u w := by unfold F1Int; dsimp; ring
    rw [hF, Int.natAbs_neg]; exact h.2

private lemma isSublatticeBasis_add_right {v u w : ℤ × ℤ} {m : ℕ} (k : ℤ)
    (h : IsSublatticeBasis v m u w) :
    IsSublatticeBasis v m u (w.1 + k * u.1, w.2 + k * u.2) := by
  refine ⟨fun p => (h.1 p).trans ?_, ?_⟩
  · constructor
    · rintro ⟨a, b, hp⟩
      exact ⟨a - k * b, b, by rw [hp]; ext <;> dsimp <;> ring⟩
    · rintro ⟨a, b, hp⟩
      exact ⟨a + k * b, b, by rw [hp]; ext <;> dsimp <;> ring⟩
  · have hF : F1Int u (w.1 + k * u.1, w.2 + k * u.2) = F1Int u w := by
      unfold F1Int; dsimp; ring
    rw [hF]; exact h.2

/-- **2D Gauss–Lagrange Basis Reduction Theorem**:
For every primitive `v ∈ ℤ × ℤ` (`Int.gcd v₁ v₂ = 1`) and modulus `m ≥ 1`, there exists an
oriented `ℤ`-basis `(u, w)` of `{ p ∈ ℤ × ℤ | (m : ℤ) ∣ F1Int v p }` satisfying:
1. `F1Int u w = (m : ℤ)` and `(m : ℤ) ∣ F1Int v u`,
2. `1 ≤ MaxNorm2 u`, `(MaxNorm2 u : ℝ) ≤ √(2 m)`, `(MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ)`,
3. `(1 / 2) * ‖u‖_∞ * ‖w‖_∞ ≤ m` and `‖u‖_∞ * ‖w‖_∞ ≤ 2 * m`,
4. `∀ a b : ℝ, (1 / 2) * max (|a| * ‖u‖_∞) (|b| * ‖w‖_∞) ≤ ‖a u + b w‖_∞`. -/
theorem exists_gaussReducedBasis {v : ℤ × ℤ} (hv : Int.gcd v.1 v.2 = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ u w : ℤ × ℤ,
      IsSublatticeBasis v m u w ∧
      F1Int u w = (m : ℤ) ∧
      ((m : ℤ) ∣ F1Int v u) ∧
      1 ≤ MaxNorm2 u ∧
      (MaxNorm2 u : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) ∧
      (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ) ∧
      (1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) ≤ (m : ℝ) ∧
      (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) ≤ 2 * (m : ℝ) ∧
      (∀ a b : ℝ,
        (1 / 2 : ℝ) * max (|a| * (MaxNorm2 u : ℝ)) (|b| * (MaxNorm2 w : ℝ)) ≤
          realNorm2 (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b))) := by
  have hexE : ∃ E : ℕ, ∃ u w : ℤ × ℤ, IsSublatticeBasis v m u w ∧ eucEnergy2 u w = E := by
    obtain ⟨u₀, w₀, hb₀⟩ := exists_sublatticeBasis hv m
    exact ⟨eucEnergy2 u₀ w₀, u₀, w₀, hb₀, rfl⟩
  let E_min := Nat.find hexE
  obtain ⟨u₁, w₁, hbas₁, hE₁⟩ := Nat.find_spec hexE
  have hmin_E : ∀ {u' w' : ℤ × ℤ}, IsSublatticeBasis v m u' w' → E_min ≤ eucEnergy2 u' w' :=
    fun hb' => Nat.find_min' hexE ⟨_, _, hb', rfl⟩
  -- Order `(u₂, w₂)` so `‖u₂‖₂² ≤ ‖w₂‖₂²`:
  obtain ⟨u₂, w₂, hbas₂, hE₂, hle_euc⟩ :
      ∃ u₂ w₂ : ℤ × ℤ, IsSublatticeBasis v m u₂ w₂ ∧ eucEnergy2 u₂ w₂ = E_min ∧
        u₂.1.natAbs ^ 2 + u₂.2.natAbs ^ 2 ≤ w₂.1.natAbs ^ 2 + w₂.2.natAbs ^ 2 := by
    rcases le_total (u₁.1.natAbs ^ 2 + u₁.2.natAbs ^ 2)
        (w₁.1.natAbs ^ 2 + w₁.2.natAbs ^ 2) with hle | hge
    · exact ⟨u₁, w₁, hbas₁, hE₁, hle⟩
    · refine ⟨w₁, u₁, isSublatticeBasis_swap hbas₁, ?_, hge⟩
      dsimp only [E_min]; unfold eucEnergy2 at hE₁ ⊢; rw [← hE₁]; ring
  -- Orient `(u, w)` so `F1Int u w = +(m : ℤ)`:
  obtain ⟨u, w, hbas, hE, hle_u_w, hdet_pos⟩ :
      ∃ u w : ℤ × ℤ, IsSublatticeBasis v m u w ∧ eucEnergy2 u w = E_min ∧
        u.1.natAbs ^ 2 + u.2.natAbs ^ 2 ≤ w.1.natAbs ^ 2 + w.2.natAbs ^ 2 ∧
        F1Int u w = (m : ℤ) := by
    rcases Int.natAbs_eq (F1Int u₂ w₂) with hpos | hneg
    · rw [hbas₂.2] at hpos
      exact ⟨u₂, w₂, hbas₂, hE₂, hle_euc, hpos⟩
    · rw [hbas₂.2] at hneg
      refine ⟨(-u₂.1, -u₂.2), w₂, isSublatticeBasis_neg_left hbas₂, ?_, ?_, ?_⟩
      · unfold eucEnergy2 at hE₂ ⊢; simp [hE₂]
      · simpa using hle_euc
      · have hF : F1Int (-u₂.1, -u₂.2) w₂ = -F1Int u₂ w₂ := by unfold F1Int; dsimp; ring
        rw [hF, hneg, neg_neg]
  -- Test `w ± u` against `E_min` to deduce `|⟨u, w⟩| ≤ (1 / 2) ‖u‖₂²`:
  let U2 : ℝ := (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2
  let W2 : ℝ := (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2
  let D : ℝ := (u.1 : ℝ) * (w.1 : ℝ) + (u.2 : ℝ) * (w.2 : ℝ)
  have hU2_le_W2 : U2 ≤ W2 := by
    dsimp [U2, W2]
    rw [eucSqReal_eq_natCast u, eucSqReal_eq_natCast w]
    exact_mod_cast hle_u_w
  have hE_real : ((E_min : ℕ) : ℝ) = U2 + W2 := by
    rw [← hE]
    unfold eucEnergy2
    dsimp [U2, W2]
    rw [eucSqReal_eq_natCast u, eucSqReal_eq_natCast w]
    push_cast; ring
  have hdot_le : |D| ≤ (1 / 2 : ℝ) * U2 := by
    have hminus : E_min ≤ eucEnergy2 u (w.1 + (-1) * u.1, w.2 + (-1) * u.2) :=
      hmin_E (isSublatticeBasis_add_right (-1) hbas)
    have hplus : E_min ≤ eucEnergy2 u (w.1 + 1 * u.1, w.2 + 1 * u.2) :=
      hmin_E (isSublatticeBasis_add_right 1 hbas)
    have hm_r : U2 + W2 ≤ U2 + ((w.1 : ℝ) - (u.1 : ℝ)) ^ 2 + ((w.2 : ℝ) - (u.2 : ℝ)) ^ 2 := by
      have hr : ((E_min : ℕ) : ℝ) ≤
          ((eucEnergy2 u (w.1 + (-1) * u.1, w.2 + (-1) * u.2) : ℕ) : ℝ) :=
        by exact_mod_cast hminus
      rw [hE_real] at hr
      have rhs_eq :
          ((eucEnergy2 u (w.1 + (-1) * u.1, w.2 + (-1) * u.2) : ℕ) : ℝ) =
            U2 + (((w.1 + (-1) * u.1 : ℤ) : ℝ) ^ 2 + ((w.2 + (-1) * u.2 : ℤ) : ℝ) ^ 2) := by
        unfold eucEnergy2
        have h1 := eucSqReal_eq_natCast u
        have h2 := eucSqReal_eq_natCast (w.1 + (-1) * u.1, w.2 + (-1) * u.2)
        dsimp [U2] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linarith only [h1, h2]
      rw [rhs_eq] at hr
      push_cast at hr
      linarith only [hr]
    have hp_r : U2 + W2 ≤ U2 + ((w.1 : ℝ) + (u.1 : ℝ)) ^ 2 + ((w.2 : ℝ) + (u.2 : ℝ)) ^ 2 := by
      have hr : ((E_min : ℕ) : ℝ) ≤
          ((eucEnergy2 u (w.1 + 1 * u.1, w.2 + 1 * u.2) : ℕ) : ℝ) :=
        by exact_mod_cast hplus
      rw [hE_real] at hr
      have rhs_eq :
          ((eucEnergy2 u (w.1 + 1 * u.1, w.2 + 1 * u.2) : ℕ) : ℝ) =
            U2 + (((w.1 + 1 * u.1 : ℤ) : ℝ) ^ 2 + ((w.2 + 1 * u.2 : ℤ) : ℝ) ^ 2) := by
        unfold eucEnergy2
        have h1 := eucSqReal_eq_natCast u
        have h2 := eucSqReal_eq_natCast (w.1 + 1 * u.1, w.2 + 1 * u.2)
        dsimp [U2] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linarith only [h1, h2]
      rw [rhs_eq] at hr
      push_cast at hr
      linarith only [hr]
    have hd1 : 2 * D ≤ U2 := by
      dsimp [U2, W2, D] at hm_r ⊢; nlinarith only [hm_r]
    have hd2 : -2 * D ≤ U2 := by
      dsimp [U2, W2, D] at hp_r ⊢; nlinarith only [hp_r]
    rw [abs_le]
    exact ⟨by linarith only [hd2], by linarith only [hd1]⟩
  -- Lagrange identity `(m : ℝ)² + D² = U2 * W2`:
  have hlagrange : (m : ℝ) ^ 2 + D ^ 2 = U2 * W2 := by
    have hdet_r : (u.1 : ℝ) * (w.2 : ℝ) - (u.2 : ℝ) * (w.1 : ℝ) = (m : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hdet_pos
      unfold F1Int at this; push_cast at this; exact this
    rw [← hdet_r]
    dsimp [U2, W2, D]
    ring
  have hU2_nn : 0 ≤ U2 := by dsimp [U2]; positivity
  have hW2_nn : 0 ≤ W2 := by dsimp [W2]; positivity
  have hD2_le : D ^ 2 ≤ (1 / 4 : ℝ) * U2 * W2 := by
    have h1 : D ^ 2 ≤ ((1 / 2 : ℝ) * U2) ^ 2 := by
      rw [← sq_abs D]
      exact pow_le_pow_left₀ (abs_nonneg D) hdot_le 2
    calc D ^ 2 ≤ (1 / 4 : ℝ) * U2 * U2 := by linarith only [h1]
      _ ≤ (1 / 4 : ℝ) * U2 * W2 :=
          mul_le_mul_of_nonneg_left hU2_le_W2 (by positivity)
  have h34_UW : (3 / 4 : ℝ) * U2 * W2 ≤ (m : ℝ) ^ 2 := by
    linarith only [hlagrange, hD2_le]
  have hm2_le_UW : (m : ℝ) ^ 2 ≤ U2 * W2 := by
    have : 0 ≤ D ^ 2 := sq_nonneg D
    linarith only [hlagrange, this]
  -- Norm comparisons between `MaxNorm2` and Euclidean square:
  have hnorm_sq_bounds : ∀ p : ℤ × ℤ,
      (MaxNorm2 p : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ∧
      (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * (MaxNorm2 p : ℝ) ^ 2 := by
    intro p
    rw [← realNorm2_intCast2]
    unfold realNorm2 intCast2
    dsimp only
    constructor
    · rcases max_choice |(p.1 : ℝ)| |(p.2 : ℝ)| with hm1 | hm2
      · rw [hm1, sq_abs]; linarith [sq_nonneg (p.2 : ℝ)]
      · rw [hm2, sq_abs]; linarith [sq_nonneg (p.1 : ℝ)]
    · have h1 : (p.1 : ℝ) ^ 2 ≤ (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ 2 := by
        rw [← sq_abs (p.1 : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : (p.2 : ℝ) ^ 2 ≤ (max |(p.1 : ℝ)| |(p.2 : ℝ)|) ^ 2 := by
        rw [← sq_abs (p.2 : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith only [h1, h2]
  have hu_ne0 : u ≠ (0, 0) := by
    rintro rfl
    unfold F1Int at hdet_pos; dsimp at hdet_pos
    omega
  have hu_pos : 1 ≤ MaxNorm2 u := by
    unfold MaxNorm2
    by_contra h0
    have h1 : u.1.natAbs = 0 := by omega
    have h2 : u.2.natAbs = 0 := by omega
    exact hu_ne0 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  have hu_dvd : (m : ℤ) ∣ F1Int v u :=
    (hbas.1 u).mpr ⟨1, 0, by ext <;> dsimp <;> ring⟩
  have hU_sq := hnorm_sq_bounds u
  have hW_sq := hnorm_sq_bounds w
  have hu_le_sqrt2m : (MaxNorm2 u : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
    have h1 : ((MaxNorm2 u : ℝ) ^ 2) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
      have hU4 : (MaxNorm2 u : ℝ) ^ 4 ≤ U2 * W2 := by
        calc (MaxNorm2 u : ℝ) ^ 4 = (MaxNorm2 u : ℝ) ^ 2 * (MaxNorm2 u : ℝ) ^ 2 := by ring
          _ ≤ U2 * U2 := mul_le_mul hU_sq.1 hU_sq.1 (sq_nonneg _) hU2_nn
          _ ≤ U2 * W2 := mul_le_mul_of_nonneg_left hU2_le_W2 hU2_nn
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith only [hU4, h34_UW, hm_ge1]
    have h2 : (MaxNorm2 u : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      nlinarith only [h1, sq_nonneg (MaxNorm2 u : ℝ), show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity]
    rw [← Real.sqrt_sq (Nat.cast_nonneg (MaxNorm2 u))]
    exact Real.sqrt_le_sqrt h2
  have hu_le_2w : (MaxNorm2 u : ℝ) ≤ 2 * (MaxNorm2 w : ℝ) := by
    have h1 : (MaxNorm2 u : ℝ) ^ 2 ≤ (2 * (MaxNorm2 w : ℝ)) ^ 2 := by
      have := hU_sq.1.trans (hU2_le_W2.trans hW_sq.2)
      nlinarith only [this, sq_nonneg (MaxNorm2 w : ℝ)]
    have hnn : 0 ≤ 2 * (MaxNorm2 w : ℝ) := by positivity
    have hu_nn : (0 : ℝ) ≤ (MaxNorm2 u : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1, hu_nn, hnn]
  have hhalf_uw_le_m : (1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) ≤ (m : ℝ) := by
    have h2 : ((1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hUW : (MaxNorm2 u : ℝ) ^ 2 * (MaxNorm2 w : ℝ) ^ 2 ≤ U2 * W2 :=
        mul_le_mul hU_sq.1 hW_sq.1 (sq_nonneg _) hU2_nn
      nlinarith only [hUW, h34_UW]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith only [h2, show 0 ≤ (1 / 2 : ℝ) * (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) by positivity,
      hm_nn]
  have huw_le_2m : (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) ≤ 2 * (m : ℝ) := by
    have h2 : ((MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ)) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
      have hUW : (MaxNorm2 u : ℝ) ^ 2 * (MaxNorm2 w : ℝ) ^ 2 ≤ U2 * W2 :=
        mul_le_mul hU_sq.1 hW_sq.1 (sq_nonneg _) hU2_nn
      nlinarith only [hUW, h34_UW]
    nlinarith only [h2, show 0 ≤ (MaxNorm2 u : ℝ) * (MaxNorm2 w : ℝ) by positivity,
      show 0 ≤ 2 * (m : ℝ) by positivity]
  refine ⟨u, w, hbas, hdet_pos, hu_dvd, hu_pos, hu_le_sqrt2m, hu_le_2w,
    hhalf_uw_le_m, huw_le_2m, ?_⟩
  intro a b
  let z := shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ) (a, b)
  have hz_eq : z = ((u.1 : ℝ) * a + (w.1 : ℝ) * b, (u.2 : ℝ) * a + (w.2 : ℝ) * b) :=
    shearLin_apply _ _ _ _ a b
  have hz_euc : z.1 ^ 2 + z.2 ^ 2 = a ^ 2 * U2 + 2 * (a * b) * D + b ^ 2 * W2 := by
    rw [hz_eq]; dsimp [U2, W2, D]; ring
  have hz_norm : z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (realNorm2 z) ^ 2 := by
    unfold realNorm2
    have h1 : z.1 ^ 2 ≤ (max |z.1| |z.2|) ^ 2 := by
      rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h2 : z.2 ^ 2 ≤ (max |z.1| |z.2|) ^ 2 := by
      rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith only [h1, h2]
  have hquad_lb :
      (1 / 2 : ℝ) * max (a ^ 2 * U2) (b ^ 2 * W2) ≤ a ^ 2 * U2 + 2 * (a * b) * D + b ^ 2 * W2 := by
    have hab_D : -(|a| * |b| * U2) ≤ 2 * (a * b) * D := by
      have h1 : |2 * (a * b) * D| ≤ |a| * |b| * U2 := by
        have habs_eq : |2 * (a * b) * D| = (2 * |a| * |b|) * |D| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        rw [habs_eq]
        calc (2 * |a| * |b|) * |D|
            ≤ (2 * |a| * |b|) * ((1 / 2 : ℝ) * U2) :=
              mul_le_mul_of_nonneg_left hdot_le (by positivity)
          _ = |a| * |b| * U2 := by ring
      exact (abs_le.mp h1).1
    have hU_W_sqrt : |a| * |b| * U2 ≤ (1 / 2 : ℝ) * a ^ 2 * U2 + (1 / 2 : ℝ) * b ^ 2 * W2 := by
      have hsq_diff : 0 ≤ (|a| - |b|) ^ 2 * U2 := mul_nonneg (sq_nonneg _) hU2_nn
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      have hbW : b ^ 2 * U2 ≤ b ^ 2 * W2 := mul_le_mul_of_nonneg_left hU2_le_W2 (sq_nonneg b)
      nlinarith only [hsq_diff, ha2, hb2, hbW]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine max_le ?_ ?_ <;> linarith only [hab_D, hU_W_sqrt, mul_nonneg (sq_nonneg a) hU2_nn,
      mul_nonneg (sq_nonneg b) hW2_nn]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hznn : 0 ≤ realNorm2 z := realNorm2_nonneg z
  refine max_le ?_ ?_
  · have hsq_a : ((1 / 2 : ℝ) * (|a| * (MaxNorm2 u : ℝ))) ^ 2 ≤ (realNorm2 z) ^ 2 := by
      have haU : a ^ 2 * (MaxNorm2 u : ℝ) ^ 2 ≤ a ^ 2 * U2 :=
        mul_le_mul_of_nonneg_left hU_sq.1 (sq_nonneg a)
      have h1 : (1 / 2 : ℝ) * (a ^ 2 * U2) ≤ 2 * (realNorm2 z) ^ 2 := by
        have hm : a ^ 2 * U2 ≤ max (a ^ 2 * U2) (b ^ 2 * W2) := le_max_left _ _
        linarith only [hm, hquad_lb, hz_euc, hz_norm]
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      nlinarith only [haU, h1, ha2]
    have hnn_a : 0 ≤ (1 / 2 : ℝ) * (|a| * (MaxNorm2 u : ℝ)) := by positivity
    nlinarith only [hsq_a, hnn_a, hznn]
  · have hsq_b : ((1 / 2 : ℝ) * (|b| * (MaxNorm2 w : ℝ))) ^ 2 ≤ (realNorm2 z) ^ 2 := by
      have hbW : b ^ 2 * (MaxNorm2 w : ℝ) ^ 2 ≤ b ^ 2 * W2 :=
        mul_le_mul_of_nonneg_left hW_sq.1 (sq_nonneg b)
      have h1 : (1 / 2 : ℝ) * (b ^ 2 * W2) ≤ 2 * (realNorm2 z) ^ 2 := by
        have hm : b ^ 2 * W2 ≤ max (a ^ 2 * U2) (b ^ 2 * W2) := le_max_right _ _
        linarith only [hm, hquad_lb, hz_euc, hz_norm]
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith only [hbW, h1, hb2]
    have hnn_b : 0 ≤ (1 / 2 : ℝ) * (|b| * (MaxNorm2 w : ℝ)) := by positivity
    nlinarith only [hsq_b, hnn_b, hznn]

/-- Half-open fundamental parallelogram cell centered at `(a * u₁ + b * w₁, a * u₂ + b * w₂)`
under the basis linear map `L_{u, w}(s, t) = s u + t w`. -/
def sublatticeCell (u w : ℤ × ℤ) (a b : ℤ) : Set (ℝ × ℝ) :=
  (shearLin (u.1 : ℝ) (u.2 : ℝ) (w.1 : ℝ) (w.2 : ℝ)) ''
    (Set.Ioc ((a : ℝ) - 1 / 2) ((a : ℝ) + 1 / 2) ×ˢ
      Set.Ioc ((b : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2))

/-- Inverse shear linear map `(1 / m) * shearLin w₂ (-u₂) (-w₁) u₁` when `F1Int u w = m`. -/
def sublatticeInvLin (u w : ℤ × ℤ) (m : ℕ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  shearLin ((w.2 : ℝ) / (m : ℝ)) (-(u.2 : ℝ) / (m : ℝ))
    (-(w.1 : ℝ) / (m : ℝ)) ((u.1 : ℝ) / (m : ℝ))

lemma sublatticeCell_eq_preimage {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) (a b : ℤ) :
    sublatticeCell u w a b =
      (sublatticeInvLin u w m) ⁻¹'
        (Set.Ioc ((a : ℝ) - 1 / 2) ((a : ℝ) + 1 / 2) ×ˢ
          Set.Ioc ((b : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)) := by
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet_r : (u.1 : ℝ) * (w.2 : ℝ) - (u.2 : ℝ) * (w.1 : ℝ) = (m : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hdet
    unfold F1Int at this; push_cast at this; exact this
  ext ⟨x₁, x₂⟩
  simp only [sublatticeCell, sublatticeInvLin, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨⟨s, t⟩, hst, h_eq⟩
    rw [shearLin_apply] at h_eq
    rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
    rw [shearLin_apply]
    have hs : ((w.2 : ℝ) / (m : ℝ)) * ((u.1 : ℝ) * s + (w.1 : ℝ) * t) +
        (-(w.1 : ℝ) / (m : ℝ)) * ((u.2 : ℝ) * s + (w.2 : ℝ) * t) = s := by
      field_simp [hm_r]; rw [← hdet_r]; ring
    have ht : (-(u.2 : ℝ) / (m : ℝ)) * ((u.1 : ℝ) * s + (w.1 : ℝ) * t) +
        ((u.1 : ℝ) / (m : ℝ)) * ((u.2 : ℝ) * s + (w.2 : ℝ) * t) = t := by
      field_simp [hm_r]; rw [← hdet_r]; ring
    rwa [hs, ht]
  · intro hpre
    rw [shearLin_apply] at hpre
    refine ⟨sublatticeInvLin u w m (x₁, x₂), ?_, ?_⟩
    · unfold sublatticeInvLin; rwa [shearLin_apply]
    · unfold sublatticeInvLin
      rw [shearLin_apply, shearLin_apply]
      ext
      · dsimp; field_simp [hm_r]; rw [← hdet_r]; ring
      · dsimp; field_simp [hm_r]; rw [← hdet_r]; ring

lemma measurableSet_sublatticeCell {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) (a b : ℤ) :
    MeasurableSet (sublatticeCell u w a b) := by
  rw [sublatticeCell_eq_preimage hm hdet a b]
  exact (continuous_shearLin _ _ _ _).measurable (measurableSet_Ioc.prod measurableSet_Ioc)

lemma mem_sublatticeCell_self (u w : ℤ × ℤ) (a b : ℤ) :
    intCast2 (a * u.1 + b * w.1, a * u.2 + b * w.2) ∈ sublatticeCell u w a b := by
  refine ⟨((a : ℝ), (b : ℝ)), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
  rw [shearLin_apply]
  unfold intCast2
  ext <;> dsimp <;> push_cast <;> ring

lemma realNorm2_sub_center_of_mem_sublatticeCell {u w : ℤ × ℤ} {a b : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ sublatticeCell u w a b) :
    realNorm2 (p - intCast2 (a * u.1 + b * w.1, a * u.2 + b * w.2)) ≤
      (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) := by
  rcases hp with ⟨⟨s, t⟩, ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩, rfl⟩
  have hds : |s - (a : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdt : |t - (b : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [shearLin_apply]
  unfold intCast2 realNorm2
  have h1 : |((u.1 : ℝ) * s + (w.1 : ℝ) * t) - (((a * u.1 + b * w.1 : ℤ) : ℝ))| ≤
      (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) := by
    have heq : ((u.1 : ℝ) * s + (w.1 : ℝ) * t) - (((a * u.1 + b * w.1 : ℤ) : ℝ)) =
        (u.1 : ℝ) * (s - (a : ℝ)) + (w.1 : ℝ) * (t - (b : ℝ)) := by push_cast; ring
    have hu1 : |(u.1 : ℝ)| ≤ (MaxNorm2 u : ℝ) := by
      rw [← realNorm2_intCast2]; exact le_max_left _ _
    have hw1 : |(w.1 : ℝ)| ≤ (MaxNorm2 w : ℝ) := by
      rw [← realNorm2_intCast2]; exact le_max_left _ _
    rw [heq]
    calc |(u.1 : ℝ) * (s - (a : ℝ)) + (w.1 : ℝ) * (t - (b : ℝ))|
        ≤ |(u.1 : ℝ) * (s - (a : ℝ))| + |(w.1 : ℝ) * (t - (b : ℝ))| := abs_add_le _ _
      _ = |(u.1 : ℝ)| * |s - (a : ℝ)| + |(w.1 : ℝ)| * |t - (b : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ (MaxNorm2 u : ℝ) * (1 / 2 : ℝ) + (MaxNorm2 w : ℝ) * (1 / 2 : ℝ) :=
          add_le_add
            (mul_le_mul hu1 hds (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_le_mul hw1 hdt (abs_nonneg _) (Nat.cast_nonneg _))
      _ = (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) := by ring
  have h2 : |((u.2 : ℝ) * s + (w.2 : ℝ) * t) - (((a * u.2 + b * w.2 : ℤ) : ℝ))| ≤
      (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) := by
    have heq : ((u.2 : ℝ) * s + (w.2 : ℝ) * t) - (((a * u.2 + b * w.2 : ℤ) : ℝ)) =
        (u.2 : ℝ) * (s - (a : ℝ)) + (w.2 : ℝ) * (t - (b : ℝ)) := by push_cast; ring
    have hu2 : |(u.2 : ℝ)| ≤ (MaxNorm2 u : ℝ) := by
      rw [← realNorm2_intCast2]; exact le_max_right _ _
    have hw2 : |(w.2 : ℝ)| ≤ (MaxNorm2 w : ℝ) := by
      rw [← realNorm2_intCast2]; exact le_max_right _ _
    rw [heq]
    calc |(u.2 : ℝ) * (s - (a : ℝ)) + (w.2 : ℝ) * (t - (b : ℝ))|
        ≤ |(u.2 : ℝ) * (s - (a : ℝ))| + |(w.2 : ℝ) * (t - (b : ℝ))| := abs_add_le _ _
      _ = |(u.2 : ℝ)| * |s - (a : ℝ)| + |(w.2 : ℝ)| * |t - (b : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ (MaxNorm2 u : ℝ) * (1 / 2 : ℝ) + (MaxNorm2 w : ℝ) * (1 / 2 : ℝ) :=
          add_le_add
            (mul_le_mul hu2 hds (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_le_mul hw2 hdt (abs_nonneg _) (Nat.cast_nonneg _))
      _ = (1 / 2 : ℝ) * ((MaxNorm2 u : ℝ) + (MaxNorm2 w : ℝ)) := by ring
  exact max_le h1 h2

lemma volume_sublatticeCell {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) (a b : ℤ) :
    volume (sublatticeCell u w a b) = ENNReal.ofReal (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdet_r : (u.1 : ℝ) * (w.2 : ℝ) - (u.2 : ℝ) * (w.1 : ℝ) = (m : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hdet
    unfold F1Int at this; push_cast at this; exact this
  have hinv_det :
      ((w.2 : ℝ) / (m : ℝ)) * ((u.1 : ℝ) / (m : ℝ)) -
        (-(u.2 : ℝ) / (m : ℝ)) * (-(w.1 : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']; linarith only [hdet_r]
  have hinv_ne :
      ((w.2 : ℝ) / (m : ℝ)) * ((u.1 : ℝ) / (m : ℝ)) -
        (-(u.2 : ℝ) / (m : ℝ)) * (-(w.1 : ℝ) / (m : ℝ)) ≠ 0 := by
    rw [hinv_det]; positivity
  rw [sublatticeCell_eq_preimage hm hdet a b]
  unfold sublatticeInvLin
  rw [volume_preimage_shearLin hinv_ne, hinv_det, abs_of_pos (by positivity)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  have hlen1 : ((a : ℝ) + 1 / 2) - ((a : ℝ) - 1 / 2) = 1 := by ring
  have hlen2 : ((b : ℝ) + 1 / 2) - ((b : ℝ) - 1 / 2) = 1 := by ring
  rw [hlen1, hlen2, ENNReal.ofReal_one, mul_one, mul_one, one_div_one_div]

lemma volume_real_sublatticeCell {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) (a b : ℤ) :
    MeasureTheory.volume.real (sublatticeCell u w a b) = (m : ℝ) := by
  rw [MeasureTheory.measureReal_def, volume_sublatticeCell hm hdet a b,
      ENNReal.toReal_ofReal (Nat.cast_nonneg m)]

lemma pairwiseDisjoint_sublatticeCell {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) :
    Pairwise fun p q : ℤ × ℤ => Disjoint (sublatticeCell u w p.1 p.2) (sublatticeCell u w q.1 q.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [sublatticeCell_eq_preimage hm hdet a₁ b₁] at hx₁
  rw [sublatticeCell_eq_preimage hm hdet a₂ b₂] at hx₂
  obtain ⟨⟨hs₁_lo, hs₁_hi⟩, ⟨ht₁_lo, ht₁_hi⟩⟩ := hx₁
  obtain ⟨⟨hs₂_lo, hs₂_hi⟩, ⟨ht₂_lo, ht₂_hi⟩⟩ := hx₂
  have ha_eq : a₁ = a₂ := by
    have hlt1 : (a₁ : ℝ) - (a₂ : ℝ) < 1 := by linarith
    have hlt2 : (a₂ : ℝ) - (a₁ : ℝ) < 1 := by linarith
    have hi1 : a₁ - a₂ < 1 := by exact_mod_cast hlt1
    have hi2 : a₂ - a₁ < 1 := by exact_mod_cast hlt2
    omega
  have hb_eq : b₁ = b₂ := by
    have hlt1 : (b₁ : ℝ) - (b₂ : ℝ) < 1 := by linarith
    have hlt2 : (b₂ : ℝ) - (b₁ : ℝ) < 1 := by linarith
    have hi1 : b₁ - b₂ < 1 := by exact_mod_cast hlt1
    have hi2 : b₂ - b₁ < 1 := by exact_mod_cast hlt2
    omega
  exact hne (Prod.ext ha_eq hb_eq)

lemma iUnion_sublatticeCell_eq_univ {u w : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hdet : F1Int u w = (m : ℤ)) :
    (⋃ p : ℤ × ℤ, sublatticeCell u w p.1 p.2) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let y := sublatticeInvLin u w m x
  let a : ℤ := Int.ceil (y.1 - 1 / 2)
  let b : ℤ := Int.ceil (y.2 - 1 / 2)
  refine ⟨(a, b), ?_⟩
  rw [sublatticeCell_eq_preimage hm hdet a b]
  change y ∈ Set.Ioc ((a : ℝ) - 1 / 2) ((a : ℝ) + 1 / 2) ×ˢ
    Set.Ioc ((b : ℝ) - 1 / 2) ((b : ℝ) + 1 / 2)
  have ha1 : y.1 - 1 / 2 ≤ (a : ℝ) := Int.le_ceil _
  have ha2 : (a : ℝ) < (y.1 - 1 / 2) + 1 := Int.ceil_lt_add_one _
  have hb1 : y.2 - 1 / 2 ≤ (b : ℝ) := Int.le_ceil _
  have hb2 : (b : ℝ) < (y.2 - 1 / 2) + 1 := Int.ceil_lt_add_one _
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end TruthMines.FanoThreefold43Manin

end
