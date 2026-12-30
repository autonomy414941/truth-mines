module

public import TruthMines.Results.WeylBlackLens.Statement.Exterior
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubled Weyl Coordinate Asymptotics and Uniform Current Limits (§10.3–§10.4, §11.4)

This module formalizes §§10.3, 10.4, and 11.4 of the 5D vacuum black-lens
asymptotic flatness pillar `(W3)`, directly discharging:
1. `Weyl.Asymptotic` (`TruthMines.Results.WeylBlackLens.Statement.Boundary`)
2. `Weyl.TimeSlices.far` (`TruthMines.Results.WeylBlackLens.Statement.Exterior`)
3. Outer axis rod identification `AxialEnd.far` (`[(0, 1)]` / `[(1, 0)]`).

Key theorems:
- `near_mink3_inv`: quantitative inversion of `3 × 3` near-Minkowski matrices
  preserving off-diagonal decay.
- `doubled_coords_asymptotic`: from `y = 2 p q₀ (1 + O₁(l^{-α}))` and Hodge
  conjugacy `dx = *_q dy` for an asymptotically flat orbit-space metric `q`
  with reflection-even off-diagonal `q₁₂ = p q₀ O(l^{-2-α})`, proves the
  axis-factored Jacobian `∂(y, x)/∂(p, q₀)`, integrated coordinate asymptotic
  `x = q₀² - p² + O(l^{2 - γ})`, and inverse logarithmic derivative bounds.
- `PolarAsymptoticBridge.weyl_asymptotic`: derives `w.Asymptotic` uniformly up
  to both axes (`sector u v` on `0 ≤ y`) via `G = M · diag(1, p², q₀²)` and
  `D_l = diag(1, l, l)` conjugation.
- `PolarAsymptoticBridge.timeSlices_far`: derives `Weyl.TimeSlices.far`
  uniformly over all angles `t ∈ (-1, 1)` via `G = D S D` with
  `(G⁻¹)₀₀ = (S⁻¹)₀₀ → -1`.
- `outer_rod_standard_of_asymptotic`: from `w.Asymptotic`, `SimpleKernel`, and
  primitivity, proves `(e.chain d).rod (e.chain d).tip = d.standard`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics

noncomputable section

open Set Filter Topology Matrix
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumLens

/-! ## Elementary 3×3 near-diagonal matrix inversion with off-diagonal preservation -/

/-- The reference Minkowski signature matrix `diag(-1, 1, 1)`. -/
def mink3 : Mat := diagonal ![-1, 1, 1]

theorem mink3_apply (i j : Fin 3) :
    mink3 i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mink3]

theorem mink3_det : mink3.det = -1 := by
  rw [mink3, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

/-- If `B : Mat` is within `δ` of `diag(-1, 1, 1)` on the diagonal and bounded by `η`
off the diagonal (`0 ≤ δ ≤ 1/8`, `0 ≤ η ≤ 1/8`), then `|B.det + 1| ≤ 4 δ + 4 η²`,
`B.det ≠ 0`, `|B⁻¹ i i - mink3 i i| ≤ 28 (δ + η²)`, and `|B⁻¹ i j| ≤ 5 η` (`i ≠ j`). -/
theorem near_mink3_inv {B : Mat} {δ η : ℝ}
    (hδ0 : 0 ≤ δ) (hη0 : 0 ≤ η) (hδ : δ ≤ 1 / 8) (hη : η ≤ 1 / 8)
    (hdiag : ∀ i : Fin 3, |B i i - mink3 i i| ≤ δ)
    (hoff : ∀ i j : Fin 3, i ≠ j → |B i j| ≤ η) :
    |B.det + 1| ≤ 4 * δ + 4 * η ^ 2 ∧
    B.det ≠ 0 ∧
    (∀ i : Fin 3, |B⁻¹ i i - mink3 i i| ≤ 28 * (δ + η ^ 2)) ∧
    (∀ i j : Fin 3, i ≠ j → |B⁻¹ i j| ≤ 5 * η) := by
  have h00 : |B 0 0 + 1| ≤ δ := by simpa [mink3] using hdiag 0
  have h11 : |B 1 1 - 1| ≤ δ := by simpa [mink3] using hdiag 1
  have h22 : |B 2 2 - 1| ≤ δ := by simpa [mink3] using hdiag 2
  have h01 : |B 0 1| ≤ η := hoff 0 1 (by decide)
  have h02 : |B 0 2| ≤ η := hoff 0 2 (by decide)
  have h10 : |B 1 0| ≤ η := hoff 1 0 (by decide)
  have h12 : |B 1 2| ≤ η := hoff 1 2 (by decide)
  have h20 : |B 2 0| ≤ η := hoff 2 0 (by decide)
  have h21 : |B 2 1| ≤ η := hoff 2 1 (by decide)
  have hb00 : |B 0 0| ≤ 9 / 8 := by
    have := abs_le.mp h00; rw [abs_le]; constructor <;> linarith
  have hb11 : |B 1 1| ≤ 9 / 8 := by
    have := abs_le.mp h11; rw [abs_le]; constructor <;> linarith
  have hb22 : |B 2 2| ≤ 9 / 8 := by
    have := abs_le.mp h22; rw [abs_le]; constructor <;> linarith
  have hdet_formula : B.det =
      B 0 0 * B 1 1 * B 2 2 + B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 1 0 * B 2 1 -
      B 0 2 * B 1 1 * B 2 0 - B 0 1 * B 1 0 * B 2 2 - B 0 0 * B 1 2 * B 2 1 := by
    rw [Matrix.det_fin_three]; ring
  have hprod_diag : |B 0 0 * B 1 1 * B 2 2 + 1| ≤ 4 * δ := by
    have hsplit : B 0 0 * B 1 1 * B 2 2 + 1 =
        (B 0 0 + 1) * (B 1 1 * B 2 2) - (B 1 1 - 1) * B 2 2 - (B 2 2 - 1) := by ring
    rw [hsplit]
    have h1 : |(B 0 0 + 1) * (B 1 1 * B 2 2)| ≤ δ * (9 / 8 * (9 / 8)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul h00 (mul_le_mul hb11 hb22 (abs_nonneg _) (by positivity))
        (by positivity) hδ0
    have h2 : |(B 1 1 - 1) * B 2 2| ≤ δ * (9 / 8) := by
      rw [abs_mul]; exact mul_le_mul h11 hb22 (abs_nonneg _) hδ0
    have htri : |(B 0 0 + 1) * (B 1 1 * B 2 2) - (B 1 1 - 1) * B 2 2 - (B 2 2 - 1)| ≤
        |(B 0 0 + 1) * (B 1 1 * B 2 2)| + |(B 1 1 - 1) * B 2 2| + |B 2 2 - 1| := by
      linarith [abs_sub ((B 0 0 + 1) * (B 1 1 * B 2 2) - (B 1 1 - 1) * B 2 2) (B 2 2 - 1),
        abs_sub ((B 0 0 + 1) * (B 1 1 * B 2 2)) ((B 1 1 - 1) * B 2 2)]
    linarith
  have h_off3 : ∀ a b c : ℝ, |a| ≤ η → |b| ≤ η → |c| ≤ η → |a * b * c| ≤ η ^ 2 / 8 := by
    intro a b c ha hb hc
    rw [abs_mul, abs_mul]
    have h1 : |a| * |b| ≤ η * η := mul_le_mul ha hb (abs_nonneg _) hη0
    have h2 : |a| * |b| * |c| ≤ η * η * η := mul_le_mul h1 hc (abs_nonneg _) (by positivity)
    nlinarith [sq_nonneg η]
  have h_off2 : ∀ d a b : ℝ, |d| ≤ 9 / 8 → |a| ≤ η → |b| ≤ η → |d * a * b| ≤ 9 / 8 * η ^ 2 := by
    intro d a b hd ha hb
    rw [abs_mul, abs_mul]
    have h1 : |d| * |a| ≤ 9 / 8 * η := mul_le_mul hd ha (abs_nonneg _) (by positivity)
    have h2 : |d| * |a| * |b| ≤ 9 / 8 * η * η := mul_le_mul h1 hb (abs_nonneg _) (by positivity)
    nlinarith
  have hdet_bd : |B.det + 1| ≤ 4 * δ + 4 * η ^ 2 := by
    rw [hdet_formula]
    have hsplit :
        B 0 0 * B 1 1 * B 2 2 + B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 1 0 * B 2 1 -
        B 0 2 * B 1 1 * B 2 0 - B 0 1 * B 1 0 * B 2 2 - B 0 0 * B 1 2 * B 2 1 + 1 =
        (B 0 0 * B 1 1 * B 2 2 + 1) + (B 0 1 * B 1 2 * B 2 0) + (B 0 2 * B 1 0 * B 2 1) -
        (B 1 1 * B 0 2 * B 2 0) - (B 2 2 * B 0 1 * B 1 0) - (B 0 0 * B 1 2 * B 2 1) := by ring
    rw [hsplit]
    have ht1 := h_off3 _ _ _ h01 h12 h20
    have ht2 := h_off3 _ _ _ h02 h10 h21
    have ht3 := h_off2 _ _ _ hb11 h02 h20
    have ht4 := h_off2 _ _ _ hb22 h01 h10
    have ht5 := h_off2 _ _ _ hb00 h12 h21
    have htri : ∀ a b c d e f : ℝ,
        |a + b + c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
      intro a b c d e f
      calc |a + b + c - d - e - f| ≤ |a + b + c - d - e| + |f| := abs_sub _ _
        _ ≤ |a + b + c - d| + |e| + |f| := by linarith [abs_sub (a + b + c - d) e]
        _ ≤ |a + b + c| + |d| + |e| + |f| := by linarith [abs_sub (a + b + c) d]
        _ ≤ |a + b| + |c| + |d| + |e| + |f| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by linarith [abs_add_le a b]
    have htr := htri (B 0 0 * B 1 1 * B 2 2 + 1) (B 0 1 * B 1 2 * B 2 0) (B 0 2 * B 1 0 * B 2 1)
      (B 1 1 * B 0 2 * B 2 0) (B 2 2 * B 0 1 * B 1 0) (B 0 0 * B 1 2 * B 2 1)
    nlinarith [sq_nonneg η]
  have hdet_le : B.det ≤ -1 / 4 := by
    have h1 := (abs_le.mp hdet_bd).2
    nlinarith [sq_nonneg η]
  have hdet_ne : B.det ≠ 0 := by linarith
  have hdet_abs : 1 / 4 ≤ |B.det| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hinv_eq : ∀ i j : Fin 3, B⁻¹ i j = (B.adjugate i j) / B.det := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      inv_mul_eq_div]
  have hadj_diag : ∀ i : Fin 3, |B.adjugate i i + mink3 i i| ≤ 3 * δ + η ^ 2 := by
    have hd0 : |B.adjugate 0 0 + mink3 0 0| ≤ 3 * δ + η ^ 2 := by
      have h : B.adjugate 0 0 = B 1 1 * B 2 2 - B 1 2 * B 2 1 := by
        simp [Matrix.adjugate_fin_three]
      rw [h, mink3_apply]; simp only [ite_true]
      have hsplit : B 1 1 * B 2 2 - B 1 2 * B 2 1 + -1 =
          (B 1 1 - 1) * B 2 2 + (B 2 2 - 1) - B 1 2 * B 2 1 := by ring
      rw [hsplit]
      have h1 : |(B 1 1 - 1) * B 2 2| ≤ δ * (9 / 8) := by
        rw [abs_mul]; exact mul_le_mul h11 hb22 (abs_nonneg _) hδ0
      have h2 : |B 1 2 * B 2 1| ≤ η ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul h12 h21 (abs_nonneg _) hη0
      linarith [abs_sub ((B 1 1 - 1) * B 2 2 + (B 2 2 - 1)) (B 1 2 * B 2 1),
        abs_add_le ((B 1 1 - 1) * B 2 2) (B 2 2 - 1)]
    have hd1 : |B.adjugate 1 1 + mink3 1 1| ≤ 3 * δ + η ^ 2 := by
      have h : B.adjugate 1 1 = B 0 0 * B 2 2 - B 0 2 * B 2 0 := by
        simp [Matrix.adjugate_fin_three]
      rw [h, mink3_apply]; simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false]
      have hsplit : B 0 0 * B 2 2 - B 0 2 * B 2 0 + 1 =
          (B 0 0 + 1) * B 2 2 - (B 2 2 - 1) - B 0 2 * B 2 0 := by ring
      rw [hsplit]
      have h1 : |(B 0 0 + 1) * B 2 2| ≤ δ * (9 / 8) := by
        rw [abs_mul]; exact mul_le_mul h00 hb22 (abs_nonneg _) hδ0
      have h2 : |B 0 2 * B 2 0| ≤ η ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul h02 h20 (abs_nonneg _) hη0
      linarith [abs_sub ((B 0 0 + 1) * B 2 2 - (B 2 2 - 1)) (B 0 2 * B 2 0),
        abs_sub ((B 0 0 + 1) * B 2 2) (B 2 2 - 1)]
    have hd2 : |B.adjugate 2 2 + mink3 2 2| ≤ 3 * δ + η ^ 2 := by
      have h : B.adjugate 2 2 = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
        simp [Matrix.adjugate_fin_three]
      rw [h, mink3_apply]; simp only [ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false]
      have hsplit : B 0 0 * B 1 1 - B 0 1 * B 1 0 + 1 =
          (B 0 0 + 1) * B 1 1 - (B 1 1 - 1) - B 0 1 * B 1 0 := by ring
      rw [hsplit]
      have h1 : |(B 0 0 + 1) * B 1 1| ≤ δ * (9 / 8) := by
        rw [abs_mul]; exact mul_le_mul h00 hb11 (abs_nonneg _) hδ0
      have h2 : |B 0 1 * B 1 0| ≤ η ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul h01 h10 (abs_nonneg _) hη0
      linarith [abs_sub ((B 0 0 + 1) * B 1 1 - (B 1 1 - 1)) (B 0 1 * B 1 0),
        abs_sub ((B 0 0 + 1) * B 1 1) (B 1 1 - 1)]
    intro i; match i with | 0 => exact hd0 | 1 => exact hd1 | 2 => exact hd2
  have hadj_off : ∀ i j : Fin 3, i ≠ j → |B.adjugate i j| ≤ 5 / 4 * η := by
    have hpair : ∀ d a b c : ℝ, |d| ≤ 9 / 8 → |a| ≤ η → |b| ≤ η → |c| ≤ η →
        |a * d - b * c| ≤ 5 / 4 * η ∧ |b * c - a * d| ≤ 5 / 4 * η := by
      intro d a b c hd ha hb hc
      have h1 : |a * d| ≤ η * (9 / 8) := by
        rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hη0
      have h2 : |b * c| ≤ η * η := by
        rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hη0
      have h3 : η * η ≤ η / 8 := by nlinarith
      constructor
      · linarith [abs_sub (a * d) (b * c)]
      · linarith [abs_sub (b * c) (a * d)]
    have ho01 : |B.adjugate 0 1| ≤ 5 / 4 * η := by
      have h : B.adjugate 0 1 = B 0 2 * B 2 1 - B 0 1 * B 2 2 := by simp [Matrix.adjugate_fin_three]; ring
      rw [h]; exact (hpair _ _ _ _ hb22 h01 h02 h21).2
    have ho02 : |B.adjugate 0 2| ≤ 5 / 4 * η := by
      have h : B.adjugate 0 2 = B 0 1 * B 1 2 - B 0 2 * B 1 1 := by simp [Matrix.adjugate_fin_three]
      rw [h]; exact (hpair _ _ _ _ hb11 h02 h01 h12).2
    have ho10 : |B.adjugate 1 0| ≤ 5 / 4 * η := by
      have h : B.adjugate 1 0 = B 1 2 * B 2 0 - B 1 0 * B 2 2 := by simp [Matrix.adjugate_fin_three]; ring
      rw [h]; exact (hpair _ _ _ _ hb22 h10 h12 h20).2
    have ho12 : |B.adjugate 1 2| ≤ 5 / 4 * η := by
      have h : B.adjugate 1 2 = B 0 2 * B 1 0 - B 1 2 * B 0 0 := by simp [Matrix.adjugate_fin_three]; ring
      rw [h]; exact (hpair _ _ _ _ hb00 h12 h02 h10).2
    have ho20 : |B.adjugate 2 0| ≤ 5 / 4 * η := by
      have h : B.adjugate 2 0 = B 1 0 * B 2 1 - B 2 0 * B 1 1 := by simp [Matrix.adjugate_fin_three]; ring
      rw [h]; exact (hpair _ _ _ _ hb11 h20 h10 h21).2
    have ho21 : |B.adjugate 2 1| ≤ 5 / 4 * η := by
      have h : B.adjugate 2 1 = B 0 1 * B 2 0 - B 2 1 * B 0 0 := by simp [Matrix.adjugate_fin_three]; ring
      rw [h]; exact (hpair _ _ _ _ hb00 h21 h01 h20).2
    intro i j hij
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 => exact ho01
    | 0, 2 => exact ho02
    | 1, 0 => exact ho10
    | 1, 1 => exact (hij rfl).elim
    | 1, 2 => exact ho12
    | 2, 0 => exact ho20
    | 2, 1 => exact ho21
    | 2, 2 => exact (hij rfl).elim
  have hdet_lb : 1 / 4 ≤ |B.det| := by
    have h1 := (abs_le.mp hdet_bd).2
    have h2 : 4 * δ + 4 * η ^ 2 ≤ 3 / 4 := by
      have hη2 : η ^ 2 ≤ 1 / 64 := by
        have := mul_le_mul hη hη hη0 (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [sq]; linarith only [this]
      linarith only [hδ, hη2]
    have hneg : B.det ≤ -1 / 4 := by linarith only [h1, h2]
    rw [abs_of_neg (by linarith only [hneg])]; linarith only [hneg]
  refine ⟨hdet_bd, hdet_ne, ?_, ?_⟩
  · intro i
    rw [hinv_eq]
    have heq : B.adjugate i i / B.det - mink3 i i =
        ((B.adjugate i i + mink3 i i) - mink3 i i * (B.det + 1)) / B.det := by
      field_simp; ring
    rw [heq, abs_div]
    have hmi : |mink3 i i| = 1 := by fin_cases i <;> simp [mink3]
    have hnum : |(B.adjugate i i + mink3 i i) - mink3 i i * (B.det + 1)| ≤ 7 * δ + 5 * η ^ 2 := by
      have h1 := hadj_diag i
      have h2 : |mink3 i i * (B.det + 1)| ≤ 4 * δ + 4 * η ^ 2 := by
        rw [abs_mul, hmi, one_mul]; exact hdet_bd
      linarith only [h1, h2, abs_sub (B.adjugate i i + mink3 i i) (mink3 i i * (B.det + 1))]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < |B.det|)]
    have h1 : 7 * δ + 5 * η ^ 2 ≤ (28 * (δ + η ^ 2)) * (1 / 4) := by linarith only [sq_nonneg η, hδ0]
    have h2 : (28 * (δ + η ^ 2)) * (1 / 4) ≤ (28 * (δ + η ^ 2)) * |B.det| :=
      mul_le_mul_of_nonneg_left hdet_lb (by positivity)
    linarith only [hnum, h1, h2]
  · intro i j hij
    rw [hinv_eq, abs_div, div_le_iff₀ (by positivity : (0 : ℝ) < |B.det|)]
    have h1 : 5 / 4 * η = (5 * η) * (1 / 4) := by ring
    have h2 : (5 * η) * (1 / 4) ≤ (5 * η) * |B.det| :=
      mul_le_mul_of_nonneg_left hdet_lb (by linarith only [hη0])
    linarith only [hadj_off i j hij, h1, h2]

/-! ## §10.3 Doubled Weyl coordinates `(y, x)` asymptotics from `y = 2 p q₀ (1 + O₁(l^{-α}))` -/

/-- Radius in the 2D polar quadrant `(p, q₀)`. -/
def rad2 (p q₀ : ℝ) : ℝ := Real.sqrt (p ^ 2 + q₀ ^ 2)

theorem rad2_sq (p q₀ : ℝ) : (rad2 p q₀) ^ 2 = p ^ 2 + q₀ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rad2_nonneg (p q₀ : ℝ) : 0 ≤ rad2 p q₀ := Real.sqrt_nonneg _

theorem rad2_pos_of_pos {p q₀ : ℝ} (hp : 0 < p) : 0 < rad2 p q₀ :=
  Real.sqrt_pos.mpr (by positivity)

theorem rad2_le_two_mul_of_le {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ M) (hb : b ≤ M) :
    rad2 a b ≤ 2 * M := by
  have hsq : a ^ 2 + b ^ 2 ≤ (2 * M) ^ 2 := by nlinarith
  calc rad2 a b = Real.sqrt (a ^ 2 + b ^ 2) := rfl
    _ ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * M := Real.sqrt_sq (by linarith)

theorem le_rad2_left {p q₀ : ℝ} (_hp : 0 ≤ p) : p ≤ rad2 p q₀ := by
  have h : p ^ 2 ≤ (rad2 p q₀) ^ 2 := by rw [rad2_sq]; linarith [sq_nonneg q₀]
  nlinarith [rad2_nonneg p q₀]

theorem le_rad2_right {p q₀ : ℝ} (_hq : 0 ≤ q₀) : q₀ ≤ rad2 p q₀ := by
  have h : q₀ ^ 2 ≤ (rad2 p q₀) ^ 2 := by rw [rad2_sq]; linarith [sq_nonneg p]
  nlinarith [rad2_nonneg p q₀]

/-- **§10.3 Axis-factored Jacobian and integrated doubled-coordinate asymptotics**:
If `y(p, q₀) = 2 p q₀ (1 + r(p, q₀))` with `r = O₁(l^{-α})` and `dx = *_q dy` for an
asymptotically flat 2D orbit metric `q` with parity-enforced `q₁₂ = p q₀ O(l^{-2-α})`,
then on a far quadrant `{0 < p, 0 < q₀, R₁ < l}`:
1. The Jacobian factors cleanly up to both axes:
   `∂_p y = 2 q₀ a₁`, `∂_{q₀} y = 2 p a₂`, `∂_p x = -2 p a₃`, `∂_{q₀} x = 2 q₀ a₄`
   with `|aᵢ - 1| ≤ C₁ l^{-α}`.
2. The Jacobian determinant is `J = 4 l² (1 + O(l^{-α})) > 0`.
3. Integrating `dx = *_q dy` along a 3-segment axis-aligned path yields
   `|x(p, q₀) - (q₀² - p²)| ≤ C₂ l^{2 - γ}` (`γ = min α (1/2)`).
4. The inverse logarithmic derivatives satisfy uniform bounds up to both axes:
   `|2 y (∂_y p)/p - 2 q₀²/l²| ≤ C₃ l^{-α}`, `|2 y (∂_y q₀)/q₀ - 2 p²/l²| ≤ C₃ l^{-α}`,
   `|2 y (∂_x p)/p + 2 p q₀/l²| ≤ C₃ l^{-α}`, `|2 y (∂_x q₀)/q₀ - 2 p q₀/l²| ≤ C₃ l^{-α}`. -/
structure DoubledCoordHyp (R₀ α : ℝ) where
  hR₀ : 1 ≤ R₀
  hα : 0 < α
  y : ℝ → ℝ → ℝ
  x : ℝ → ℝ → ℝ
  r : ℝ → ℝ → ℝ
  dy_dp : ℝ → ℝ → ℝ
  dy_dq : ℝ → ℝ → ℝ
  dx_dp : ℝ → ℝ → ℝ
  dx_dq : ℝ → ℝ → ℝ
  dr_dp : ℝ → ℝ → ℝ
  dr_dq : ℝ → ℝ → ℝ
  q11 : ℝ → ℝ → ℝ
  q12 : ℝ → ℝ → ℝ
  q22 : ℝ → ℝ → ℝ
  C : ℝ
  hC : 0 ≤ C
  y_eq : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ → y p q₀ = 2 * p * q₀ * (1 + r p q₀)
  r_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ → |r p q₀| ≤ C * (rad2 p q₀) ^ (-α)
  dr_dp_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    |dr_dp p q₀| ≤ C * (rad2 p q₀) ^ (-α - 1)
  dr_dq_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    |dr_dq p q₀| ≤ C * (rad2 p q₀) ^ (-α - 1)
  dy_dp_eq : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    dy_dp p q₀ = 2 * q₀ * (1 + r p q₀ + p * dr_dp p q₀)
  dy_dq_eq : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    dy_dq p q₀ = 2 * p * (1 + r p q₀ + q₀ * dr_dq p q₀)
  q11_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ → |q11 p q₀ - 1| ≤ C * (rad2 p q₀) ^ (-α)
  q22_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ → |q22 p q₀ - 1| ≤ C * (rad2 p q₀) ^ (-α)
  q12_bd : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    |q12 p q₀| ≤ C * p * q₀ * (rad2 p q₀) ^ (-2 - α)
  dx_dp_eq : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    dx_dp p q₀ = -(q11 p q₀ * dy_dq p q₀ - q12 p q₀ * dy_dp p q₀) /
      Real.sqrt (q11 p q₀ * q22 p q₀ - (q12 p q₀) ^ 2)
  dx_dq_eq : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    dx_dq p q₀ = (q22 p q₀ * dy_dp p q₀ - q12 p q₀ * dy_dq p q₀) /
      Real.sqrt (q11 p q₀ * q22 p q₀ - (q12 p q₀) ^ 2)
  x_deriv_p : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    HasDerivAt (fun s => x s q₀) (dx_dp p q₀) p
  x_deriv_q : ∀ p q₀, 0 < p → 0 < q₀ → R₀ < rad2 p q₀ →
    HasDerivAt (fun s => x p s) (dx_dq p q₀) q₀

/-- Auxiliary elementary bound: if `|u - 1| ≤ δ ≤ 1/4`, then `|1 / √u - 1| ≤ 2 δ`. -/
theorem inv_sqrt_sub_one_le {u δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hu : |u - 1| ≤ δ) :
    |1 / Real.sqrt u - 1| ≤ 2 * δ := by
  have hu_lo : 3 / 4 ≤ u := by linarith [(abs_le.mp hu).1]
  have hu_pos : 0 < u := by linarith
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsq_lo : 1 / 2 ≤ Real.sqrt u := by
    have : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt u) ^ 2 := by rw [Real.sq_sqrt hu_pos.le]; linarith
    nlinarith
  have hdiff : 1 / Real.sqrt u - 1 = (1 - u) / (Real.sqrt u * (1 + Real.sqrt u)) := by
    have h1 : 1 - u = (1 - Real.sqrt u) * (1 + Real.sqrt u) := by
      have := Real.sq_sqrt hu_pos.le; nlinarith
    rw [h1]
    have hne : 1 + Real.sqrt u ≠ 0 := by linarith
    field_simp
  rw [hdiff, abs_div, abs_sub_comm]
  have hden : 1 / 2 ≤ |Real.sqrt u * (1 + Real.sqrt u)| := by
    rw [abs_of_pos (by positivity)]
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private theorem coord_x_three_seg_bound
    {h dh_p dh_q : ℝ → ℝ → ℝ} {R_a R_b C_eff γ C₂ p q₀ : ℝ}
    (hRb_pos : 0 < R_b) (hRb_gt : R_a < R_b) (hCe_pos : 0 < C_eff)
    (hγ_pos : 0 < γ) (hγ_le_half : γ ≤ 1 / 2)
    (hC₂_ge : 288 * C_eff + |h R_b R_b| ≤ C₂)
    (hp : 0 < p) (hq : 0 < q₀) (hl : 2 * R_b < rad2 p q₀) (hl_1 : 1 < rad2 p q₀)
    (hdh_p : ∀ p' q' : ℝ, 0 < p' → 0 < q' → R_a < rad2 p' q' →
      HasDerivAt (fun s => h s q') (dh_p p' q') p' ∧ |dh_p p' q'| ≤ 48 * C_eff * (rad2 p' q') ^ (1 - γ))
    (hdh_q : ∀ p' q' : ℝ, 0 < p' → 0 < q' → R_a < rad2 p' q' →
      HasDerivAt (fun s => h p' s) (dh_q p' q') q' ∧ |dh_q p' q'| ≤ 48 * C_eff * (rad2 p' q') ^ (1 - γ)) :
    |h p q₀| ≤ C₂ * (rad2 p q₀) ^ (2 - γ) := by
  have hmvt_seg : ∀ (f f' : ℝ → ℝ) (a b K : ℝ), a ≤ b → 0 ≤ K →
      (∀ t ∈ Icc a b, HasDerivAt f (f' t) t ∧ |f' t| ≤ K) →
      |f b - f a| ≤ K * (b - a) := by
    intro f f' a b K hab hK hf
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (fun t ht => (hf t ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hf t (Ioo_subset_Icc_self ht)).1)
      have heq : f b - f a = f' c * (b - a) := ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hf c (Ioo_subset_Icc_self hc)).2 (sub_pos.mpr hlt).le
  set l := rad2 p q₀
  let M := max p q₀
  have hM_le_l : M ≤ l := max_le (le_rad2_left hp.le) (le_rad2_right hq.le)
  have hM_pos0 : 0 < M := lt_of_lt_of_le hp (le_max_left p q₀)
  have hM_ge_Rb : R_b ≤ M := by
    have hpM : p ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hp.le (le_max_left p q₀) 2
    have hqM : q₀ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hq.le (le_max_right p q₀) 2
    have hsq : l ^ 2 ≤ 2 * M ^ 2 := by rw [rad2_sq]; linarith
    have h2Rb : (2 * R_b) ^ 2 < l ^ 2 := pow_lt_pow_left₀ hl (by positivity) (by decide)
    have hRb_sq : R_b ^ 2 < M ^ 2 := by linarith [show (2 * R_b) ^ 2 = 4 * R_b ^ 2 by ring, sq_nonneg R_b]
    by_contra hlt; push Not at hlt
    have : M ^ 2 < R_b ^ 2 := pow_lt_pow_left₀ hlt hM_pos0.le (by decide)
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hRb_pos hM_ge_Rb
  have h1γ_nn : 0 ≤ 1 - γ := by linarith only [hγ_le_half]
  have h48C_nn : 0 ≤ 48 * C_eff := by linarith only [hCe_pos]
  have hK_nn : 0 ≤ 48 * C_eff * (2 * M) ^ (1 - γ) :=
    mul_nonneg h48C_nn (Real.rpow_nonneg (by linarith only [hM_pos]) _)
  have hseg1 : |h M R_b - h R_b R_b| ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * (M - R_b) := by
    refine hmvt_seg (fun s => h s R_b) (fun s => dh_p s R_b) R_b M _ hM_ge_Rb hK_nn ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hRb_pos hs.1
    have hrad_gt : R_a < rad2 s R_b := lt_of_lt_of_le hRb_gt (le_rad2_right hRb_pos.le)
    have hrad_le : rad2 s R_b ≤ 2 * M := rad2_le_two_mul_of_le hs_pos.le hRb_pos.le hs.2 hM_ge_Rb
    obtain ⟨hd, hbd⟩ := hdh_p s R_b hs_pos hRb_pos hrad_gt
    exact ⟨hd, hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad2_nonneg s R_b) hrad_le h1γ_nn) h48C_nn)⟩
  have hseg2 : |h M M - h M R_b| ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * (M - R_b) := by
    refine hmvt_seg (fun s => h M s) (fun s => dh_q M s) R_b M _ hM_ge_Rb hK_nn ?_
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hRb_pos hs.1
    have hrad_gt : R_a < rad2 M s := lt_of_lt_of_le hRb_gt (hM_ge_Rb.trans (le_rad2_left hM_pos.le))
    have hrad_le : rad2 M s ≤ 2 * M := rad2_le_two_mul_of_le hM_pos.le hs_pos.le le_rfl hs.2
    obtain ⟨hd, hbd⟩ := hdh_q M s hM_pos hs_pos hrad_gt
    exact ⟨hd, hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad2_nonneg M s) hrad_le h1γ_nn) h48C_nn)⟩
  have hseg3 : |h p q₀ - h M M| ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * M := by
    by_cases hpq : p ≤ q₀
    · have hMq : M = q₀ := max_eq_right hpq
      have h1 := hmvt_seg (fun s => h s q₀) (fun s => dh_p s q₀) p q₀
        (48 * C_eff * (2 * M) ^ (1 - γ)) hpq hK_nn (fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le hp hs.1
          have hrad_gt : R_a < rad2 s q₀ :=
            lt_of_lt_of_le hRb_gt (hM_ge_Rb.trans (by rw [hMq]; exact le_rad2_right hq.le))
          have hrad_le : rad2 s q₀ ≤ 2 * M :=
            rad2_le_two_mul_of_le hs_pos.le hq.le (hs.2.trans_eq hMq.symm) (le_of_eq hMq.symm)
          obtain ⟨hd, hbd⟩ := hdh_p s q₀ hs_pos hq hrad_gt
          exact ⟨hd, hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad2_nonneg s q₀) hrad_le h1γ_nn) h48C_nn)⟩)
      calc |h p q₀ - h M M| = |h q₀ q₀ - h p q₀| := by rw [hMq, abs_sub_comm]
        _ ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * (q₀ - p) := h1
        _ ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * M :=
            mul_le_mul_of_nonneg_left (by linarith only [hp, hMq]) hK_nn
    · push Not at hpq
      have hMp : M = p := max_eq_left hpq.le
      have h1 := hmvt_seg (fun s => h p s) (fun s => dh_q p s) q₀ p
        (48 * C_eff * (2 * M) ^ (1 - γ)) hpq.le hK_nn (fun s hs => by
          have hs_pos : 0 < s := lt_of_lt_of_le hq hs.1
          have hrad_gt : R_a < rad2 p s :=
            lt_of_lt_of_le hRb_gt (hM_ge_Rb.trans (by rw [hMp]; exact le_rad2_left hp.le))
          have hrad_le : rad2 p s ≤ 2 * M :=
            rad2_le_two_mul_of_le hp.le hs_pos.le (le_of_eq hMp.symm) (hs.2.trans_eq hMp.symm)
          obtain ⟨hd, hbd⟩ := hdh_q p s hp hs_pos hrad_gt
          exact ⟨hd, hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rad2_nonneg p s) hrad_le h1γ_nn) h48C_nn)⟩)
      calc |h p q₀ - h M M| = |h p p - h p q₀| := by rw [hMp, abs_sub_comm]
        _ ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * (p - q₀) := h1
        _ ≤ 48 * C_eff * (2 * M) ^ (1 - γ) * M :=
            mul_le_mul_of_nonneg_left (by linarith only [hq, hMp]) hK_nn
  have hdiff : |h p q₀ - h R_b R_b| ≤ 3 * (48 * C_eff * (2 * M) ^ (1 - γ) * M) := by
    have htri : |h p q₀ - h R_b R_b| ≤
        |h p q₀ - h M M| + |h M M - h M R_b| + |h M R_b - h R_b R_b| := by
      have hsp : h p q₀ - h R_b R_b =
          (h p q₀ - h M M) + (h M M - h M R_b) + (h M R_b - h R_b R_b) := by ring
      rw [hsp]
      linarith only [abs_add_le ((h p q₀ - h M M) + (h M M - h M R_b)) (h M R_b - h R_b R_b),
        abs_add_le (h p q₀ - h M M) (h M M - h M R_b)]
    have hm1 : M - R_b ≤ M := by linarith only [hRb_pos]
    have hs1 := hseg1.trans (mul_le_mul_of_nonneg_left hm1 hK_nn)
    have hs2 := hseg2.trans (mul_le_mul_of_nonneg_left hm1 hK_nn)
    linarith only [htri, hs1, hs2, hseg3]
  have hpow2 : (2 : ℝ) ^ (1 - γ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - γ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hMpow : (2 * M) ^ (1 - γ) * M ≤ 2 * l ^ (2 - γ) := by
    rw [Real.mul_rpow (by norm_num) hM_pos.le]
    calc (2 : ℝ) ^ (1 - γ) * M ^ (1 - γ) * M
        ≤ 2 * M ^ (1 - γ) * M := by
          have h1 : (2 : ℝ) ^ (1 - γ) * M ^ (1 - γ) ≤ 2 * M ^ (1 - γ) :=
            mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg hM_pos.le (1 - γ))
          exact mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = 2 * (M ^ (1 - γ) * M ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * M ^ (2 - γ) := by rw [← Real.rpow_add hM_pos]; congr 2; ring
      _ ≤ 2 * l ^ (2 - γ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM_pos.le hM_le_l (by linarith)) (by norm_num)
  have h1_le_lpow : 1 ≤ l ^ (2 - γ) := Real.one_le_rpow hl_1.le (by linarith)
  calc |h p q₀| = |(h p q₀ - h R_b R_b) + h R_b R_b| := by ring_nf
    _ ≤ |h p q₀ - h R_b R_b| + |h R_b R_b| := abs_add_le _ _
    _ ≤ 3 * (48 * C_eff * (2 * l ^ (2 - γ))) + |h R_b R_b| * l ^ (2 - γ) := by
        have h1 : |h p q₀ - h R_b R_b| ≤ 3 * (48 * C_eff * (2 * l ^ (2 - γ))) :=
          hdiff.trans (mul_le_mul_of_nonneg_left
            (by calc 48 * C_eff * (2 * M) ^ (1 - γ) * M
                  = 48 * C_eff * ((2 * M) ^ (1 - γ) * M) := by ring
                _ ≤ 48 * C_eff * (2 * l ^ (2 - γ)) := mul_le_mul_of_nonneg_left hMpow h48C_nn)
            (by norm_num))
        have h2 : |h R_b R_b| ≤ |h R_b R_b| * l ^ (2 - γ) :=
          le_mul_of_one_le_right (abs_nonneg _) h1_le_lpow
        linarith
    _ = (288 * C_eff + |h R_b R_b|) * l ^ (2 - γ) := by ring
    _ ≤ C₂ * l ^ (2 - γ) :=
        mul_le_mul_of_nonneg_right hC₂_ge (Real.rpow_nonneg (rad2_nonneg p q₀) _)

private theorem doubled_jac_factors {R₀ α : ℝ} (H : DoubledCoordHyp R₀ α)
    {C_eff R_a : ℝ} (hC_le : H.C ≤ C_eff) (hCe_pos : 0 < C_eff)
    (hRa_ge_R0 : R₀ ≤ R_a) (hRa_ge_1 : 1 ≤ R_a)
    (hsmall : ∀ l, R_a < l → C_eff * l ^ (-α) ≤ 1 / 64) :
    ∀ p q₀, 0 < p → 0 < q₀ → R_a < rad2 p q₀ →
      let l := rad2 p q₀
      let δ := C_eff * l ^ (-α)
      |H.dy_dp p q₀ / (2 * q₀) - 1| ≤ 2 * δ ∧
      |H.dy_dq p q₀ / (2 * p) - 1| ≤ 2 * δ ∧
      |H.dx_dp p q₀ / (-2 * p) - 1| ≤ 24 * δ ∧
      |H.dx_dq p q₀ / (2 * q₀) - 1| ≤ 24 * δ := by
  have hα := H.hα
  intro p q₀ hp hq hl
  dsimp only
  set l := rad2 p q₀
  set δ := C_eff * l ^ (-α)
  have hlR0 : R₀ < l := lt_of_le_of_lt hRa_ge_R0 hl
  have hl1 : 1 < l := lt_of_le_of_lt hRa_ge_1 hl
  have hl_pos : 0 < l := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ 1 / 64 := hsmall l hl
  have hp_le : p ≤ l := le_rad2_left hp.le
  have hq_le : q₀ ≤ l := le_rad2_right hq.le
  have hr := (H.r_bd p q₀ hp hq hlR0).trans
    (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
  have hdp_r : |p * H.dr_dp p q₀| ≤ δ := by
    rw [abs_mul, abs_of_pos hp]
    have h1 := (H.dr_dp_bd p q₀ hp hq hlR0).trans
      (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    calc p * |H.dr_dp p q₀| ≤ l * (C_eff * l ^ (-α - 1)) :=
          mul_le_mul hp_le h1 (abs_nonneg _) hl_pos.le
      _ = C_eff * (l ^ (1 : ℝ) * l ^ (-α - 1)) := by rw [Real.rpow_one]; ring
      _ = C_eff * l ^ (-α) := by rw [← Real.rpow_add hl_pos, show (1 : ℝ) + (-α - 1) = -α by ring]
  have hdq_r : |q₀ * H.dr_dq p q₀| ≤ δ := by
    rw [abs_mul, abs_of_pos hq]
    have h1 := (H.dr_dq_bd p q₀ hp hq hlR0).trans
      (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    calc q₀ * |H.dr_dq p q₀| ≤ l * (C_eff * l ^ (-α - 1)) :=
          mul_le_mul hq_le h1 (abs_nonneg _) hl_pos.le
      _ = C_eff * (l ^ (1 : ℝ) * l ^ (-α - 1)) := by rw [Real.rpow_one]; ring
      _ = C_eff * l ^ (-α) := by rw [← Real.rpow_add hl_pos, show (1 : ℝ) + (-α - 1) = -α by ring]
  have ha1 : |H.dy_dp p q₀ / (2 * q₀) - 1| ≤ 2 * δ := by
    rw [H.dy_dp_eq p q₀ hp hq hlR0, mul_div_cancel_left₀ _ (by positivity)]
    have hsub : 1 + H.r p q₀ + p * H.dr_dp p q₀ - 1 = H.r p q₀ + p * H.dr_dp p q₀ := by ring
    rw [hsub]; linarith [abs_add_le (H.r p q₀) (p * H.dr_dp p q₀)]
  have ha2 : |H.dy_dq p q₀ / (2 * p) - 1| ≤ 2 * δ := by
    rw [H.dy_dq_eq p q₀ hp hq hlR0, mul_div_cancel_left₀ _ (by positivity)]
    have hsub : 1 + H.r p q₀ + q₀ * H.dr_dq p q₀ - 1 = H.r p q₀ + q₀ * H.dr_dq p q₀ := by ring
    rw [hsub]; linarith [abs_add_le (H.r p q₀) (q₀ * H.dr_dq p q₀)]
  have hq11 := (H.q11_bd p q₀ hp hq hlR0).trans
    (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
  have hq22 := (H.q22_bd p q₀ hp hq hlR0).trans
    (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
  have hq12_raw := (H.q12_bd p q₀ hp hq hlR0).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_le hp.le) hq.le) (Real.rpow_nonneg hl_pos.le _))
  have hq12_le : |H.q12 p q₀| ≤ δ := by
    have hpq : p * q₀ ≤ l ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [hp_le, hq_le]
    calc |H.q12 p q₀| ≤ C_eff * (p * q₀) * l ^ (-2 - α) := by linarith
      _ ≤ C_eff * l ^ (2 : ℝ) * l ^ (-2 - α) := by
          have := mul_le_mul_of_nonneg_left hpq hCe_pos.le
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hl_pos.le _)
      _ = C_eff * (l ^ (2 : ℝ) * l ^ (-2 - α)) := by ring
      _ = C_eff * l ^ (-α) := by rw [← Real.rpow_add hl_pos, show (2 : ℝ) + (-2 - α) = -α by ring]
  have hdetq : |H.q11 p q₀ * H.q22 p q₀ - (H.q12 p q₀) ^ 2 - 1| ≤ 4 * δ := by
    have hsplit : H.q11 p q₀ * H.q22 p q₀ - (H.q12 p q₀) ^ 2 - 1 =
        (H.q11 p q₀ - 1) * H.q22 p q₀ + (H.q22 p q₀ - 1) - (H.q12 p q₀) ^ 2 := by ring
    rw [hsplit]
    have hq22_abs : |H.q22 p q₀| ≤ 2 := by
      have := abs_le.mp hq22; rw [abs_le]; constructor <;> linarith
    have h1 : |(H.q11 p q₀ - 1) * H.q22 p q₀| ≤ δ * 2 := by
      rw [abs_mul]; exact mul_le_mul hq11 hq22_abs (abs_nonneg _) hδ0
    have h2 : |(H.q12 p q₀) ^ 2| ≤ δ := by
      rw [abs_pow]; nlinarith [abs_nonneg (H.q12 p q₀)]
    have htri : |(H.q11 p q₀ - 1) * H.q22 p q₀ + (H.q22 p q₀ - 1) - (H.q12 p q₀) ^ 2| ≤
        |(H.q11 p q₀ - 1) * H.q22 p q₀| + |H.q22 p q₀ - 1| + |(H.q12 p q₀) ^ 2| := by
      linarith [abs_sub ((H.q11 p q₀ - 1) * H.q22 p q₀ + (H.q22 p q₀ - 1)) ((H.q12 p q₀) ^ 2),
        abs_add_le ((H.q11 p q₀ - 1) * H.q22 p q₀) (H.q22 p q₀ - 1)]
    linarith
  have hinv_sq : |1 / Real.sqrt (H.q11 p q₀ * H.q22 p q₀ - (H.q12 p q₀) ^ 2) - 1| ≤ 8 * δ := by
    have := inv_sqrt_sub_one_le (δ := 4 * δ) (by positivity) (by linarith) hdetq
    linarith
  set a1 := H.dy_dp p q₀ / (2 * q₀)
  set a2 := H.dy_dq p q₀ / (2 * p)
  set s := 1 / Real.sqrt (H.q11 p q₀ * H.q22 p q₀ - (H.q12 p q₀) ^ 2)
  have ha1_abs : |a1| ≤ 2 := by have := abs_le.mp ha1; rw [abs_le]; constructor <;> linarith
  have ha2_abs : |a2| ≤ 2 := by have := abs_le.mp ha2; rw [abs_le]; constructor <;> linarith
  have hs_abs : |s| ≤ 2 := by have := abs_le.mp hinv_sq; rw [abs_le]; constructor <;> linarith
  have hq12_q : |H.q12 p q₀ * q₀ / p| ≤ δ := by
    rw [abs_div, abs_mul, abs_of_pos hq, abs_of_pos hp, div_le_iff₀ hp]
    have hq2 : q₀ ^ 2 ≤ l ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [hq_le]
    calc |H.q12 p q₀| * q₀ ≤ (C_eff * p * q₀ * l ^ (-2 - α)) * q₀ :=
          mul_le_mul_of_nonneg_right hq12_raw hq.le
      _ = C_eff * p * q₀ ^ 2 * l ^ (-2 - α) := by ring
      _ ≤ C_eff * p * l ^ (2 : ℝ) * l ^ (-2 - α) := by
          have := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ C_eff * p)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hl_pos.le _)
      _ = C_eff * (l ^ (2 : ℝ) * l ^ (-2 - α)) * p := by ring
      _ = δ * p := by rw [← Real.rpow_add hl_pos]; congr 3; ring
  have hq12_p : |H.q12 p q₀ * p / q₀| ≤ δ := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hq, div_le_iff₀ hq]
    have hp2 : p ^ 2 ≤ l ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [hp_le]
    calc |H.q12 p q₀| * p ≤ (C_eff * p * q₀ * l ^ (-2 - α)) * p :=
          mul_le_mul_of_nonneg_right hq12_raw hp.le
      _ = C_eff * q₀ * p ^ 2 * l ^ (-2 - α) := by ring
      _ ≤ C_eff * q₀ * l ^ (2 : ℝ) * l ^ (-2 - α) := by
          have := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ C_eff * q₀)
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hl_pos.le _)
      _ = C_eff * (l ^ (2 : ℝ) * l ^ (-2 - α)) * q₀ := by ring
      _ = δ * q₀ := by rw [← Real.rpow_add hl_pos]; congr 3; ring
  have ha3 : |H.dx_dp p q₀ / (-2 * p) - 1| ≤ 24 * δ := by
    have heq : H.dx_dp p q₀ / (-2 * p) = (H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1) * s := by
      rw [H.dx_dp_eq p q₀ hp hq hlR0]
      have hdyp : H.dy_dp p q₀ = 2 * q₀ * a1 := by simp only [a1]; field_simp
      have hdyq : H.dy_dq p q₀ = 2 * p * a2 := by simp only [a2]; field_simp
      rw [hdyp, hdyq]
      simp only [s]; field_simp
    rw [heq]
    have hnum : |H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1 - 1| ≤ 6 * δ := by
      have hsp : H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1 - 1 =
          (H.q11 p q₀ - 1) * a2 + (a2 - 1) - (H.q12 p q₀ * q₀ / p) * a1 := by ring
      rw [hsp]
      have h1 : |(H.q11 p q₀ - 1) * a2| ≤ δ * 2 := by
        rw [abs_mul]; exact mul_le_mul hq11 ha2_abs (abs_nonneg _) hδ0
      have h2 : |(H.q12 p q₀ * q₀ / p) * a1| ≤ δ * 2 := by
        rw [abs_mul]; exact mul_le_mul hq12_q ha1_abs (abs_nonneg _) hδ0
      have htri : |(H.q11 p q₀ - 1) * a2 + (a2 - 1) - (H.q12 p q₀ * q₀ / p) * a1| ≤
          |(H.q11 p q₀ - 1) * a2| + |a2 - 1| + |(H.q12 p q₀ * q₀ / p) * a1| := by
        linarith [abs_sub ((H.q11 p q₀ - 1) * a2 + (a2 - 1)) ((H.q12 p q₀ * q₀ / p) * a1),
          abs_add_le ((H.q11 p q₀ - 1) * a2) (a2 - 1)]
      linarith
    have hsp2 : (H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1) * s - 1 =
        (H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1 - 1) * s + (s - 1) := by ring
    rw [hsp2]
    have h1 : |(H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1 - 1) * s| ≤ 6 * δ * 2 := by
      rw [abs_mul]; exact mul_le_mul hnum hs_abs (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((H.q11 p q₀ * a2 - (H.q12 p q₀ * q₀ / p) * a1 - 1) * s) (s - 1)]
  have ha4 : |H.dx_dq p q₀ / (2 * q₀) - 1| ≤ 24 * δ := by
    have heq : H.dx_dq p q₀ / (2 * q₀) = (H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2) * s := by
      rw [H.dx_dq_eq p q₀ hp hq hlR0]
      have hdyp : H.dy_dp p q₀ = 2 * q₀ * a1 := by simp only [a1]; field_simp
      have hdyq : H.dy_dq p q₀ = 2 * p * a2 := by simp only [a2]; field_simp
      rw [hdyp, hdyq]
      simp only [s]; field_simp
    rw [heq]
    have hnum : |H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2 - 1| ≤ 6 * δ := by
      have hsp : H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2 - 1 =
          (H.q22 p q₀ - 1) * a1 + (a1 - 1) - (H.q12 p q₀ * p / q₀) * a2 := by ring
      rw [hsp]
      have h1 : |(H.q22 p q₀ - 1) * a1| ≤ δ * 2 := by
        rw [abs_mul]; exact mul_le_mul hq22 ha1_abs (abs_nonneg _) hδ0
      have h2 : |(H.q12 p q₀ * p / q₀) * a2| ≤ δ * 2 := by
        rw [abs_mul]; exact mul_le_mul hq12_p ha2_abs (abs_nonneg _) hδ0
      have htri : |(H.q22 p q₀ - 1) * a1 + (a1 - 1) - (H.q12 p q₀ * p / q₀) * a2| ≤
          |(H.q22 p q₀ - 1) * a1| + |a1 - 1| + |(H.q12 p q₀ * p / q₀) * a2| := by
        linarith [abs_sub ((H.q22 p q₀ - 1) * a1 + (a1 - 1)) ((H.q12 p q₀ * p / q₀) * a2),
          abs_add_le ((H.q22 p q₀ - 1) * a1) (a1 - 1)]
      linarith
    have hsp2 : (H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2) * s - 1 =
        (H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2 - 1) * s + (s - 1) := by ring
    rw [hsp2]
    have h1 : |(H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2 - 1) * s| ≤ 6 * δ * 2 := by
      rw [abs_mul]; exact mul_le_mul hnum hs_abs (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((H.q22 p q₀ * a1 - (H.q12 p q₀ * p / q₀) * a2 - 1) * s) (s - 1)]
  exact ⟨ha1, ha2, ha3, ha4⟩

theorem DoubledCoordHyp.jacobian_and_coord_asymptotic {R₀ α : ℝ} (H : DoubledCoordHyp R₀ α) :
    ∃ R₁ ≥ R₀, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,
      let γ := min α (1 / 2)
      ∀ p q₀, 0 < p → 0 < q₀ → R₁ < rad2 p q₀ →
        let l := rad2 p q₀
        let J := H.dy_dp p q₀ * H.dx_dq p q₀ - H.dy_dq p q₀ * H.dx_dp p q₀
        |H.dy_dp p q₀ / (2 * q₀) - 1| ≤ C₁ * l ^ (-α) ∧
        |H.dy_dq p q₀ / (2 * p) - 1| ≤ C₁ * l ^ (-α) ∧
        |H.dx_dp p q₀ / (-2 * p) - 1| ≤ C₁ * l ^ (-α) ∧
        |H.dx_dq p q₀ / (2 * q₀) - 1| ≤ C₁ * l ^ (-α) ∧
        0 < J ∧
        |J / (4 * l ^ 2) - 1| ≤ C₁ * l ^ (-α) ∧
        |H.x p q₀ - (q₀ ^ 2 - p ^ 2)| ≤ C₂ * l ^ (2 - γ) ∧
        |2 * H.y p q₀ * (H.dx_dq p q₀ / J) / p - 2 * q₀ ^ 2 / l ^ 2| ≤ C₁ * l ^ (-α) ∧
        |2 * H.y p q₀ * (-H.dx_dp p q₀ / J) / q₀ - 2 * p ^ 2 / l ^ 2| ≤ C₁ * l ^ (-α) ∧
        |2 * H.y p q₀ * (-H.dy_dq p q₀ / J) / p + 2 * p * q₀ / l ^ 2| ≤ C₁ * l ^ (-α) ∧
        |2 * H.y p q₀ * (H.dy_dp p q₀ / J) / q₀ - 2 * p * q₀ / l ^ 2| ≤ C₁ * l ^ (-α) := by
  have hα := H.hα
  have hC := H.hC
  have hR₀ := H.hR₀
  let C_eff := max H.C 1
  have hCe_pos : 0 < C_eff := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_le : H.C ≤ C_eff := le_max_left _ _
  -- Choose R_a so that C_eff * l^{-α} ≤ 1/64 for l > R_a.
  let R_a := max R₀ ((64 * C_eff) ^ (1 / α))
  have hRa_ge_R0 : R₀ ≤ R_a := le_max_left _ _
  have hRa_ge_1 : 1 ≤ R_a := hR₀.trans hRa_ge_R0
  have hsmall : ∀ l, R_a < l → C_eff * l ^ (-α) ≤ 1 / 64 := by
    intro l hl
    have hl_pos : 0 < l := by linarith
    have hl_pow : (64 * C_eff) ^ (1 / α) < l := lt_of_le_of_lt (le_max_right _ _) hl
    have h1 : 64 * C_eff ≤ l ^ α := by
      have hp := Real.rpow_le_rpow (by positivity) hl_pow.le hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp
      exact hp
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos α)]
    linarith
  -- Step 1: axis-factored Jacobian bounds on l > R_a.
  have hjac := doubled_jac_factors H hC_le hCe_pos hRa_ge_R0 hRa_ge_1 hsmall
  -- Step 2: integrated x bound via 3-segment axis-aligned path from (R_b, R_b) where R_b = R_a + 1.
  let R_b := R_a + 1
  have hRb_gt : R_a < R_b := by dsimp only [R_b]; linarith
  have hRb_pos : 0 < R_b := by linarith
  let γ := min α (1 / 2)
  have hγ_pos : 0 < γ := lt_min hα (by norm_num)
  have hγ_le_α : γ ≤ α := min_le_left _ _
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  let h : ℝ → ℝ → ℝ := fun p q₀ => H.x p q₀ - (q₀ ^ 2 - p ^ 2)
  have hdh_p : ∀ p q₀, 0 < p → 0 < q₀ → R_a < rad2 p q₀ →
      HasDerivAt (fun s => h s q₀) (H.dx_dp p q₀ + 2 * p) p ∧
      |H.dx_dp p q₀ + 2 * p| ≤ 48 * C_eff * (rad2 p q₀) ^ (1 - γ) := by
    intro p q₀ hp hq hl
    have hlR0 : R₀ < rad2 p q₀ := lt_of_le_of_lt hRa_ge_R0 hl
    have hl1 : 1 ≤ rad2 p q₀ := (hRa_ge_1.trans hl.le)
    have hl_pos : 0 < rad2 p q₀ := by linarith
    constructor
    · have h1 := H.x_deriv_p p q₀ hp hq hlR0
      have h2 : HasDerivAt (fun s : ℝ => q₀ ^ 2 - s ^ 2) (-(2 * p)) p := by
        simpa using! (hasDerivAt_pow 2 p).const_sub (q₀ ^ 2)
      have h3 := h1.fun_sub h2
      simpa [h, sub_neg_eq_add] using! h3
    · have ha3 := (hjac p q₀ hp hq hl).2.2.1
      have heq : H.dx_dp p q₀ + 2 * p = (-2 * p) * (H.dx_dp p q₀ / (-2 * p) - 1) := by
        field_simp; ring
      rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hp]
      have hp_le : p ≤ rad2 p q₀ := le_rad2_left hp.le
      have hpow_le : (rad2 p q₀) ^ (-α) ≤ (rad2 p q₀) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      calc 2 * p * |H.dx_dp p q₀ / (-2 * p) - 1|
          ≤ 2 * rad2 p q₀ * (24 * (C_eff * (rad2 p q₀) ^ (-γ))) := by
            have h1 := ha3.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le hCe_pos.le) (by norm_num))
            exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
        _ = 48 * C_eff * ((rad2 p q₀) ^ (1 : ℝ) * (rad2 p q₀) ^ (-γ)) := by
            rw [Real.rpow_one]; ring
        _ = 48 * C_eff * (rad2 p q₀) ^ (1 - γ) := by
            rw [← Real.rpow_add hl_pos, show (1 : ℝ) + -γ = 1 - γ by ring]
  have hdh_q : ∀ p q₀, 0 < p → 0 < q₀ → R_a < rad2 p q₀ →
      HasDerivAt (fun s => h p s) (H.dx_dq p q₀ - 2 * q₀) q₀ ∧
      |H.dx_dq p q₀ - 2 * q₀| ≤ 48 * C_eff * (rad2 p q₀) ^ (1 - γ) := by
    intro p q₀ hp hq hl
    have hlR0 : R₀ < rad2 p q₀ := lt_of_le_of_lt hRa_ge_R0 hl
    have hl1 : 1 ≤ rad2 p q₀ := hRa_ge_1.trans hl.le
    have hl_pos : 0 < rad2 p q₀ := by linarith
    constructor
    · have h1 := H.x_deriv_q p q₀ hp hq hlR0
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 - p ^ 2) (2 * q₀) q₀ := by
        simpa using! (hasDerivAt_pow 2 q₀).sub_const (p ^ 2)
      simpa [h] using! h1.fun_sub h2
    · have ha4 := (hjac p q₀ hp hq hl).2.2.2
      have heq : H.dx_dq p q₀ - 2 * q₀ = (2 * q₀) * (H.dx_dq p q₀ / (2 * q₀) - 1) := by
        field_simp
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hq]
      have hq_le : q₀ ≤ rad2 p q₀ := le_rad2_right hq.le
      have hpow_le : (rad2 p q₀) ^ (-α) ≤ (rad2 p q₀) ^ (-γ) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      calc 2 * q₀ * |H.dx_dq p q₀ / (2 * q₀) - 1|
          ≤ 2 * rad2 p q₀ * (24 * (C_eff * (rad2 p q₀) ^ (-γ))) := by
            have h1 := ha4.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le hCe_pos.le) (by norm_num))
            exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
        _ = 48 * C_eff * ((rad2 p q₀) ^ (1 : ℝ) * (rad2 p q₀) ^ (-γ)) := by
            rw [Real.rpow_one]; ring
        _ = 48 * C_eff * (rad2 p q₀) ^ (1 - γ) := by
            rw [← Real.rpow_add hl_pos, show (1 : ℝ) + -γ = 1 - γ by ring]
  -- Choose R₁ = 2 * R_b so that l > R₁ implies max p q₀ ≥ l / √2 > R_b.
  let R₁ := 2 * R_b
  have hR₁_ge : R₀ ≤ R₁ := by dsimp only [R₁, R_b]; linarith
  let C₂ := 300 * C_eff + |h R_b R_b|
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let C₁ := 600 * C_eff
  have hC₁_nn : 0 ≤ C₁ := by positivity
  refine ⟨R₁, hR₁_ge, C₁, hC₁_nn, C₂, hC₂_nn, fun p q₀ hp hq hl => ?_⟩
  dsimp only
  set l := rad2 p q₀
  have hl_Ra : R_a < l := by dsimp only [R₁, R_b] at hl; linarith
  have hl_R0 : R₀ < l := lt_of_le_of_lt hRa_ge_R0 hl_Ra
  have hl_1 : 1 < l := lt_of_le_of_lt hRa_ge_1 hl_Ra
  have hl_pos : 0 < l := by linarith
  set δ := C_eff * l ^ (-α)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : δ ≤ 1 / 64 := hsmall l hl_Ra
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hjac p q₀ hp hq hl_Ra
  set a1 := H.dy_dp p q₀ / (2 * q₀)
  set a2 := H.dy_dq p q₀ / (2 * p)
  set a3 := H.dx_dp p q₀ / (-2 * p)
  set a4 := H.dx_dq p q₀ / (2 * q₀)
  have ha1_abs : |a1| ≤ 2 := by have := abs_le.mp ha1; rw [abs_le]; constructor <;> linarith
  have ha2_abs : |a2| ≤ 2 := by have := abs_le.mp ha2; rw [abs_le]; constructor <;> linarith
  have ha3_abs : |a3| ≤ 2 := by have := abs_le.mp ha3; rw [abs_le]; constructor <;> linarith
  have ha4_abs : |a4| ≤ 2 := by have := abs_le.mp ha4; rw [abs_le]; constructor <;> linarith
  -- Jacobian determinant J = 4 (q₀² a1 a4 + p² a2 a3).
  set J := H.dy_dp p q₀ * H.dx_dq p q₀ - H.dy_dq p q₀ * H.dx_dp p q₀
  have hJ_eq : J / (4 * l ^ 2) = (q₀ ^ 2 / l ^ 2) * (a1 * a4) + (p ^ 2 / l ^ 2) * (a2 * a3) := by
    have h1 : H.dy_dp p q₀ = 2 * q₀ * a1 := by simp only [a1]; field_simp
    have h2 : H.dy_dq p q₀ = 2 * p * a2 := by simp only [a2]; field_simp
    have h3 : H.dx_dp p q₀ = -2 * p * a3 := by simp only [a3]; field_simp
    have h4 : H.dx_dq p q₀ = 2 * q₀ * a4 := by simp only [a4]; field_simp
    simp only [J, h1, h2, h3, h4]
    field_simp; ring
  have h14 : |a1 * a4 - 1| ≤ 28 * δ := by
    have hsp : a1 * a4 - 1 = (a1 - 1) * a4 + (a4 - 1) := by ring
    rw [hsp]
    have h1 : |(a1 - 1) * a4| ≤ 2 * δ * 2 := by
      rw [abs_mul]; exact mul_le_mul ha1 ha4_abs (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((a1 - 1) * a4) (a4 - 1)]
  have h23 : |a2 * a3 - 1| ≤ 28 * δ := by
    have hsp : a2 * a3 - 1 = (a2 - 1) * a3 + (a3 - 1) := by ring
    rw [hsp]
    have h1 : |(a2 - 1) * a3| ≤ 2 * δ * 2 := by
      rw [abs_mul]; exact mul_le_mul ha2 ha3_abs (abs_nonneg _) (by positivity)
    linarith [abs_add_le ((a2 - 1) * a3) (a3 - 1)]
  have hJ_bd : |J / (4 * l ^ 2) - 1| ≤ 28 * δ := by
    have hsum1 : q₀ ^ 2 / l ^ 2 + p ^ 2 / l ^ 2 = 1 := by
      rw [← add_div, add_comm, ← rad2_sq p q₀, div_self (by positivity)]
    have hsp : J / (4 * l ^ 2) - 1 =
        (q₀ ^ 2 / l ^ 2) * (a1 * a4 - 1) + (p ^ 2 / l ^ 2) * (a2 * a3 - 1) := by
      calc J / (4 * l ^ 2) - 1
          = (q₀ ^ 2 / l ^ 2) * (a1 * a4) + (p ^ 2 / l ^ 2) * (a2 * a3) -
              (q₀ ^ 2 / l ^ 2 + p ^ 2 / l ^ 2) := by rw [hJ_eq, hsum1]
        _ = (q₀ ^ 2 / l ^ 2) * (a1 * a4 - 1) + (p ^ 2 / l ^ 2) * (a2 * a3 - 1) := by ring
    rw [hsp]
    have h1 : |(q₀ ^ 2 / l ^ 2) * (a1 * a4 - 1)| ≤ (q₀ ^ 2 / l ^ 2) * (28 * δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h14 (by positivity)
    have h2 : |(p ^ 2 / l ^ 2) * (a2 * a3 - 1)| ≤ (p ^ 2 / l ^ 2) * (28 * δ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h23 (by positivity)
    calc |(q₀ ^ 2 / l ^ 2) * (a1 * a4 - 1) + (p ^ 2 / l ^ 2) * (a2 * a3 - 1)|
        ≤ |(q₀ ^ 2 / l ^ 2) * (a1 * a4 - 1)| + |(p ^ 2 / l ^ 2) * (a2 * a3 - 1)| := abs_add_le _ _
      _ ≤ (q₀ ^ 2 / l ^ 2) * (28 * δ) + (p ^ 2 / l ^ 2) * (28 * δ) := add_le_add h1 h2
      _ = (q₀ ^ 2 / l ^ 2 + p ^ 2 / l ^ 2) * (28 * δ) := by ring
      _ = 28 * δ := by rw [hsum1, one_mul]
  have hJ_pos : 0 < J := by
    have h1 : 1 / 2 ≤ J / (4 * l ^ 2) := by linarith [(abs_le.mp hJ_bd).1]
    have h4l : 0 < 4 * l ^ 2 := by positivity
    have h2 := (le_div_iff₀ h4l).mp h1
    linarith
  -- Step 3: 3-segment MVT bound for |h p q₀| = |H.x p q₀ - (q₀² - p²)|.
  have hx_bd : |H.x p q₀ - (q₀ ^ 2 - p ^ 2)| ≤ C₂ * l ^ (2 - γ) :=
    coord_x_three_seg_bound hRb_pos hRb_gt hCe_pos hγ_pos hγ_le_half
      (by dsimp only [C₂]; linarith) hp hq hl hl_1 hdh_p hdh_q
  have hy_eq : H.y p q₀ = 2 * p * q₀ * (1 + H.r p q₀) := H.y_eq p q₀ hp hq hl_R0
  have hr_bd : |H.r p q₀| ≤ δ :=
    (H.r_bd p q₀ hp hq hl_R0).trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  have hratio : ∀ a : ℝ, |a - 1| ≤ 24 * δ →
      |(1 + H.r p q₀) * a / (J / (4 * l ^ 2)) - 1| ≤ 200 * δ := by
    intro a ha
    have ha_abs : |a| ≤ 2 := by have := abs_le.mp ha; rw [abs_le]; constructor <;> linarith
    have hnum : |(1 + H.r p q₀) * a - J / (4 * l ^ 2)| ≤ 54 * δ := by
      have hsp : (1 + H.r p q₀) * a - J / (4 * l ^ 2) =
          H.r p q₀ * a + (a - 1) - (J / (4 * l ^ 2) - 1) := by ring
      rw [hsp]
      have hra : |H.r p q₀ * a| ≤ 2 * δ := by
        rw [abs_mul]; linarith [mul_le_mul hr_bd ha_abs (abs_nonneg _) hδ0]
      calc |H.r p q₀ * a + (a - 1) - (J / (4 * l ^ 2) - 1)|
          ≤ |H.r p q₀ * a + (a - 1)| + |J / (4 * l ^ 2) - 1| := abs_sub _ _
        _ ≤ (|H.r p q₀ * a| + |a - 1|) + |J / (4 * l ^ 2) - 1| := by linarith [abs_add_le (H.r p q₀ * a) (a - 1)]
        _ ≤ 54 * δ := by linarith
    have hden_lo : 1 / 2 ≤ J / (4 * l ^ 2) := by linarith [(abs_le.mp hJ_bd).1]
    have hden_pos : 0 < J / (4 * l ^ 2) := by linarith
    have hsub : (1 + H.r p q₀) * a / (J / (4 * l ^ 2)) - 1 =
        ((1 + H.r p q₀) * a - J / (4 * l ^ 2)) / (J / (4 * l ^ 2)) := by field_simp
    rw [hsub, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |(1 + H.r p q₀) * a - J / (4 * l ^ 2)| ≤ 54 * δ := hnum
      _ ≤ 200 * δ * (1 / 2) := by linarith
      _ ≤ 200 * δ * (J / (4 * l ^ 2)) := mul_le_mul_of_nonneg_left hden_lo (by positivity)
  have hq_sq_le : 2 * q₀ ^ 2 / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : l ^ 2 = p ^ 2 + q₀ ^ 2 := rad2_sq p q₀
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    linarith
  have hp_sq_le : 2 * p ^ 2 / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : l ^ 2 = p ^ 2 + q₀ ^ 2 := rad2_sq p q₀
    have hq2 : 0 ≤ q₀ ^ 2 := sq_nonneg q₀
    linarith
  have hpq_le : 2 * p * q₀ / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : l ^ 2 = p ^ 2 + q₀ ^ 2 := rad2_sq p q₀
    have hpq2 : 2 * p * q₀ ≤ p ^ 2 + q₀ ^ 2 := two_mul_le_add_sq p q₀
    linarith [sq_nonneg l]
  refine ⟨ha1.trans (by dsimp only [C₁, δ]; linarith),
    ha2.trans (by dsimp only [C₁, δ]; linarith),
    ha3.trans (by dsimp only [C₁, δ]; linarith),
    ha4.trans (by dsimp only [C₁, δ]; linarith),
    hJ_pos,
    hJ_bd.trans (by dsimp only [C₁, δ]; linarith),
    hx_bd, ?_, ?_, ?_, ?_⟩
  · have heq : 2 * H.y p q₀ * (H.dx_dq p q₀ / J) / p - 2 * q₀ ^ 2 / l ^ 2 =
        (2 * q₀ ^ 2 / l ^ 2) * ((1 + H.r p q₀) * a4 / (J / (4 * l ^ 2)) - 1) := by
      have h4 : H.dx_dq p q₀ = 2 * q₀ * a4 := by simp only [a4]; field_simp
      rw [hy_eq, h4]; field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul hq_sq_le (hratio a4 ha4) (abs_nonneg _) (by norm_num)
    dsimp only [C₁, δ]; linarith
  · have heq : 2 * H.y p q₀ * (-H.dx_dp p q₀ / J) / q₀ - 2 * p ^ 2 / l ^ 2 =
        (2 * p ^ 2 / l ^ 2) * ((1 + H.r p q₀) * a3 / (J / (4 * l ^ 2)) - 1) := by
      have h3 : H.dx_dp p q₀ = -2 * p * a3 := by simp only [a3]; field_simp
      rw [hy_eq, h3]; field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul hp_sq_le (hratio a3 ha3) (abs_nonneg _) (by norm_num)
    dsimp only [C₁, δ]; linarith
  · have heq : 2 * H.y p q₀ * (-H.dy_dq p q₀ / J) / p + 2 * p * q₀ / l ^ 2 =
        -(2 * p * q₀ / l ^ 2) * ((1 + H.r p q₀) * a2 / (J / (4 * l ^ 2)) - 1) := by
      have h2 : H.dy_dq p q₀ = 2 * p * a2 := by simp only [a2]; field_simp
      rw [hy_eq, h2]; field_simp; ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have := mul_le_mul hpq_le (hratio a2 (ha2.trans (by linarith))) (abs_nonneg _) (by norm_num)
    dsimp only [C₁, δ]; linarith
  · have heq : 2 * H.y p q₀ * (H.dy_dp p q₀ / J) / q₀ - 2 * p * q₀ / l ^ 2 =
        (2 * p * q₀ / l ^ 2) * ((1 + H.r p q₀) * a1 / (J / (4 * l ^ 2)) - 1) := by
      have h1 : H.dy_dp p q₀ = 2 * q₀ * a1 := by simp only [a1]; field_simp
      rw [hy_eq, h1]; field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul hpq_le (hratio a1 (ha1.trans (by linarith))) (abs_nonneg _) (by norm_num)
    dsimp only [C₁, δ]; linarith

/-! ## §10.4 & §11.4 Uniform current limits discharging `Weyl.Asymptotic` and `Weyl.TimeSlices.far` -/

/-- Matrix conjugation identity: for `G = M * D²` with `D = diag(1, p, q₀)`, if
`L(G) = L(M) * D² + M * (Λ * D²)` where `Λ = diag(0, lam1, lam2)`, then
`D_l⁻¹ * (L(G) * G⁻¹) * D_l = (D_l⁻¹ * L(M) * D_l) * B⁻¹ + B * Λ * B⁻¹`
where `D_l = diag(1, l, l)` and `B = D_l⁻¹ * M * D_l`. -/
theorem current_conjugation_bound {M dM : Mat} {p q₀ l lam1 lam2 δ η : ℝ}
    (hp : 0 < p) (hq : 0 < q₀) (hl : 0 < l)
    (hδ0 : 0 ≤ δ) (hη0 : 0 ≤ η) (hδ : δ ≤ 1 / 8) (hη : η ≤ 1 / 8)
    (hlam1 : |lam1| ≤ 3) (hlam2 : |lam2| ≤ 3)
    (hM_diag : ∀ i : Fin 3, |M i i - mink3 i i| ≤ δ)
    (hM_01 : l * |M 0 1| ≤ η) (hM_02 : l * |M 0 2| ≤ η)
    (hM_10 : |M 1 0| / l ≤ η) (hM_20 : |M 2 0| / l ≤ η)
    (hM_12 : |M 1 2| ≤ η) (hM_21 : |M 2 1| ≤ η)
    (hdM_diag : ∀ i : Fin 3, |dM i i| ≤ δ)
    (hdM_01 : l * |dM 0 1| ≤ η) (hdM_02 : l * |dM 0 2| ≤ η)
    (hdM_10 : |dM 1 0| / l ≤ η) (hdM_20 : |dM 2 0| / l ≤ η)
    (hdM_12 : |dM 1 2| ≤ η) (hdM_21 : |dM 2 1| ≤ η) :
    let D2 : Mat := diagonal ![1, p ^ 2, q₀ ^ 2]
    let Λ : Mat := diagonal ![0, lam1, lam2]
    let G : Mat := M * D2
    let LG : Mat := dM * D2 + M * (Λ * D2)
    let K : Mat := LG * G⁻¹
    (∀ i : Fin 3, |K i i - Λ i i| ≤ 200 * (δ + η ^ 2)) ∧
    |K 1 0| ≤ 100 * l * η ∧ |K 2 0| ≤ 100 * l * η ∧
    |K 0 1| ≤ 100 * (η / l) ∧ |K 0 2| ≤ 100 * (η / l) ∧
    |K 1 2| ≤ 100 * η ∧ |K 2 1| ≤ 100 * η := by
  dsimp only
  set D2 : Mat := diagonal ![1, p ^ 2, q₀ ^ 2]
  set Λ : Mat := diagonal ![0, lam1, lam2]
  set Dl : Mat := diagonal ![1, l, l]
  set Dl_inv : Mat := diagonal ![1, l⁻¹, l⁻¹]
  set B : Mat := Dl_inv * M * Dl
  set E : Mat := Dl_inv * dM * Dl
  have hDl_mul : Dl * Dl_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dl, Dl_inv, hl.ne']
  have hDl_mul' : Dl_inv * Dl = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dl, Dl_inv, hl.ne']
  have hB_entry : ∀ i j : Fin 3, B i j =
      (if i = 0 then 1 else l⁻¹) * M i j * (if j = 0 then 1 else l) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [B, Dl, Dl_inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hE_entry : ∀ i j : Fin 3, E i j =
      (if i = 0 then 1 else l⁻¹) * dM i j * (if j = 0 then 1 else l) := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [E, Dl, Dl_inv, Matrix.mul_apply, Fin.sum_univ_three]
  have hB_diag : ∀ i : Fin 3, |B i i - mink3 i i| ≤ δ := by
    intro i; rw [hB_entry]
    fin_cases i
    · simpa using hM_diag 0
    · have : l⁻¹ * M 1 1 * l = M 1 1 := by field_simp [hl.ne']
      simpa [this] using hM_diag 1
    · have : l⁻¹ * M 2 2 * l = M 2 2 := by field_simp [hl.ne']
      simpa [this] using hM_diag 2
  have hB_off : ∀ i j : Fin 3, i ≠ j → |B i j| ≤ η := by
    intro i j hij; rw [hB_entry]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [abs_mul, abs_of_pos hl, mul_comm] using hM_01
    · simpa [abs_mul, abs_of_pos hl, mul_comm] using hM_02
    · simpa [abs_mul, abs_of_pos hl, div_eq_inv_mul] using hM_10
    · exact (hij rfl).elim
    · have : l⁻¹ * M 1 2 * l = M 1 2 := by field_simp [hl.ne']
      simpa [this] using hM_12
    · simpa [abs_mul, abs_of_pos hl, div_eq_inv_mul] using hM_20
    · have : l⁻¹ * M 2 1 * l = M 2 1 := by field_simp [hl.ne']
      simpa [this] using hM_21
    · exact (hij rfl).elim
  have hE_diag : ∀ i : Fin 3, |E i i| ≤ δ := by
    intro i; rw [hE_entry]
    fin_cases i
    · simpa using hdM_diag 0
    · have : l⁻¹ * dM 1 1 * l = dM 1 1 := by field_simp [hl.ne']
      simpa [this] using hdM_diag 1
    · have : l⁻¹ * dM 2 2 * l = dM 2 2 := by field_simp [hl.ne']
      simpa [this] using hdM_diag 2
  have hE_off : ∀ i j : Fin 3, i ≠ j → |E i j| ≤ η := by
    intro i j hij; rw [hE_entry]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [abs_mul, abs_of_pos hl, mul_comm] using hdM_01
    · simpa [abs_mul, abs_of_pos hl, mul_comm] using hdM_02
    · simpa [abs_mul, abs_of_pos hl, div_eq_inv_mul] using hdM_10
    · exact (hij rfl).elim
    · have : l⁻¹ * dM 1 2 * l = dM 1 2 := by field_simp [hl.ne']
      simpa [this] using hdM_12
    · simpa [abs_mul, abs_of_pos hl, div_eq_inv_mul] using hdM_20
    · have : l⁻¹ * dM 2 1 * l = dM 2 1 := by field_simp [hl.ne']
      simpa [this] using hdM_21
    · exact (hij rfl).elim
  obtain ⟨_, hBdet, hBinv_diag, hBinv_off⟩ := near_mink3_inv hδ0 hη0 hδ hη hB_diag hB_off
  -- Prove K = Dl * (E * B⁻¹ + B * Λ * B⁻¹) * Dl_inv.
  have hM_eq : M = Dl * B * Dl_inv := by
    simp only [B, Matrix.mul_assoc, hDl_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc Dl Dl_inv, hDl_mul, Matrix.one_mul]
  have hdM_eq : dM = Dl * E * Dl_inv := by
    simp only [E, Matrix.mul_assoc, hDl_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc Dl Dl_inv, hDl_mul, Matrix.one_mul]
  have hD2_inv : D2 * diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D2, hp.ne', hq.ne']
  have hD2_inv' : diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * D2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D2, hp.ne', hq.ne']
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hBdet)
  have hBinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)
  have hG_inv : (M * D2)⁻¹ = diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv) := by
    have hmul : (M * D2) * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv)) = 1 := by
      calc M * D2 * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv))
          = M * (D2 * diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹]) * (Dl * B⁻¹ * Dl_inv) := by
            simp only [Matrix.mul_assoc]
        _ = M * (Dl * B⁻¹ * Dl_inv) := by rw [hD2_inv, Matrix.mul_one]
        _ = Dl * B * (Dl_inv * Dl) * B⁻¹ * Dl_inv := by rw [hM_eq]; simp only [Matrix.mul_assoc]
        _ = Dl * (B * B⁻¹) * Dl_inv := by rw [hDl_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hBBinv, Matrix.mul_one, hDl_mul]
    have hdetG : (M * D2).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hG_unit : IsUnit (M * D2).det := isUnit_iff_ne_zero.mpr hdetG
    calc (M * D2)⁻¹ = (M * D2)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (M * D2)⁻¹ * ((M * D2) * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv))) := by rw [hmul]
      _ = ((M * D2)⁻¹ * (M * D2)) * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv)) := by
            rw [← Matrix.mul_assoc]
      _ = diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv) := by
            rw [Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
  have hDl_Λ : Dl_inv * Λ = Λ * Dl_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Dl_inv, Λ, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  set Q : Mat := E * B⁻¹ + B * Λ * B⁻¹
  have hK_eq : (dM * D2 + M * (Λ * D2)) * (M * D2)⁻¹ = Dl * Q * Dl_inv := by
    rw [hG_inv, Matrix.add_mul]
    have hterm1 : dM * D2 * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv)) =
        Dl * (E * B⁻¹) * Dl_inv := by
      calc dM * D2 * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv))
          = dM * (D2 * diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹]) * (Dl * B⁻¹ * Dl_inv) := by
            simp only [Matrix.mul_assoc]
        _ = Dl * E * (Dl_inv * Dl) * B⁻¹ * Dl_inv := by
            rw [hD2_inv, Matrix.mul_one, hdM_eq]; simp only [Matrix.mul_assoc]
        _ = Dl * (E * B⁻¹) * Dl_inv := by rw [hDl_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hterm2 : M * (Λ * D2) * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv)) =
        Dl * (B * Λ * B⁻¹) * Dl_inv := by
      calc M * (Λ * D2) * (diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹] * (Dl * B⁻¹ * Dl_inv))
          = M * Λ * (D2 * diagonal ![1, (p ^ 2)⁻¹, (q₀ ^ 2)⁻¹]) * (Dl * B⁻¹ * Dl_inv) := by
            simp only [Matrix.mul_assoc]
        _ = Dl * B * (Dl_inv * Λ) * Dl * B⁻¹ * Dl_inv := by
            rw [hD2_inv, Matrix.mul_one, hM_eq]; simp only [Matrix.mul_assoc]
        _ = Dl * B * Λ * (Dl_inv * Dl) * B⁻¹ * Dl_inv := by
            rw [hDl_Λ]; simp only [Matrix.mul_assoc]
        _ = Dl * (B * Λ * B⁻¹) * Dl_inv := by
            rw [hDl_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2]
    simp only [Q, Matrix.mul_add, Matrix.add_mul]
  -- Entry bounds on Q = E * B⁻¹ + B * Λ * B⁻¹.
  have hB_diag_abs : ∀ i : Fin 3, |B i i| ≤ 2 := by
    intro i; have h1 := abs_le.mp (hB_diag i)
    have hm : |mink3 i i| = 1 := by fin_cases i <;> simp [mink3]
    have hm_le := abs_le.mp (hm.le)
    rw [abs_le]; constructor <;> linarith
  have hBinv_diag_abs : ∀ i : Fin 3, |B⁻¹ i i| ≤ 6 := by
    intro i; have h1 := abs_le.mp (hBinv_diag i)
    have hm : |mink3 i i| = 1 := by fin_cases i <;> simp [mink3]
    have hm_le := abs_le.mp (hm.le)
    have hsmall : 28 * (δ + η ^ 2) ≤ 4 := by nlinarith
    rw [abs_le]; constructor <;> linarith
  have hΛ_abs : ∀ k : Fin 3, |Λ k k| ≤ 3 := by
    intro k; fin_cases k <;> simp [Λ, hlam1, hlam2]
  have hEB_diag : ∀ i : Fin 3, |(E * B⁻¹) i i| ≤ 6 * δ + 10 * η ^ 2 := by
    intro i
    rw [Matrix.mul_apply]
    have hsplit : ∑ k : Fin 3, E i k * B⁻¹ k i =
        E i i * B⁻¹ i i + ∑ k ∈ Finset.univ.erase i, E i k * B⁻¹ k i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    have h1 : |E i i * B⁻¹ i i| ≤ δ * 6 := by
      rw [abs_mul]; exact mul_le_mul (hE_diag i) (hBinv_diag_abs i) (abs_nonneg _) hδ0
    have h2 : |∑ k ∈ Finset.univ.erase i, E i k * B⁻¹ k i| ≤ 10 * η ^ 2 := by
      calc |∑ k ∈ Finset.univ.erase i, E i k * B⁻¹ k i|
          ≤ ∑ k ∈ Finset.univ.erase i, |E i k * B⁻¹ k i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i, (5 * η ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            rw [abs_mul]
            have := mul_le_mul (hE_off i k hki.symm) (hBinv_off k i hki) (abs_nonneg _) hη0
            nlinarith
        _ = 10 * η ^ 2 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    linarith [abs_add_le (E i i * B⁻¹ i i) (∑ k ∈ Finset.univ.erase i, E i k * B⁻¹ k i)]
  have hEB_off : ∀ i j : Fin 3, i ≠ j → |(E * B⁻¹) i j| ≤ 10 * η := by
    intro i j hij
    rw [Matrix.mul_apply]
    have hsplit1 : ∑ k : Fin 3, |E i k * B⁻¹ k j| =
        |E i i * B⁻¹ i j| + ∑ k ∈ Finset.univ.erase i, |E i k * B⁻¹ k j| :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit2 : ∑ k ∈ Finset.univ.erase i, |E i k * B⁻¹ k j| =
        |E i j * B⁻¹ j j| + ∑ k ∈ (Finset.univ.erase i).erase j, |E i k * B⁻¹ k j| :=
      (Finset.add_sum_erase _ _ hj_mem).symm
    have ht1 : |E i i * B⁻¹ i j| ≤ 1 * η := by
      rw [abs_mul]
      have h1 := mul_le_mul (hE_diag i) (hBinv_off i j hij) (abs_nonneg _) hδ0
      have h2 : δ * (5 * η) ≤ (1 / 8) * (5 * η) := mul_le_mul_of_nonneg_right hδ (by linarith only [hη0])
      linarith only [h1, h2, hη0]
    have ht2 : |E i j * B⁻¹ j j| ≤ 6 * η := by
      rw [abs_mul]
      have h1 := mul_le_mul (hE_off i j hij) (hBinv_diag_abs j) (abs_nonneg _) hη0
      linarith only [h1]
    have ht3 : ∑ k ∈ (Finset.univ.erase i).erase j, |E i k * B⁻¹ k j| ≤ 1 * η := by
      calc ∑ k ∈ (Finset.univ.erase i).erase j, |E i k * B⁻¹ k j|
          ≤ ∑ _k ∈ (Finset.univ.erase i).erase j, (1 * η) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            rw [abs_mul]
            have h1 := mul_le_mul (hE_off i k hki.symm) (hBinv_off k j hkj) (abs_nonneg _) hη0
            have h2 : η * (5 * η) ≤ (1 / 8) * (5 * η) := mul_le_mul_of_nonneg_right hη (by linarith only [hη0])
            linarith only [h1, h2, hη0]
        _ = 1 * η := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem hj_mem,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]; norm_num
    calc |∑ k : Fin 3, E i k * B⁻¹ k j| ≤ ∑ k : Fin 3, |E i k * B⁻¹ k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = |E i i * B⁻¹ i j| + |E i j * B⁻¹ j j| +
            ∑ k ∈ (Finset.univ.erase i).erase j, |E i k * B⁻¹ k j| := by rw [hsplit1, hsplit2, add_assoc]
      _ ≤ 10 * η := by linarith only [ht1, ht2, ht3, hη0]
  have hBLB_entry : ∀ i j : Fin 3, (B * Λ * B⁻¹) i j = ∑ k : Fin 3, B i k * Λ k k * B⁻¹ k j := by
    intro i j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Λ, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
  have hBLB_diag : ∀ i : Fin 3, |(B * Λ * B⁻¹) i i - Λ i i| ≤ 180 * (δ + η ^ 2) := by
    intro i
    rw [hBLB_entry]
    have hsplit : ∑ k : Fin 3, B i k * Λ k k * B⁻¹ k i =
        B i i * Λ i i * B⁻¹ i i + ∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit]
    have hmain : |B i i * Λ i i * B⁻¹ i i - Λ i i| ≤ 150 * (δ + η ^ 2) := by
      have hm2 : (mink3 i i) ^ 2 = 1 := by fin_cases i <;> simp [mink3]
      have hsp : B i i * Λ i i * B⁻¹ i i - Λ i i =
          Λ i i * ((B i i - mink3 i i) * B⁻¹ i i + mink3 i i * (B⁻¹ i i - mink3 i i)) := by
        linear_combination Λ i i * hm2
      rw [hsp, abs_mul]
      have h1 : |(B i i - mink3 i i) * B⁻¹ i i| ≤ δ * 6 := by
        rw [abs_mul]; exact mul_le_mul (hB_diag i) (hBinv_diag_abs i) (abs_nonneg _) hδ0
      have hmi : |mink3 i i| = 1 := by fin_cases i <;> simp [mink3]
      have h2 : |mink3 i i * (B⁻¹ i i - mink3 i i)| ≤ 28 * (δ + η ^ 2) := by
        rw [abs_mul, hmi, one_mul]; exact hBinv_diag i
      have h3 : |(B i i - mink3 i i) * B⁻¹ i i + mink3 i i * (B⁻¹ i i - mink3 i i)| ≤
          34 * (δ + η ^ 2) := by
        have := abs_add_le ((B i i - mink3 i i) * B⁻¹ i i) (mink3 i i * (B⁻¹ i i - mink3 i i))
        linarith only [this, h1, h2, sq_nonneg η]
      calc |Λ i i| * |(B i i - mink3 i i) * B⁻¹ i i + mink3 i i * (B⁻¹ i i - mink3 i i)|
          ≤ 3 * (34 * (δ + η ^ 2)) := mul_le_mul (hΛ_abs i) h3 (abs_nonneg _) (by norm_num)
        _ ≤ 150 * (δ + η ^ 2) := by linarith only [hδ0, sq_nonneg η]
    have hrem : |∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i| ≤ 30 * η ^ 2 := by
      calc |∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i|
          ≤ ∑ k ∈ Finset.univ.erase i, |B i k * Λ k k * B⁻¹ k i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase i, (15 * η ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            rw [abs_mul, abs_mul]
            have h1 := mul_le_mul (hB_off i k hki.symm) (hΛ_abs k) (abs_nonneg _) hη0
            have h2 := mul_le_mul h1 (hBinv_off k i hki) (abs_nonneg _) (by linarith only [hη0])
            have h3 : η * 3 * (5 * η) = 15 * η ^ 2 := by ring
            linarith only [h2, h3]
        _ = 30 * η ^ 2 := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
    have hsp : B i i * Λ i i * B⁻¹ i i + (∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i) - Λ i i =
        (B i i * Λ i i * B⁻¹ i i - Λ i i) + ∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i := by ring
    rw [hsp]
    linarith only [abs_add_le (B i i * Λ i i * B⁻¹ i i - Λ i i)
      (∑ k ∈ Finset.univ.erase i, B i k * Λ k k * B⁻¹ k i), hmain, hrem, hδ0]
  have hBLB_off : ∀ i j : Fin 3, i ≠ j → |(B * Λ * B⁻¹) i j| ≤ 90 * η := by
    intro i j hij
    rw [hBLB_entry]
    calc |∑ k : Fin 3, B i k * Λ k k * B⁻¹ k j|
        ≤ ∑ k : Fin 3, |B i k * Λ k k * B⁻¹ k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, (30 * η) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_mul]
          by_cases hki : k = i
          · subst hki
            have h1 := mul_le_mul (hB_diag_abs k) (hΛ_abs k) (abs_nonneg _) (by norm_num)
            have h2 := mul_le_mul h1 (hBinv_off k j hij) (abs_nonneg _) (by norm_num)
            linarith only [h2]
          · have h1 := mul_le_mul (hB_off i k (Ne.symm hki)) (hΛ_abs k) (abs_nonneg _) hη0
            by_cases hkj : k = j
            · subst hkj
              have h2 := mul_le_mul h1 (hBinv_diag_abs k) (abs_nonneg _) (by linarith only [hη0])
              linarith only [h2, hη0]
            · have h2 := mul_le_mul h1 (hBinv_off k j hkj) (abs_nonneg _) (by linarith only [hη0])
              have h3 : η * 3 * (5 * η) = 15 * η * η := by ring
              have h4 : 15 * η * η ≤ 15 * η * (1 / 8) :=
                mul_le_mul_of_nonneg_left hη (by linarith only [hη0])
              linarith only [h2, h3, h4, hη0]
      _ = 90 * η := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  have hQ_diag : ∀ i : Fin 3, |Q i i - Λ i i| ≤ 200 * (δ + η ^ 2) := by
    intro i
    have hsp : Q i i - Λ i i = (E * B⁻¹) i i + ((B * Λ * B⁻¹) i i - Λ i i) := by
      simp only [Q, Matrix.add_apply]; ring
    rw [hsp]
    have := abs_add_le ((E * B⁻¹) i i) ((B * Λ * B⁻¹) i i - Λ i i)
    have h1 := hEB_diag i; have h2 := hBLB_diag i
    linarith only [this, h1, h2, hδ0, sq_nonneg η]
  have hQ_off : ∀ i j : Fin 3, i ≠ j → |Q i j| ≤ 100 * η := by
    intro i j hij
    simp only [Q, Matrix.add_apply]
    linarith only [abs_add_le ((E * B⁻¹) i j) ((B * Λ * B⁻¹) i j), hEB_off i j hij, hBLB_off i j hij]
  -- Unconjugate K = Dl * Q * Dl_inv.
  have hK_entry : ∀ i j : Fin 3, ((dM * D2 + M * (Λ * D2)) * (M * D2)⁻¹) i j =
      (if i = 0 then 1 else l) * Q i j * (if j = 0 then 1 else l⁻¹) := by
    intro i j; rw [hK_eq]
    fin_cases i <;> fin_cases j <;> simp [Dl, Dl_inv, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hK_entry]
    fin_cases i
    · simpa using hQ_diag 0
    · have : l * Q 1 1 * l⁻¹ = Q 1 1 := by field_simp [hl.ne']
      simpa [this] using hQ_diag 1
    · have : l * Q 2 2 * l⁻¹ = Q 2 2 := by field_simp [hl.ne']
      simpa [this] using hQ_diag 2
  · rw [hK_entry]; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true, mul_one]
    rw [abs_mul, abs_of_pos hl]
    have := mul_le_mul_of_nonneg_left (hQ_off 1 0 (by decide)) hl.le; linarith
  · rw [hK_entry]; simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, ite_true, mul_one]
    rw [abs_mul, abs_of_pos hl]
    have := mul_le_mul_of_nonneg_left (hQ_off 2 0 (by decide)) hl.le; linarith
  · rw [hK_entry]; simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, one_mul]
    rw [abs_mul, abs_inv, abs_of_pos hl, ← div_eq_mul_inv]
    have := div_le_div_of_nonneg_right (hQ_off 0 1 (by decide)) hl.le; rw [mul_div_assoc] at this; exact this
  · rw [hK_entry]; simp only [ite_true, show (2 : Fin 3) ≠ 0 by decide, ite_false, one_mul]
    rw [abs_mul, abs_inv, abs_of_pos hl, ← div_eq_mul_inv]
    have := div_le_div_of_nonneg_right (hQ_off 0 2 (by decide)) hl.le; rw [mul_div_assoc] at this; exact this
  · rw [hK_entry]; simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    have : l * Q 1 2 * l⁻¹ = Q 1 2 := by field_simp [hl.ne']
    rw [this]; exact hQ_off 1 2 (by decide)
  · rw [hK_entry]; simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    have : l * Q 2 1 * l⁻¹ = Q 2 1 := by field_simp [hl.ne']
    rw [this]; exact hQ_off 2 1 (by decide)

/-- Symmetric factorization lapse bound: if `G = D * S * D` with `D = diag(1, p, q₀)`
(`p, q₀ > 0`) and `S` is near `mink3`, then `(G⁻¹) 0 0 = S⁻¹ 0 0` is near `-1`. -/
theorem lapse_bound_of_symm_factor {S : Mat} {p q₀ δ η : ℝ}
    (hp : 0 < p) (hq : 0 < q₀)
    (hδ0 : 0 ≤ δ) (hη0 : 0 ≤ η) (hδ : δ ≤ 1 / 8) (hη : η ≤ 1 / 8)
    (hS_diag : ∀ i : Fin 3, |S i i - mink3 i i| ≤ δ)
    (hS_off : ∀ i j : Fin 3, i ≠ j → |S i j| ≤ η) :
    let D : Mat := diagonal ![1, p, q₀]
    let G : Mat := D * S * D
    |G⁻¹ 0 0 + 1| ≤ 28 * (δ + η ^ 2) := by
  dsimp only
  set D : Mat := diagonal ![1, p, q₀]
  set Dinv : Mat := diagonal ![1, p⁻¹, q₀⁻¹]
  have hDD : D * Dinv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hp.ne', hq.ne']
  have hDD' : Dinv * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hp.ne', hq.ne']
  obtain ⟨_, hSdet, hSinv_diag, _⟩ := near_mink3_inv hδ0 hη0 hδ hη hS_diag hS_off
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  set G : Mat := D * S * D
  have hGinv : G⁻¹ = Dinv * S⁻¹ * Dinv := by
    have hmul : G * (Dinv * S⁻¹ * Dinv) = 1 := by
      calc G * (Dinv * S⁻¹ * Dinv)
          = D * S * (D * Dinv) * S⁻¹ * Dinv := by simp only [G, Matrix.mul_assoc]
        _ = D * (S * S⁻¹) * Dinv := by rw [hDD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSS, Matrix.mul_one, hDD]
    have hdetG : G.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hgu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdetG
    have h1 := congrArg (fun X => G⁻¹ * X) hmul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hgu, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  rw [hGinv]
  have h00 : (Dinv * S⁻¹ * Dinv) 0 0 = S⁻¹ 0 0 := by
    simp [Dinv, Matrix.mul_apply, Fin.sum_univ_three]
  rw [h00]
  simpa [mink3] using hSinv_diag 0

/-! ### Minimal bridge from polar coordinates on `0 < y` to `Weyl.Asymptotic` & `TimeSlices.far` -/

/-- Minimal polar-asymptotic interface bridging `(§10.1–§10.3)` outputs on the far open
half-plane `{q : Plane | 0 < q.1 ∧ R₀ < rad 0 q}` to `Weyl.Asymptotic` and
`Weyl.TimeSlices.far` on the merged `WeylBlackLens.Weyl` structure. -/
structure PolarAsymptoticBridge (w : Weyl) where
  R₀ : ℝ
  α : ℝ
  ε : ℝ
  C : ℝ
  hR₀ : 1 ≤ R₀
  hα : 0 < α
  hε : 0 < ε
  hC : 0 ≤ C
  /-- Continuity of `g, U, V` up to the outer axes `{0 ≤ y, R₀ < rad 0 q}`. -/
  g_cont : ContinuousOn w.g {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q}
  U_cont : ContinuousOn w.U {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q}
  V_cont : ContinuousOn w.V {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q}
  /-- Polar coordinate pullback `(p, q₀)` on the open far half-plane `y > 0`. -/
  p : Plane → ℝ
  q₀ : Plane → ℝ
  p_pos : ∀ q, 0 < q.1 → R₀ < rad 0 q → 0 < p q
  q₀_pos : ∀ q, 0 < q.1 → R₀ < rad 0 q → 0 < q₀ q
  l_ge_one : ∀ q, 0 < q.1 → R₀ < rad 0 q → 1 ≤ rad2 (p q) (q₀ q)
  /-- Doubled-coordinate asymptotic comparison (§10.3). -/
  y_asymp : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |q.1 - 2 * p q * q₀ q| ≤ C * (rad2 (p q) (q₀ q)) ^ (2 - α)
  x_asymp : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |q.2 - ((q₀ q) ^ 2 - (p q) ^ 2)| ≤ C * (rad2 (p q) (q₀ q)) ^ (2 - α)
  /-- Axis-factored Gram decomposition `w.g q = M q * diag(1, p², q₀²)` and its
  logarithmic derivatives `w.U q = (Uy_M * D² + M * Λ_U * D²) * (w.g q)⁻¹`,
  `w.V q = (Vx_M * D² + M * Λ_V * D²) * (w.g q)⁻¹`. -/
  M : Plane → Mat
  LU_M : Plane → Mat
  LV_M : Plane → Mat
  lamU1 : Plane → ℝ
  lamU2 : Plane → ℝ
  lamV1 : Plane → ℝ
  lamV2 : Plane → ℝ
  g_eq : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    w.g q = M q * diagonal ![1, (p q) ^ 2, (q₀ q) ^ 2]
  g_symm : ∀ q, 0 < q.1 → R₀ < rad 0 q → (w.g q)ᵀ = w.g q
  U_eq : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    w.U q = (LU_M q * diagonal ![1, (p q) ^ 2, (q₀ q) ^ 2] +
      M q * (diagonal ![0, lamU1 q, lamU2 q] * diagonal ![1, (p q) ^ 2, (q₀ q) ^ 2])) * (w.g q)⁻¹
  V_eq : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    w.V q = (LV_M q * diagonal ![1, (p q) ^ 2, (q₀ q) ^ 2] +
      M q * (diagonal ![0, lamV1 q, lamV2 q] * diagonal ![1, (p q) ^ 2, (q₀ q) ^ 2])) * (w.g q)⁻¹
  /-- Decay of `M` (§10.2): diagonal `mink3 + O(l^{-α})`, off-diagonal in `D_l`-frame `O(l^{-2-ε})`. -/
  M_diag : ∀ q, 0 < q.1 → R₀ < rad 0 q → ∀ i : Fin 3,
    |M q i i - mink3 i i| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  M_01 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |M q 0 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  M_02 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |M q 0 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  M_10 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |M q 1 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  M_20 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |M q 2 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  M_12 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |M q 1 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  M_21 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |M q 2 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  /-- Symmetric-frame off-diagonal bounds (`g_{01}/p`, `g_{02}/q₀`, `g_{12}/(p q₀) = O(l^{-2-ε})`). -/
  S_01 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |w.g q 0 1| / p q ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  S_02 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |w.g q 0 2| / q₀ q ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  S_12 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |w.g q 1 2| / (p q * q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  /-- Decay of logarithmic derivatives `LU_M`, `LV_M` (§10.2–§10.4). -/
  LU_diag : ∀ q, 0 < q.1 → R₀ < rad 0 q → ∀ i : Fin 3,
    |LU_M q i i| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  LU_01 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |LU_M q 0 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LU_02 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |LU_M q 0 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LU_10 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LU_M q 1 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LU_20 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LU_M q 2 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LU_12 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LU_M q 1 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LU_21 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LU_M q 2 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_diag : ∀ q, 0 < q.1 → R₀ < rad 0 q → ∀ i : Fin 3,
    |LV_M q i i| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  LV_01 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |LV_M q 0 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_02 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    rad2 (p q) (q₀ q) * |LV_M q 0 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_10 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LV_M q 1 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_20 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LV_M q 2 0| / rad2 (p q) (q₀ q) ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_12 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LV_M q 1 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  LV_21 : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |LV_M q 2 1| ≤ C * (rad2 (p q) (q₀ q)) ^ (-2 - ε)
  /-- Inverse logarithmic derivative asymptotics (§10.3). -/
  lamU1_bd : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |lamU1 q - 2 * (q₀ q) ^ 2 / (rad2 (p q) (q₀ q)) ^ 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  lamU2_bd : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |lamU2 q - 2 * (p q) ^ 2 / (rad2 (p q) (q₀ q)) ^ 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  lamV1_bd : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |lamV1 q + 2 * p q * q₀ q / (rad2 (p q) (q₀ q)) ^ 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)
  lamV2_bd : ∀ q, 0 < q.1 → R₀ < rad 0 q →
    |lamV2 q - 2 * p q * q₀ q / (rad2 (p q) (q₀ q)) ^ 2| ≤ C * (rad2 (p q) (q₀ q)) ^ (-α)

/-- Extending a closed inequality from the open half-plane `{0 < q.1, R₀ < rad 0 q}` to
the closed half-plane `{0 ≤ q.1, R₀ < rad 0 q}` by right-continuity in `q.1`. -/
theorem closed_halfplane_le_of_open {R₀ : ℝ} {f g : Plane → ℝ}
    (hf : ContinuousOn f {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q})
    (hg : ContinuousOn g {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q})
    (hopen : ∀ q, 0 < q.1 → R₀ < rad 0 q → f q ≤ g q) :
    ∀ q, 0 ≤ q.1 → R₀ < rad 0 q → f q ≤ g q := by
  intro q hq1 hqr
  rcases eq_or_lt_of_le hq1 with h0 | hpos
  · let γ : ℝ → Plane := fun t => (t, q.2)
    have hγ0 : γ 0 = q := by ext <;> simp [γ, h0]
    have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[{p : Plane | 0 ≤ p.1 ∧ R₀ < rad 0 p}] q) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : ContinuousAt γ 0 := (by fun_prop : Continuous γ).continuousAt
        rw [← hγ0]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ⟨le_of_lt ht, ?_⟩
        have hle : rad 0 q ≤ rad 0 (t, q.2) := by
          unfold rad
          exact Real.sqrt_le_sqrt (by nlinarith [h0])
        exact lt_of_lt_of_le hqr hle
    have hf_t := (hf q ⟨hq1, hqr⟩).tendsto.comp hγ_tend
    have hg_t := (hg q ⟨hq1, hqr⟩).tendsto.comp hγ_tend
    refine le_of_tendsto_of_tendsto hf_t hg_t ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hle : rad 0 q ≤ rad 0 (t, q.2) := by
      unfold rad
      exact Real.sqrt_le_sqrt (by nlinarith [h0])
    exact hopen (t, q.2) ht (lt_of_lt_of_le hqr hle)
  · exact hopen q hpos hqr

theorem continuous_rad0 : Continuous (rad 0) := by
  unfold rad
  fun_prop

theorem rad0_nonneg (q : Plane) : 0 ≤ rad 0 q := Real.sqrt_nonneg _

theorem rad0_sq (q : Plane) : (rad 0 q) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  unfold rad
  simpa using Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + (q.2 - 0) ^ 2)

theorem continuousOn_cs0 {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ContinuousOn (cs 0) {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q} := by
  unfold cs
  refine ContinuousOn.div (by fun_prop) continuous_rad0.continuousOn ?_
  intro q hq
  have : 0 < rad 0 q := lt_of_le_of_lt hR₀ hq.2
  exact this.ne'

theorem continuousOn_sn0 {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ContinuousOn (sn 0) {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q} := by
  unfold sn
  refine ContinuousOn.div (by fun_prop) continuous_rad0.continuousOn ?_
  intro q hq
  have : 0 < rad 0 q := lt_of_le_of_lt hR₀ hq.2
  exact this.ne'

theorem continuousOn_rad0_rpow {R₀ p : ℝ} (hR₀ : 0 ≤ R₀) :
    ContinuousOn (fun q : Plane => (rad 0 q) ^ p) {q : Plane | 0 ≤ q.1 ∧ R₀ < rad 0 q} :=
  fun _ hq => (continuous_rad0.continuousAt.rpow_const
    (Or.inl (lt_of_le_of_lt hR₀ hq.2).ne')).continuousWithinAt

/-- 2D Euclidean triangle inequality: `|√(a² + b²) - √(c² + d²)| ≤ |a - c| + |b - d|`. -/
theorem abs_sqrt_sum_sq_sub_le (a b c d : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  have h1 : ∀ x y z w : ℝ, Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt (z ^ 2 + w ^ 2) + |x - z| + |y - w| := by
    intro x y z w
    have hs1 : 0 ≤ Real.sqrt (z ^ 2 + w ^ 2) := Real.sqrt_nonneg _
    have hdx : x ^ 2 ≤ (|z| + |x - z|) ^ 2 := by
      have : |x| ≤ |z| + |x - z| := by
        simpa [add_sub_cancel] using abs_add_le z (x - z)
      nlinarith [sq_abs x, sq_abs z, abs_nonneg x, abs_nonneg z, abs_nonneg (x - z)]
    have hdy : y ^ 2 ≤ (|w| + |y - w|) ^ 2 := by
      have : |y| ≤ |w| + |y - w| := by
        simpa [add_sub_cancel] using abs_add_le w (y - w)
      nlinarith [sq_abs y, sq_abs w, abs_nonneg y, abs_nonneg w, abs_nonneg (y - w)]
    have hz_le : |z| ≤ Real.sqrt (z ^ 2 + w ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w])
    have hw_le : |w| ≤ Real.sqrt (z ^ 2 + w ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
    have hsq : x ^ 2 + y ^ 2 ≤ (Real.sqrt (z ^ 2 + w ^ 2) + |x - z| + |y - w|) ^ 2 := by
      have hsqz : (Real.sqrt (z ^ 2 + w ^ 2)) ^ 2 = z ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
      have hx_exp : (|z| + |x - z|) ^ 2 = z ^ 2 + 2 * |z| * |x - z| + |x - z| ^ 2 := by
        rw [add_sq, sq_abs]
      have hy_exp : (|w| + |y - w|) ^ 2 = w ^ 2 + 2 * |w| * |y - w| + |y - w| ^ 2 := by
        rw [add_sq, sq_abs]
      nlinarith [abs_nonneg (x - z), abs_nonneg (y - w), hz_le, hw_le]
    rw [Real.sqrt_le_left (by positivity)]
    exact hsq
  rw [abs_le]
  constructor
  · have := h1 c d a b; rw [abs_sub_comm c a, abs_sub_comm d b] at this; linarith
  · have := h1 a b c d; linarith

/-- Radius and polar-angle comparison on the open far half-plane for `PolarAsymptoticBridge`. -/
theorem PolarAsymptoticBridge.rad_and_angle_bounds {w : Weyl} (B : PolarAsymptoticBridge w) :
    ∃ R₁ ≥ B.R₀, ∃ K ≥ 0,
      ∀ q, 0 < q.1 → R₁ < rad 0 q →
        let l := rad2 (B.p q) (B.q₀ q)
        let r := rad 0 q
        1 ≤ l ∧
        B.C * l ^ (-B.α) ≤ 1 / 8 ∧
        B.C * l ^ (-2 - B.ε) ≤ 1 / 8 ∧
        r / 2 ≤ l ^ 2 ∧ l ^ 2 ≤ 2 * r ∧
        |l ^ 2 / r - 1| ≤ K * r ^ (-B.α / 2) ∧
        |2 * (B.p q) ^ 2 / r - (1 - cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
        |2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
        |2 * B.p q * B.q₀ q / r - sn 0 q| ≤ K * r ^ (-B.α / 2) ∧
        |2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
        |2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
        |2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q| ≤ K * r ^ (-B.α / 2) := by
  have hα := B.hα
  have hε := B.hε
  have hC := B.hC
  have hR₀ := B.hR₀
  let C1 := max B.C 1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_le : B.C ≤ C1 := le_max_left _ _
  let L₀ := max (max 1 ((16 * C1) ^ (1 / B.α))) ((16 * C1) ^ (1 / (2 + B.ε)))
  have hL0_ge1 : 1 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  let R₁ := max B.R₀ ((1 + 2 * C1) * L₀ ^ 2)
  have hR₁_ge : B.R₀ ≤ R₁ := le_max_left _ _
  let K := 20 * C1 * (2 : ℝ) ^ (B.α / 2)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨R₁, hR₁_ge, K, hK_nn, fun q hq1 hqr => ?_⟩
  dsimp only
  set l := rad2 (B.p q) (B.q₀ q)
  set r := rad 0 q
  have hqR0 : B.R₀ < r := lt_of_le_of_lt hR₁_ge hqr
  have hr_pos : 0 < r := lt_trans (by linarith) hqR0
  have hl1 : 1 ≤ l := B.l_ge_one q hq1 hqR0
  have hl_pos : 0 < l := by linarith
  have hy := B.y_asymp q hq1 hqR0
  have hx := B.x_asymp q hq1 hqR0
  have hl2_eq : Real.sqrt ((2 * B.p q * B.q₀ q) ^ 2 + ((B.q₀ q) ^ 2 - (B.p q) ^ 2) ^ 2) = l ^ 2 := by
    have hid : (2 * B.p q * B.q₀ q) ^ 2 + ((B.q₀ q) ^ 2 - (B.p q) ^ 2) ^ 2 = (l ^ 2) ^ 2 := by
      rw [rad2_sq]; ring
    rw [hid, Real.sqrt_sq (by positivity)]
  have hrad_diff : |r - l ^ 2| ≤ 2 * C1 * l ^ (2 - B.α) := by
    have htri := abs_sqrt_sum_sq_sub_le q.1 q.2 (2 * B.p q * B.q₀ q) ((B.q₀ q) ^ 2 - (B.p q) ^ 2)
    have hr_eq : r = Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := by simp [r, rad]
    rw [← hr_eq, hl2_eq] at htri
    have h1 := hy.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    have h2 := hx.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    linarith
  have hl_gt_L0 : L₀ < l := by
    have hr_le : r ≤ (1 + 2 * C1) * l ^ 2 := by
      have hpow : l ^ (2 - B.α) ≤ l ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      have h1 := (abs_le.mp hrad_diff).2
      nlinarith
    have hr_gt : (1 + 2 * C1) * L₀ ^ 2 < r := lt_of_le_of_lt (le_max_right _ _) hqr
    have hsq : L₀ ^ 2 < l ^ 2 := by nlinarith
    nlinarith [hL0_ge1]
  have hsmall_α : C1 * l ^ (-B.α) ≤ 1 / 16 := by
    have h1 : (16 * C1) ^ (1 / B.α) < l :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hl_gt_L0
    have h2 : 16 * C1 ≤ l ^ B.α := by
      have hp := Real.rpow_le_rpow (by positivity) h1.le hα.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hp
      exact hp
    rw [Real.rpow_neg hl_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hl_pos B.α)]
    linarith
  have hsmall_ε : C1 * l ^ (-2 - B.ε) ≤ 1 / 16 := by
    have h1 : (16 * C1) ^ (1 / (2 + B.ε)) < l := lt_of_le_of_lt (le_max_right _ _) hl_gt_L0
    have h2 : 16 * C1 ≤ l ^ (2 + B.ε) := by
      have hp := Real.rpow_le_rpow (by positivity) h1.le (by linarith : (0 : ℝ) ≤ 2 + B.ε)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : (2 + B.ε : ℝ) ≠ 0), Real.rpow_one] at hp
      exact hp
    rw [show -2 - B.ε = -(2 + B.ε) by ring, Real.rpow_neg hl_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hl_pos (2 + B.ε))]
    linarith
  have hC_α : B.C * l ^ (-B.α) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le (-B.α)); linarith
  have hC_ε : B.C * l ^ (-2 - B.ε) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le (-2 - B.ε)); linarith
  have hl2_rpow : l ^ (2 - B.α) = l ^ 2 * l ^ (-B.α) := by
    rw [show (2 - B.α : ℝ) = (2 : ℝ) + (-B.α) by ring, Real.rpow_add hl_pos,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrad_rel : |r - l ^ 2| ≤ 2 * (C1 * l ^ (-B.α)) * l ^ 2 := by
    rw [hl2_rpow] at hrad_diff; linarith
  have hr_ge : l ^ 2 / 2 ≤ r := by
    have h1 := (abs_le.mp hrad_rel).1
    nlinarith [sq_nonneg l]
  have hr_le : r ≤ 2 * l ^ 2 := by
    have h1 := (abs_le.mp hrad_rel).2
    nlinarith [sq_nonneg l]
  have hl2_ge : r / 2 ≤ l ^ 2 := by linarith
  have hl2_le : l ^ 2 ≤ 2 * r := by linarith
  have hl_to_r : l ^ (-B.α) ≤ (2 : ℝ) ^ (B.α / 2) * r ^ (-B.α / 2) := by
    have hbase : (r / 2) ^ (1 / 2 : ℝ) ≤ l := by
      have h1 := Real.rpow_le_rpow (by positivity) hl2_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl_pos.le] at h1
      simpa using h1
    have h2 : l ^ (-B.α) ≤ ((r / 2) ^ (1 / 2 : ℝ)) ^ (-B.α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
    have he1 : (1 / 2 : ℝ) * (-B.α) = -B.α / 2 := by ring
    rw [he1, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(-B.α / 2) = B.α / 2 by ring, mul_comm] at h2
    exact h2
  set η := C1 * l ^ (-B.α)
  have hη_le : η ≤ C1 * (2 : ℝ) ^ (B.α / 2) * r ^ (-B.α / 2) := by
    dsimp only [η]
    calc C1 * l ^ (-B.α) ≤ C1 * ((2 : ℝ) ^ (B.α / 2) * r ^ (-B.α / 2)) :=
          mul_le_mul_of_nonneg_left hl_to_r hC1_pos.le
      _ = C1 * (2 : ℝ) ^ (B.α / 2) * r ^ (-B.α / 2) := by ring
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  have hl2r : |l ^ 2 / r - 1| ≤ 4 * η := by
    have hsp : l ^ 2 / r - 1 = (l ^ 2 - r) / r := by field_simp
    rw [hsp, abs_div, abs_of_pos hr_pos, abs_sub_comm, div_le_iff₀ hr_pos]
    calc |r - l ^ 2| ≤ 2 * η * l ^ 2 := hrad_rel
      _ ≤ 2 * η * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * η * r := by ring
  have hxr : |((B.q₀ q) ^ 2 - (B.p q) ^ 2) / r - cs 0 q| ≤ 2 * η := by
    have hcs : cs 0 q = q.2 / r := by simp [cs, r]
    rw [hcs, ← sub_div, abs_div, abs_of_pos hr_pos, abs_sub_comm, div_le_iff₀ hr_pos]
    have h1 := hx.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    rw [hl2_rpow] at h1
    calc |q.2 - ((B.q₀ q) ^ 2 - (B.p q) ^ 2)| ≤ η * l ^ 2 := by
          have : C1 * (l ^ 2 * l ^ (-B.α)) = η * l ^ 2 := by dsimp only [η]; ring
          linarith
      _ ≤ η * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hη_nn
      _ = 2 * η * r := by ring
  have hyr : |2 * B.p q * B.q₀ q / r - sn 0 q| ≤ 2 * η := by
    have hsn : sn 0 q = q.1 / r := by simp [sn, r]
    rw [hsn, ← sub_div, abs_div, abs_of_pos hr_pos, abs_sub_comm, div_le_iff₀ hr_pos]
    have h1 := hy.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hl_pos.le _))
    rw [hl2_rpow] at h1
    calc |q.1 - 2 * B.p q * B.q₀ q| ≤ η * l ^ 2 := by
          have : C1 * (l ^ 2 * l ^ (-B.α)) = η * l ^ 2 := by dsimp only [η]; ring
          linarith
      _ ≤ η * (2 * r) := mul_le_mul_of_nonneg_left (by linarith) hη_nn
      _ = 2 * η * r := by ring
  have h2p2_r : |2 * (B.p q) ^ 2 / r - (1 - cs 0 q)| ≤ 6 * η := by
    have hsp : 2 * (B.p q) ^ 2 / r - (1 - cs 0 q) =
        (l ^ 2 / r - 1) - (((B.q₀ q) ^ 2 - (B.p q) ^ 2) / r - cs 0 q) := by
      have hl2 : l ^ 2 = (B.p q) ^ 2 + (B.q₀ q) ^ 2 := rad2_sq _ _
      rw [hl2]; field_simp; ring
    rw [hsp]; linarith [abs_sub (l ^ 2 / r - 1) (((B.q₀ q) ^ 2 - (B.p q) ^ 2) / r - cs 0 q)]
  have h2q2_r : |2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)| ≤ 6 * η := by
    have hsp : 2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q) =
        (l ^ 2 / r - 1) + (((B.q₀ q) ^ 2 - (B.p q) ^ 2) / r - cs 0 q) := by
      have hl2 : l ^ 2 = (B.p q) ^ 2 + (B.q₀ q) ^ 2 := rad2_sq _ _
      rw [hl2]; field_simp; ring
    rw [hsp]; linarith [abs_add_le (l ^ 2 / r - 1) (((B.q₀ q) ^ 2 - (B.p q) ^ 2) / r - cs 0 q)]
  have hrl2 : |r / l ^ 2 - 1| ≤ 2 * η := by
    have hsp : r / l ^ 2 - 1 = (r - l ^ 2) / l ^ 2 := by field_simp
    rw [hsp, abs_div, abs_of_pos (by positivity : 0 < l ^ 2), div_le_iff₀ (by positivity)]
    linarith [hrad_rel]
  have hcs_abs : |cs 0 q| ≤ 1 := by
    rw [cs, sub_zero, abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith only [sq_nonneg q.1])
  have hsn_abs : |sn 0 q| ≤ 1 := by
    rw [sn, abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith only [sq_nonneg q.2])
  have h2q2_l : |2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)| ≤ 16 * η := by
    have hsp : 2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q) =
        (2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)) * (r / l ^ 2) + (1 + cs 0 q) * (r / l ^ 2 - 1) := by
      field_simp; ring
    rw [hsp]
    have hrl_le : |r / l ^ 2| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : |(2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)) * (r / l ^ 2)| ≤ 6 * η * 2 := by
      rw [abs_mul]; exact mul_le_mul h2q2_r hrl_le (abs_nonneg _) (by positivity)
    have h2 : |(1 + cs 0 q) * (r / l ^ 2 - 1)| ≤ 2 * (2 * η) := by
      rw [abs_mul]
      have hcs2 : |1 + cs 0 q| ≤ 2 := by
        have := abs_add_le (1 : ℝ) (cs 0 q); rw [abs_one] at this; linarith only [this, hcs_abs]
      exact mul_le_mul hcs2 hrl2 (abs_nonneg _) (by norm_num)
    linarith [abs_add_le ((2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)) * (r / l ^ 2))
      ((1 + cs 0 q) * (r / l ^ 2 - 1))]
  have h2p2_l : |2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)| ≤ 16 * η := by
    have hsp : 2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q) =
        (2 * (B.p q) ^ 2 / r - (1 - cs 0 q)) * (r / l ^ 2) + (1 - cs 0 q) * (r / l ^ 2 - 1) := by
      field_simp; ring
    rw [hsp]
    have hrl_le : |r / l ^ 2| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : |(2 * (B.p q) ^ 2 / r - (1 - cs 0 q)) * (r / l ^ 2)| ≤ 6 * η * 2 := by
      rw [abs_mul]; exact mul_le_mul h2p2_r hrl_le (abs_nonneg _) (by positivity)
    have h2 : |(1 - cs 0 q) * (r / l ^ 2 - 1)| ≤ 2 * (2 * η) := by
      rw [abs_mul]
      have hcs2 : |1 - cs 0 q| ≤ 2 := by
        have := abs_sub (1 : ℝ) (cs 0 q); rw [abs_one] at this; linarith only [this, hcs_abs]
      exact mul_le_mul hcs2 hrl2 (abs_nonneg _) (by norm_num)
    linarith [abs_add_le ((2 * (B.p q) ^ 2 / r - (1 - cs 0 q)) * (r / l ^ 2))
      ((1 - cs 0 q) * (r / l ^ 2 - 1))]
  have h2pq_l : |2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q| ≤ 10 * η := by
    have hsp : 2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q =
        (2 * B.p q * B.q₀ q / r - sn 0 q) * (r / l ^ 2) + sn 0 q * (r / l ^ 2 - 1) := by
      field_simp; ring
    rw [hsp]
    have hrl_le : |r / l ^ 2| ≤ 2 := by
      rw [abs_of_pos (by positivity)]; rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : |(2 * B.p q * B.q₀ q / r - sn 0 q) * (r / l ^ 2)| ≤ 2 * η * 2 := by
      rw [abs_mul]; exact mul_le_mul hyr hrl_le (abs_nonneg _) (by positivity)
    have h2 : |sn 0 q * (r / l ^ 2 - 1)| ≤ 1 * (2 * η) := by
      rw [abs_mul]; exact mul_le_mul hsn_abs hrl2 (abs_nonneg _) (by norm_num)
    linarith [abs_add_le ((2 * B.p q * B.q₀ q / r - sn 0 q) * (r / l ^ 2))
      (sn 0 q * (r / l ^ 2 - 1))]
  have h20η : 20 * η ≤ K * r ^ (-B.α / 2) := by
    dsimp only [K]; linarith
  refine ⟨hl1, hC_α, hC_ε, hl2_ge, hl2_le,
    hl2r.trans (by linarith), h2p2_r.trans (by linarith), h2q2_r.trans (by linarith),
    hyr.trans (by linarith), h2q2_l.trans (by linarith), h2p2_l.trans (by linarith),
    h2pq_l.trans (by linarith)⟩

/-- Helper: `rad 0 (location q) = q.1 * rad 0 q.2` for `0 < q.1`. -/
theorem rad0_location {R : ℝ} (hR : 0 < R) (p : Plane) :
    rad 0 (location (R, p)) = R * rad 0 p := by
  simp only [location, rad, sub_zero]
  rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

/-- Helper: for any `c > 0` and `(u, v)` on the unit semicircle, `(rad 0 (location q)) ^ (-c) → 0`
along `sector u v`. -/
theorem tendsto_rad0_rpow_neg_sector {u v c : ℝ} (hc : 0 < c) (huv : u ^ 2 + v ^ 2 = 1) :
    Tendsto (fun q : ℝ × Plane => (rad 0 (location q)) ^ (-c)) (sector u v) (𝓝 0) := by
  have hnorm : Tendsto (fun q : ℝ × Plane => rad 0 q.2) (sector u v) (𝓝 1) := by
    have h1 : Tendsto (fun p : Plane => rad 0 p) (𝓝[{p : Plane | 0 ≤ p.1}] (u, v)) (𝓝 (rad 0 (u, v))) :=
      continuous_rad0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad1 : rad 0 (u, v) = 1 := by simp [rad, huv]
    rw [hrad1] at h1
    exact h1.comp tendsto_snd
  have hrad_top : Tendsto (fun q : ℝ × Plane => rad 0 (location q)) (sector u v) atTop := by
    have hmul : Tendsto (fun q : ℝ × Plane => q.1 * rad 0 q.2) (sector u v) atTop :=
      Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_fst hnorm
    refine hmul.congr' ?_
    filter_upwards [(tendsto_fst (f := atTop) (g := 𝓝[{p : Plane | 0 ≤ p.1}] (u, v))).eventually
      (Ioi_mem_atTop (0 : ℝ))] with q hq
    exact (rad0_location hq q.2).symm
  exact (tendsto_rpow_neg_atTop hc).comp hrad_top

/-- Helper for `weyl_asymptotic`: open-half-plane decay bounds on `w.U` and `w.V`. -/
private theorem PolarAsymptoticBridge.open_current_bounds {w : Weyl} (B : PolarAsymptoticBridge w)
    {R₁ K M_g γ : ℝ} (hR₁_ge : B.R₀ ≤ R₁) (hR₁_ge1 : 1 ≤ R₁) (hR₁_pos : 0 < R₁)
    (hK_nn : 0 ≤ K) (hγ_pos : 0 < γ)
    (_hγ_le_α : γ ≤ B.α / 2) (_hγ_le_ε : γ ≤ B.ε / 2)
    (hMg1 : 100 * (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) ≤ M_g)
    (hMg2 : 200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) ≤ M_g)
    (hMg3 : 200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) +
      B.C * (2 : ℝ) ^ (B.α / 2) + K ≤ M_g)
    (hrad : ∀ q : Plane, 0 < q.1 → R₁ < rad 0 q →
      let l := rad2 (B.p q) (B.q₀ q)
      let r := rad 0 q
      1 ≤ l ∧ B.C * l ^ (-B.α) ≤ 1 / 8 ∧ B.C * l ^ (-2 - B.ε) ≤ 1 / 8 ∧
      r / 2 ≤ l ^ 2 ∧ l ^ 2 ≤ 2 * r ∧
      |l ^ 2 / r - 1| ≤ K * r ^ (-B.α / 2) ∧
      |2 * (B.p q) ^ 2 / r - (1 - cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
      |2 * (B.q₀ q) ^ 2 / r - (1 + cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
      |2 * B.p q * B.q₀ q / r - sn 0 q| ≤ K * r ^ (-B.α / 2) ∧
      |2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
      |2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)| ≤ K * r ^ (-B.α / 2) ∧
      |2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q| ≤ K * r ^ (-B.α / 2))
    (hpow_cmp : ∀ q, 0 < q.1 → R₁ < rad 0 q →
      let l := rad2 (B.p q) (B.q₀ q)
      let r := rad 0 q
      l ^ (-B.α) ≤ (2 : ℝ) ^ (B.α / 2) * r ^ (-γ) ∧
      l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-1 - γ) ∧
      l * l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) ∧
      l ^ 2 * l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) ∧
      r ^ (-B.α / 2) ≤ r ^ (-γ)) :
    ∀ q, 0 < q.1 → R₁ < rad 0 q →
      (|w.U q 0 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.U q 1 1 - (1 + cs 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.U q 2 2 - (1 - cs 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.U q 1 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.U q 2 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.U q 0 1| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.U q 0 2| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.U q 1 2| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.U q 2 1| ≤ M_g * (rad 0 q) ^ (-γ)) ∧
      (|w.V q 0 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.V q 1 1 - (-sn 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.V q 2 2 - sn 0 q| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.V q 1 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |w.V q 2 0| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.V q 0 1| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.V q 0 2| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.V q 1 2| ≤ M_g * (rad 0 q) ^ (-γ) ∧
       |rad 0 q * w.V q 2 1| ≤ M_g * (rad 0 q) ^ (-γ)) := by
  have hC := B.hC
  intro q hq1 hqr
  have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr
  have hr_pos : 0 < rad 0 q := lt_trans hR₁_pos hqr
  have hp := B.p_pos q hq1 hqR0
  have hq0 := B.q₀_pos q hq1 hqR0
  set l := rad2 (B.p q) (B.q₀ q)
  have hl_pos : 0 < l := rad2_pos_of_pos hp
  obtain ⟨hl1, hδ, hη, _, hl2_le, _, _, _, _, h2q2_l, h2p2_l, h2pq_l⟩ := hrad q hq1 hqr
  set δ := B.C * l ^ (-B.α)
  set η := B.C * l ^ (-2 - B.ε)
  have hδ0 : 0 ≤ δ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have h2q2_le : 2 * (B.q₀ q) ^ 2 / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < l ^ 2), rad2_sq]; linarith [sq_nonneg (B.p q)]
  have h2p2_le : 2 * (B.p q) ^ 2 / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < l ^ 2), rad2_sq]; linarith [sq_nonneg (B.q₀ q)]
  have h2pq_le : 2 * B.p q * B.q₀ q / l ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < l ^ 2), rad2_sq]; nlinarith [sq_nonneg (B.p q - B.q₀ q)]
  have hlamU1_abs : |B.lamU1 q| ≤ 3 := by
    have h1 := abs_le.mp (B.lamU1_bd q hq1 hqR0)
    rw [abs_le]; constructor <;> linarith [show 0 ≤ 2 * (B.q₀ q) ^ 2 / l ^ 2 by positivity]
  have hlamU2_abs : |B.lamU2 q| ≤ 3 := by
    have h1 := abs_le.mp (B.lamU2_bd q hq1 hqR0)
    rw [abs_le]; constructor <;> linarith [show 0 ≤ 2 * (B.p q) ^ 2 / l ^ 2 by positivity]
  have hlamV1_abs : |B.lamV1 q| ≤ 3 := by
    have h1 := abs_le.mp (B.lamV1_bd q hq1 hqR0)
    rw [abs_le]; constructor <;> linarith [show 0 ≤ 2 * B.p q * B.q₀ q / l ^ 2 by positivity]
  have hlamV2_abs : |B.lamV2 q| ≤ 3 := by
    have h1 := abs_le.mp (B.lamV2_bd q hq1 hqR0)
    rw [abs_le]; constructor <;> linarith [show 0 ≤ 2 * B.p q * B.q₀ q / l ^ 2 by positivity]
  obtain ⟨hαp, hε_inv, hε_l, hε_l2, hγp⟩ := hpow_cmp q hq1 hqr
  have hδ_r : δ ≤ B.C * (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by
    dsimp only [δ]; calc B.C * l ^ (-B.α) ≤ B.C * ((2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hαp hC
      _ = _ := by ring
  have hη2_r : η ^ 2 ≤ B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε) * (rad 0 q) ^ (-γ) := by
    have h1 : η ≤ B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-1 - γ) := by
      dsimp only [η]; calc B.C * l ^ (-2 - B.ε)
          ≤ B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-1 - γ)) := mul_le_mul_of_nonneg_left hε_inv hC
        _ = _ := by ring
    have hr1 : 1 ≤ rad 0 q := hR₁_ge1.trans hqr.le
    have hr_pow : ((rad 0 q) ^ (-1 - γ)) ^ 2 ≤ (rad 0 q) ^ (-γ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
    have h2sq : ((2 : ℝ) ^ (1 + B.ε / 2)) ^ 2 = (2 : ℝ) ^ (2 + B.ε) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    calc η ^ 2 ≤ (B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-1 - γ)) ^ 2 := pow_le_pow_left₀ hη0 h1 2
      _ = B.C ^ 2 * ((2 : ℝ) ^ (1 + B.ε / 2)) ^ 2 * ((rad 0 q) ^ (-1 - γ)) ^ 2 := by ring
      _ ≤ B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε) * (rad 0 q) ^ (-γ) := by
          rw [h2sq]; exact mul_le_mul_of_nonneg_left hr_pow (by positivity)
  have hlη_r : 100 * l * η ≤ M_g * (rad 0 q) ^ (-γ) := by
    have h1 : l * η ≤ B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ) := by
      dsimp only [η]
      calc l * (B.C * l ^ (-2 - B.ε)) = B.C * (l * l ^ (-2 - B.ε)) := by ring
        _ ≤ B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := mul_le_mul_of_nonneg_left hε_l hC
        _ = _ := by ring
    have hcoef : 100 * (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) ≤ M_g := hMg1
    calc 100 * l * η = 100 * (l * η) := by ring
      _ ≤ 100 * (B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := by linarith only [h1]
      _ = (100 * (B.C * (2 : ℝ) ^ (1 + B.ε / 2))) * (rad 0 q) ^ (-γ) := by ring
      _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr_pos.le _)
  have hrη_r : 100 * rad 0 q * η ≤ M_g * (rad 0 q) ^ (-γ) := by
    have h1 : rad 0 q * η ≤ 2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ) := by
      have hr_le : rad 0 q ≤ 2 * l ^ 2 := by
        obtain ⟨_, _, _, hl2_ge, _⟩ := hrad q hq1 hqr; linarith only [hl2_ge]
      dsimp only [η]
      calc rad 0 q * (B.C * l ^ (-2 - B.ε)) ≤ (2 * l ^ 2) * (B.C * l ^ (-2 - B.ε)) :=
            mul_le_mul_of_nonneg_right hr_le (by positivity)
        _ = 2 * B.C * (l ^ 2 * l ^ (-2 - B.ε)) := by ring
        _ ≤ 2 * B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) :=
            mul_le_mul_of_nonneg_left hε_l2 (by positivity)
        _ = _ := by ring
    have hcoef : 200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) ≤ M_g := hMg2
    calc 100 * rad 0 q * η = 100 * (rad 0 q * η) := by ring
      _ ≤ 100 * (2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := by linarith only [h1]
      _ = (200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2)) * (rad 0 q) ^ (-γ) := by ring
      _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr_pos.le _)
  have hrηl_r : 100 * rad 0 q * (η / l) ≤ M_g * (rad 0 q) ^ (-γ) := by
    have h1 : η / l ≤ η := div_le_self hη0 hl1
    calc 100 * rad 0 q * (η / l) ≤ 100 * rad 0 q * η :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ M_g * (rad 0 q) ^ (-γ) := hrη_r
  have hdiag_r : 200 * (δ + η ^ 2) + δ + K * (rad 0 q) ^ (-B.α / 2) ≤ M_g * (rad 0 q) ^ (-γ) := by
    have hK_r : K * (rad 0 q) ^ (-B.α / 2) ≤ K * (rad 0 q) ^ (-γ) :=
      mul_le_mul_of_nonneg_left hγp hK_nn
    have hcoef : 200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) +
        B.C * (2 : ℝ) ^ (B.α / 2) + K ≤ M_g := hMg3
    calc 200 * (δ + η ^ 2) + δ + K * (rad 0 q) ^ (-B.α / 2)
        ≤ (200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) +
            B.C * (2 : ℝ) ^ (B.α / 2) + K) * (rad 0 q) ^ (-γ) := by linarith only [hδ_r, hη2_r, hK_r]
      _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr_pos.le _)
  have hU := current_conjugation_bound hp hq0 hl_pos hδ0 hη0 hδ hη hlamU1_abs hlamU2_abs
    (B.M_diag q hq1 hqR0) (B.M_01 q hq1 hqR0) (B.M_02 q hq1 hqR0) (B.M_10 q hq1 hqR0)
    (B.M_20 q hq1 hqR0) (B.M_12 q hq1 hqR0) (B.M_21 q hq1 hqR0)
    (B.LU_diag q hq1 hqR0) (B.LU_01 q hq1 hqR0) (B.LU_02 q hq1 hqR0) (B.LU_10 q hq1 hqR0)
    (B.LU_20 q hq1 hqR0) (B.LU_12 q hq1 hqR0) (B.LU_21 q hq1 hqR0)
  have hV := current_conjugation_bound hp hq0 hl_pos hδ0 hη0 hδ hη hlamV1_abs hlamV2_abs
    (B.M_diag q hq1 hqR0) (B.M_01 q hq1 hqR0) (B.M_02 q hq1 hqR0) (B.M_10 q hq1 hqR0)
    (B.M_20 q hq1 hqR0) (B.M_12 q hq1 hqR0) (B.M_21 q hq1 hqR0)
    (B.LV_diag q hq1 hqR0) (B.LV_01 q hq1 hqR0) (B.LV_02 q hq1 hqR0) (B.LV_10 q hq1 hqR0)
    (B.LV_20 q hq1 hqR0) (B.LV_12 q hq1 hqR0) (B.LV_21 q hq1 hqR0)
  have hUeq : w.U q = (B.LU_M q * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2] +
      B.M q * (diagonal ![0, B.lamU1 q, B.lamU2 q] * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2])) *
      (B.M q * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2])⁻¹ := by
    rw [← B.g_eq q hq1 hqR0]; exact B.U_eq q hq1 hqR0
  have hVeq : w.V q = (B.LV_M q * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2] +
      B.M q * (diagonal ![0, B.lamV1 q, B.lamV2 q] * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2])) *
      (B.M q * diagonal ![1, (B.p q) ^ 2, (B.q₀ q) ^ 2])⁻¹ := by
    rw [← B.g_eq q hq1 hqR0]; exact B.V_eq q hq1 hqR0
  dsimp only at hU hV
  rw [← hUeq] at hU
  rw [← hVeq] at hV
  obtain ⟨hUd, hU10, hU20, hU01, hU02, hU12, hU21⟩ := hU
  obtain ⟨hVd, hV10, hV20, hV01, hV02, hV12, hV21⟩ := hV
  constructor
  · refine ⟨?_, ?_, ?_, hU10.trans hlη_r, hU20.trans hlη_r, ?_, ?_, ?_, ?_⟩
    · have h0 := hUd 0; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, sub_zero] at h0
      linarith [show 0 ≤ K * (rad 0 q) ^ (-B.α / 2) by positivity]
    · have h1 := hUd 1; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have h2 := B.lamU1_bd q hq1 hqR0
      have htri : |w.U q 1 1 - (1 + cs 0 q)| ≤
          |w.U q 1 1 - B.lamU1 q| + |B.lamU1 q - 2 * (B.q₀ q) ^ 2 / l ^ 2| +
          |2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)| := by
        have hsp : w.U q 1 1 - (1 + cs 0 q) = (w.U q 1 1 - B.lamU1 q) +
            (B.lamU1 q - 2 * (B.q₀ q) ^ 2 / l ^ 2) + (2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)) := by ring
        rw [hsp]
        linarith [abs_add_le ((w.U q 1 1 - B.lamU1 q) + (B.lamU1 q - 2 * (B.q₀ q) ^ 2 / l ^ 2))
          (2 * (B.q₀ q) ^ 2 / l ^ 2 - (1 + cs 0 q)),
          abs_add_le (w.U q 1 1 - B.lamU1 q) (B.lamU1 q - 2 * (B.q₀ q) ^ 2 / l ^ 2)]
      linarith
    · have h1 := hUd 2; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at h1
      have h2 := B.lamU2_bd q hq1 hqR0
      have htri : |w.U q 2 2 - (1 - cs 0 q)| ≤
          |w.U q 2 2 - B.lamU2 q| + |B.lamU2 q - 2 * (B.p q) ^ 2 / l ^ 2| +
          |2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)| := by
        have hsp : w.U q 2 2 - (1 - cs 0 q) = (w.U q 2 2 - B.lamU2 q) +
            (B.lamU2 q - 2 * (B.p q) ^ 2 / l ^ 2) + (2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)) := by ring
        rw [hsp]
        linarith [abs_add_le ((w.U q 2 2 - B.lamU2 q) + (B.lamU2 q - 2 * (B.p q) ^ 2 / l ^ 2))
          (2 * (B.p q) ^ 2 / l ^ 2 - (1 - cs 0 q)),
          abs_add_le (w.U q 2 2 - B.lamU2 q) (B.lamU2 q - 2 * (B.p q) ^ 2 / l ^ 2)]
      linarith
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hU01 hr_pos.le).trans (by linarith [hrηl_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hU02 hr_pos.le).trans (by linarith [hrηl_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hU12 hr_pos.le).trans (by linarith [hrη_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hU21 hr_pos.le).trans (by linarith [hrη_r])
  · refine ⟨?_, ?_, ?_, hV10.trans hlη_r, hV20.trans hlη_r, ?_, ?_, ?_, ?_⟩
    · have h0 := hVd 0; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, sub_zero] at h0
      linarith [show 0 ≤ K * (rad 0 q) ^ (-B.α / 2) by positivity]
    · have h1 := hVd 1; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have h2 := B.lamV1_bd q hq1 hqR0
      have htri : |w.V q 1 1 - (-sn 0 q)| ≤
          |w.V q 1 1 - B.lamV1 q| + |B.lamV1 q + 2 * B.p q * B.q₀ q / l ^ 2| +
          |2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q| := by
        have hsp : w.V q 1 1 - (-sn 0 q) = (w.V q 1 1 - B.lamV1 q) +
            (B.lamV1 q + 2 * B.p q * B.q₀ q / l ^ 2) - (2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q) := by ring
        rw [hsp]
        linarith [abs_sub ((w.V q 1 1 - B.lamV1 q) + (B.lamV1 q + 2 * B.p q * B.q₀ q / l ^ 2))
          (2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q),
          abs_add_le (w.V q 1 1 - B.lamV1 q) (B.lamV1 q + 2 * B.p q * B.q₀ q / l ^ 2)]
      linarith
    · have h1 := hVd 2; simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at h1
      have h2 := B.lamV2_bd q hq1 hqR0
      have htri : |w.V q 2 2 - sn 0 q| ≤
          |w.V q 2 2 - B.lamV2 q| + |B.lamV2 q - 2 * B.p q * B.q₀ q / l ^ 2| +
          |2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q| := by
        have hsp : w.V q 2 2 - sn 0 q = (w.V q 2 2 - B.lamV2 q) +
            (B.lamV2 q - 2 * B.p q * B.q₀ q / l ^ 2) + (2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q) := by ring
        rw [hsp]
        linarith [abs_add_le ((w.V q 2 2 - B.lamV2 q) + (B.lamV2 q - 2 * B.p q * B.q₀ q / l ^ 2))
          (2 * B.p q * B.q₀ q / l ^ 2 - sn 0 q),
          abs_add_le (w.V q 2 2 - B.lamV2 q) (B.lamV2 q - 2 * B.p q * B.q₀ q / l ^ 2)]
      linarith
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hV01 hr_pos.le).trans (by linarith [hrηl_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hV02 hr_pos.le).trans (by linarith [hrηl_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hV12 hr_pos.le).trans (by linarith [hrη_r])
    · rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul_of_nonneg_left hV21 hr_pos.le).trans (by linarith [hrη_r])

/-- **Main Theorem (§10.4): Discharging `Weyl.Asymptotic`**.
From `PolarAsymptoticBridge w`, proves the exact merged `Weyl.Asymptotic` statement
uniformly on `sector u v` up to both axes (`0 ≤ y`). -/
private theorem tendsto_mat_iff {α : Type*} {l : Filter α} {F : α → Mat} {M : Mat} :
    Tendsto F l (𝓝 M) ↔ ∀ i j : Fin 3, Tendsto (fun x => F x i j) l (𝓝 (M i j)) := by
  constructor
  · intro h i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp h
  · intro h
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

theorem PolarAsymptoticBridge.weyl_asymptotic {w : Weyl} (B : PolarAsymptoticBridge w) :
    w.Asymptotic := by
  obtain ⟨R₁, hR₁_ge, K, hK_nn, hrad⟩ := B.rad_and_angle_bounds
  have hR₁_ge1 : 1 ≤ R₁ := B.hR₀.trans hR₁_ge
  have hR₁_pos : 0 < R₁ := by linarith
  have hα := B.hα
  have hε := B.hε
  have hC := B.hC
  let γ : ℝ := min (B.α / 2) (B.ε / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos hα) (half_pos hε)
  have hsub : {q : Plane | 0 ≤ q.1 ∧ R₁ < rad 0 q} ⊆ {q : Plane | 0 ≤ q.1 ∧ B.R₀ < rad 0 q} :=
    fun q hq => ⟨hq.1, lt_of_le_of_lt hR₁_ge hq.2⟩
  have hg_cont := B.g_cont.mono hsub
  have hU_cont := B.U_cont.mono hsub
  have hV_cont := B.V_cont.mono hsub
  have hentry_cont : ∀ (F : Plane → Mat), ContinuousOn F {q : Plane | 0 ≤ q.1 ∧ R₁ < rad 0 q} →
      ∀ i j : Fin 3, ContinuousOn (fun q => F q i j) {q : Plane | 0 ≤ q.1 ∧ R₁ < rad 0 q} := by
    intro F hF i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousOn.comp hF (mapsTo_image _ _)
  -- Step 1: derive closed-half-plane uniform bounds on {0 ≤ q.1, R₁ < rad 0 q} for g, U, V.
  let M_g : ℝ := max (2 * B.C * (2 : ℝ) ^ (B.α / 2) + K + 2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2))
    (200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) +
     200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) + K + B.C * (2 : ℝ) ^ (B.α / 2) + 1)
  have hMg_nn : 0 ≤ M_g := le_trans (by positivity) (le_max_right _ _)
  -- Useful power comparisons on 0 < q.1, R₁ < rad 0 q:
  have hpow_cmp : ∀ q, 0 < q.1 → R₁ < rad 0 q →
      let l := rad2 (B.p q) (B.q₀ q)
      let r := rad 0 q
      l ^ (-B.α) ≤ (2 : ℝ) ^ (B.α / 2) * r ^ (-γ) ∧
      l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-1 - γ) ∧
      l * l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) ∧
      l ^ 2 * l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) ∧
      r ^ (-B.α / 2) ≤ r ^ (-γ) := by
    intro q hq1 hqr
    dsimp only
    set l := rad2 (B.p q) (B.q₀ q)
    set r := rad 0 q
    obtain ⟨hl1, _, _, hl2_ge, hl2_le, _⟩ := hrad q hq1 hqr
    have hr1 : 1 ≤ r := (hR₁_ge1.trans hqr.le)
    have hr_pos : 0 < r := by linarith
    have hl_pos : 0 < l := by linarith
    have hbase : (r / 2) ^ (1 / 2 : ℝ) ≤ l := by
      have h1 := Real.rpow_le_rpow (by positivity) hl2_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl_pos.le] at h1
      simpa using h1
    have hα_r : l ^ (-B.α) ≤ (2 : ℝ) ^ (B.α / 2) * r ^ (-B.α / 2) := by
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : (-B.α : ℝ) ≤ 0)
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
      rw [show (1 / 2 : ℝ) * (-B.α) = -B.α / 2 by ring, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-B.α / 2) = B.α / 2 by ring,
        mul_comm] at h2
      exact h2
    have hε_r : l ^ (-2 - B.ε) ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-1 - B.ε / 2) := by
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : (-2 - B.ε : ℝ) ≤ 0)
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
      rw [show (1 / 2 : ℝ) * (-2 - B.ε) = -1 - B.ε / 2 by ring, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-1 - B.ε / 2) = 1 + B.ε / 2 by ring,
        mul_comm] at h2
      exact h2
    have hγ_le1 : r ^ (-B.α / 2) ≤ r ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by have := min_le_left (B.α / 2) (B.ε / 2); linarith)
    have hγ_le2 : r ^ (-1 - B.ε / 2) ≤ r ^ (-1 - γ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by have := min_le_right (B.α / 2) (B.ε / 2); linarith)
    have hγ_le3 : r ^ (-B.ε / 2) ≤ r ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by have := min_le_right (B.α / 2) (B.ε / 2); linarith)
    have hl_le_l2 : l ≤ l ^ 2 := by nlinarith
    have hl2_mul : l ^ 2 * l ^ (-2 - B.ε) = l ^ (-B.ε) := by
      rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl_pos]; congr 1; push_cast; ring
    have hε_r0 : l ^ (-B.ε) ≤ (2 : ℝ) ^ (B.ε / 2) * r ^ (-B.ε / 2) := by
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : (-B.ε : ℝ) ≤ 0)
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
      rw [show (1 / 2 : ℝ) * (-B.ε) = -B.ε / 2 by ring, div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-B.ε / 2) = B.ε / 2 by ring,
        mul_comm] at h2
      exact h2
    have h2_le : (2 : ℝ) ^ (B.ε / 2) ≤ (2 : ℝ) ^ (1 + B.ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine ⟨hα_r.trans (mul_le_mul_of_nonneg_left hγ_le1 (by positivity)),
      hε_r.trans (mul_le_mul_of_nonneg_left hγ_le2 (by positivity)), ?_, ?_, hγ_le1⟩
    · calc l * l ^ (-2 - B.ε) ≤ l ^ 2 * l ^ (-2 - B.ε) :=
            mul_le_mul_of_nonneg_right hl_le_l2 (Real.rpow_nonneg hl_pos.le _)
        _ = l ^ (-B.ε) := hl2_mul
        _ ≤ (2 : ℝ) ^ (B.ε / 2) * r ^ (-B.ε / 2) := hε_r0
        _ ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) :=
            mul_le_mul h2_le hγ_le3 (Real.rpow_nonneg hr_pos.le _) (by positivity)
    · calc l ^ 2 * l ^ (-2 - B.ε) = l ^ (-B.ε) := hl2_mul
        _ ≤ (2 : ℝ) ^ (B.ε / 2) * r ^ (-B.ε / 2) := hε_r0
        _ ≤ (2 : ℝ) ^ (1 + B.ε / 2) * r ^ (-γ) :=
            mul_le_mul h2_le hγ_le3 (Real.rpow_nonneg hr_pos.le _) (by positivity)
  -- Closed-half-plane bounds for w.g:
  have hg00_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.g q 0 0 - (-1)| ≤ M_g * (rad 0 q) ^ (-γ) := by
    refine closed_halfplane_le_of_open
      (((hentry_cont w.g hg_cont 0 0).sub continuousOn_const).abs)
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le)) ?_
    intro q hq1 hqr
    have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr
    have hgeq := B.g_eq q hq1 hqR0
    have h00 : w.g q 0 0 = B.M q 0 0 := by rw [hgeq]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h00]
    have h1 := B.M_diag q hq1 hqR0 0
    simp only [mink3, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h1
    have h2 := (hpow_cmp q hq1 hqr).1
    have h3 : B.C * (rad2 (B.p q) (B.q₀ q)) ^ (-B.α) ≤ M_g * (rad 0 q) ^ (-γ) := by
      have hC_le : B.C * (2 : ℝ) ^ (B.α / 2) ≤ M_g := by
        refine le_trans ?_ (le_max_left _ _)
        have : 0 ≤ B.C * (2 : ℝ) ^ (B.α / 2) := by positivity
        linarith [show 0 ≤ 2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) by positivity]
      calc B.C * (rad2 (B.p q) (B.q₀ q)) ^ (-B.α)
          ≤ B.C * ((2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ)) := mul_le_mul_of_nonneg_left h2 hC
        _ = (B.C * (2 : ℝ) ^ (B.α / 2)) * (rad 0 q) ^ (-γ) := by ring
        _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (rad0_nonneg q) _)
    exact h1.trans h3
  have hg11_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q →
      |w.g q 1 1 / rad 0 q - (1 - cs 0 q) / 2| ≤ M_g * (rad 0 q) ^ (-γ) := by
    have hrad_ne : ∀ q ∈ {q : Plane | 0 ≤ q.1 ∧ R₁ < rad 0 q}, rad 0 q ≠ 0 :=
      fun q hq => (lt_trans hR₁_pos hq.2).ne'
    refine closed_halfplane_le_of_open
      ((((hentry_cont w.g hg_cont 1 1).div continuous_rad0.continuousOn hrad_ne).sub
        ((continuousOn_const.sub (continuousOn_cs0 hR₁_pos.le)).div_const 2)).abs)
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le)) ?_
    intro q hq1 hqr
    have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr
    have hr_pos : 0 < rad 0 q := lt_trans hR₁_pos hqr
    have hgeq := B.g_eq q hq1 hqR0
    have h11 : w.g q 1 1 = B.M q 1 1 * (B.p q) ^ 2 := by
      rw [hgeq]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h11]
    obtain ⟨_, _, _, _, hl2_le, _, h2p2, _⟩ := hrad q hq1 hqr
    have hM11 := B.M_diag q hq1 hqR0 1
    simp only [mink3, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at hM11
    have hp2_r : (B.p q) ^ 2 / rad 0 q ≤ 2 := by
      rw [div_le_iff₀ hr_pos]
      have hle1 : (B.p q) ^ 2 ≤ (rad2 (B.p q) (B.q₀ q)) ^ 2 := by
        rw [rad2_sq]; linarith only [sq_nonneg (B.q₀ q)]
      linarith only [hle1, hl2_le]
    have hsp : B.M q 1 1 * (B.p q) ^ 2 / rad 0 q - (1 - cs 0 q) / 2 =
        (B.M q 1 1 - 1) * ((B.p q) ^ 2 / rad 0 q) + (2 * (B.p q) ^ 2 / rad 0 q - (1 - cs 0 q)) / 2 := by
      ring
    rw [hsp]
    have h1 : |(B.M q 1 1 - 1) * ((B.p q) ^ 2 / rad 0 q)| ≤
        2 * B.C * (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hr_pos.le)]
      have hαp := (hpow_cmp q hq1 hqr).1
      calc |B.M q 1 1 - 1| * ((B.p q) ^ 2 / rad 0 q)
          ≤ (B.C * (rad2 (B.p q) (B.q₀ q)) ^ (-B.α)) * 2 :=
            mul_le_mul hM11 hp2_r (div_nonneg (sq_nonneg _) hr_pos.le)
              (mul_nonneg hC (Real.rpow_nonneg (rad2_nonneg _ _) _))
        _ ≤ (B.C * ((2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ))) * 2 := by
            have hm := mul_le_mul_of_nonneg_left hαp hC; linarith only [hm]
        _ = 2 * B.C * (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by ring
    have h2 : |(2 * (B.p q) ^ 2 / rad 0 q - (1 - cs 0 q)) / 2| ≤ K * (rad 0 q) ^ (-γ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hγp := (hpow_cmp q hq1 hqr).2.2.2.2
      have hK_r_nn : 0 ≤ K * (rad 0 q) ^ (-γ) := mul_nonneg hK_nn (Real.rpow_nonneg hr_pos.le _)
      have htr := h2p2.trans (mul_le_mul_of_nonneg_left hγp hK_nn)
      linarith only [htr, hK_r_nn]
    have hM_le : 2 * B.C * (2 : ℝ) ^ (B.α / 2) + K ≤ M_g := by
      refine le_trans ?_ (le_max_left _ _)
      have hnn : 0 ≤ 2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) := by positivity
      linarith only [hnn]
    calc |(B.M q 1 1 - 1) * ((B.p q) ^ 2 / rad 0 q) + (2 * (B.p q) ^ 2 / rad 0 q - (1 - cs 0 q)) / 2|
        ≤ |(B.M q 1 1 - 1) * ((B.p q) ^ 2 / rad 0 q)| +
          |(2 * (B.p q) ^ 2 / rad 0 q - (1 - cs 0 q)) / 2| := abs_add_le _ _
      _ ≤ (2 * B.C * (2 : ℝ) ^ (B.α / 2) + K) * (rad 0 q) ^ (-γ) := by
          have hadd := add_le_add h1 h2; linarith only [hadd]
      _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hr_pos.le _)
  have hg22_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q →
      |w.g q 2 2 / rad 0 q - (1 + cs 0 q) / 2| ≤ M_g * (rad 0 q) ^ (-γ) := by
    have hrad_ne : ∀ q ∈ {q : Plane | 0 ≤ q.1 ∧ R₁ < rad 0 q}, rad 0 q ≠ 0 :=
      fun q hq => (lt_trans hR₁_pos hq.2).ne'
    refine closed_halfplane_le_of_open
      ((((hentry_cont w.g hg_cont 2 2).div continuous_rad0.continuousOn hrad_ne).sub
        ((continuousOn_const.add (continuousOn_cs0 hR₁_pos.le)).div_const 2)).abs)
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le)) ?_
    intro q hq1 hqr
    have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr
    have hr_pos : 0 < rad 0 q := lt_trans hR₁_pos hqr
    have hgeq := B.g_eq q hq1 hqR0
    have h22 : w.g q 2 2 = B.M q 2 2 * (B.q₀ q) ^ 2 := by
      rw [hgeq]; simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [h22]
    obtain ⟨_, _, _, _, hl2_le, _, _, h2q2, _⟩ := hrad q hq1 hqr
    have hM22 := B.M_diag q hq1 hqR0 2
    simp only [mink3, Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hM22
    have hq2_r : (B.q₀ q) ^ 2 / rad 0 q ≤ 2 := by
      rw [div_le_iff₀ hr_pos]
      have hle1 : (B.q₀ q) ^ 2 ≤ (rad2 (B.p q) (B.q₀ q)) ^ 2 := by
        rw [rad2_sq]; linarith only [sq_nonneg (B.p q)]
      linarith only [hle1, hl2_le]
    have hsp : B.M q 2 2 * (B.q₀ q) ^ 2 / rad 0 q - (1 + cs 0 q) / 2 =
        (B.M q 2 2 - 1) * ((B.q₀ q) ^ 2 / rad 0 q) + (2 * (B.q₀ q) ^ 2 / rad 0 q - (1 + cs 0 q)) / 2 := by
      ring
    rw [hsp]
    have h1 : |(B.M q 2 2 - 1) * ((B.q₀ q) ^ 2 / rad 0 q)| ≤
        2 * B.C * (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hr_pos.le)]
      have hαp := (hpow_cmp q hq1 hqr).1
      calc |B.M q 2 2 - 1| * ((B.q₀ q) ^ 2 / rad 0 q)
          ≤ (B.C * (rad2 (B.p q) (B.q₀ q)) ^ (-B.α)) * 2 :=
            mul_le_mul hM22 hq2_r (div_nonneg (sq_nonneg _) hr_pos.le)
              (mul_nonneg hC (Real.rpow_nonneg (rad2_nonneg _ _) _))
        _ ≤ (B.C * ((2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ))) * 2 := by
            have hm := mul_le_mul_of_nonneg_left hαp hC; linarith only [hm]
        _ = 2 * B.C * (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by ring
    have h2 : |(2 * (B.q₀ q) ^ 2 / rad 0 q - (1 + cs 0 q)) / 2| ≤ K * (rad 0 q) ^ (-γ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hγp := (hpow_cmp q hq1 hqr).2.2.2.2
      have hK_r_nn : 0 ≤ K * (rad 0 q) ^ (-γ) := mul_nonneg hK_nn (Real.rpow_nonneg hr_pos.le _)
      have htr := h2q2.trans (mul_le_mul_of_nonneg_left hγp hK_nn)
      linarith only [htr, hK_r_nn]
    have hM_le : 2 * B.C * (2 : ℝ) ^ (B.α / 2) + K ≤ M_g := by
      refine le_trans ?_ (le_max_left _ _)
      have hnn : 0 ≤ 2 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) := by positivity
      linarith only [hnn]
    calc |(B.M q 2 2 - 1) * ((B.q₀ q) ^ 2 / rad 0 q) + (2 * (B.q₀ q) ^ 2 / rad 0 q - (1 + cs 0 q)) / 2|
        ≤ |(B.M q 2 2 - 1) * ((B.q₀ q) ^ 2 / rad 0 q)| +
          |(2 * (B.q₀ q) ^ 2 / rad 0 q - (1 + cs 0 q)) / 2| := abs_add_le _ _
      _ ≤ (2 * B.C * (2 : ℝ) ^ (B.α / 2) + K) * (rad 0 q) ^ (-γ) := by
          have hadd := add_le_add h1 h2; linarith only [hadd]
      _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hr_pos.le _)
  have hg_off_cl : ∀ i j : Fin 3, i ≠ j →
      ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.g q i j| ≤ M_g * (rad 0 q) ^ (-γ) := by
    intro i j hij
    refine closed_halfplane_le_of_open
      ((hentry_cont w.g hg_cont i j).abs)
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le)) ?_
    intro q hq1 hqr
    have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr
    have hp := B.p_pos q hq1 hqR0
    have hq0 := B.q₀_pos q hq1 hqR0
    set l := rad2 (B.p q) (B.q₀ q)
    have hl_pos : 0 < l := rad2_pos_of_pos hp
    have hp_le : B.p q ≤ l := le_rad2_left hp.le
    have hq_le : B.q₀ q ≤ l := le_rad2_right hq0.le
    have hsym : w.g q j i = w.g q i j := by
      have := congrFun (congrFun (B.g_symm q hq1 hqR0) i) j
      simpa [Matrix.transpose_apply] using this
    have hC_le_Mg : B.C * (2 : ℝ) ^ (1 + B.ε / 2) ≤ M_g := by
      refine le_trans ?_ (le_max_left _ _)
      have : 0 ≤ B.C * (2 : ℝ) ^ (1 + B.ε / 2) := by positivity
      linarith [show 0 ≤ 2 * B.C * (2 : ℝ) ^ (B.α / 2) by positivity]
    have hε1 := (hpow_cmp q hq1 hqr).2.2.1
    have hε2 := (hpow_cmp q hq1 hqr).2.2.2.1
    have hg01 : |w.g q 0 1| ≤ M_g * (rad 0 q) ^ (-γ) := by
      have h1 := (div_le_iff₀ hp).mp (B.S_01 q hq1 hqR0)
      calc |w.g q 0 1| ≤ B.C * l ^ (-2 - B.ε) * B.p q := h1
        _ ≤ B.C * l ^ (-2 - B.ε) * l := mul_le_mul_of_nonneg_left hp_le (by positivity)
        _ = B.C * (l * l ^ (-2 - B.ε)) := by ring
        _ ≤ B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := mul_le_mul_of_nonneg_left hε1 hC
        _ = (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) * (rad 0 q) ^ (-γ) := by ring
        _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hC_le_Mg (Real.rpow_nonneg (rad0_nonneg q) _)
    have hg02 : |w.g q 0 2| ≤ M_g * (rad 0 q) ^ (-γ) := by
      have h1 := (div_le_iff₀ hq0).mp (B.S_02 q hq1 hqR0)
      calc |w.g q 0 2| ≤ B.C * l ^ (-2 - B.ε) * B.q₀ q := h1
        _ ≤ B.C * l ^ (-2 - B.ε) * l := mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = B.C * (l * l ^ (-2 - B.ε)) := by ring
        _ ≤ B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := mul_le_mul_of_nonneg_left hε1 hC
        _ = (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) * (rad 0 q) ^ (-γ) := by ring
        _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hC_le_Mg (Real.rpow_nonneg (rad0_nonneg q) _)
    have hg12 : |w.g q 1 2| ≤ M_g * (rad 0 q) ^ (-γ) := by
      have h1 := (div_le_iff₀ (mul_pos hp hq0)).mp (B.S_12 q hq1 hqR0)
      have hpq : B.p q * B.q₀ q ≤ l ^ 2 := by nlinarith [hp_le, hq_le]
      calc |w.g q 1 2| ≤ B.C * l ^ (-2 - B.ε) * (B.p q * B.q₀ q) := h1
        _ ≤ B.C * l ^ (-2 - B.ε) * l ^ 2 := mul_le_mul_of_nonneg_left hpq (by positivity)
        _ = B.C * (l ^ 2 * l ^ (-2 - B.ε)) := by ring
        _ ≤ B.C * ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-γ)) := mul_le_mul_of_nonneg_left hε2 hC
        _ = (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) * (rad 0 q) ^ (-γ) := by ring
        _ ≤ M_g * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right hC_le_Mg (Real.rpow_nonneg (rad0_nonneg q) _)
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hg01
    · exact hg02
    · rw [← hsym]; exact hg01
    · exact (hij rfl).elim
    · exact hg12
    · rw [← hsym]; exact hg02
    · rw [← hsym]; exact hg12
    · exact (hij rfl).elim
  -- Closed-half-plane bounds for U and V via current_conjugation_bound!
  have hMg1 : 100 * (B.C * (2 : ℝ) ^ (1 + B.ε / 2)) ≤ M_g := by
    refine le_trans ?_ (le_max_right _ _)
    have ha : 0 ≤ B.C * (2 : ℝ) ^ (1 + B.ε / 2) := by positivity
    have hb : 0 ≤ 200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) := by positivity
    have hc : 0 ≤ B.C * (2 : ℝ) ^ (B.α / 2) := by positivity
    linarith only [ha, hb, hc, hK_nn]
  have hMg2 : 200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) ≤ M_g := by
    refine le_trans ?_ (le_max_right _ _)
    have hb : 0 ≤ 200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) := by positivity
    have hc : 0 ≤ B.C * (2 : ℝ) ^ (B.α / 2) := by positivity
    linarith only [hb, hc, hK_nn]
  have hMg3 : 200 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) +
      B.C * (2 : ℝ) ^ (B.α / 2) + K ≤ M_g := by
    refine le_trans ?_ (le_max_right _ _)
    have ha : 0 ≤ 200 * B.C * (2 : ℝ) ^ (1 + B.ε / 2) := by positivity
    linarith only [ha]
  have hcur_open := B.open_current_bounds hR₁_ge hR₁_ge1 hR₁_pos hK_nn hγ_pos
    (min_le_left _ _) (min_le_right _ _) hMg1 hMg2 hMg3 hrad hpow_cmp
  -- Extend all U and V bounds to {0 ≤ q.1, R₁ < rad 0 q} by continuity.
  have hU00_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.U q 0 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.U hU_cont 0 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.1
  have hU11_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.U q 1 1 - (1 + cs 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open
      ((hentry_cont w.U hU_cont 1 1).sub (continuousOn_const.add (continuousOn_cs0 hR₁_pos.le))).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.1
  have hU22_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.U q 2 2 - (1 - cs 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open
      ((hentry_cont w.U hU_cont 2 2).sub (continuousOn_const.sub (continuousOn_cs0 hR₁_pos.le))).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.1
  have hU10_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.U q 1 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.U hU_cont 1 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.1
  have hU20_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.U q 2 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.U hU_cont 2 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.2.1
  have hU01_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.U q 0 1| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.U hU_cont 0 1)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.2.2.1
  have hU02_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.U q 0 2| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.U hU_cont 0 2)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.2.2.2.1
  have hU12_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.U q 1 2| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.U hU_cont 1 2)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.2.2.2.2.1
  have hU21_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.U q 2 1| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.U hU_cont 2 1)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).1.2.2.2.2.2.2.2.2
  have hV00_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.V q 0 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.V hV_cont 0 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.1
  have hV11_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.V q 1 1 - (-sn 0 q)| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open
      ((hentry_cont w.V hV_cont 1 1).sub (continuousOn_sn0 hR₁_pos.le).neg).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.1
  have hV22_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.V q 2 2 - sn 0 q| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open
      ((hentry_cont w.V hV_cont 2 2).sub (continuousOn_sn0 hR₁_pos.le)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.1
  have hV10_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.V q 1 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.V hV_cont 1 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.1
  have hV20_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |w.V q 2 0| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (hentry_cont w.V hV_cont 2 0).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.2.1
  have hV01_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.V q 0 1| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.V hV_cont 0 1)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.2.2.1
  have hV02_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.V q 0 2| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.V hV_cont 0 2)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.2.2.2.1
  have hV12_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.V q 1 2| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.V hV_cont 1 2)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.2.2.2.2.1
  have hV21_cl : ∀ q, 0 ≤ q.1 → R₁ < rad 0 q → |rad 0 q * w.V q 2 1| ≤ M_g * (rad 0 q) ^ (-γ) :=
    closed_halfplane_le_of_open (continuous_rad0.continuousOn.mul (hentry_cont w.V hV_cont 2 1)).abs
      (continuousOn_const.mul (continuousOn_rad0_rpow hR₁_pos.le))
      fun q h1 hr => (hcur_open q h1 hr).2.2.2.2.2.2.2.2.2
  -- Step 2: deduce Tendsto on sector u v for all entries of metricScale g, currentScale U, currentScale V.
  intro u v _ huv
  have hnorm_t : Tendsto (fun q : ℝ × Plane => rad 0 q.2) (sector u v) (𝓝 1) := by
    have h1 : Tendsto (fun p : Plane => rad 0 p) (𝓝[{p : Plane | 0 ≤ p.1}] (u, v)) (𝓝 (rad 0 (u, v))) :=
      continuous_rad0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad1 : rad 0 (u, v) = 1 := by simp [rad, huv]
    rw [hrad1] at h1
    exact h1.comp tendsto_snd
  have hcs_t : Tendsto (fun q : ℝ × Plane => cs 0 (location q)) (sector u v) (𝓝 v) := by
    have hcs_snd : Tendsto (fun q : ℝ × Plane => q.2.2 / rad 0 q.2) (sector u v) (𝓝 v) := by
      have h2 : Tendsto (fun q : ℝ × Plane => q.2.2) (sector u v) (𝓝 v) :=
        (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
      have h := h2.div hnorm_t one_ne_zero
      rw [div_one] at h
      exact h
    refine hcs_snd.congr' ?_
    filter_upwards [(tendsto_fst (f := atTop) (g := 𝓝[{p : Plane | 0 ≤ p.1}] (u, v))).eventually
      (Ioi_mem_atTop (0 : ℝ))] with q hq
    simp only [cs, sub_zero]
    rw [rad0_location hq q.2]
    simp only [location]
    exact (mul_div_mul_left q.2.2 (rad 0 q.2) hq.ne').symm
  have hsn_t : Tendsto (fun q : ℝ × Plane => sn 0 (location q)) (sector u v) (𝓝 u) := by
    have hsn_snd : Tendsto (fun q : ℝ × Plane => q.2.1 / rad 0 q.2) (sector u v) (𝓝 u) := by
      have h1 : Tendsto (fun q : ℝ × Plane => q.2.1) (sector u v) (𝓝 u) :=
        (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_snd
      have h := h1.div hnorm_t one_ne_zero
      rw [div_one] at h
      exact h
    refine hsn_snd.congr' ?_
    filter_upwards [(tendsto_fst (f := atTop) (g := 𝓝[{p : Plane | 0 ≤ p.1}] (u, v))).eventually
      (Ioi_mem_atTop (0 : ℝ))] with q hq
    simp only [sn]
    rw [rad0_location hq q.2]
    simp only [location]
    exact (mul_div_mul_left q.2.1 (rad 0 q.2) hq.ne').symm
  have hdecay_t : Tendsto (fun q : ℝ × Plane => M_g * (rad 0 (location q)) ^ (-γ)) (sector u v) (𝓝 0) := by
    simpa using (tendsto_rad0_rpow_neg_sector hγ_pos huv).const_mul M_g
  have hev_dom : ∀ᶠ q : ℝ × Plane in sector u v,
      0 < q.1 ∧ 0 < rad 0 q.2 ∧ 0 ≤ (location q).1 ∧ R₁ < rad 0 (location q) := by
    have hR : ∀ᶠ q : ℝ × Plane in sector u v, max (2 * R₁) 1 < q.1 :=
      (tendsto_fst (f := atTop) (g := 𝓝[{p : Plane | 0 ≤ p.1}] (u, v))).eventually
        (Ioi_mem_atTop (max (2 * R₁) 1))
    have hrad2 : ∀ᶠ q : ℝ × Plane in sector u v, 1 / 2 < rad 0 q.2 :=
      hnorm_t.eventually (Ioi_mem_nhds (by norm_num))
    have hnonneg : ∀ᶠ q : ℝ × Plane in sector u v, 0 ≤ q.2.1 :=
      tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [hR, hrad2, hnonneg] with q hqR hqr2 hq0
    have hq1_pos : 0 < q.1 := lt_of_le_of_lt (le_max_right _ _) hqR |> lt_trans zero_lt_one
    have hq1_big : 2 * R₁ < q.1 := lt_of_le_of_lt (le_max_left _ _) hqR
    refine ⟨hq1_pos, by linarith, mul_nonneg hq1_pos.le hq0, ?_⟩
    rw [rad0_location hq1_pos q.2]
    nlinarith
  have squeeze_fn : ∀ (f g : ℝ × Plane → ℝ) (L : ℝ),
      Tendsto g (sector u v) (𝓝 L) →
      (∀ᶠ q in sector u v, |f q - g q| ≤ M_g * (rad 0 (location q)) ^ (-γ)) →
      Tendsto f (sector u v) (𝓝 L) := by
    intro f g L hg hbd
    have hdiff : Tendsto (fun q => f q - g q) (sector u v) (𝓝 0) :=
      squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd) hdecay_t
    simpa using hdiff.add hg
  have squeeze_zero_fn : ∀ (f : ℝ × Plane → ℝ),
      (∀ᶠ q in sector u v, |f q| ≤ M_g * (rad 0 (location q)) ^ (-γ)) →
      Tendsto f (sector u v) (𝓝 0) :=
    fun f hbd => squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd) hdecay_t
  refine ⟨?_, ?_, ?_⟩
  · -- metricScale q.1 (w.g (location q)) → diagonal ![-1, (1-v)/2, (1+v)/2]
    refine tendsto_mat_iff.2 fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [metricScale]
    · exact squeeze_fn _ (fun _ => -1) (-1) tendsto_const_nhds
        (hev_dom.mono fun q hq => hg00_cl _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 0 1 (by decide) _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 0 2 (by decide) _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 1 0 (by decide) _ hq.2.2.1 hq.2.2.2)
    · have h1 : Tendsto (fun q : ℝ × Plane => w.g (location q) 1 1 / rad 0 (location q))
          (sector u v) (𝓝 ((1 - v) / 2)) :=
        squeeze_fn _ (fun q => (1 - cs 0 (location q)) / 2) ((1 - v) / 2)
          ((tendsto_const_nhds.sub hcs_t).div_const 2)
          (hev_dom.mono fun q hq => hg11_cl _ hq.2.2.1 hq.2.2.2)
      have h2 := h1.mul hnorm_t
      rw [mul_one] at h2
      refine h2.congr' (hev_dom.mono fun q hq => ?_)
      rw [rad0_location hq.1 q.2]; field_simp [hq.1.ne', hq.2.1.ne']
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 1 2 (by decide) _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 2 0 (by decide) _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hg_off_cl 2 1 (by decide) _ hq.2.2.1 hq.2.2.2)
    · have h1 : Tendsto (fun q : ℝ × Plane => w.g (location q) 2 2 / rad 0 (location q))
          (sector u v) (𝓝 ((1 + v) / 2)) :=
        squeeze_fn _ (fun q => (1 + cs 0 (location q)) / 2) ((1 + v) / 2)
          ((tendsto_const_nhds.add hcs_t).div_const 2)
          (hev_dom.mono fun q hq => hg22_cl _ hq.2.2.1 hq.2.2.2)
      have h2 := h1.mul hnorm_t
      rw [mul_one] at h2
      refine h2.congr' (hev_dom.mono fun q hq => ?_)
      rw [rad0_location hq.1 q.2]; field_simp [hq.1.ne', hq.2.1.ne']
  · -- currentScale q.1 (w.U (location q)) → diagonal ![0, 1+v, 1-v]
    refine tendsto_mat_iff.2 fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [currentScale]
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hU00_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hU01_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hU02_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hU10_cl _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_fn _ (fun q => 1 + cs 0 (location q)) (1 + v)
        (tendsto_const_nhds.add hcs_t) (hev_dom.mono fun q hq => hU11_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hU12_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hU20_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hU21_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_fn _ (fun q => 1 - cs 0 (location q)) (1 - v)
        (tendsto_const_nhds.sub hcs_t) (hev_dom.mono fun q hq => hU22_cl _ hq.2.2.1 hq.2.2.2)
  · -- currentScale q.1 (w.V (location q)) → diagonal ![0, -u, u]
    refine tendsto_mat_iff.2 fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [currentScale]
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hV00_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hV01_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hV02_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hV10_cl _ hq.2.2.1 hq.2.2.2)
    · exact squeeze_fn _ (fun q => -sn 0 (location q)) (-u)
        hsn_t.neg (hev_dom.mono fun q hq => hV11_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hV12_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_zero_fn _ (hev_dom.mono fun q hq => hV20_cl _ hq.2.2.1 hq.2.2.2)
    · have h1 := (squeeze_zero_fn _ (hev_dom.mono fun q hq => hV21_cl _ hq.2.2.1 hq.2.2.2)).div
        hnorm_t one_ne_zero
      rw [zero_div] at h1
      refine h1.congr' (hev_dom.mono fun q hq => ?_)
      dsimp only [Pi.div_apply]; rw [show rad 0 (location q) = q.1 * rad 0 q.2 by simpa using rad0_location hq.1 q.2]; field_simp [hq.2.1.ne']
    · exact squeeze_fn _ (fun q => sn 0 (location q)) u
        hsn_t (hev_dom.mono fun q hq => hV22_cl _ hq.2.2.1 hq.2.2.2)

/-- **Discharging `Weyl.TimeSlices.far` (§11.4)**:
From `PolarAsymptoticBridge w`, the squared lapse `w.lapseSq (meridian h p)` is uniformly
`≤ 1 + ε` for all `p.2 ∈ (-1, 1)` and sufficiently large `p.1`. -/
theorem PolarAsymptoticBridge.timeSlices_far {w : Weyl} (B : PolarAsymptoticBridge w) (h : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
      R ≤ p.1 → w.lapseSq (Weyl.meridian h p) ≤ 1 + ε := by
  obtain ⟨R₁, hR₁_ge, _, _, hrad⟩ := B.rad_and_angle_bounds
  intro ε hε
  let γ : ℝ := min (B.α / 2) (B.ε / 2)
  have hγ_pos : 0 < γ := lt_min (half_pos B.hα) (half_pos B.hε)
  let c0 : ℝ := min (ε / (2 * (1 + ε))) (1 / 2)
  have hc0_pos : 0 < c0 := lt_min (div_pos hε (by linarith only [hε])) (by norm_num)
  have hc0_le_half : c0 ≤ 1 / 2 := min_le_right _ _
  let K0 : ℝ := max (28 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε))) 1
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R₂ := max R₁ ((K0 / c0) ^ (1 / γ)) + 1
  refine ⟨R₂ + |h| / 2 + 1, fun p hp1 hp2 hpR => ?_⟩
  set q := Weyl.meridian h p
  have hq1_pos : 0 < q.1 := by
    simp only [q, Weyl.meridian]
    have h1 : 0 < 1 - p.2 ^ 2 := by nlinarith only [hp2.1, hp2.2]
    exact mul_pos hp1 (Real.sqrt_pos.mpr h1)
  have hrad_ge : p.1 - |h| / 2 ≤ rad 0 q := by
    have htri := abs_sqrt_sum_sq_sub_le (p.1 * Real.sqrt (1 - p.2 ^ 2)) (h / 2 + p.1 * p.2)
      (p.1 * Real.sqrt (1 - p.2 ^ 2)) (p.1 * p.2)
    have hnorm_p : Real.sqrt ((p.1 * Real.sqrt (1 - p.2 ^ 2)) ^ 2 + (p.1 * p.2) ^ 2) = p.1 := by
      have h1 : 0 ≤ 1 - p.2 ^ 2 := by nlinarith only [hp2.1, hp2.2]
      rw [mul_pow, Real.sq_sqrt h1, mul_pow]
      have hid : p.1 ^ 2 * (1 - p.2 ^ 2) + p.1 ^ 2 * p.2 ^ 2 = p.1 ^ 2 := by ring
      rw [hid, Real.sqrt_sq hp1.le]
    have hq_eq : rad 0 q = Real.sqrt ((p.1 * Real.sqrt (1 - p.2 ^ 2)) ^ 2 + (h / 2 + p.1 * p.2) ^ 2) := by
      simp [q, Weyl.meridian, rad]
    rw [← hq_eq, hnorm_p, sub_self, abs_zero, zero_add, add_sub_cancel_right, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith only [(abs_le.mp htri).1]
  have hqr2 : R₂ < rad 0 q := by linarith only [hpR, hrad_ge]
  have hqr1 : R₁ < rad 0 q :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)) hqr2
  have hqR0 : B.R₀ < rad 0 q := lt_of_le_of_lt hR₁_ge hqr1
  have hr_pos : 0 < rad 0 q := lt_trans (lt_of_lt_of_le zero_lt_one (B.hR₀.trans hR₁_ge)) hqr1
  have hpp := B.p_pos q hq1_pos hqR0
  have hqp := B.q₀_pos q hq1_pos hqR0
  set l := rad2 (B.p q) (B.q₀ q)
  obtain ⟨hl1, hδ, hη, hl2_ge, _⟩ := hrad q hq1_pos hqr1
  set D : Mat := diagonal ![1, B.p q, B.q₀ q]
  set Dinv : Mat := diagonal ![1, (B.p q)⁻¹, (B.q₀ q)⁻¹]
  set S : Mat := Dinv * w.g q * Dinv
  have hDD : D * Dinv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hpp.ne', hqp.ne']
  have hDD' : Dinv * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, hpp.ne', hqp.ne']
  have hg_fac : w.g q = D * S * D := by
    simp only [S, Matrix.mul_assoc, hDD', Matrix.mul_one]
    rw [← Matrix.mul_assoc D Dinv, hDD, Matrix.one_mul]
  have hS_diag : ∀ i : Fin 3, |S i i - mink3 i i| ≤ B.C * l ^ (-B.α) := by
    have hgeq := B.g_eq q hq1_pos hqR0
    have hd0 : |S 0 0 - mink3 0 0| ≤ B.C * l ^ (-B.α) := by
      have h0 : S 0 0 = B.M q 0 0 := by
        simp [S, Dinv, hgeq, Matrix.mul_apply, Fin.sum_univ_three]
      rw [h0]; exact B.M_diag q hq1_pos hqR0 0
    have hd1 : |S 1 1 - mink3 1 1| ≤ B.C * l ^ (-B.α) := by
      have h1 : S 1 1 = B.M q 1 1 := by
        simp [S, Dinv, hgeq, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hpp.ne']
      rw [h1]; exact B.M_diag q hq1_pos hqR0 1
    have hd2 : |S 2 2 - mink3 2 2| ≤ B.C * l ^ (-B.α) := by
      have h2 : S 2 2 = B.M q 2 2 := by
        simp [S, Dinv, hgeq, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hqp.ne']
      rw [h2]; exact B.M_diag q hq1_pos hqR0 2
    intro i; match i with | 0 => exact hd0 | 1 => exact hd1 | 2 => exact hd2
  have hS_off : ∀ i j : Fin 3, i ≠ j → |S i j| ≤ B.C * l ^ (-2 - B.ε) := by
    have hsym : ∀ a b : Fin 3, w.g q b a = w.g q a b := fun a b => by
      have := congrFun (congrFun (B.g_symm q hq1_pos hqR0) a) b
      simpa [Matrix.transpose_apply] using this
    have hs01 : |S 0 1| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 0 1 = w.g q 0 1 / B.p q := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three, div_eq_mul_inv]
      rw [h, abs_div, abs_of_pos hpp]; exact B.S_01 q hq1_pos hqR0
    have hs02 : |S 0 2| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 0 2 = w.g q 0 2 / B.q₀ q := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three, div_eq_mul_inv]
      rw [h, abs_div, abs_of_pos hqp]; exact B.S_02 q hq1_pos hqR0
    have hs10 : |S 1 0| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 1 0 = w.g q 0 1 / B.p q := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hsym 0 1, div_eq_inv_mul]
      rw [h, abs_div, abs_of_pos hpp]; exact B.S_01 q hq1_pos hqR0
    have hs12 : |S 1 2| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 1 2 = w.g q 1 2 / (B.p q * B.q₀ q) := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three]; field_simp [hpp.ne', hqp.ne']
      rw [h, abs_div, abs_of_pos (mul_pos hpp hqp)]; exact B.S_12 q hq1_pos hqR0
    have hs20 : |S 2 0| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 2 0 = w.g q 0 2 / B.q₀ q := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hsym 0 2, div_eq_inv_mul]
      rw [h, abs_div, abs_of_pos hqp]; exact B.S_02 q hq1_pos hqR0
    have hs21 : |S 2 1| ≤ B.C * l ^ (-2 - B.ε) := by
      have h : S 2 1 = w.g q 1 2 / (B.p q * B.q₀ q) := by
        simp [S, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hsym 1 2]; field_simp [hpp.ne', hqp.ne']
      rw [h, abs_div, abs_of_pos (mul_pos hpp hqp)]; exact B.S_12 q hq1_pos hqR0
    intro i j hij
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 => exact hs01
    | 0, 2 => exact hs02
    | 1, 0 => exact hs10
    | 1, 1 => exact (hij rfl).elim
    | 1, 2 => exact hs12
    | 2, 0 => exact hs20
    | 2, 1 => exact hs21
    | 2, 2 => exact (hij rfl).elim
  have hl_nonneg : 0 ≤ l := le_trans zero_le_one hl1
  have hinv00 := lapse_bound_of_symm_factor hpp hqp
    (mul_nonneg B.hC (Real.rpow_nonneg hl_nonneg _))
    (mul_nonneg B.hC (Real.rpow_nonneg hl_nonneg _)) hδ hη hS_diag hS_off
  dsimp only at hinv00
  rw [← hg_fac] at hinv00
  have hbase : (rad 0 q / 2) ^ (1 / 2 : ℝ) ≤ l := by
    have h1 := Real.rpow_le_rpow (by positivity) hl2_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl_nonneg] at h1
    simpa using h1
  have hr1 : 1 ≤ rad 0 q := (B.hR₀.trans hR₁_ge).trans hqr1.le
  have hα_r : l ^ (-B.α) ≤ (2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ) := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith only [B.hα] : (-B.α : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
    rw [show (1 / 2 : ℝ) * (-B.α) = -B.α / 2 by ring, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-B.α / 2) = B.α / 2 by ring,
      mul_comm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 (by have hle : γ ≤ B.α / 2 := min_le_left _ _; linarith only [hle])) (by positivity))
  have hε2_r : (l ^ (-2 - B.ε)) ^ 2 ≤ (2 : ℝ) ^ (2 + B.ε) * (rad 0 q) ^ (-γ) := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith only [B.hε] : (-2 - B.ε : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by positivity), Real.div_rpow hr_pos.le (by norm_num)] at h2
    rw [show (1 / 2 : ℝ) * (-2 - B.ε) = -1 - B.ε / 2 by ring, div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(-1 - B.ε / 2) = 1 + B.ε / 2 by ring,
      mul_comm] at h2
    have h3 : (l ^ (-2 - B.ε)) ^ 2 ≤ ((2 : ℝ) ^ (1 + B.ε / 2) * (rad 0 q) ^ (-1 - B.ε / 2)) ^ 2 := by
      nlinarith only [h2, Real.rpow_nonneg hl_nonneg (-2 - B.ε)]
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((rad 0 q) ^ _) 2, ← Real.rpow_mul hr_pos.le] at h3
    have h4 : (rad 0 q) ^ ((-1 - B.ε / 2) * ((2 : ℕ) : ℝ)) ≤ (rad 0 q) ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by
        have hle : γ ≤ B.ε / 2 := min_le_right _ _
        push_cast; linarith only [hle, B.hε])
    have h5 : (1 + B.ε / 2) * ((2 : ℕ) : ℝ) = 2 + B.ε := by push_cast; ring
    rw [h5] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  have hsmall_c0 : K0 * (rad 0 q) ^ (-γ) ≤ c0 := by
    have hpow_gt : (K0 / c0) ^ (1 / γ) < rad 0 q := by
      have : max R₁ ((K0 / c0) ^ (1 / γ)) < rad 0 q :=
        lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hqr2
      exact lt_of_le_of_lt (le_max_right _ _) this
    have h1 : K0 / c0 ≤ (rad 0 q) ^ γ := by
      have hp := Real.rpow_le_rpow (by positivity) hpow_gt.le hγ_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ_pos.ne', Real.rpow_one] at hp
      exact hp
    rw [Real.rpow_neg hr_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hr_pos γ)]
    have hmul := (div_le_iff₀ hc0_pos).mp h1
    linarith only [hmul]
  have hinv_c0 : |(w.g q)⁻¹ 0 0 + 1| ≤ c0 := by
    calc |(w.g q)⁻¹ 0 0 + 1| ≤ 28 * (B.C * l ^ (-B.α) + (B.C * l ^ (-2 - B.ε)) ^ 2) := hinv00
      _ ≤ 28 * (B.C * ((2 : ℝ) ^ (B.α / 2) * (rad 0 q) ^ (-γ)) +
            B.C ^ 2 * ((2 : ℝ) ^ (2 + B.ε) * (rad 0 q) ^ (-γ))) := by
          have h1 := mul_le_mul_of_nonneg_left hα_r B.hC
          have h2 : (B.C * l ^ (-2 - B.ε)) ^ 2 ≤ B.C ^ 2 * ((2 : ℝ) ^ (2 + B.ε) * (rad 0 q) ^ (-γ)) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left hε2_r (sq_nonneg B.C)
          linarith only [h1, h2]
      _ = 28 * (B.C * (2 : ℝ) ^ (B.α / 2) + B.C ^ 2 * (2 : ℝ) ^ (2 + B.ε)) * (rad 0 q) ^ (-γ) := by ring
      _ ≤ K0 * (rad 0 q) ^ (-γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_pos.le _)
      _ ≤ c0 := hsmall_c0
  have hneg : -(w.g q)⁻¹ 0 0 ≥ 1 - c0 := by linarith only [(abs_le.mp hinv_c0).2]
  have hneg_pos : 0 < -(w.g q)⁻¹ 0 0 := by linarith only [hneg, hc0_le_half]
  have hlapse_eq : w.lapseSq q = (-(w.g q)⁻¹ 0 0)⁻¹ := by
    simp [Weyl.lapseSq, Weyl.inverseGram]
  rw [hlapse_eq, inv_le_comm₀ hneg_pos (by linarith only [hε])]
  rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hε])]
  have hc0_le_eps : c0 ≤ ε / (2 * (1 + ε)) := min_le_left _ _
  have h1 : c0 * (1 + ε) ≤ ε / 2 := by
    have := (le_div_iff₀ (by linarith only [hε] : (0 : ℝ) < 2 * (1 + ε))).mp hc0_le_eps
    linarith only [this]
  have h2 : (1 - c0) * (1 + ε) ≤ (-(w.g q)⁻¹ 0 0) * (1 + ε) :=
    mul_le_mul_of_nonneg_right hneg (by linarith only [hε])
  have h3 : (1 - c0) * (1 + ε) = 1 + ε - c0 * (1 + ε) := by ring
  linarith only [h1, h2, h3, hε]

/-! ## Outer rod standard-axis identification (`AxialEnd.far`) -/

/-- **Discharging `AxialEnd.far` (`[(0, 1)]` / `[(1, 0)]`)**:
From `w.Asymptotic`, any primitive outer rod `u` that lies in the kernel of `w.g (0, x)`
for sufficiently far `x` on the end `d` must equal `d.standard` (`(0, 1)` for `left`,
`(1, 0)` for `right`). -/
theorem outer_rod_standard_of_asymptotic {w : Weyl} (hasymp : w.Asymptotic)
    (d : End) (u : ℤ × ℤ)
    (hprim : Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (hker : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → w.g (0, d.sign * R) *ᵥ rotation u = 0) :
    u = d.standard := by
  obtain ⟨R₀, hker⟩ := hker
  cases d with
  | right =>
    have hsect : Tendsto (fun R : ℝ => (R, ((0 : ℝ), (1 : ℝ)))) atTop (sector 0 1) := by
      rw [sector, tendsto_prod_iff']
      exact ⟨tendsto_id, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_const_nhds (Eventually.of_forall fun _ => show (0 : ℝ) ≤ 0 from le_rfl)⟩
    have hg := (hasymp 0 1 le_rfl (by norm_num)).1.comp hsect
    have hg21 : Tendsto (fun R : ℝ => w.g (0, R) 2 1) atTop (𝓝 0) := by
      have h := tendsto_mat_iff.1 hg 2 1
      simp only [Matrix.diagonal_apply, show (2 : Fin 3) ≠ 1 by decide, ite_false] at h
      exact h.congr fun R => by simp [metricScale, location]
    have hg22 : Tendsto (fun R : ℝ => w.g (0, R) 2 2 / R) atTop (𝓝 1) := by
      have h := tendsto_mat_iff.1 hg 2 2
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        show (1 + (1 : ℝ)) / 2 = 1 by norm_num] at h
      exact h.congr fun R => by simp [metricScale, location]
    have hlim : Tendsto (fun R : ℝ => (w.g (0, R) 2 1 / R) * (u.1 : ℝ) +
        (w.g (0, R) 2 2 / R) * (u.2 : ℝ)) atTop (𝓝 (u.2 : ℝ)) := by
      have h1 : Tendsto (fun R : ℝ => w.g (0, R) 2 1 / R) atTop (𝓝 0) := by
        simpa using hg21.div_atTop tendsto_id
      have h2 := (h1.mul_const (u.1 : ℝ)).add (hg22.mul_const (u.2 : ℝ))
      simpa using h2
    have hzero : ∀ᶠ R : ℝ in atTop,
        (w.g (0, R) 2 1 / R) * (u.1 : ℝ) + (w.g (0, R) 2 2 / R) * (u.2 : ℝ) = 0 := by
      filter_upwards [Ioi_mem_atTop (max R₀ 0)] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt (le_max_right _ _) hR
      have hR_gt : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hk := congrFun (hker R hR_gt) 2
      simp only [End.sign, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        rotation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, Pi.zero_apply] at hk
      have : (w.g (0, R) 2 1 * (u.1 : ℝ) + w.g (0, R) 2 2 * (u.2 : ℝ)) / R = 0 := by
        rw [hk, zero_div]
      linarith [show (w.g (0, R) 2 1 / R) * (u.1 : ℝ) + (w.g (0, R) 2 2 / R) * (u.2 : ℝ) =
        (w.g (0, R) 2 1 * (u.1 : ℝ) + w.g (0, R) 2 2 * (u.2 : ℝ)) / R by ring]
    have hu2_real : (u.2 : ℝ) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    have hu2 : u.2 = 0 := Int.cast_eq_zero.mp hu2_real
    rcases hprim.2 with hu1_pos | ⟨_, hu2_pos⟩
    · have hgcd : u.1.natAbs = 1 := by simpa [hu2] using hprim.1
      have hu1 : u.1 = 1 := by omega
      ext <;> simp [End.standard, hu1, hu2]
    · omega
  | left =>
    have hsect : Tendsto (fun R : ℝ => (R, ((0 : ℝ), (-1 : ℝ)))) atTop (sector 0 (-1)) := by
      rw [sector, tendsto_prod_iff']
      exact ⟨tendsto_id, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_const_nhds (Eventually.of_forall fun _ => show (0 : ℝ) ≤ 0 from le_rfl)⟩
    have hg := (hasymp 0 (-1) le_rfl (by norm_num)).1.comp hsect
    have hg12 : Tendsto (fun R : ℝ => w.g (0, -R) 1 2) atTop (𝓝 0) := by
      have h := tendsto_mat_iff.1 hg 1 2
      simp only [Matrix.diagonal_apply, show (1 : Fin 3) ≠ 2 by decide, ite_false] at h
      exact h.congr fun R => by simp [metricScale, location]
    have hg11 : Tendsto (fun R : ℝ => w.g (0, -R) 1 1 / R) atTop (𝓝 1) := by
      have h := tendsto_mat_iff.1 hg 1 1
      simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        show (1 - (-1 : ℝ)) / 2 = 1 by norm_num] at h
      exact h.congr fun R => by simp [metricScale, location]
    have hlim : Tendsto (fun R : ℝ => (w.g (0, -R) 1 1 / R) * (u.1 : ℝ) +
        (w.g (0, -R) 1 2 / R) * (u.2 : ℝ)) atTop (𝓝 (u.1 : ℝ)) := by
      have h1 : Tendsto (fun R : ℝ => w.g (0, -R) 1 2 / R) atTop (𝓝 0) := by
        simpa using hg12.div_atTop tendsto_id
      have h2 := (hg11.mul_const (u.1 : ℝ)).add (h1.mul_const (u.2 : ℝ))
      simpa using h2
    have hzero : ∀ᶠ R : ℝ in atTop,
        (w.g (0, -R) 1 1 / R) * (u.1 : ℝ) + (w.g (0, -R) 1 2 / R) * (u.2 : ℝ) = 0 := by
      filter_upwards [Ioi_mem_atTop (max R₀ 0)] with R hR
      have hR_gt : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
      have hk := congrFun (hker R hR_gt) 1
      simp only [End.sign, neg_one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        rotation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, Pi.zero_apply] at hk
      have : (w.g (0, -R) 1 1 * (u.1 : ℝ) + w.g (0, -R) 1 2 * (u.2 : ℝ)) / R = 0 := by
        rw [hk, zero_div]
      linarith [show (w.g (0, -R) 1 1 / R) * (u.1 : ℝ) + (w.g (0, -R) 1 2 / R) * (u.2 : ℝ) =
        (w.g (0, -R) 1 1 * (u.1 : ℝ) + w.g (0, -R) 1 2 * (u.2 : ℝ)) / R by ring]
    have hu1_real : (u.1 : ℝ) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm))
    have hu1 : u.1 = 0 := Int.cast_eq_zero.mp hu1_real
    rcases hprim.2 with hu1_pos | ⟨_, hu2_pos⟩
    · omega
    · have hgcd : u.2.natAbs = 1 := by simpa [hu1] using hprim.1
      have hu2 : u.2 = 1 := by omega
      ext <;> simp [End.standard, hu1, hu2]

/-- Direct corollary for a `Pattern` chain: discharges `AxialEnd.far` directly. -/
theorem pattern_outer_rod_standard {w : Weyl} {e : Pattern} (d : End)
    (hasymp : w.Asymptotic)
    (hlength : 0 ≤ e.h)
    (hlast : (e.chain d).tip ∈ (e.chain d).sites)
    (hbounds : ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip)
    (hprim : let u := (e.chain d).rod (e.chain d).tip
      Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2))
    (hopen : ∀ x ∉ e.endpoints, SimpleKernel w (e.n x) x) :
    (e.chain d).rod (e.chain d).tip = d.standard := by
  refine outer_rod_standard_of_asymptotic hasymp d _ hprim ?_
  let Sbd : ℝ := ∑ y ∈ e.endpoints, |y|
  let R₀ := max (max e.h (e.chain d).tip) Sbd + 1
  have hnot_mem : ∀ x : ℝ, Sbd < |x| → x ∉ e.endpoints := fun x hx hm => by
    have hle : |x| ≤ Sbd :=
      Finset.single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) hm
    linarith
  refine ⟨R₀, fun R hR => ?_⟩
  have htip_ge_h : e.h ≤ (e.chain d).tip := (hbounds _ hlast).1
  have hR_gt_S : Sbd < R := by
    have : Sbd ≤ max (max e.h (e.chain d).tip) Sbd := le_max_right _ _
    dsimp only [R₀] at hR; linarith
  have hR_gt_tip : (e.chain d).tip < R := by
    have : (e.chain d).tip ≤ max (max e.h (e.chain d).tip) Sbd :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp only [R₀] at hR; linarith
  have hR_pos : 0 < R := by linarith
  cases d with
  | right =>
    simp only [Pattern.chain] at *
    have hx_gt_h : e.h < R := lt_of_le_of_lt htip_ge_h hR_gt_tip
    have hx_not_mem : R ∉ e.endpoints := hnot_mem R (by rw [abs_of_pos hR_pos]; exact hR_gt_S)
    have hker := (hopen R hx_not_mem).ker
    have hprev : e.right.previous e.h R = e.right.tip := by
      unfold Chain.previous
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        rcases Finset.mem_insert.mp hy with rfl | hyf
        · exact htip_ge_h
        · exact (hbounds y (Finset.mem_filter.mp hyf).1).2
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hlast, hR_gt_tip⟩))
    have hn : e.n R = rotation (e.right.rod e.right.tip) := by
      simp [Pattern.n, show ¬R < 0 by linarith, hx_gt_h, Chain.direction, hprev]
    simpa [End.sign, hn] using hker
  | left =>
    simp only [Pattern.chain] at *
    have hx_not_mem : -R ∉ e.endpoints :=
      hnot_mem (-R) (by rw [abs_neg, abs_of_pos hR_pos]; exact hR_gt_S)
    have hker := (hopen (-R) hx_not_mem).ker
    have hX_gt_tip : e.left.tip < e.h + R := by linarith
    have hprev : e.left.previous e.h (e.h + R) = e.left.tip := by
      unfold Chain.previous
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        rcases Finset.mem_insert.mp hy with rfl | hyf
        · exact htip_ge_h
        · exact (hbounds y (Finset.mem_filter.mp hyf).1).2
      · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hlast, hX_gt_tip⟩))
    have hn : e.n (-R) = rotation (e.left.rod e.left.tip) := by
      simp [Pattern.n, show -R < 0 by linarith, Chain.direction, sub_neg_eq_add, hprev]
    simpa [End.sign, hn] using hker

end

end TruthMines.Results.VacuumBlackLensNonexistence.Asymptotics
