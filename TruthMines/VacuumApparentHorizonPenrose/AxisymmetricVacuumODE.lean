module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Complex.ExponentialBounds
public import TruthMines.VacuumApparentHorizonPenrose.AxisymmetricLift
public import TruthMines.VacuumApparentHorizonPenrose.AxisymmetricSurfaceAndAF

/-!
# Global `C^∞` Axisymmetric Vacuum ODE Solution, Unified Tail Invariant Tube, and AF Asymptotics

This module constructs the global `C^∞` solution `(axR, axRp, axD, axQ0, axB, axS)` of the 5-state
pure-vacuum axisymmetric ODE system (`SatisfiesAxisymmetricVacuumODE`) with initial data
`(r(0), r'(0), d(0), q₀(0), B(0)) = (3/20, 0, 5, 15, -1/2)`, defines the `AxisymmetricCoreBounds`
certificate interface on the compact core `ρ ∈ [-3, 7/2]`, proves the unified invariant-tube
asymptotic theorem on `[7/2, +∞)` and `(-∞, -3]`, and establishes
`HasAxisymmetricTwoEndedAFAsymptotics` and `IsCompleteTwoEndedAFVacuumData3` with `0 < axADM` and
`2 * axADM < 38551 / 100000`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Smooth control profile `axSCtrl` and regime simplification lemmas -/

/-- Smooth `C^∞` control profile `S(ρ, B)` with four smooth cutoff arguments. -/
def axSCtrl (ρ B : ℝ) : ℝ :=
  let g_neg := Real.smoothTransition ((-20 * B - 22) / 7)
  let w_out := Real.smoothTransition ((-20 * B - 35) / 9)
  let s_out := g_neg * (-9 / 5 * B + w_out * (36 / 25 + 23 / 5 * B))
  let t_in := Real.smoothTransition ((-25 * ρ - 7 / 2) / 2)
  let w_in := Real.smoothTransition ((20 * B - 30) / 9)
  let s_in := t_in * (13 / 10 + w_in * (7 / 50 - 14 / 5 * B))
  s_out + s_in

lemma contDiff_axSCtrl_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => axSCtrl p.1 p.2) := by
  unfold axSCtrl
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((-20 * p.2 - 22) / 7)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul hB).sub contDiff_const).div_const 7)
  have hwo : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((-20 * p.2 - 35) / 9)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul hB).sub contDiff_const).div_const 9)
  have hso : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((-20 * p.2 - 22) / 7) *
        (-9 / 5 * p.2 + Real.smoothTransition ((-20 * p.2 - 35) / 9) *
          (36 / 25 + 23 / 5 * p.2))) :=
    hg.mul ((contDiff_const.mul hB).add (hwo.mul (contDiff_const.add (contDiff_const.mul hB))))
  have hti : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((-25 * p.1 - 7 / 2) / 2)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul hρ).sub contDiff_const).div_const 2)
  have hwi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((20 * p.2 - 30) / 9)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul hB).sub contDiff_const).div_const 9)
  have hsi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ =>
      Real.smoothTransition ((-25 * p.1 - 7 / 2) / 2) *
        (13 / 10 + Real.smoothTransition ((20 * p.2 - 30) / 9) *
          (7 / 50 - 14 / 5 * p.2))) :=
    hti.mul (contDiff_const.add (hwi.mul (contDiff_const.sub (contDiff_const.mul hB))))
  exact hso.add hsi

/-- On the outer tail (`ρ ≥ -7/50`, `B ≤ -11/5`), `axSCtrl ρ B = 36/25 + 14/5 * B`. -/
lemma axSCtrl_eq_outer_tail {ρ B : ℝ} (hρ : -7 / 50 ≤ ρ) (hB : B ≤ -11 / 5) :
    axSCtrl ρ B = 36 / 25 + 14 / 5 * B := by
  unfold axSCtrl
  have hg : Real.smoothTransition ((-20 * B - 22) / 7) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hwo : Real.smoothTransition ((-20 * B - 35) / 9) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hti : Real.smoothTransition ((-25 * ρ - 7 / 2) / 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hg, hwo, hti]
  ring

/-- On the inner horizon shell and inner tail (`ρ ≤ -11/50`, `B ≥ 39/20`),
`axSCtrl ρ B = 36/25 - 14/5 * B`. -/
lemma axSCtrl_eq_inner_tail {ρ B : ℝ} (hρ : ρ ≤ -11 / 50) (hB : 39 / 20 ≤ B) :
    axSCtrl ρ B = 36 / 25 - 14 / 5 * B := by
  unfold axSCtrl
  have hg : Real.smoothTransition ((-20 * B - 22) / 7) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hti : Real.smoothTransition ((-25 * ρ - 7 / 2) / 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hwi : Real.smoothTransition ((20 * B - 30) / 9) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [hg, hti, hwi]
  ring

/-! ### 2. Smoothly clamped 5-state ODE system and global `C^∞` trajectory on `ℝ` -/

/-- 5-component real state vector `(r, r', d, q₀, B)`. -/
abbrev AxVec5 := Fin 5 → ℝ

/-- Explicit constructor for `AxVec5`. -/
def axVec5Mk (y0 y1 y2 y3 y4 : ℝ) : AxVec5 :=
  ![y0, y1, y2, y3, y4]

@[simp] lemma axVec5Mk_zero (y0 y1 y2 y3 y4 : ℝ) : axVec5Mk y0 y1 y2 y3 y4 0 = y0 := rfl
@[simp] lemma axVec5Mk_one (y0 y1 y2 y3 y4 : ℝ) : axVec5Mk y0 y1 y2 y3 y4 1 = y1 := rfl
@[simp] lemma axVec5Mk_two (y0 y1 y2 y3 y4 : ℝ) : axVec5Mk y0 y1 y2 y3 y4 2 = y2 := rfl
@[simp] lemma axVec5Mk_three (y0 y1 y2 y3 y4 : ℝ) : axVec5Mk y0 y1 y2 y3 y4 3 = y3 := rfl
@[simp] lemma axVec5Mk_four (y0 y1 y2 y3 y4 : ℝ) : axVec5Mk y0 y1 y2 y3 y4 4 = y4 := rfl

private lemma contDiff_axVec5Mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f0 f1 f2 f3 f4 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2)
    (h3 : ContDiff ℝ n f3) (h4 : ContDiff ℝ n f4) :
    ContDiff ℝ n (fun x => axVec5Mk (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simpa using ‹_›

private def axProj5 (i : Fin 5) : AxVec5 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) i

private lemma contDiff_axVec5_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → AxVec5} (hf : ContDiff ℝ n f) (i : Fin 5) :
    ContDiff ℝ n (fun x => f x i) :=
  (axProj5 i).contDiff.comp hf

private lemma hasDerivAt_axVec5_apply {f : ℝ → AxVec5} {f' : AxVec5} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 5) :
    HasDerivAt (fun s => f s i) (f' i) t :=
  (axProj5 i).hasFDerivAt.comp_hasDerivAt t hf

/-- Smooth positive clamp `c + smoothTransition((x - c)/c) * (x - c) ≥ c` (`= x` for `x ≥ 2c`). -/
def axClampPos (c x : ℝ) : ℝ :=
  c + Real.smoothTransition ((x - c) / c) * (x - c)

private lemma contDiff_axClampPos (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (axClampPos c) := by
  unfold axClampPos
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - c) / c) :=
    (contDiff_id.sub contDiff_const).div_const c
  exact contDiff_const.add
    (((Real.smoothTransition.contDiff (n := ⊤)).comp hlin).mul (contDiff_id.sub contDiff_const))

private lemma le_axClampPos {c : ℝ} (hc : 0 < c) (x : ℝ) : c ≤ axClampPos c x := by
  unfold axClampPos
  rcases le_or_gt x c with hle | hgt
  · have hnp : (x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
    rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero]
  · have hnn : 0 ≤ Real.smoothTransition ((x - c) / c) * (x - c) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    linarith

private lemma axClampPos_eq_self {c x : ℝ} (hc : 0 < c) (hx : 2 * c ≤ x) :
    axClampPos c x = x := by
  unfold axClampPos
  have h1 : 1 ≤ (x - c) / c := by rw [le_div_iff₀ hc]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, one_mul]
  ring

/-- 1D smooth plateau cutoff equal to `1` on `[a1, b1]` and `0` outside `(a0, b0)`
when `b1 - a1`, `a1 - a0`, `b0 - b1 > 0`. Uses affine scale `b0 - b1 = a1 - a0 = δ > 0`. -/
def axSmoothBox1D (a0 a1 b1 b0 x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a0) / (a1 - a0)) *
    Real.smoothTransition ((b0 - x) / (b0 - b1))

private lemma contDiff_axSmoothBox1D (a0 a1 b1 b0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (axSmoothBox1D a0 a1 b1 b0) := by
  unfold axSmoothBox1D
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - a0) / (a1 - a0)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (b0 - x) / (b0 - b1)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact ((Real.smoothTransition.contDiff (n := ⊤)).comp h1).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp h2)

private lemma axSmoothBox1D_nonneg (a0 a1 b1 b0 x : ℝ) : 0 ≤ axSmoothBox1D a0 a1 b1 b0 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma axSmoothBox1D_le_one (a0 a1 b1 b0 x : ℝ) : axSmoothBox1D a0 a1 b1 b0 x ≤ 1 := by
  unfold axSmoothBox1D
  calc _ ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma axSmoothBox1D_eq_one {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hb : b1 < b0) (hx1 : a1 ≤ x) (hx2 : x ≤ b1) :
    axSmoothBox1D a0 a1 b1 b0 x = 1 := by
  unfold axSmoothBox1D
  have h1 : 1 ≤ (x - a0) / (a1 - a0) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 1 ≤ (b0 - x) / (b0 - b1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma axSmoothBox1D_eq_zero_of_le {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hx : x ≤ a0) : axSmoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold axSmoothBox1D
  have h1 : (x - a0) / (a1 - a0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma axSmoothBox1D_eq_zero_of_ge {a0 a1 b1 b0 x : ℝ}
    (hb : b1 < b0) (hx : b0 ≤ x) : axSmoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold axSmoothBox1D
  have h2 : (b0 - x) / (b0 - b1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Smooth time-expanding upper envelope `10 + 6 * √(1 + ρ²)` for `r(ρ)`. -/
def axRUpperEnv (ρ : ℝ) : ℝ :=
  10 + 6 * Real.sqrt (1 + ρ ^ 2)

private lemma contDiff_axRUpperEnv : ContDiff ℝ (⊤ : ℕ∞) axRUpperEnv := by
  unfold axRUpperEnv
  rw [contDiff_iff_contDiffAt]
  intro ρ
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => 1 + s ^ 2) ρ :=
    contDiffAt_const.add (contDiffAt_id.pow 2)
  exact contDiffAt_const.add (contDiffAt_const.mul (h1.sqrt (by positivity)))

private lemma abs_le_sqrt_one_add_sq (ρ : ℝ) : |ρ| ≤ Real.sqrt (1 + ρ ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma sqrt_one_add_sq_le (ρ : ℝ) : Real.sqrt (1 + ρ ^ 2) ≤ 1 + |ρ| := by
  have hnn : 0 ≤ 1 + |ρ| := by positivity
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  nlinarith [abs_nonneg ρ, sq_abs ρ]

/-- Smooth cutoff `χ(ρ, Y)` equal to `1` on
`[1/10, axRUpperEnv ρ] × [-4, 4] × [-15, 15] × [-30, 30] × [-10, 10]`
and `0` outside
`(1/20, axRUpperEnv ρ + 2) × (-5, 5) × (-20, 20) × (-40, 40) × (-12, 12)`. -/
def axBoxChi (ρ : ℝ) (Y : AxVec5) : ℝ :=
  axSmoothBox1D (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0) *
    axSmoothBox1D (-5) (-4) 4 5 (Y 1) *
    axSmoothBox1D (-20) (-15) 15 20 (Y 2) *
    axSmoothBox1D (-40) (-30) 30 40 (Y 3) *
    axSmoothBox1D (-12) (-10) 10 12 (Y 4)

private lemma contDiff_axBoxChi_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry axBoxChi) := by
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => p.1) := contDiff_fst
  have hy (i : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => p.2 i) :=
    contDiff_axVec5_apply contDiff_snd i
  have henv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => axRUpperEnv p.1) :=
    contDiff_axRUpperEnv.comp hρ
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      axSmoothBox1D (1 / 20) (1 / 10) (axRUpperEnv p.1) (axRUpperEnv p.1 + 2) (p.2 0)) := by
    have hsub1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => (p.2 0 - 1 / 20) / (1 / 10 - 1 / 20)) :=
      ((hy 0).sub contDiff_const).div_const _
    have hsub2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
        (axRUpperEnv p.1 + 2 - p.2 0) / (axRUpperEnv p.1 + 2 - axRUpperEnv p.1)) := by
      have hden : ∀ p : ℝ × AxVec5,
          (axRUpperEnv p.1 + 2 - p.2 0) / (axRUpperEnv p.1 + 2 - axRUpperEnv p.1) =
            (axRUpperEnv p.1 + 2 - p.2 0) / 2 := fun p => by ring
      simp_rw [hden]
      exact ((henv.add contDiff_const).sub (hy 0)).div_const 2
    exact ((Real.smoothTransition.contDiff (n := ⊤)).comp hsub1).mul
      ((Real.smoothTransition.contDiff (n := ⊤)).comp hsub2)
  have h1 := (contDiff_axSmoothBox1D (-5) (-4) 4 5).comp (hy 1)
  have h2 := (contDiff_axSmoothBox1D (-20) (-15) 15 20).comp (hy 2)
  have h3 := (contDiff_axSmoothBox1D (-40) (-30) 30 40).comp (hy 3)
  have h4 := (contDiff_axSmoothBox1D (-12) (-10) 10 12).comp (hy 4)
  exact (((h0.mul h1).mul h2).mul h3).mul h4

private lemma axBoxChi_nonneg (ρ : ℝ) (Y : AxVec5) : 0 ≤ axBoxChi ρ Y := by
  unfold axBoxChi
  positivity [axSmoothBox1D_nonneg (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0),
    axSmoothBox1D_nonneg (-5) (-4) 4 5 (Y 1),
    axSmoothBox1D_nonneg (-20) (-15) 15 20 (Y 2),
    axSmoothBox1D_nonneg (-40) (-30) 30 40 (Y 3),
    axSmoothBox1D_nonneg (-12) (-10) 10 12 (Y 4)]

private lemma axBoxChi_le_one (ρ : ℝ) (Y : AxVec5) : axBoxChi ρ Y ≤ 1 := by
  unfold axBoxChi
  have b0 := axSmoothBox1D_le_one (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0)
  have b1 := axSmoothBox1D_le_one (-5) (-4) 4 5 (Y 1)
  have b2 := axSmoothBox1D_le_one (-20) (-15) 15 20 (Y 2)
  have b3 := axSmoothBox1D_le_one (-40) (-30) 30 40 (Y 3)
  have b4 := axSmoothBox1D_le_one (-12) (-10) 10 12 (Y 4)
  have n0 := axSmoothBox1D_nonneg (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0)
  have n1 := axSmoothBox1D_nonneg (-5) (-4) 4 5 (Y 1)
  have n2 := axSmoothBox1D_nonneg (-20) (-15) 15 20 (Y 2)
  have n3 := axSmoothBox1D_nonneg (-40) (-30) 30 40 (Y 3)
  have n4 := axSmoothBox1D_nonneg (-12) (-10) 10 12 (Y 4)
  have m01 : axSmoothBox1D (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0) *
      axSmoothBox1D (-5) (-4) 4 5 (Y 1) ≤ 1 := by nlinarith
  have m012 : axSmoothBox1D (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0) *
      axSmoothBox1D (-5) (-4) 4 5 (Y 1) * axSmoothBox1D (-20) (-15) 15 20 (Y 2) ≤ 1 := by nlinarith
  have m0123 : axSmoothBox1D (1 / 20) (1 / 10) (axRUpperEnv ρ) (axRUpperEnv ρ + 2) (Y 0) *
      axSmoothBox1D (-5) (-4) 4 5 (Y 1) * axSmoothBox1D (-20) (-15) 15 20 (Y 2) *
      axSmoothBox1D (-40) (-30) 30 40 (Y 3) ≤ 1 := by nlinarith
  nlinarith

private lemma axBoxChi_eq_one {ρ : ℝ} {Y : AxVec5}
    (h0 : 1 / 10 ≤ Y 0 ∧ Y 0 ≤ axRUpperEnv ρ)
    (h1 : |Y 1| ≤ 4) (h2 : |Y 2| ≤ 15) (h3 : |Y 3| ≤ 30) (h4 : |Y 4| ≤ 10) :
    axBoxChi ρ Y = 1 := by
  unfold axBoxChi
  rw [axSmoothBox1D_eq_one (by norm_num) (by linarith) h0.1 h0.2,
    axSmoothBox1D_eq_one (by norm_num) (by norm_num) (abs_le.mp h1).1 (abs_le.mp h1).2,
    axSmoothBox1D_eq_one (by norm_num) (by norm_num) (abs_le.mp h2).1 (abs_le.mp h2).2,
    axSmoothBox1D_eq_one (by norm_num) (by norm_num) (abs_le.mp h3).1 (abs_le.mp h3).2,
    axSmoothBox1D_eq_one (by norm_num) (by norm_num) (abs_le.mp h4).1 (abs_le.mp h4).2]
  ring

private lemma axBoxChi_support_bounds {ρ : ℝ} {Y : AxVec5} (hne : axBoxChi ρ Y ≠ 0) :
    1 / 20 ≤ Y 0 ∧ Y 0 ≤ axRUpperEnv ρ + 2 ∧
    |Y 1| ≤ 5 ∧ |Y 2| ≤ 20 ∧ |Y 3| ≤ 40 ∧ |Y 4| ≤ 12 := by
  unfold axBoxChi at hne
  have h0a : 1 / 20 ≤ Y 0 := by
    by_contra h
    exact hne (by
      rw [axSmoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h)]; ring)
  have h0b : Y 0 ≤ axRUpperEnv ρ + 2 := by
    by_contra h
    exact hne (by
      rw [axSmoothBox1D_eq_zero_of_ge (by linarith) (le_of_not_ge h)]; ring)
  have h1 : |Y 1| ≤ 5 := by
    rw [abs_le]; constructor
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_le (a0 := -5) (a1 := -4) (by norm_num) (le_of_not_ge h)]; ring)
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_ge (b1 := 4) (b0 := 5) (by norm_num) (le_of_not_ge h)]; ring)
  have h2 : |Y 2| ≤ 20 := by
    rw [abs_le]; constructor
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_le (a0 := -20) (a1 := -15) (by norm_num) (le_of_not_ge h)]
        ring)
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_ge (b1 := 15) (b0 := 20) (by norm_num) (le_of_not_ge h)]; ring)
  have h3 : |Y 3| ≤ 40 := by
    rw [abs_le]; constructor
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_le (a0 := -40) (a1 := -30) (by norm_num) (le_of_not_ge h)]
        ring)
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_ge (b1 := 30) (b0 := 40) (by norm_num) (le_of_not_ge h)]; ring)
  have h4 : |Y 4| ≤ 12 := by
    rw [abs_le]; constructor
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_le (a0 := -12) (a1 := -10) (by norm_num) (le_of_not_ge h)]
        ring)
    · by_contra h; exact hne (by
        rw [axSmoothBox1D_eq_zero_of_ge (b1 := 10) (b0 := 12) (by norm_num) (le_of_not_ge h)]; ring)
  exact ⟨h0a, h0b, h1, h2, h3, h4⟩

/-- Exact unclamped 5-state pure-vacuum ODE right-hand side at `(ρ, r, rp, d, q0, B)`. -/
def axRawRHS (ρ r rp d q0 B : ℝ) : AxVec5 :=
  let S := axSCtrl ρ B
  axVec5Mk
    rp
    ((1 - rp ^ 2) / (2 * r) + (r / 4) * axJ0 d q0 B S)
    ((d / r) * ((-2 * B ^ 2 + S ^ 2 / 2 - 3 / 2) * rp + 3 * B))
    (((2 * axA0 d q0 B S - q0) * rp - B * d) / r)
    (((2 * B ^ 3 - B * S ^ 2 / 2 - 3 * B / 2) * rp -
      B ^ 2 - S ^ 2 / 2 - 2 * S - 1 / 2) / r)

/-- Smoothly clamped global 5-state ODE vector field on `ℝ × AxVec5`. -/
def axClampedVecField (ρ : ℝ) (Y : AxVec5) : AxVec5 :=
  axBoxChi ρ Y • axRawRHS ρ (axClampPos (1 / 40) (Y 0)) (Y 1) (Y 2) (Y 3) (Y 4)

private lemma contDiff_axClampedVecField_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry axClampedVecField) := by
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => p.1) := contDiff_fst
  have hy (i : Fin 5) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => p.2 i) :=
    contDiff_axVec5_apply contDiff_snd i
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => axClampPos (1 / 40) (p.2 0)) :=
    (contDiff_axClampPos (1 / 40)).comp (hy 0)
  have hr_ne : ∀ p : ℝ × AxVec5, axClampPos (1 / 40) (p.2 0) ≠ 0 := fun p =>
    ne_of_gt (lt_of_lt_of_le (by norm_num) (le_axClampPos (by norm_num) (p.2 0)))
  have h2r_ne : ∀ p : ℝ × AxVec5, 2 * axClampPos (1 / 40) (p.2 0) ≠ 0 := fun p =>
    mul_ne_zero two_ne_zero (hr_ne p)
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => axSCtrl p.1 (p.2 4)) :=
    contDiff_axSCtrl_uncurry.comp (hρ.prodMk (hy 4))
  have hA2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 => axA2 (p.2 4) (axSCtrl p.1 (p.2 4))) := by
    unfold axA2
    exact (((hS.pow 2).sub (contDiff_const.mul ((hy 4).pow 2))).sub contDiff_const).div_const 4
  have hA0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      axA0 (p.2 2) (p.2 3) (p.2 4) (axSCtrl p.1 (p.2 4))) := by
    unfold axA0
    exact (((hA2.neg).sub contDiff_const).mul (hy 3)).add
      ((((hy 4).pow 2).sub ((hS.pow 2).div_const 2)).mul (hy 2))
  have hJ0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      axJ0 (p.2 2) (p.2 3) (p.2 4) (axSCtrl p.1 (p.2 4))) := by
    unfold axJ0
    exact (((contDiff_const.mul ((hy 4).pow 2)).mul (hy 3)).mul ((hy 3).add (hy 2))).sub
      (((hS.pow 2).mul (((hy 3).add (hy 2)).pow 2)).div_const 2)
  have hF0 := hy 1
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      (1 - (p.2 1) ^ 2) / (2 * axClampPos (1 / 40) (p.2 0)) +
        (axClampPos (1 / 40) (p.2 0) / 4) * axJ0 (p.2 2) (p.2 3) (p.2 4) (axSCtrl p.1 (p.2 4))) :=
    ((contDiff_const.sub ((hy 1).pow 2)).div (contDiff_const.mul hr) h2r_ne).add
      ((hr.div_const 4).mul hJ0)
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      ((p.2 2) / axClampPos (1 / 40) (p.2 0)) *
        ((-2 * (p.2 4) ^ 2 + (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 3 / 2) * (p.2 1) + 3 * (p.2 4))) :=
    ((hy 2).div hr hr_ne).mul
      ((((((contDiff_const.mul ((hy 4).pow 2)).add ((hS.pow 2).div_const 2)).sub
        contDiff_const).mul (hy 1)).add (contDiff_const.mul (hy 4))))
  have hF3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      ((2 * axA0 (p.2 2) (p.2 3) (p.2 4) (axSCtrl p.1 (p.2 4)) - p.2 3) * p.2 1 -
        p.2 4 * p.2 2) / axClampPos (1 / 40) (p.2 0)) :=
    (((((contDiff_const.mul hA0).sub (hy 3)).mul (hy 1)).sub
      ((hy 4).mul (hy 2)))).div hr hr_ne
  have hF4 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
      (((2 * (p.2 4) ^ 3 - p.2 4 * (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 3 * (p.2 4) / 2) * p.2 1 -
        (p.2 4) ^ 2 - (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 2 * axSCtrl p.1 (p.2 4) - 1 / 2) /
          axClampPos (1 / 40) (p.2 0))) := by
    have hcoeff : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
        2 * (p.2 4) ^ 3 - p.2 4 * (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 3 * (p.2 4) / 2) :=
      ((contDiff_const.mul ((hy 4).pow 3)).sub (((hy 4).mul (hS.pow 2)).div_const 2)).sub
        ((contDiff_const.mul (hy 4)).div_const 2)
    have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × AxVec5 =>
        (2 * (p.2 4) ^ 3 - p.2 4 * (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 3 * (p.2 4) / 2) * p.2 1 -
          (p.2 4) ^ 2 - (axSCtrl p.1 (p.2 4)) ^ 2 / 2 - 2 * axSCtrl p.1 (p.2 4) - 1 / 2) :=
      ((((hcoeff.mul (hy 1)).sub ((hy 4).pow 2)).sub ((hS.pow 2).div_const 2)).sub
        (contDiff_const.mul hS)).sub contDiff_const
    exact hnum.div hr hr_ne
  exact contDiff_axBoxChi_uncurry.smul (contDiff_axVec5Mk hF0 hF1 hF2 hF3 hF4)

private lemma axClampedVecField_eq_zero_of_norm_ge {M : ℕ} {ρ : ℝ} {Y : AxVec5}
    (hρ : ρ ∈ Icc (-(M : ℝ)) (M : ℝ)) (hY : (41 + 6 * (M : ℝ) : ℝ) ≤ ‖Y‖) :
    axClampedVecField ρ Y = 0 := by
  by_cases hchi : axBoxChi ρ Y = 0
  · simp [axClampedVecField, hchi]
  · exfalso
    obtain ⟨h0a, h0b, h1, h2, h3, h4⟩ := axBoxChi_support_bounds hchi
    have habsρ : |ρ| ≤ (M : ℝ) := abs_le.mpr hρ
    have henv : axRUpperEnv ρ + 2 ≤ 18 + 6 * (M : ℝ) := by
      unfold axRUpperEnv
      have hsq := sqrt_one_add_sq_le ρ
      linarith
    have h0_abs : |Y 0| ≤ 40 + 6 * (M : ℝ) := by
      rw [abs_le]
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      constructor <;> linarith
    have hnorm_le : ‖Y‖ ≤ 40 + 6 * (M : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      fin_cases i
      · change |Y 0| ≤ _; linarith
      · change |Y 1| ≤ _; linarith
      · change |Y 2| ≤ _; linarith
      · change |Y 3| ≤ _; linarith
      · change |Y 4| ≤ _; linarith
    linarith

/-- Initial state `Y(0) = (3/20, 0, 5, 15, -1/2)` at `ρ = 0`. -/
def axInitVec5 : AxVec5 :=
  axVec5Mk (3 / 20) 0 5 15 (-1 / 2)

private lemma exists_ax_bounds_on_slab (M : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(M : ℝ)) (M : ℝ), ∀ Y : AxVec5, ‖axClampedVecField t Y‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Icc (-(M : ℝ)) (M : ℝ), LipschitzWith K (axClampedVecField t)) := by
  let R_M : ℝ := 42 + 6 * (M : ℝ)
  let S_M : Set (ℝ × AxVec5) := Icc (-(M : ℝ)) (M : ℝ) ×ˢ closedBall (0 : AxVec5) R_M
  have hcomp : IsCompact S_M := isCompact_Icc.prod (isCompact_closedBall (0 : AxVec5) R_M)
  have hcd1 : ContDiff ℝ 1 (Function.uncurry axClampedVecField) :=
    contDiff_axClampedVecField_uncurry.of_le (by simp)
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn hcd1.continuous.continuousOn
  let L : ℝ≥0 := ⟨max L0 0, le_max_right L0 0⟩
  have hnorm_le :
      ∀ t ∈ Icc (-(M : ℝ)) (M : ℝ), ∀ Y : AxVec5, ‖axClampedVecField t Y‖ ≤ (L : ℝ) := by
    intro t ht Y
    by_cases hY : ‖Y‖ ≤ R_M
    · have hmem : (t, Y) ∈ S_M := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
      exact (hL0 (t, Y) hmem).trans (le_max_left L0 0)
    · rw [axClampedVecField_eq_zero_of_norm_ge ht (by dsimp [R_M] at hY; linarith), norm_zero]
      exact le_max_right L0 0
  have hcontDF :
      Continuous (fun p : ℝ × AxVec5 => fderiv ℝ (Function.uncurry axClampedVecField) p) :=
    hcd1.continuous_fderiv one_ne_zero
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hcontDF.continuousOn
  let K : ℝ≥0 := ⟨max K0 0, le_max_right K0 0⟩
  have hlip : ∀ t ∈ Icc (-(M : ℝ)) (M : ℝ), LipschitzWith K (axClampedVecField t) := by
    intro t ht
    rw [← lipschitzOnWith_univ]
    apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro Y _
      have hd : DifferentiableAt ℝ (Function.uncurry axClampedVecField) (t, Y) :=
        hcd1.differentiable one_ne_zero (t, Y)
      exact hd.comp Y ((differentiableAt_const t).prodMk differentiableAt_id)
    · intro Y _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      by_cases hY : ‖Y‖ ≤ R_M
      · have hmem : (t, Y) ∈ S_M := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
        have hinr : HasFDerivAt (fun Z : AxVec5 => (t, Z))
            (ContinuousLinearMap.inr ℝ ℝ AxVec5) Y :=
          (hasFDerivAt_const t Y).prodMk (hasFDerivAt_id Y)
        have hd : DifferentiableAt ℝ (Function.uncurry axClampedVecField) (t, Y) :=
          hcd1.differentiable one_ne_zero (t, Y)
        have hfeq : fderiv ℝ (axClampedVecField t) Y =
            (fderiv ℝ (Function.uncurry axClampedVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ AxVec5) :=
          (hd.hasFDerivAt.comp Y hinr).fderiv
        rw [hfeq]
        calc ‖(fderiv ℝ (Function.uncurry axClampedVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ AxVec5)‖
            ≤ ‖fderiv ℝ (Function.uncurry axClampedVecField) (t, Y)‖ *
                ‖(ContinuousLinearMap.inr ℝ ℝ AxVec5)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (Function.uncurry axClampedVecField) (t, Y)‖ * 1 := by
              gcongr
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [Prod.norm_def]
          _ = ‖fderiv ℝ (Function.uncurry axClampedVecField) (t, Y)‖ := mul_one _
          _ ≤ K0 := hK0 (t, Y) hmem
          _ ≤ (K : ℝ) := le_max_left K0 0
      · have hopen : IsOpen {Z : AxVec5 | (41 + 6 * (M : ℝ) : ℝ) < ‖Z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hmem41 : Y ∈ {Z : AxVec5 | (41 + 6 * (M : ℝ) : ℝ) < ‖Z‖} := by
          change (41 + 6 * (M : ℝ) : ℝ) < ‖Y‖; dsimp [R_M] at hY; linarith
        have hev : axClampedVecField t =ᶠ[𝓝 Y] (fun _ => (0 : AxVec5)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hmem41) fun Z hZ =>
            axClampedVecField_eq_zero_of_norm_ge ht (le_of_lt hZ)
        have h0fd : HasFDerivAt (axClampedVecField t) (0 : AxVec5 →L[ℝ] AxVec5) Y :=
          (hasFDerivAt_const (0 : AxVec5) Y).congr_of_eventuallyEq hev
        rw [h0fd.fderiv, norm_zero]
        exact le_max_right K0 0
  exact ⟨L, K, hnorm_le, hlip⟩

lemma exists_ax_slab_solution (N : ℕ) :
    ∃ α : ℝ → AxVec5, α 0 = axInitVec5 ∧
      ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        HasDerivWithinAt α (axClampedVecField t (α t))
          (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t := by
  set M : ℕ := N + 1
  obtain ⟨L, K, hL, hK⟩ := exists_ax_bounds_on_slab M
  have h0mem : (0 : ℝ) ∈ Icc (-(M : ℝ)) (M : ℝ) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) M], Nat.cast_nonneg M⟩
  let a : ℝ≥0 := L * (M : ℝ≥0) + 1
  have hpl : IsPicardLindelof axClampedVecField ⟨0, h0mem⟩ axInitVec5 a 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ =>
        (contDiff_axClampedVecField_uncurry.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      norm_le := fun t ht x _ => hL t ht x
      mul_max_le := by
        rw [tsub_zero]
        dsimp only [a]
        push_cast
        simp only [zero_sub, neg_neg, max_self, sub_zero]
        linarith }
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hαd⟩

def axSolSlab (N : ℕ) : ℝ → AxVec5 :=
  Classical.choose (exists_ax_slab_solution N)

private lemma axSolSlab_zero (N : ℕ) : axSolSlab N 0 = axInitVec5 :=
  (Classical.choose_spec (exists_ax_slab_solution N)).1

private lemma axSolSlab_derivWithin (N : ℕ) :
    ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
      HasDerivWithinAt (axSolSlab N) (axClampedVecField t (axSolSlab N t))
        (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t :=
  (Classical.choose_spec (exists_ax_slab_solution N)).2

private lemma axSolSlab_hasDerivAt (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    HasDerivAt (axSolSlab N) (axClampedVecField t (axSolSlab N t)) t :=
  (axSolSlab_derivWithin N t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma axSolSlab_eqOn {M N : ℕ} (hMN : M ≤ N) :
    EqOn (axSolSlab M) (axSolSlab N)
      (Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)) := by
  obtain ⟨_, K, _, hK⟩ := exists_ax_bounds_on_slab (N + 1)
  have hMN1 : ((M + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hMN 1
  have hsub : Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) ⊆
      Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, hpos⟩
  apply ODE_solution_unique_of_mem_Icc
    (v := axClampedVecField) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
  · intro t ht
    exact (hK t (hsub ⟨ht.1.le, ht.2.le⟩)).lipschitzOnWith
  · exact h0
  · exact fun t ht => (axSolSlab_derivWithin M t ht).continuousWithinAt
  · intro t ht; exact axSolSlab_hasDerivAt M ht
  · intro _ _; trivial
  · exact (show ContinuousOn (axSolSlab N) _ from
      fun t ht => (axSolSlab_derivWithin N t ht).continuousWithinAt).mono hsub
  · intro t ht; exact axSolSlab_hasDerivAt N ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro _ _; trivial
  · rw [axSolSlab_zero M, axSolSlab_zero N]

/-- Global `C^∞` 5-component trajectory `axState : ℝ → AxVec5` on `ℝ`. -/
def axState (ρ : ℝ) : AxVec5 :=
  axSolSlab (Nat.ceil |ρ| + 1) ρ

private lemma axState_eq_slab_on {N : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    axState ρ = axSolSlab N ρ := by
  unfold axState
  set M : ℕ := Nat.ceil |ρ| + 1
  rcases le_total M N with hMN | hNM
  · have habs : |ρ| ≤ ((M + 1 : ℕ) : ℝ) := by
      have hc : |ρ| ≤ (Nat.ceil |ρ| : ℝ) := Nat.le_ceil |ρ|
      dsimp only [M]; push_cast; linarith
    exact axSolSlab_eqOn hMN ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · exact (axSolSlab_eqOn hNM hρ).symm

lemma axState_zero : axState 0 = axInitVec5 := by
  rw [axState_eq_slab_on (N := 0) (by norm_num), axSolSlab_zero]

lemma hasDerivAt_axState (ρ : ℝ) :
    HasDerivAt axState (axClampedVecField ρ (axState ρ)) ρ := by
  let N : ℕ := Nat.ceil |ρ| + 1
  have hN : |ρ| < ((N + 1 : ℕ) : ℝ) := by
    have hc : |ρ| ≤ (Nat.ceil |ρ| : ℝ) := Nat.le_ceil |ρ|
    dsimp only [N]; push_cast; linarith
  have hmem : ρ ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := abs_lt.mp hN
  have hev : axState =ᶠ[𝓝 ρ] axSolSlab N :=
    Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2) fun s hs =>
      axState_eq_slab_on ⟨hs.1.le, hs.2.le⟩
  rw [hev.self_of_nhds]
  exact (axSolSlab_hasDerivAt N hmem).congr_of_eventuallyEq hev

lemma contDiff_axState : ContDiff ℝ (⊤ : ℕ∞) axState := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ axState := fun t => (hasDerivAt_axState t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    have hdiff : Differentiable ℝ axState := fun t => (hasDerivAt_axState t).differentiableAt
    have hdeq : deriv axState = fun t => Function.uncurry axClampedVecField (t, axState t) :=
      funext fun t => (hasDerivAt_axState t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : WithTop ℕ∞) axState := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      exact (contDiff_axClampedVecField_uncurry.of_le (by simp)).comp (contDiff_id.prodMk ih)
    exact_mod_cast hcd

/-- The five smooth radial state functions `axR, axRp, axD, axQ0, axB : ℝ → ℝ` and `axS`. -/
def axR (ρ : ℝ) : ℝ := axState ρ 0
def axRp (ρ : ℝ) : ℝ := axState ρ 1
def axD (ρ : ℝ) : ℝ := axState ρ 2
def axQ0 (ρ : ℝ) : ℝ := axState ρ 3
def axB (ρ : ℝ) : ℝ := axState ρ 4
def axS (ρ : ℝ) : ℝ := axSCtrl ρ (axB ρ)

@[simp] lemma axR_zero : axR 0 = 3 / 20 := by
  change axState 0 0 = 3 / 20; rw [axState_zero]; rfl

lemma contDiff_axR : ContDiff ℝ (⊤ : ℕ∞) axR := contDiff_axVec5_apply contDiff_axState 0
lemma contDiff_axRp : ContDiff ℝ (⊤ : ℕ∞) axRp := contDiff_axVec5_apply contDiff_axState 1
lemma contDiff_axD : ContDiff ℝ (⊤ : ℕ∞) axD := contDiff_axVec5_apply contDiff_axState 2
lemma contDiff_axQ0 : ContDiff ℝ (⊤ : ℕ∞) axQ0 := contDiff_axVec5_apply contDiff_axState 3
lemma contDiff_axB : ContDiff ℝ (⊤ : ℕ∞) axB := contDiff_axVec5_apply contDiff_axState 4
lemma contDiff_axS : ContDiff ℝ (⊤ : ℕ∞) axS :=
  contDiff_axSCtrl_uncurry.comp (contDiff_id.prodMk contDiff_axB)

/-- Unconditional derivative bound `|(axR)'(ρ)| ≤ 5` everywhere on `ℝ` (even before unclamping). -/
private lemma abs_deriv_axR_le_five (ρ : ℝ) : |axClampedVecField ρ (axState ρ) 0| ≤ 5 := by
  by_cases hchi : axBoxChi ρ (axState ρ) = 0
  · simp [axClampedVecField, hchi]
  · obtain ⟨_, _, h1, _, _, _⟩ := axBoxChi_support_bounds hchi
    change |axBoxChi ρ (axState ρ) * axState ρ 1| ≤ 5
    rw [abs_mul, abs_of_nonneg (axBoxChi_nonneg ρ (axState ρ))]
    calc axBoxChi ρ (axState ρ) * |axState ρ 1|
        ≤ 1 * 5 := mul_le_mul (axBoxChi_le_one ρ (axState ρ)) h1 (abs_nonneg _) zero_le_one
      _ = 5 := one_mul 5

/-- Unconditional linear upper bound `axR ρ ≤ 3/20 + 5 * |ρ|` everywhere on `ℝ`, guaranteeing
`axR ρ ≤ axRUpperEnv ρ` at all times without circularity. -/
lemma axR_le_linear_unconditional (ρ : ℝ) : axR ρ ≤ 3 / 20 + 5 * |ρ| := by
  have hd : ∀ s : ℝ, HasDerivAt axR (axClampedVecField s (axState s) 0) s :=
    fun s => hasDerivAt_axVec5_apply (hasDerivAt_axState s) 0
  have hdiff : Differentiable ℝ axR := fun s => (hd s).differentiableAt
  rcases le_or_gt 0 ρ with hρ | hρ
  · have hlip := convex_Icc (0 : ℝ) ρ |>.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hdiff s) (fun s _ => by
        rw [(hd s).deriv, Real.norm_eq_abs]; exact abs_deriv_axR_le_five s)
      (left_mem_Icc.mpr hρ) (right_mem_Icc.mpr hρ)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hρ, axR_zero] at hlip
    rw [abs_of_nonneg hρ]
    linarith [(abs_le.mp hlip).2]
  · have hlip := convex_Icc ρ 0 |>.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => hdiff s) (fun s _ => by
        rw [(hd s).deriv, Real.norm_eq_abs]; exact abs_deriv_axR_le_five s)
      (left_mem_Icc.mpr hρ.le) (right_mem_Icc.mpr hρ.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, zero_sub, abs_neg, abs_of_neg hρ, axR_zero] at hlip
    rw [abs_of_neg hρ]
    linarith [(abs_le.mp hlip).1]

private lemma axR_le_axRUpperEnv (ρ : ℝ) : axR ρ ≤ axRUpperEnv ρ := by
  unfold axRUpperEnv
  have h1 := axR_le_linear_unconditional ρ
  have h2 := abs_le_sqrt_one_add_sq ρ
  linarith [abs_nonneg ρ]

/-- Pointwise unclamping lemma: whenever `(axR ρ, axRp ρ, axD ρ, axQ0 ρ, axB ρ)` lies in
`[1/10, ∞) × [-4, 4] × [-15, 15] × [-30, 30] × [-10, 10]`, `axClampedVecField` coincides with
the exact unclamped pure-vacuum right-hand side `axRawRHS`. -/
lemma hasDerivAt_axState_unclamped {ρ : ℝ}
    (hr : 1 / 10 ≤ axR ρ) (hrp : |axRp ρ| ≤ 4) (hd : |axD ρ| ≤ 15)
    (hq : |axQ0 ρ| ≤ 30) (hB : |axB ρ| ≤ 10) :
    HasDerivAt axState (axRawRHS ρ (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ) (axB ρ)) ρ := by
  have hchi : axBoxChi ρ (axState ρ) = 1 :=
    axBoxChi_eq_one ⟨hr, axR_le_axRUpperEnv ρ⟩ hrp hd hq hB
  have hcl : axClampPos (1 / 40) (axState ρ 0) = axR ρ :=
    axClampPos_eq_self (by norm_num) (by change 2 * (1 / 40 : ℝ) ≤ axR ρ; linarith)
  have hvec : axClampedVecField ρ (axState ρ) =
      axRawRHS ρ (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ) (axB ρ) := by
    unfold axClampedVecField
    rw [hchi, one_smul, hcl]
    rfl
  rw [← hvec]
  exact hasDerivAt_axState ρ

/-! ### 3. Unified tail invariant-tube theorem (`ρ ≥ 7/2` and `ρ ≤ -3`) -/

/-- Left-sided derivative contradiction helper: if `g` has derivative `g' < 0` at `t* > t₀` and
`g s ≤ g t*` for all `s ∈ [t₀, t*]`, contradiction. -/
private lemma not_hasDerivAt_neg_of_le_on_Icc {g : ℝ → ℝ} {t₀ t_star g' : ℝ}
    (hlt : t₀ < t_star) (hd : HasDerivAt g g' t_star) (hneg : g' < 0)
    (hle : ∀ s ∈ Icc t₀ t_star, g s ≤ g t_star) : False := by
  have hd_left : HasDerivWithinAt g g' (Iio t_star) t_star := hd.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd_left
  obtain ⟨δ, hδ_pos, hδ⟩ := hd_left (-g' / 2) (by linarith)
  let s : ℝ := max t₀ (t_star - δ / 2)
  have hs_lt : s < t_star := max_lt hlt (by linarith)
  have hs_ge : t₀ ≤ s := le_max_left _ _
  have hs_dist : dist s t_star < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : t_star - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hslope_dist := hδ ⟨hs_lt, hs_lt.ne⟩ hs_dist
  rw [Real.dist_eq, slope_def_field] at hslope_dist
  have hslope_nonneg : 0 ≤ (g s - g t_star) / (s - t_star) :=
    div_nonneg_of_nonpos (by linarith [hle s ⟨hs_ge, hs_lt.le⟩]) (by linarith)
  linarith [(abs_lt.mp hslope_dist).2]

/-- Left-sided derivative contradiction helper for `g' > 0` with `g t* ≤ g s` on `[t₀, t*]`. -/
private lemma not_hasDerivAt_pos_of_ge_on_Icc {g : ℝ → ℝ} {t₀ t_star g' : ℝ}
    (hlt : t₀ < t_star) (hd : HasDerivAt g g' t_star) (hpos : 0 < g')
    (hge : ∀ s ∈ Icc t₀ t_star, g t_star ≤ g s) : False :=
  not_hasDerivAt_neg_of_le_on_Icc hlt hd.neg (by linarith) fun s hs => neg_le_neg (hge s hs)

private lemma tail_poly_half_S2_sub_2b2 {b : ℝ} (_hb1 : -59 / 20 ≤ b) (hb2 : b ≤ -9 / 4) :
    8 / 5 ≤ (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ -9 / 4 - b) (by linarith : 0 ≤ -48 / 25 * b - 99 / 500)]

private lemma tail_axJ0_upper_bound {d q b : ℝ} (hb1 : -59 / 20 ≤ b) (hb2 : b ≤ -9 / 4) :
    axJ0 d q b (36 / 25 + 14 / 5 * b) ≤ 50 * d ^ 2 := by
  set st : ℝ := 36 / 25 + 14 / 5 * b
  have hden : 8 / 5 ≤ st ^ 2 / 2 - 2 * b ^ 2 := tail_poly_half_S2_sub_2b2 hb1 hb2
  have hb_sq : b ^ 2 ≤ (59 / 20 : ℝ) ^ 2 := by nlinarith
  have hb_pow4 : b ^ 4 ≤ (59 / 20 : ℝ) ^ 4 := by nlinarith
  unfold axJ0
  have hid : 2 * b ^ 2 * q * (q + d) - st ^ 2 * (q + d) ^ 2 / 2 =
      -(st ^ 2 / 2 - 2 * b ^ 2) * (q + d) ^ 2 - 2 * b ^ 2 * (q + d) * d := by ring
  rw [hid]
  have hsq : 0 ≤ (8 / 5 : ℝ) * ((q + d) + (5 / 8) * b ^ 2 * d) ^ 2 := by positivity
  have h1 : -(st ^ 2 / 2 - 2 * b ^ 2) * (q + d) ^ 2 ≤ -(8 / 5 : ℝ) * (q + d) ^ 2 := by
    nlinarith [sq_nonneg (q + d)]
  nlinarith

private lemma tail_b_upper_barrier {v : ℝ} (_hv1 : 9 / 10 ≤ v) (hv2 : v ≤ 21 / 20) :
    let b : ℝ := -9 / 4
    let st : ℝ := 36 / 25 + 14 / 5 * b
    (2 * b ^ 3 - b * st ^ 2 / 2 - 3 * b / 2) * v - b ^ 2 - st ^ 2 / 2 - 2 * st - 1 / 2 < 0 := by
  dsimp only
  linarith

private lemma tail_b_lower_barrier {v : ℝ} (hv1 : 9 / 10 ≤ v) (_hv2 : v ≤ 21 / 20) :
    let b : ℝ := -59 / 20
    let st : ℝ := 36 / 25 + 14 / 5 * b
    0 < (2 * b ^ 3 - b * st ^ 2 / 2 - 3 * b / 2) * v - b ^ 2 - st ^ 2 / 2 - 2 * st - 1 / 2 := by
  dsimp only
  linarith

private lemma tail_d4_rate_neg {b v : ℝ}
    (hb1 : -59 / 20 ≤ b) (hb2 : b ≤ -9 / 4) (_hv1 : 9 / 10 ≤ v) (hv2 : v ≤ 21 / 20) :
    (5 / 2 + (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2) * v + 3 * b ≤ -1 / 20 := by
  have hpos_coeff : 0 ≤ 5 / 2 + (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2 := by
    linarith [tail_poly_half_S2_sub_2b2 hb1 hb2]
  have hle21 : (5 / 2 + (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2) * v + 3 * b ≤
      (5 / 2 + (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2) * (21 / 20) + 3 * b := by
    nlinarith
  have hquad : (5 / 2 + (36 / 25 + 14 / 5 * b) ^ 2 / 2 - 2 * b ^ 2) * (21 / 20) + 3 * b + 1 / 20 ≤
      0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b + 59 / 20)
      (by linarith : b + 9 / 4 ≤ 0)]
  linarith

private lemma tail_q3_perturb_bound {b v : ℝ}
    (hb1 : -59 / 20 ≤ b) (hb2 : b ≤ -9 / 4) (hv1 : 9 / 10 ≤ v) (hv2 : v ≤ 21 / 20) :
    |(2 * b ^ 2 - (36 / 25 + 14 / 5 * b) ^ 2) * v - b| ≤ 60 := by
  have hb_sq : b ^ 2 ≤ (59 / 20 : ℝ) ^ 2 := by nlinarith
  have hst_abs : |36 / 25 + 14 / 5 * b| ≤ 7 := by rw [abs_le]; constructor <;> linarith
  have hst_sq : (36 / 25 + 14 / 5 * b) ^ 2 ≤ 49 := by nlinarith [sq_abs (36 / 25 + 14 / 5 * b)]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b, sq_nonneg (36 / 25 + 14 / 5 * b)]

/-- Unified positive-invariance theorem for both the outer tail (`t = ρ ≥ 7/2`) and the reflected
inner tail (`t = -ρ ≥ 3`). -/
theorem unified_tail_invariant_tube
    {t₀ r_min Q₀ M_cap : ℝ} {rt vt dt qt bt : ℝ → ℝ}
    (hr_min : 2 ≤ r_min) (hQ₀_lo : 1 ≤ Q₀) (hQ₀_hi : Q₀ ≤ 12) (hM_pos : 0 < M_cap)
    (hM_cap_lo : (9 / 10 : ℝ) ^ 2 + 1 / 200 ≤ 1 - M_cap / r_min)
    (hcont : Continuous rt ∧ Continuous vt ∧ Continuous dt ∧ Continuous qt ∧ Continuous bt)
    (hinit_r : r_min < rt t₀)
    (hinit_v : 9 / 10 < vt t₀ ∧ vt t₀ < 21 / 20)
    (hinit_b : -59 / 20 < bt t₀ ∧ bt t₀ < -9 / 4)
    (hinit_d : ((rt t₀) ^ 4 * dt t₀) ^ 2 < (1 / 1000 : ℝ) ^ 2)
    (hinit_q : ((rt t₀) ^ 3 * qt t₀) ^ 2 < Q₀ ^ 2)
    (hinit_M : 2 * axHawkingMass (rt t₀) (vt t₀) (dt t₀) (qt t₀) +
      (1 / 10000) / rt t₀ < M_cap)
    (hode : ∀ t : ℝ, t₀ ≤ t →
      1 ≤ rt t → |vt t| ≤ 3 → |dt t| ≤ 1 → |qt t| ≤ 5 → |bt t| ≤ 4 → bt t ≤ -11 / 5 →
      let st := 36 / 25 + 14 / 5 * bt t
      HasDerivAt rt (vt t) t ∧
      HasDerivAt vt ((1 - (vt t) ^ 2) / (2 * rt t) +
        (rt t / 4) * axJ0 (dt t) (qt t) (bt t) st) t ∧
      HasDerivAt dt ((dt t / rt t) *
        ((-2 * (bt t) ^ 2 + st ^ 2 / 2 - 3 / 2) * vt t + 3 * bt t)) t ∧
      HasDerivAt qt (((2 * axA0 (dt t) (qt t) (bt t) st - qt t) * vt t -
        bt t * dt t) / rt t) t ∧
      HasDerivAt bt (((2 * (bt t) ^ 3 - bt t * st ^ 2 / 2 - 3 * bt t / 2) * vt t -
        (bt t) ^ 2 - st ^ 2 / 2 - 2 * st - 1 / 2) / rt t) t) :
    ∀ t : ℝ, t₀ ≤ t →
      r_min ≤ rt t ∧
      (9 / 10 ≤ vt t ∧ vt t ≤ 21 / 20) ∧
      (-59 / 20 ≤ bt t ∧ bt t ≤ -9 / 4) ∧
      (rt t) ^ 4 * |dt t| ≤ 1 / 1000 ∧
      (rt t) ^ 3 * |qt t| ≤ Q₀ ∧
      2 * axHawkingMass (rt t) (vt t) (dt t) (qt t) ≤ M_cap := by
  obtain ⟨hcr, hcv, hcd, hcq, hcb⟩ := hcont
  let OpenTube : Set ℝ :=
    {t : ℝ | r_min < rt t ∧ 9 / 10 < vt t ∧ vt t < 21 / 20 ∧
      -59 / 20 < bt t ∧ bt t < -9 / 4 ∧
      ((rt t) ^ 4 * dt t) ^ 2 < (1 / 1000 : ℝ) ^ 2 ∧
      ((rt t) ^ 3 * qt t) ^ 2 < Q₀ ^ 2 ∧
      2 * axHawkingMass (rt t) (vt t) (dt t) (qt t) + (1 / 10000) / rt t < M_cap}
  have hM_cont : Continuous (fun t : ℝ =>
      2 * axHawkingMass (rt t) (vt t) (dt t) (qt t)) := by
    unfold axHawkingMass
    exact continuous_const.mul ((hcr.div_const 2).mul
      ((continuous_const.sub (hcv.pow 2)).add
        (((hcr.pow 2).div_const 4).mul ((hcq.add (hcd.div_const 3)).pow 2))))
  have hc6_all : Continuous (fun u : ℝ => ((rt u) ^ 4 * dt u) ^ 2) :=
    ((hcr.pow 4).mul hcd).pow 2
  have hc7_all : Continuous (fun u : ℝ => ((rt u) ^ 3 * qt u) ^ 2) :=
    ((hcr.pow 3).mul hcq).pow 2
  -- First prove `t ∈ OpenTube` for all `t ≥ t₀` by first-exit contradiction
  suffices hall : ∀ t : ℝ, t₀ ≤ t → t ∈ OpenTube by
    intro t ht
    obtain ⟨hr, hv1, hv2, hb1, hb2, hd4, hq3, hM⟩ := hall t ht
    have hr_pos : 0 < rt t := lt_of_lt_of_le (by linarith) hr.le
    have hd_abs : (rt t) ^ 4 * |dt t| ≤ 1 / 1000 := by
      have h1 : |(rt t) ^ 4 * dt t| ≤ 1 / 1000 := by
        have := sq_le_sq.mp hd4.le
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)] using this
      simpa [abs_mul, abs_of_pos (pow_pos hr_pos 4)] using h1
    have hq_abs : (rt t) ^ 3 * |qt t| ≤ Q₀ := by
      have h1 : |(rt t) ^ 3 * qt t| ≤ Q₀ := by
        have := sq_le_sq.mp hq3.le
        simpa [abs_of_pos (lt_of_lt_of_le one_pos hQ₀_lo)] using this
      simpa [abs_mul, abs_of_pos (pow_pos hr_pos 3)] using h1
    have hdiv_pos : 0 < (1 / 10000 : ℝ) / rt t := div_pos (by norm_num) hr_pos
    exact ⟨hr.le, ⟨hv1.le, hv2.le⟩, ⟨hb1.le, hb2.le⟩, hd_abs, hq_abs, by linarith⟩
  intro t_target ht_target
  by_contra hnot_target
  let Bad : Set ℝ := {t : ℝ | t₀ ≤ t ∧ t ∉ OpenTube}
  have hBad_nonempty : Bad.Nonempty := ⟨t_target, ht_target, hnot_target⟩
  have hBad_bdd : BddBelow Bad := ⟨t₀, fun t ht => ht.1⟩
  let t_star : ℝ := sInf Bad
  have ht0_le_star : t₀ ≤ t_star := le_csInf hBad_nonempty fun t ht => ht.1
  have h0_in : t₀ ∈ OpenTube :=
    ⟨hinit_r, hinit_v.1, hinit_v.2, hinit_b.1, hinit_b.2, hinit_d, hinit_q, hinit_M⟩
  -- Auxiliary neighborhood openness around any point with `rt s > 1`
  have hisOpen_near : ∀ s : ℝ, 1 < rt s → s ∈ OpenTube → ∀ᶠ u in 𝓝 s, u ∈ OpenTube := by
    intro s hrs hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    have hcont8 : ContinuousAt (fun u : ℝ =>
        2 * axHawkingMass (rt u) (vt u) (dt u) (qt u) + (1 / 10000) / rt u) s :=
      hM_cont.continuousAt.add (continuousAt_const.div hcr.continuousAt (by linarith))
    filter_upwards [hcr.continuousAt.eventually (lt_mem_nhds h1),
      hcv.continuousAt.eventually (lt_mem_nhds h2),
      hcv.continuousAt.eventually (gt_mem_nhds h3),
      hcb.continuousAt.eventually (lt_mem_nhds h4),
      hcb.continuousAt.eventually (gt_mem_nhds h5),
      hc6_all.continuousAt.eventually (gt_mem_nhds h6),
      hc7_all.continuousAt.eventually (gt_mem_nhds h7),
      hcont8.eventually (gt_mem_nhds h8)] with u u1 u2 u3 u4 u5 u6 u7 u8
    exact ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩
  -- Every `s ∈ [t₀, t_star)` belongs to `OpenTube`
  have hpre : ∀ s : ℝ, t₀ ≤ s → s < t_star → s ∈ OpenTube := by
    intro s hs0 hslt
    by_contra hsnot
    exact not_le_of_gt hslt (csInf_le hBad_bdd ⟨hs0, hsnot⟩)
  -- `t₀ < t_star` because `OpenTube` holds on a neighborhood of `t₀`
  have ht0_lt_star : t₀ < t_star := by
    refine lt_of_le_of_ne ht0_le_star fun heq => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hisOpen_near t₀ (by linarith) h0_in)
    have hlb : t₀ + δ / 2 ≤ sInf Bad := by
      refine le_csInf hBad_nonempty fun u hu => ?_
      by_contra hlt_u
      push Not at hlt_u
      have hdist : dist u t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
        linarith
      exact hu.2 (hδ hdist)
    linarith [heq]
  -- Closed-tube bounds hold on all of `[t₀, t_star]` by continuity from `[t₀, t_star)`
  have hclosed_on : ∀ s ∈ Icc t₀ t_star,
      r_min ≤ rt s ∧ 9 / 10 ≤ vt s ∧ vt s ≤ 21 / 20 ∧
      -59 / 20 ≤ bt s ∧ bt s ≤ -9 / 4 ∧
      ((rt s) ^ 4 * dt s) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 ∧
      ((rt s) ^ 3 * qt s) ^ 2 ≤ Q₀ ^ 2 ∧
      2 * axHawkingMass (rt s) (vt s) (dt s) (qt s) + (1 / 10000) / rt s ≤ M_cap := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hslt | rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpre s hs.1 hslt
      exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le⟩
    · have hcl : t_star ∈ closure (Ico t₀ t_star) := by
        rw [closure_Ico ht0_lt_star.ne]; exact right_mem_Icc.mpr ht0_lt_star.le
      have hr_star : r_min ≤ rt t_star :=
        (isClosed_le continuous_const hcr).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).1.le) hcl
      have hv1_star : 9 / 10 ≤ vt t_star :=
        (isClosed_le continuous_const hcv).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.1.le) hcl
      have hv2_star : vt t_star ≤ 21 / 20 :=
        (isClosed_le hcv continuous_const).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.2.1.le) hcl
      have hb1_star : -59 / 20 ≤ bt t_star :=
        (isClosed_le continuous_const hcb).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.2.2.1.le) hcl
      have hb2_star : bt t_star ≤ -9 / 4 :=
        (isClosed_le hcb continuous_const).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.2.2.2.1.le) hcl
      have hd4_star : ((rt t_star) ^ 4 * dt t_star) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
        (isClosed_le hc6_all continuous_const).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.2.2.2.2.1.le) hcl
      have hq3_star : ((rt t_star) ^ 3 * qt t_star) ^ 2 ≤ Q₀ ^ 2 :=
        (isClosed_le hc7_all continuous_const).closure_subset_iff.mpr
          (fun u hu => (hpre u hu.1 hu.2).2.2.2.2.2.2.1.le) hcl
      -- For the 8th inequality, `rt t_star ≥ r_min ≥ 2 > 0`, so `1 / rt` is continuous at `t_star`
      have hcont8_at : ContinuousAt (fun u : ℝ =>
          2 * axHawkingMass (rt u) (vt u) (dt u) (qt u) + (1 / 10000) / rt u) t_star :=
        hM_cont.continuousAt.add (continuousAt_const.div hcr.continuousAt (by linarith))
      have hM_star : 2 * axHawkingMass (rt t_star) (vt t_star) (dt t_star) (qt t_star) +
          (1 / 10000) / rt t_star ≤ M_cap := by
        by_contra hgt; push Not at hgt
        have hev := hcont8_at.eventually (lt_mem_nhds hgt)
        rw [mem_closure_iff_nhds] at hcl
        obtain ⟨u, hu_nhds, hu_Ico⟩ := hcl _ hev
        exact not_le_of_gt hu_nhds (hpre u hu_Ico.1 hu_Ico.2).2.2.2.2.2.2.2.le
      exact ⟨hr_star, hv1_star, hv2_star, hb1_star, hb2_star, hd4_star, hq3_star, hM_star⟩
  -- `t_star ∉ OpenTube` (otherwise `hisOpen_near` would push `sInf Bad` past `t_star`)
  have hstar_not_in : t_star ∉ OpenTube := by
    intro hin
    have hr_gt1 : 1 < rt t_star := by linarith [(hclosed_on t_star ⟨ht0_lt_star.le, le_rfl⟩).1]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hisOpen_near t_star hr_gt1 hin)
    obtain ⟨u, hu_Bad, hu_lt⟩ := Real.lt_sInf_add_pos hBad_nonempty (half_pos hδ_pos)
    have hu_ge : t_star ≤ u := csInf_le hBad_bdd hu_Bad
    have hdist : dist u t_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    exact hu_Bad.2 (hδ hdist)
  -- Exact ODE derivatives hold at every `s ∈ [t₀, t_star]`!
  have hode_on : ∀ s ∈ Icc t₀ t_star,
      let st := 36 / 25 + 14 / 5 * bt s
      HasDerivAt rt (vt s) s ∧
      HasDerivAt vt ((1 - (vt s) ^ 2) / (2 * rt s) +
        (rt s / 4) * axJ0 (dt s) (qt s) (bt s) st) s ∧
      HasDerivAt dt ((dt s / rt s) *
        ((-2 * (bt s) ^ 2 + st ^ 2 / 2 - 3 / 2) * vt s + 3 * bt s)) s ∧
      HasDerivAt qt (((2 * axA0 (dt s) (qt s) (bt s) st - qt s) * vt s -
        bt s * dt s) / rt s) s ∧
      HasDerivAt bt (((2 * (bt s) ^ 3 - bt s * st ^ 2 / 2 - 3 * bt s / 2) * vt s -
        (bt s) ^ 2 - st ^ 2 / 2 - 2 * st - 1 / 2) / rt s) s := by
    intro s hs
    obtain ⟨hrs, hvs1, hvs2, hbs1, hbs2, hds4, hqs3, _⟩ := hclosed_on s hs
    have hrs_pos : 0 < rt s := by linarith
    have hd_abs1 : |dt s| ≤ 1 := by
      have h1 : |(rt s) ^ 4 * dt s| ≤ 1 / 1000 := by
        have := sq_le_sq.mp hds4; simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)] using this
      rw [abs_mul, abs_of_pos (pow_pos hrs_pos 4)] at h1
      have hr4 : (16 : ℝ) ≤ (rt s) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (rt s) ^ 4 := pow_le_pow_left₀ zero_le_two (hr_min.trans hrs) 4
      have hnn : 0 ≤ |dt s| := abs_nonneg (dt s)
      nlinarith only [h1, hr4, hnn]
    have hq_abs5 : |qt s| ≤ 5 := by
      have h1 : |(rt s) ^ 3 * qt s| ≤ Q₀ := by
        have := sq_le_sq.mp hqs3
        simpa [abs_of_pos (lt_of_lt_of_le one_pos hQ₀_lo)] using this
      rw [abs_mul, abs_of_pos (pow_pos hrs_pos 3)] at h1
      have hr3 : (8 : ℝ) ≤ (rt s) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (rt s) ^ 3 := pow_le_pow_left₀ zero_le_two (hr_min.trans hrs) 3
      have hnn : 0 ≤ |qt s| := abs_nonneg (qt s)
      nlinarith only [h1, hr3, hnn, hQ₀_hi]
    exact hode s hs.1 (by linarith only [hr_min, hrs])
      (by rw [abs_le]; constructor <;> linarith only [hvs1, hvs2])
      hd_abs1 hq_abs5 (by rw [abs_le]; constructor <;> linarith only [hbs1, hbs2])
      (by linarith only [hbs2])
  -- Now verify that ALL 8 strict inequalities of `OpenTube` hold at `t_star`, contradicting `hstar_not_in`!
  obtain ⟨hr_st, hv1_st, hv2_st, hb1_st, hb2_st, hd4_st, hq3_st, hM_st⟩ :=
    hclosed_on t_star ⟨ht0_lt_star.le, le_rfl⟩
  have hr_st_pos : 0 < rt t_star := by linarith only [hr_min, hr_st]
  -- (1) `r_min < rt t_star` because `rt' = vt ≥ 0` on `[t₀, t_star]` so `rt t_star ≥ rt t₀ > r_min`
  have h_strict_r : r_min < rt t_star := by
    have hmono : MonotoneOn rt (Icc t₀ t_star) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t_star) hcr.continuousOn
      · intro s hs; exact (hode_on s (interior_subset hs)).1.differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Icc t₀ t_star := interior_subset hs
        rw [(hode_on s hs').1.deriv]
        linarith only [(hclosed_on s hs').2.1]
    exact lt_of_lt_of_le hinit_r (hmono ⟨le_rfl, ht0_lt_star.le⟩ ⟨ht0_lt_star.le, le_rfl⟩ ht0_lt_star.le)
  -- (2) `2 * axHawkingMass + (1/10000)/rt` is antitone on `[t₀, t_star]`, hence `< M_cap` at `t_star`
  have h_strict_M :
      2 * axHawkingMass (rt t_star) (vt t_star) (dt t_star) (qt t_star) +
        (1 / 10000) / rt t_star < M_cap := by
    let ΦM : ℝ → ℝ := fun s =>
      2 * axHawkingMass (rt s) (vt s) (dt s) (qt s) + (1 / 10000) / rt s
    have hΦ_deriv : ∀ s ∈ Icc t₀ t_star, ∃ dΦ : ℝ, HasDerivAt ΦM dΦ s ∧ dΦ ≤ 0 := by
      intro s hs
      obtain ⟨hdr, hdv, hdd, hdq, _⟩ := hode_on s hs
      obtain ⟨hrs, hvs1, hvs2, hbs1, hbs2, hds4, _, _⟩ := hclosed_on s hs
      have hrs_pos : 0 < rt s := by linarith only [hr_min, hrs]
      set st : ℝ := 36 / 25 + 14 / 5 * bt s
      have hdM2 : HasDerivAt (fun u => 2 * axHawkingMass (rt u) (vt u) (dt u) (qt u))
          ((2 * (bt s) ^ 2 + st ^ 2) * (dt s) ^ 2 * (rt s) ^ 2 * vt s / 9) s := by
        unfold axHawkingMass
        have h2 : HasDerivAt (fun u => 1 - (vt u) ^ 2)
            (-2 * vt s * ((1 - (vt s) ^ 2) / (2 * rt s) +
              (rt s / 4) * axJ0 (dt s) (qt s) (bt s) st)) s := by
          convert (hasDerivAt_const s (1 : ℝ)).sub (hdv.pow 2) using 1; ring
        have h3 : HasDerivAt (fun u => (rt u) ^ 2 / 4) (rt s * vt s / 2) s := by
          convert (hdr.pow 2).div_const 4 using 1; ring
        have h4 : HasDerivAt (fun u => (qt u + dt u / 3) ^ 2)
            (2 * (qt s + dt s / 3) *
              ((((2 * axA0 (dt s) (qt s) (bt s) st - qt s) * vt s - bt s * dt s) / rt s) +
               ((dt s / rt s) * ((-2 * (bt s) ^ 2 + st ^ 2 / 2 - 3 / 2) * vt s + 3 * bt s)) / 3)) s := by
          have hsum : HasDerivAt (fun u => qt u + dt u / 3)
              ((((2 * axA0 (dt s) (qt s) (bt s) st - qt s) * vt s - bt s * dt s) / rt s) +
               ((dt s / rt s) * ((-2 * (bt s) ^ 2 + st ^ 2 / 2 - 3 / 2) * vt s + 3 * bt s)) / 3) s :=
            hdq.add (hdd.div_const 3)
          convert hsum.pow 2 using 1; ring
        have h34 : HasDerivAt (fun u => (rt u) ^ 2 / 4 * (qt u + dt u / 3) ^ 2) _ s := h3.mul h4
        have h234 : HasDerivAt (fun u => 1 - (vt u) ^ 2 + (rt u) ^ 2 / 4 * (qt u + dt u / 3) ^ 2) _ s :=
          h2.add h34
        have hrew : (fun u => 2 * (rt u / 2 * (1 - (vt u) ^ 2 + (rt u) ^ 2 / 4 * (qt u + dt u / 3) ^ 2))) =
            (fun u => rt u * (1 - (vt u) ^ 2 + (rt u) ^ 2 / 4 * (qt u + dt u / 3) ^ 2)) := by
          ext u; ring
        rw [hrew]
        have hprod : HasDerivAt (fun u => rt u * (1 - (vt u) ^ 2 + (rt u) ^ 2 / 4 * (qt u + dt u / 3) ^ 2)) _ s :=
          hdr.mul h234
        convert hprod using 1
        unfold axJ0 axA0 axA2
        field_simp [hrs_pos.ne']
        ring
      have hd_inv : HasDerivAt (fun u => (1 / 10000 : ℝ) / rt u)
          (-(1 / 10000 : ℝ) * vt s / (rt s) ^ 2) s := by
        have hinv1 : HasDerivAt (fun u => (rt u)⁻¹) (-(vt s) / (rt s) ^ 2) s := hdr.inv hrs_pos.ne'
        have hinv2 : HasDerivAt (fun u => (1 / 10000 : ℝ) * (rt u)⁻¹)
            ((1 / 10000 : ℝ) * (-(vt s) / (rt s) ^ 2)) s := hinv1.const_mul (1 / 10000 : ℝ)
        have hfn : (fun u => (1 / 10000 : ℝ) / rt u) = (fun u => (1 / 10000 : ℝ) * (rt u)⁻¹) := by
          ext u; ring
        rw [hfn]
        convert hinv2 using 1
        ring
      refine ⟨(2 * (bt s) ^ 2 + st ^ 2) * (dt s) ^ 2 * (rt s) ^ 2 * vt s / 9 +
        (-(1 / 10000 : ℝ) * vt s / (rt s) ^ 2), hdM2.add hd_inv, ?_⟩
      have h2b_st : 2 * (bt s) ^ 2 + st ^ 2 ≤ 90 := by
        have hst_b : -7 ≤ st ∧ st ≤ 0 := by dsimp [st]; constructor <;> linarith only [hbs1, hbs2]
        nlinarith only [hbs1, hbs2, hst_b.1, hst_b.2]
      have hr8 : (rt s) ^ 8 * (dt s) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        calc (rt s) ^ 8 * (dt s) ^ 2 = ((rt s) ^ 4 * dt s) ^ 2 := by ring
          _ ≤ (1 / 1000 : ℝ) ^ 2 := hds4
      have hr4_ge : (16 : ℝ) ≤ (rt s) ^ 4 := by
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (rt s) ^ 4 := pow_le_pow_left₀ zero_le_two (hr_min.trans hrs) 4
      have hd2_r4 : (dt s) ^ 2 * (rt s) ^ 4 ≤ (1 / 1000 : ℝ) ^ 2 / 16 := by
        have h16 : 16 * ((dt s) ^ 2 * (rt s) ^ 4) ≤ (rt s) ^ 8 * (dt s) ^ 2 := by
          have hnn : 0 ≤ (dt s) ^ 2 * (rt s) ^ 4 := by positivity
          have : (rt s) ^ 8 * (dt s) ^ 2 = (rt s) ^ 4 * ((dt s) ^ 2 * (rt s) ^ 4) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right hr4_ge hnn
        linarith only [h16, hr8]
      have hnum_le : (2 * (bt s) ^ 2 + st ^ 2) * ((dt s) ^ 2 * (rt s) ^ 4) * vt s / 9 ≤
          (1 / 10000 : ℝ) * vt s := by
        have hnn_d : 0 ≤ (dt s) ^ 2 * (rt s) ^ 4 := by positivity
        have hprod1 : (2 * (bt s) ^ 2 + st ^ 2) * ((dt s) ^ 2 * (rt s) ^ 4) ≤
            90 * ((1 / 1000 : ℝ) ^ 2 / 16) :=
          mul_le_mul h2b_st hd2_r4 hnn_d (by norm_num)
        have hcoef : (2 * (bt s) ^ 2 + st ^ 2) * ((dt s) ^ 2 * (rt s) ^ 4) / 9 ≤ 1 / 10000 := by
          linarith only [hprod1]
        have hv_nn : 0 ≤ vt s := by linarith only [hvs1]
        have hmul_v := mul_le_mul_of_nonneg_right hcoef hv_nn
        linarith only [hmul_v]
      have hdiv_r2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg (rt s))
      have heq_lhs : (2 * (bt s) ^ 2 + st ^ 2) * ((dt s) ^ 2 * (rt s) ^ 4) * vt s / 9 / (rt s) ^ 2 =
          (2 * (bt s) ^ 2 + st ^ 2) * (dt s) ^ 2 * (rt s) ^ 2 * vt s / 9 := by
        field_simp [hrs_pos.ne']
      have heq_rhs : -(1 / 10000 : ℝ) * vt s / (rt s) ^ 2 =
          -((1 / 10000 : ℝ) * vt s / (rt s) ^ 2) := by ring
      linarith only [hdiv_r2, heq_lhs, heq_rhs]
    have hΦ_cont : ContinuousOn ΦM (Icc t₀ t_star) := fun s hs =>
      (hΦ_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
    have hanti : AntitoneOn ΦM (Icc t₀ t_star) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t_star) hΦ_cont
      · intro s hs
        exact (hΦ_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro s hs
        obtain ⟨dΦ, hdΦ, hle0⟩ := hΦ_deriv s (interior_subset hs)
        rw [hdΦ.deriv]; exact hle0
    exact lt_of_le_of_lt
      (hanti ⟨le_rfl, ht0_lt_star.le⟩ ⟨ht0_lt_star.le, le_rfl⟩ ht0_lt_star.le) hinit_M
  -- (3) `9 / 10 < vt t_star` from `h_strict_M` and `hM_cap_lo`
  have h_strict_v1 : 9 / 10 < vt t_star := by
    have hdiv_pos : 0 < (1 / 10000 : ℝ) / rt t_star := div_pos (by norm_num) hr_st_pos
    have hM2_lt : 2 * axHawkingMass (rt t_star) (vt t_star) (dt t_star) (qt t_star) < M_cap := by
      linarith only [h_strict_M, hdiv_pos]
    unfold axHawkingMass at hM2_lt
    have hnn_q : 0 ≤ (rt t_star) ^ 2 / 4 * (qt t_star + dt t_star / 3) ^ 2 := by positivity
    have h1 : rt t_star * (1 - (vt t_star) ^ 2) < M_cap := by
      nlinarith only [hM2_lt, hnn_q, hr_st_pos]
    have h2 : 1 - (vt t_star) ^ 2 < M_cap / rt t_star :=
      (lt_div_iff₀ hr_st_pos).mpr (by linarith only [h1])
    have h3 : M_cap / rt t_star ≤ M_cap / r_min :=
      div_le_div_of_nonneg_left hM_pos.le (by linarith only [hr_min]) hr_st
    have hv_sq : (9 / 10 : ℝ) ^ 2 < (vt t_star) ^ 2 := by linarith only [h2, h3, hM_cap_lo]
    nlinarith only [hv_sq, hv1_st]
  -- (4) `vt t_star < 21 / 20`
  have h_strict_v2 : vt t_star < 21 / 20 := by
    refine lt_of_le_of_ne hv2_st fun heq => ?_
    obtain ⟨_, hdv, _, _, _⟩ := hode_on t_star ⟨ht0_lt_star.le, le_rfl⟩
    have hJ0 := tail_axJ0_upper_bound (d := dt t_star) (q := qt t_star) hb1_st hb2_st
    have hr8 : (rt t_star) ^ 8 * (dt t_star) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      calc (rt t_star) ^ 8 * (dt t_star) ^ 2 = ((rt t_star) ^ 4 * dt t_star) ^ 2 := by ring
        _ ≤ (1 / 1000 : ℝ) ^ 2 := hd4_st
    have hr6_ge : (64 : ℝ) ≤ (rt t_star) ^ 6 := by
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ (rt t_star) ^ 6 := pow_le_pow_left₀ zero_le_two (hr_min.trans hr_st) 6
    have hd2_r2 : (rt t_star) ^ 2 * (dt t_star) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 / 64 := by
      have h64 : 64 * ((rt t_star) ^ 2 * (dt t_star) ^ 2) ≤ (rt t_star) ^ 8 * (dt t_star) ^ 2 := by
        have hnn : 0 ≤ (rt t_star) ^ 2 * (dt t_star) ^ 2 := by positivity
        have : (rt t_star) ^ 8 * (dt t_star) ^ 2 = (rt t_star) ^ 6 * ((rt t_star) ^ 2 * (dt t_star) ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hr6_ge hnn
      linarith only [h64, hr8]
    have hneg : (1 - (vt t_star) ^ 2) / (2 * rt t_star) +
        (rt t_star / 4) * axJ0 (dt t_star) (qt t_star) (bt t_star)
          (36 / 25 + 14 / 5 * bt t_star) < 0 := by
      rw [heq]
      have hterm2 : (rt t_star / 4) *
          axJ0 (dt t_star) (qt t_star) (bt t_star) (36 / 25 + 14 / 5 * bt t_star) ≤
          ((25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2)) / rt t_star := by
        have hmul : (rt t_star / 4) *
            axJ0 (dt t_star) (qt t_star) (bt t_star) (36 / 25 + 14 / 5 * bt t_star) ≤
            (rt t_star / 4) * (50 * (dt t_star) ^ 2) :=
          mul_le_mul_of_nonneg_left hJ0 (by positivity)
        have heq_r : (rt t_star / 4) * (50 * (dt t_star) ^ 2) =
            ((25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2)) / rt t_star := by
          field_simp [hr_st_pos.ne']; ring
        linarith only [hmul, heq_r]
      have hnum_neg : (1 - (21 / 20 : ℝ) ^ 2) / 2 +
          (25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2) < 0 := by linarith only [hd2_r2]
      have hdiv_neg : ((1 - (21 / 20 : ℝ) ^ 2) / 2 +
          (25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2)) / rt t_star < 0 :=
        div_neg_of_neg_of_pos hnum_neg hr_st_pos
      have hsplit : (1 - (21 / 20 : ℝ) ^ 2) / (2 * rt t_star) +
          ((25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2)) / rt t_star =
          ((1 - (21 / 20 : ℝ) ^ 2) / 2 +
            (25 : ℝ) / 2 * ((rt t_star) ^ 2 * (dt t_star) ^ 2)) / rt t_star := by
        field_simp [hr_st_pos.ne']
      linarith only [hterm2, hdiv_neg, hsplit]
    exact not_hasDerivAt_neg_of_le_on_Icc ht0_lt_star hdv hneg fun s hs =>
      heq ▸ (hclosed_on s hs).2.2.1
  -- (5) `-59 / 20 < bt t_star` and `bt t_star < -9 / 4`
  have h_strict_b1 : -59 / 20 < bt t_star := by
    refine lt_of_le_of_ne hb1_st fun heq => ?_
    obtain ⟨_, _, _, _, hdb⟩ := hode_on t_star ⟨ht0_lt_star.le, le_rfl⟩
    have hnum := tail_b_lower_barrier hv1_st hv2_st
    have hpos : 0 < (((2 * (bt t_star) ^ 3 - bt t_star * (36 / 25 + 14 / 5 * bt t_star) ^ 2 / 2 -
        3 * bt t_star / 2) * vt t_star - (bt t_star) ^ 2 -
        (36 / 25 + 14 / 5 * bt t_star) ^ 2 / 2 - 2 * (36 / 25 + 14 / 5 * bt t_star) - 1 / 2) /
        rt t_star) := by
      rw [← heq]
      exact div_pos hnum hr_st_pos
    exact not_hasDerivAt_pos_of_ge_on_Icc ht0_lt_star hdb hpos fun s hs =>
      heq ▸ (hclosed_on s hs).2.2.2.1
  have h_strict_b2 : bt t_star < -9 / 4 := by
    refine lt_of_le_of_ne hb2_st fun heq => ?_
    obtain ⟨_, _, _, _, hdb⟩ := hode_on t_star ⟨ht0_lt_star.le, le_rfl⟩
    have hnum := tail_b_upper_barrier hv1_st hv2_st
    have hneg : (((2 * (bt t_star) ^ 3 - bt t_star * (36 / 25 + 14 / 5 * bt t_star) ^ 2 / 2 -
        3 * bt t_star / 2) * vt t_star - (bt t_star) ^ 2 -
        (36 / 25 + 14 / 5 * bt t_star) ^ 2 / 2 - 2 * (36 / 25 + 14 / 5 * bt t_star) - 1 / 2) /
        rt t_star) < 0 := by
      rw [heq]
      exact div_neg_of_neg_of_pos hnum hr_st_pos
    exact not_hasDerivAt_neg_of_le_on_Icc ht0_lt_star hdb hneg fun s hs =>
      heq ▸ (hclosed_on s hs).2.2.2.2.1
  -- (6) `((rt t_star)^4 * dt t_star)^2 < (1 / 1000)^2`
  have h_strict_d4 : ((rt t_star) ^ 4 * dt t_star) ^ 2 < (1 / 1000 : ℝ) ^ 2 := by
    refine lt_of_le_of_ne hd4_st fun heq => ?_
    obtain ⟨hdr, _, hdd, _, _⟩ := hode_on t_star ⟨ht0_lt_star.le, le_rfl⟩
    set st : ℝ := 36 / 25 + 14 / 5 * bt t_star
    have hdD4 : HasDerivAt (fun u => ((rt u) ^ 4 * dt u) ^ 2)
        (2 * ((rt t_star) ^ 4 * dt t_star) ^ 2 / rt t_star *
          ((5 / 2 + st ^ 2 / 2 - 2 * (bt t_star) ^ 2) * vt t_star + 3 * bt t_star)) t_star := by
      have hp1 : HasDerivAt (fun u => (rt u) ^ 4) (4 * (rt t_star) ^ 3 * vt t_star) t_star := by
        convert hdr.pow 4 using 1
      have hp2 : HasDerivAt (fun u => (rt u) ^ 4 * dt u) _ t_star := hp1.mul hdd
      have hp3 : HasDerivAt (fun u => ((rt u) ^ 4 * dt u) ^ 2) _ t_star := hp2.pow 2
      convert hp3 using 1
      field_simp [hr_st_pos.ne']
      norm_num; ring
    have hrate := tail_d4_rate_neg hb1_st hb2_st hv1_st hv2_st
    have hcoef_pos : 0 < 2 * ((rt t_star) ^ 4 * dt t_star) ^ 2 / rt t_star := by
      rw [heq]; positivity
    have hneg : 2 * ((rt t_star) ^ 4 * dt t_star) ^ 2 / rt t_star *
        ((5 / 2 + st ^ 2 / 2 - 2 * (bt t_star) ^ 2) * vt t_star + 3 * bt t_star) < 0 :=
      mul_neg_of_pos_of_neg hcoef_pos (by dsimp [st]; linarith only [hrate])
    exact not_hasDerivAt_neg_of_le_on_Icc ht0_lt_star hdD4 hneg fun s hs =>
      heq.symm ▸ (hclosed_on s hs).2.2.2.2.2.1
  -- (7) `((rt t_star)^3 * qt t_star)^2 < Q₀^2`
  have h_strict_q3 : ((rt t_star) ^ 3 * qt t_star) ^ 2 < Q₀ ^ 2 := by
    refine lt_of_le_of_ne hq3_st fun heq => ?_
    obtain ⟨hdr, _, _, hdq, _⟩ := hode_on t_star ⟨ht0_lt_star.le, le_rfl⟩
    set st : ℝ := 36 / 25 + 14 / 5 * bt t_star
    set Q3_st : ℝ := (rt t_star) ^ 3 * qt t_star
    set D4_st : ℝ := (rt t_star) ^ 4 * dt t_star
    have hdQ3_sq : HasDerivAt (fun u => ((rt u) ^ 3 * qt u) ^ 2)
        ((2 / rt t_star) *
          (((4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 * vt t_star) * Q3_st ^ 2 +
           ((2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star) * Q3_st *
             (D4_st / rt t_star))) t_star := by
      have hp1 : HasDerivAt (fun u => (rt u) ^ 3) (3 * (rt t_star) ^ 2 * vt t_star) t_star := by
        convert hdr.pow 3 using 1
      have hp2 : HasDerivAt (fun u => (rt u) ^ 3 * qt u) _ t_star := hp1.mul hdq
      have hp3 : HasDerivAt (fun u => ((rt u) ^ 3 * qt u) ^ 2) _ t_star := hp2.pow 2
      convert hp3 using 1
      dsimp only [Q3_st, D4_st]
      unfold axA0 axA2
      field_simp [hr_st_pos.ne']
      norm_num; ring
    have hc_q : (4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 * vt t_star ≤ -9 / 100 := by
      have h1 := tail_poly_half_S2_sub_2b2 hb1_st hb2_st
      have h2 : (4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 ≤ -1 / 10 := by
        dsimp [st]; linarith only [h1]
      nlinarith only [h2, hv1_st]
    have hQ3_abs : |Q3_st| = Q₀ := by
      have := congr_arg Real.sqrt heq
      simpa [Real.sqrt_sq_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos hQ₀_lo)] using this
    have hD4_abs : |D4_st| ≤ 1 / 1000 := by
      have := sq_le_sq.mp hd4_st
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)] using this
    have hpert : |((2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star) * Q3_st *
        (D4_st / rt t_star)| ≤ (3 / 100) * Q₀ := by
      rw [abs_mul, abs_mul, hQ3_abs, abs_div, abs_of_pos hr_st_pos]
      have hp1 : |(2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star| ≤ 60 :=
        tail_q3_perturb_bound hb1_st hb2_st hv1_st hv2_st
      have hp2 : |D4_st| / rt t_star ≤ (1 / 1000 : ℝ) / 2 :=
        div_le_div₀ (by norm_num) hD4_abs (by norm_num) (by linarith only [hr_min, hr_st])
      have hQ_pos : 0 < Q₀ := lt_of_lt_of_le one_pos hQ₀_lo
      have hmul12 : |(2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star| *
          (|D4_st| / rt t_star) ≤ 60 * ((1 / 1000 : ℝ) / 2) :=
        mul_le_mul hp1 hp2 (by positivity) (by norm_num)
      have hmulQ := mul_le_mul_of_nonneg_right hmul12 hQ_pos.le
      linarith only [hmulQ]
    have hinner_neg :
        ((4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 * vt t_star) * Q3_st ^ 2 +
          ((2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star) * Q3_st *
            (D4_st / rt t_star) < 0 := by
      have hmain : ((4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 * vt t_star) * Q3_st ^ 2 ≤
          (-9 / 100) * Q₀ ^ 2 := by
        rw [heq]; nlinarith only [hc_q, hQ₀_lo]
      have hQ2_ge : Q₀ ≤ Q₀ ^ 2 := by nlinarith only [hQ₀_lo]
      linarith only [hmain, hQ2_ge, (abs_le.mp hpert).2, hQ₀_lo]
    have hneg : (2 / rt t_star) *
        (((4 * (bt t_star) ^ 2 - st ^ 2 + 3) / 2 * vt t_star) * Q3_st ^ 2 +
         ((2 * (bt t_star) ^ 2 - st ^ 2) * vt t_star - bt t_star) * Q3_st *
           (D4_st / rt t_star)) < 0 :=
      mul_neg_of_pos_of_neg (div_pos two_pos hr_st_pos) hinner_neg
    exact not_hasDerivAt_neg_of_le_on_Icc ht0_lt_star hdQ3_sq hneg fun s hs =>
      heq.symm ▸ (hclosed_on s hs).2.2.2.2.2.2.1
  exact hstar_not_in
    ⟨h_strict_r, h_strict_v1, h_strict_v2, h_strict_b1, h_strict_b2, h_strict_d4,
      h_strict_q3, h_strict_M⟩

/-! ### 4. Core certificate interface `AxisymmetricCoreBounds` and global unclamped ODE solution -/

/-- Rational bounds on the compact core `ρ ∈ [-3, 7/2]` checked by the independent interval
verifier in `certificates/vacuum-apparent-horizon-penrose`. Here `outer_v` uses `axRp (7 / 2) < 1` (`< 21 / 20`),
which simultaneously provides tail entry and strict positivity `0 < axHawkingMass` at `ρ = 7 / 2`. -/
structure AxisymmetricCoreBounds : Prop where
  core_box : ∀ ρ ∈ Icc (-3 : ℝ) (7 / 2),
    7 / 50 ≤ axR ρ ∧ |axRp ρ| ≤ 4 ∧ |axD ρ| ≤ 15 ∧ |axQ0 ρ| ≤ 30 ∧ |axB ρ| ≤ 10
  outer_r : 9 / 2 < axR (7 / 2)
  outer_v : 9 / 10 < axRp (7 / 2) ∧ axRp (7 / 2) < 1
  outer_b : -59 / 20 < axB (7 / 2) ∧ axB (7 / 2) < -9 / 4
  outer_d : ((axR (7 / 2)) ^ 4 * axD (7 / 2)) ^ 2 < (1 / 1000 : ℝ) ^ 2
  outer_q : ((axR (7 / 2)) ^ 3 * axQ0 (7 / 2)) ^ 2 < (11 : ℝ) ^ 2
  outer_M : 2 * axHawkingMass (axR (7 / 2)) (axRp (7 / 2)) (axD (7 / 2)) (axQ0 (7 / 2)) +
    (1 / 10000) / axR (7 / 2) < 38551 / 100000
  inner_r : 23 / 10 < axR (-3)
  inner_v : 9 / 10 < -axRp (-3) ∧ -axRp (-3) < 1
  inner_b : -59 / 20 < -axB (-3) ∧ -axB (-3) < -9 / 4
  inner_d : ((axR (-3)) ^ 4 * axD (-3)) ^ 2 < (1 / 1000 : ℝ) ^ 2
  inner_q : ((axR (-3)) ^ 3 * axQ0 (-3)) ^ 2 < (1 : ℝ) ^ 2
  inner_M : 2 * axHawkingMass (axR (-3)) (axRp (-3)) (axD (-3)) (axQ0 (-3)) +
    (1 / 10000) / axR (-3) < 2 / 5
  round_sphere_core : ∀ ρ ∈ Icc (-2 / 5 : ℝ) (7 / 2),
    1 / 50 ≤ 2 * axRp ρ / axR ρ + axQ0 ρ + min 0 (axD ρ)
  horizon_band_r : ∀ ρ ∈ Icc (-40962 / 100000 : ℝ) (-4082 / 10000), 39655 / 100000 ≤ axR ρ

/-- Pointwise component projection of `hasDerivAt_axState_unclamped`. -/
private lemma hasDerivAt_axComponents_unclamped {ρ : ℝ}
    (hr : 1 / 10 ≤ axR ρ) (hrp : |axRp ρ| ≤ 4) (hd : |axD ρ| ≤ 15)
    (hq : |axQ0 ρ| ≤ 30) (hB : |axB ρ| ≤ 10) :
    HasDerivAt axR (axRp ρ) ρ ∧
    HasDerivAt axRp
      ((1 - (axRp ρ) ^ 2) / (2 * axR ρ) +
        (axR ρ / 4) * axJ0 (axD ρ) (axQ0 ρ) (axB ρ) (axS ρ)) ρ ∧
    HasDerivAt axD
      ((axD ρ / axR ρ) *
        ((-2 * (axB ρ) ^ 2 + (axS ρ) ^ 2 / 2 - 3 / 2) * axRp ρ + 3 * axB ρ)) ρ ∧
    HasDerivAt axQ0
      (((2 * axA0 (axD ρ) (axQ0 ρ) (axB ρ) (axS ρ) - axQ0 ρ) * axRp ρ -
        axB ρ * axD ρ) / axR ρ) ρ ∧
    HasDerivAt axB
      (((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) / axR ρ) ρ := by
  have hst := hasDerivAt_axState_unclamped hr hrp hd hq hB
  exact ⟨hasDerivAt_axVec5_apply hst 0, hasDerivAt_axVec5_apply hst 1,
    hasDerivAt_axVec5_apply hst 2, hasDerivAt_axVec5_apply hst 3,
    hasDerivAt_axVec5_apply hst 4⟩

/-- Outer tail invariant-tube bounds on `ρ ≥ 7 / 2` deduced from `AxisymmetricCoreBounds`. -/
lemma ax_outer_tail_bounds (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : 7 / 2 ≤ ρ) :
    9 / 2 ≤ axR ρ ∧
    (9 / 10 ≤ axRp ρ ∧ axRp ρ ≤ 21 / 20) ∧
    (-59 / 20 ≤ axB ρ ∧ axB ρ ≤ -9 / 4) ∧
    (axR ρ) ^ 4 * |axD ρ| ≤ 1 / 1000 ∧
    (axR ρ) ^ 3 * |axQ0 ρ| ≤ 11 ∧
    2 * axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ) ≤ 38551 / 100000 := by
  refine unified_tail_invariant_tube (t₀ := 7 / 2) (r_min := 9 / 2) (Q₀ := 11) (M_cap := 38551 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨contDiff_axR.continuous, contDiff_axRp.continuous, contDiff_axD.continuous,
      contDiff_axQ0.continuous, contDiff_axB.continuous⟩
    hcore.outer_r ⟨hcore.outer_v.1, hcore.outer_v.2.trans (by norm_num)⟩
    hcore.outer_b hcore.outer_d hcore.outer_q hcore.outer_M ?_ ρ hρ
  intro t ht hr hv hd hq hb hble
  have hcomp := hasDerivAt_axComponents_unclamped
    (by linarith : (1 / 10 : ℝ) ≤ axR t)
    (hv.trans (by norm_num)) (hd.trans (by norm_num))
    (hq.trans (by norm_num)) (hb.trans (by norm_num))
  have hS_eq : axS t = 36 / 25 + 14 / 5 * axB t :=
    axSCtrl_eq_outer_tail (by linarith) hble
  dsimp only
  rw [← hS_eq]
  exact hcomp

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun u => f (-u)) (-f') t := by
  have hc : HasDerivAt (fun u => f (-u)) (f' * (-1)) t := hf.comp t (hasDerivAt_neg t)
  exact hc.congr_deriv (by ring)

/-- Inner tail invariant-tube bounds on `ρ ≤ -3` deduced from `AxisymmetricCoreBounds` via the
exact reflection symmetry `(ρ, r, rp, d, q0, B, S) ↦ (-ρ, r, -rp, -d, -q0, -B, S)`. -/
lemma ax_inner_tail_bounds (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : ρ ≤ -3) :
    23 / 10 ≤ axR ρ ∧
    (9 / 10 ≤ -axRp ρ ∧ -axRp ρ ≤ 21 / 20) ∧
    (-59 / 20 ≤ -axB ρ ∧ -axB ρ ≤ -9 / 4) ∧
    (axR ρ) ^ 4 * |axD ρ| ≤ 1 / 1000 ∧
    (axR ρ) ^ 3 * |axQ0 ρ| ≤ 1 ∧
    2 * axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ) ≤ 2 / 5 := by
  have ht : 3 ≤ -ρ := by linarith
  have hM_sym : ∀ r v d q : ℝ,
      axHawkingMass r (-v) (-d) (-q) = axHawkingMass r v d q := by
    intro r v d q; unfold axHawkingMass; ring
  have hres := unified_tail_invariant_tube (t₀ := 3) (r_min := 23 / 10) (Q₀ := 1) (M_cap := 2 / 5)
    (rt := fun t => axR (-t)) (vt := fun t => -axRp (-t)) (dt := fun t => -axD (-t))
    (qt := fun t => -axQ0 (-t)) (bt := fun t => -axB (-t))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨contDiff_axR.continuous.comp continuous_neg,
      (contDiff_axRp.continuous.comp continuous_neg).neg,
      (contDiff_axD.continuous.comp continuous_neg).neg,
      (contDiff_axQ0.continuous.comp continuous_neg).neg,
      (contDiff_axB.continuous.comp continuous_neg).neg⟩
    (by simpa using hcore.inner_r)
    ⟨by simpa using hcore.inner_v.1, (by simpa using hcore.inner_v.2 : -axRp (-3) < 1).trans (by norm_num)⟩
    (by simpa using hcore.inner_b)
    (by simpa [mul_neg, neg_sq] using hcore.inner_d)
    (by simpa [mul_neg, neg_sq] using hcore.inner_q)
    (by simpa [hM_sym] using hcore.inner_M)
    (?_) (-ρ) ht
  · simpa [neg_neg, abs_neg, hM_sym] using hres
  · intro t ht3 hr hv hd hq hb hble
    have hv' : |axRp (-t)| ≤ 3 := by simpa [abs_neg] using hv
    have hd' : |axD (-t)| ≤ 1 := by simpa [abs_neg] using hd
    have hq' : |axQ0 (-t)| ≤ 5 := by simpa [abs_neg] using hq
    have hb' : |axB (-t)| ≤ 4 := by simpa [abs_neg] using hb
    obtain ⟨hdr, hdrp, hdd, hdq, hdb⟩ := hasDerivAt_axComponents_unclamped
      (ρ := -t) (by linarith) (hv'.trans (by norm_num)) (hd'.trans (by norm_num))
      (hq'.trans (by norm_num)) (hb'.trans (by norm_num))
    have hS_eq : axS (-t) = 36 / 25 + 14 / 5 * (-axB (-t)) := by
      have h1 := axSCtrl_eq_inner_tail (ρ := -t) (B := axB (-t)) (by linarith) (by linarith)
      change axSCtrl (-t) (axB (-t)) = _
      linarith
    have hr_pos : 0 < axR (-t) := lt_of_lt_of_le one_pos hr
    dsimp only
    refine ⟨hasDerivAt_comp_neg hdr, ?_, ?_, ?_, ?_⟩
    · refine (hasDerivAt_comp_neg hdrp).neg.congr_deriv ?_
      rw [hS_eq]; unfold axJ0; field_simp [hr_pos.ne']; ring
    · refine (hasDerivAt_comp_neg hdd).neg.congr_deriv ?_
      rw [hS_eq]; field_simp [hr_pos.ne']; ring
    · refine (hasDerivAt_comp_neg hdq).neg.congr_deriv ?_
      rw [hS_eq]; unfold axA0 axA2; field_simp [hr_pos.ne']; ring
    · refine (hasDerivAt_comp_neg hdb).neg.congr_deriv ?_
      rw [hS_eq]; field_simp [hr_pos.ne']; ring

/-- Global box bounds on all of `ℝ`: the solution never leaves the unclamped plateau of
`axBoxChi`. -/
lemma ax_global_box_bounds (hcore : AxisymmetricCoreBounds) (ρ : ℝ) :
    7 / 50 ≤ axR ρ ∧ |axRp ρ| ≤ 4 ∧ |axD ρ| ≤ 15 ∧ |axQ0 ρ| ≤ 30 ∧ |axB ρ| ≤ 10 := by
  rcases lt_trichotomy ρ (-3) with hlt | rfl | hgt
  · obtain ⟨hr, hv, hb, hd4, hq3, _⟩ := ax_inner_tail_bounds hcore hlt.le
    have hr1 : 1 ≤ axR ρ := by linarith
    have hr4 : 1 ≤ (axR ρ) ^ 4 := one_le_pow₀ hr1
    have hr3 : 1 ≤ (axR ρ) ^ 3 := one_le_pow₀ hr1
    refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
    · nlinarith [abs_nonneg (axD ρ)]
    · nlinarith [abs_nonneg (axQ0 ρ)]
    · rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  · exact hcore.core_box (-3) ⟨le_rfl, by norm_num⟩
  · rcases le_or_gt ρ (7 / 2) with hle | hgt2
    · exact hcore.core_box ρ ⟨hgt.le, hle⟩
    · obtain ⟨hr, hv, hb, hd4, hq3, _⟩ := ax_outer_tail_bounds hcore hgt2.le
      have hr1 : 1 ≤ axR ρ := by linarith
      have hr4 : 1 ≤ (axR ρ) ^ 4 := one_le_pow₀ hr1
      have hr3 : 1 ≤ (axR ρ) ^ 3 := one_le_pow₀ hr1
      refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      · nlinarith [abs_nonneg (axD ρ)]
      · nlinarith [abs_nonneg (axQ0 ρ)]
      · rw [abs_le]; constructor <;> linarith [hb.1, hb.2]

/-- `axR` is globally admissible (`C^∞`, bounded below by `7 / 50 > 0`, linear upper growth). -/
lemma ax_admissible (hcore : AxisymmetricCoreBounds) : IsAdmissibleRadialProfile axR where
  smooth := contDiff_axR
  exists_floor := ⟨7 / 50, by norm_num, fun ρ => (ax_global_box_bounds hcore ρ).1⟩
  exists_linear_upper := ⟨3 / 20, 5, by norm_num, by norm_num, axR_le_linear_unconditional⟩

/-- Global `SatisfiesAxisymmetricVacuumODE` witness for `(axR, axRp, axD, axQ0, axB, axS)`. -/
theorem ax_satisfiesVacuumODE (hcore : AxisymmetricCoreBounds) :
    SatisfiesAxisymmetricVacuumODE axR axRp axD axQ0 axB axS := by
  have hcomp : ∀ ρ : ℝ, _ := fun ρ => by
    obtain ⟨hr, hrp, hd, hq, hB⟩ := ax_global_box_bounds hcore ρ
    exact hasDerivAt_axComponents_unclamped (by linarith) hrp hd hq hB
  refine
    { admissible_r := ax_admissible hcore
      smooth_rp := contDiff_axRp
      smooth_d := contDiff_axD
      smooth_q0 := contDiff_axQ0
      smooth_B := contDiff_axB
      smooth_S := contDiff_axS
      deriv_r := fun ρ => (hcomp ρ).1
      deriv_rp := fun ρ => (hcomp ρ).2.1
      deriv_d := fun ρ => (hcomp ρ).2.2.1
      deriv_q0 := fun ρ => (hcomp ρ).2.2.2.1
      deriv_B := fun ρ => (hcomp ρ).2.2.2.2 }

/-- Strict positivity of the round-sphere expansion lower bound on all of `[-2/5, +∞)`,
combining `hcore.round_sphere_core` on `[-2/5, 7/2]` with `ax_outer_tail_bounds` on `[7/2, +∞)`. -/
lemma ax_round_sphere_expansion_pos (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : -2 / 5 ≤ ρ) :
    0 < 2 * axRp ρ / axR ρ + axQ0 ρ + min 0 (axD ρ) := by
  rcases le_or_gt ρ (7 / 2) with hle | hgt
  · linarith [hcore.round_sphere_core ρ ⟨hρ, hle⟩]
  · obtain ⟨hr, hv, _, hd4, hq3, _⟩ := ax_outer_tail_bounds hcore hgt.le
    have hr_pos : 0 < axR ρ := by linarith
    have hr2_ge : (9 / 2 : ℝ) ^ 2 ≤ (axR ρ) ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
    have hr3_ge : (9 / 2 : ℝ) ^ 3 ≤ (axR ρ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
    have hq_r : axR ρ * |axQ0 ρ| ≤ 11 / (9 / 2 : ℝ) ^ 2 := by
      have h1 : axR ρ * |axQ0 ρ| ≤ 11 / (axR ρ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hr_pos 2)]
        calc axR ρ * |axQ0 ρ| * (axR ρ) ^ 2 = (axR ρ) ^ 3 * |axQ0 ρ| := by ring
          _ ≤ 11 := hq3
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr2_ge)
    have hd_r : axR ρ * |axD ρ| ≤ (1 / 1000 : ℝ) / (9 / 2 : ℝ) ^ 3 := by
      have h1 : axR ρ * |axD ρ| ≤ (1 / 1000 : ℝ) / (axR ρ) ^ 3 := by
        rw [le_div_iff₀ (pow_pos hr_pos 3)]
        calc axR ρ * |axD ρ| * (axR ρ) ^ 3 = (axR ρ) ^ 4 * |axD ρ| := by ring
          _ ≤ 1 / 1000 := hd4
      exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hr3_ge)
    have hmin_ge : -|axD ρ| ≤ min 0 (axD ρ) :=
      le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)
    have hq_ge : -|axQ0 ρ| ≤ axQ0 ρ := neg_abs_le _
    have hmul_pos : 0 < axR ρ * (2 * axRp ρ / axR ρ + axQ0 ρ + min 0 (axD ρ)) := by
      have hexp : axR ρ * (2 * axRp ρ / axR ρ + axQ0 ρ + min 0 (axD ρ)) =
          2 * axRp ρ + axR ρ * axQ0 ρ + axR ρ * min 0 (axD ρ) := by
        field_simp [hr_pos.ne']
      rw [hexp]
      have h2 : -(axR ρ * |axQ0 ρ|) ≤ axR ρ * axQ0 ρ := by nlinarith
      have h3 : -(axR ρ * |axD ρ|) ≤ axR ρ * min 0 (axD ρ) := by nlinarith
      linarith [hv.1, hq_r, hd_r, h2, h3]
    exact pos_of_mul_pos_right hmul_pos hr_pos.le

/-! ### 5. Monotone-sandwich construction of `axADM`, `axCScale`, `axCIn`, and AF completeness -/

/-- Elementary exponential bound `|exp x - 1| ≤ 2 * |x|` for `|x| ≤ 1 / 2` from `add_one_le_exp`. -/
private lemma abs_exp_sub_one_le_two_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp hx
  rcases le_or_gt 0 x with hnn | hneg
  · have hge : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have h1mx_pos : 0 < 1 - x := by linarith
    have hinv : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x), ← Real.exp_neg]
      exact inv_anti₀ h1mx_pos hinv
    have hsub_le : Real.exp x - 1 ≤ 2 * x := by
      have h1 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mx_pos]
        nlinarith
      linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hnn]
    exact hsub_le
  · have hexp_le1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hneg.le
    have hge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [abs_of_nonpos (by linarith), abs_of_neg hneg]
    linarith

/-- Monotone-antitone sandwich limit helper on `[t₀, +∞)`: if `f - e` is `MonotoneOn` and `f + e`
is `AntitoneOn` on `Ici t₀` with `0 ≤ e` on `Ici t₀`, then `L := sSup ((f - e) '' Ici t₀)`
satisfies `|f t - L| ≤ e t` for all `t ≥ t₀`. -/
private lemma monotone_antitone_sandwich_bound {f e : ℝ → ℝ} {t₀ : ℝ}
    (he_nn : ∀ t : ℝ, t₀ ≤ t → 0 ≤ e t)
    (hmono : MonotoneOn (fun t => f t - e t) (Ici t₀))
    (hanti : AntitoneOn (fun t => f t + e t) (Ici t₀)) :
    let L := sSup ((fun t => f t - e t) '' Ici t₀)
    ∀ t : ℝ, t₀ ≤ t → |f t - L| ≤ e t := by
  intro L t ht
  have hbdd : BddAbove ((fun s => f s - e s) '' Ici t₀) := by
    refine ⟨f t₀ + e t₀, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have h1 : f s - e s ≤ f s + e s := by linarith [he_nn s hs]
    exact h1.trans (hanti (le_rfl : t₀ ≤ t₀) hs hs)
  have hne : ((fun s => f s - e s) '' Ici t₀).Nonempty :=
    ⟨f t₀ - e t₀, t₀, (le_rfl : t₀ ≤ t₀), rfl⟩
  have hlo : f t - e t ≤ L := le_csSup hbdd ⟨t, ht, rfl⟩
  have hhi : L ≤ f t + e t := by
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    let m : ℝ := max t s
    have hm_ge : t₀ ≤ m := ht.trans (le_max_left t s)
    calc f s - e s ≤ f m - e m := hmono hs hm_ge (le_max_right t s)
      _ ≤ f m + e m := by linarith [he_nn m hm_ge]
      _ ≤ f t + e t := hanti ht hm_ge (le_max_left t s)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Linear lower growth of `axR` on `[7/2, +∞)`: `axR ρ ≥ 9/2 + (9/10) * (ρ - 7/2)`. -/
private lemma axR_outer_linear_lower (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : 7 / 2 ≤ ρ) :
    9 / 2 + (9 / 10) * (ρ - 7 / 2) ≤ axR ρ := by
  have hode := ax_satisfiesVacuumODE hcore
  let g : ℝ → ℝ := fun s => axR s - (9 / 10) * s
  have hg_mono : MonotoneOn g (Ici (7 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (7 / 2))
    · exact (contDiff_axR.continuous.sub (continuous_const.mul continuous_id)).continuousOn
    · intro s _
      exact ((hode.deriv_r s).differentiableAt.sub
        (differentiableAt_id.const_mul (9 / 10))).differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hlin_d : HasDerivAt (fun u : ℝ => (9 / 10 : ℝ) * u) (9 / 10) s :=
        ((hasDerivAt_id s).const_mul (9 / 10)).congr_deriv (mul_one _)
      have hd : HasDerivAt g (axRp s - 9 / 10) s := (hode.deriv_r s).sub hlin_d
      rw [hd.deriv]
      have hv := (ax_outer_tail_bounds hcore hs.le).2.1.1
      linarith
  have h1 := hg_mono (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2) hρ hρ
  dsimp [g] at h1
  linarith [hcore.outer_r]

/-- Linear lower growth of `axR` on `(-∞, -3]`: `axR ρ ≥ 23/10 + (9/10) * (-3 - ρ)`. -/
private lemma axR_inner_linear_lower (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : ρ ≤ -3) :
    23 / 10 + (9 / 10) * (-3 - ρ) ≤ axR ρ := by
  have hode := ax_satisfiesVacuumODE hcore
  let g : ℝ → ℝ := fun t => axR (-t) - (9 / 10) * t
  have hg_mono : MonotoneOn g (Ici 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
    · exact ((contDiff_axR.continuous.comp continuous_neg).sub
        (continuous_const.mul continuous_id)).continuousOn
    · intro t _
      exact ((hasDerivAt_comp_neg (hode.deriv_r (-t))).differentiableAt.sub
        (differentiableAt_id.const_mul (9 / 10))).differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_gt : (3 : ℝ) < t := ht
      have hd1 : HasDerivAt (fun u => axR (-u)) (-axRp (-t)) t :=
        hasDerivAt_comp_neg (hode.deriv_r (-t))
      have hlin_d : HasDerivAt (fun u : ℝ => (9 / 10 : ℝ) * u) (9 / 10) t :=
        ((hasDerivAt_id t).const_mul (9 / 10)).congr_deriv (mul_one _)
      have hd : HasDerivAt g (-axRp (-t) - 9 / 10) t := hd1.sub hlin_d
      rw [hd.deriv]
      have hv := (ax_inner_tail_bounds hcore (ρ := -t) (by linarith)).2.1.1
      linarith
  have ht3 : (3 : ℝ) ≤ -ρ := by linarith
  have h1 := hg_mono (le_rfl : (3 : ℝ) ≤ 3) ht3 ht3
  dsimp [g] at h1
  rw [neg_neg] at h1
  linarith [hcore.inner_r]

private lemma tendsto_axR_atTop (hcore : AxisymmetricCoreBounds) :
    Tendsto axR atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_
    (Filter.tendsto_atTop_add_const_left atTop (9 / 2 : ℝ)
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 10)
        (Filter.tendsto_atTop_add_const_right atTop (-7 / 2 : ℝ) tendsto_id)))
  filter_upwards [eventually_ge_atTop (7 / 2 : ℝ)] with ρ hρ
  have hlow := axR_outer_linear_lower hcore hρ
  change 9 / 2 + (9 / 10) * (ρ + -7 / 2) ≤ axR ρ
  linarith

/-- Outer limit of the modified mass `axADM := sSup (M '' Ici (7/2))`. -/
def axADM : ℝ :=
  sSup ((fun ρ : ℝ => axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ)) '' Ici (7 / 2))

lemma axADM_pos_and_bound (hcore : AxisymmetricCoreBounds) :
    0 < axADM ∧ 2 * axADM < 38551 / 100000 := by
  have hode := ax_satisfiesVacuumODE hcore
  let M : ℝ → ℝ := fun ρ => axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ)
  have hM_mono : MonotoneOn M (Ici (7 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (7 / 2))
    · unfold M axHawkingMass
      exact ((contDiff_axR.continuous.div_const 2).mul
        ((continuous_const.sub (contDiff_axRp.continuous.pow 2)).add
          (((contDiff_axR.continuous.pow 2).div_const 4).mul
            ((contDiff_axQ0.continuous.add
              (contDiff_axD.continuous.div_const 3)).pow 2)))).continuousOn
    · intro s _; exact (hasDerivAt_axHawkingMass hode s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hasDerivAt_axHawkingMass hode s).deriv]
      obtain ⟨hr, hv, _, _, _, _⟩ := ax_outer_tail_bounds hcore hs.le
      have hr_pos : 0 ≤ axR s := by linarith
      have hv_pos : 0 ≤ axRp s := by linarith [hv.1]
      positivity
  -- Actually refine the upper cap using `2 * M s + (1/10000) / axR s` being antitone on `[7/2, ∞)`!
  let M_env : ℝ → ℝ := fun ρ => 2 * M ρ + (1 / 10000) / axR ρ
  have hM_env_anti : AntitoneOn M_env (Ici (7 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (7 / 2))
    · refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.mul (by
          unfold M axHawkingMass
          exact (contDiff_axR.continuous.div_const 2).mul
            ((continuous_const.sub (contDiff_axRp.continuous.pow 2)).add
              (((contDiff_axR.continuous.pow 2).div_const 4).mul
                ((contDiff_axQ0.continuous.add
                  (contDiff_axD.continuous.div_const 3)).pow 2))))).continuousOn
      · exact continuousOn_const.div contDiff_axR.continuous.continuousOn fun s hs =>
          (ax_admissible hcore).ne_zero s
    · intro s _
      have hd1 := (hasDerivAt_axHawkingMass hode s).const_mul 2
      have hd2 := ((hode.deriv_r s).inv ((ax_admissible hcore).ne_zero s)).const_mul (1 / 10000)
      exact (hd1.add (by simpa [div_eq_mul_inv] using hd2)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs_gt : (7 / 2 : ℝ) < s := hs
      obtain ⟨hr, hv, hb, hd4, _, _⟩ := ax_outer_tail_bounds hcore hs_gt.le
      have hr_pos : 0 < axR s := by linarith
      have hd1 := (hasDerivAt_axHawkingMass hode s).const_mul 2
      have hd2 : HasDerivAt (fun u => (1 / 10000 : ℝ) / axR u)
          (-((1 / 10000 : ℝ) * axRp s / (axR s) ^ 2)) s := by
        have h := ((hode.deriv_r s).inv hr_pos.ne').const_mul (1 / 10000 : ℝ)
        convert h using 1; simp [div_eq_mul_inv]; ring
      have hd_env : HasDerivAt M_env
          (2 * ((2 * (axB s) ^ 2 + (axS s) ^ 2) * (axD s) ^ 2 * (axR s) ^ 2 * axRp s / 18) +
            (-((1 / 10000 : ℝ) * axRp s / (axR s) ^ 2))) s := hd1.add hd2
      rw [hd_env.deriv]
      have hS_eq : axS s = 36 / 25 + 14 / 5 * axB s :=
        axSCtrl_eq_outer_tail (by linarith) (by linarith [hb.2])
      have hb_sq : (axB s) ^ 2 ≤ (59 / 20 : ℝ) ^ 2 := by nlinarith [hb.1, hb.2]
      have hS_abs : |axS s| ≤ 7 := by rw [hS_eq, abs_le]; constructor <;> linarith [hb.1, hb.2]
      have hS_sq : (axS s) ^ 2 ≤ 49 := by nlinarith [sq_abs (axS s)]
      have hcoef : 2 * (axB s) ^ 2 + (axS s) ^ 2 ≤ 72 := by linarith
      have hd_sq : (axR s) ^ 4 * (axD s) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
        have h1 : (axR s) ^ 8 * (axD s) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hd4 2
          simpa [mul_pow, sq_abs, ← pow_mul] using this
        have hr4_ge1 : 1 ≤ (axR s) ^ 4 := one_le_pow₀ (by linarith)
        nlinarith [sq_nonneg (axD s)]
      have hnum_le : 2 * ((2 * (axB s) ^ 2 + (axS s) ^ 2) * (axD s) ^ 2 * (axR s) ^ 2 *
          axRp s / 18) ≤ (1 / 10000 : ℝ) * axRp s / (axR s) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hr_pos 2)]
        have hrew : 2 * ((2 * (axB s) ^ 2 + (axS s) ^ 2) * (axD s) ^ 2 * (axR s) ^ 2 *
            axRp s / 18) * (axR s) ^ 2 =
            ((2 * (axB s) ^ 2 + (axS s) ^ 2) / 9) * ((axR s) ^ 4 * (axD s) ^ 2) * axRp s := by
          ring
        rw [hrew]
        have hprod : ((2 * (axB s) ^ 2 + (axS s) ^ 2) / 9) * ((axR s) ^ 4 * (axD s) ^ 2) ≤
            8 * (1 / 1000 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (axD s), sq_nonneg (axB s), sq_nonneg (axS s)]
        have hv_nn : 0 ≤ axRp s := by linarith [hv.1]
        nlinarith
      linarith
  have hcap : ∀ s ∈ Ici (7 / 2 : ℝ), M s ≤ M_env (7 / 2) / 2 := by
    intro s hs
    have h1 := hM_env_anti (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2) hs hs
    have hdiv_pos : 0 < (1 / 10000 : ℝ) / axR s :=
      div_pos (by norm_num) ((ax_admissible hcore).pos s)
    dsimp [M_env] at h1
    linarith
  have hbdd : BddAbove (M '' Ici (7 / 2)) := by
    refine ⟨M_env (7 / 2) / 2, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hcap s hs
  have hne : (M '' Ici (7 / 2)).Nonempty := ⟨M (7 / 2), 7 / 2, (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2), rfl⟩
  have hM0_pos : 0 < M (7 / 2) := by
    dsimp [M]; unfold axHawkingMass
    have hr0 := hcore.outer_r
    have hv0 := hcore.outer_v
    have h1mv2 : 0 < 1 - (axRp (7 / 2)) ^ 2 := by nlinarith [hv0.1, hv0.2]
    have hnn : 0 ≤ ((axR (7 / 2)) ^ 2 / 4) * (axQ0 (7 / 2) + axD (7 / 2) / 3) ^ 2 := by positivity
    nlinarith
  have hADM_ge : M (7 / 2) ≤ axADM := le_csSup hbdd ⟨7 / 2, (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2), rfl⟩
  have hADM_le : axADM ≤ M_env (7 / 2) / 2 := by
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hcap s hs
  have hlt : M_env (7 / 2) < 38551 / 100000 := hcore.outer_M
  exact ⟨lt_of_lt_of_le hM0_pos hADM_ge, by linarith⟩

private lemma tendsto_axHawkingMass_atTop (hcore : AxisymmetricCoreBounds) :
    Tendsto (fun ρ : ℝ => axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ)) atTop (𝓝 axADM) := by
  have hode := ax_satisfiesVacuumODE hcore
  let M : ℝ → ℝ := fun ρ => axHawkingMass (axR ρ) (axRp ρ) (axD ρ) (axQ0 ρ)
  have hM_mono : MonotoneOn M (Ici (7 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (7 / 2))
    · unfold M axHawkingMass
      exact ((contDiff_axR.continuous.div_const 2).mul
        ((continuous_const.sub (contDiff_axRp.continuous.pow 2)).add
          (((contDiff_axR.continuous.pow 2).div_const 4).mul
            ((contDiff_axQ0.continuous.add
              (contDiff_axD.continuous.div_const 3)).pow 2)))).continuousOn
    · intro s _; exact (hasDerivAt_axHawkingMass hode s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hasDerivAt_axHawkingMass hode s).deriv]
      obtain ⟨hr, hv, _, _, _, _⟩ := ax_outer_tail_bounds hcore hs.le
      have hr_pos : 0 ≤ axR s := by linarith
      have hv_pos : 0 ≤ axRp s := by linarith [hv.1]
      positivity
  have hbdd : BddAbove (M '' Ici (7 / 2)) := by
    refine ⟨97 / 500, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have := (ax_outer_tail_bounds hcore hs).2.2.2.2.2
    dsimp [M]; linarith
  have hne : (M '' Ici (7 / 2)).Nonempty := ⟨M (7 / 2), 7 / 2, (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2), rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : axADM - ε < sSup (M '' Ici (7 / 2)) := by unfold axADM; linarith
  obtain ⟨_, ⟨ρ₁, hρ₁_ge, rfl⟩, hρ₁_gt⟩ := exists_lt_of_lt_csSup hne hlt
  refine ⟨ρ₁, fun ρ hρ => ?_⟩
  have h_ge : (7 / 2 : ℝ) ≤ ρ := hρ₁_ge.trans hρ
  have hle_sup : M ρ ≤ axADM := le_csSup hbdd ⟨ρ, h_ge, rfl⟩
  have hge_1 : M ρ₁ ≤ M ρ := hM_mono hρ₁_ge h_ge hρ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma tendsto_outer_mass_axADM (hcore : AxisymmetricCoreBounds) :
    Tendsto (fun ρ : ℝ => axR ρ * (1 - axRp ρ)) atTop (𝓝 axADM) := by
  have hr_top := tendsto_axR_atTop hcore
  have h2M := (tendsto_axHawkingMass_atTop hcore).const_mul 2
  -- Step 1: `(axR ρ)^3 / 4 * (axQ0 ρ + axD ρ / 3)^2 → 0`
  have hrem0 : Tendsto (fun ρ : ℝ =>
      ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2) atTop (𝓝 0) := by
    have hinv0 : Tendsto (fun ρ : ℝ => 36 * ((axR ρ) ^ 3)⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hr_top)).const_mul 36
      simpa using h1
    refine squeeze_zero_norm' ?_ hinv0
    filter_upwards [eventually_ge_atTop (7 / 2 : ℝ)] with ρ hρ
    obtain ⟨hr, _, _, hd4, hq3, _⟩ := ax_outer_tail_bounds hcore hρ
    have hr_pos : 0 < axR ρ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hqd : (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3| ≤ 12 := by
      have hd3 : (axR ρ) ^ 3 * |axD ρ / 3| ≤ 1 := by
        rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]
        have hr1 : 1 ≤ axR ρ := by linarith
        nlinarith [abs_nonneg (axD ρ)]
      calc (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3|
          ≤ (axR ρ) ^ 3 * (|axQ0 ρ| + |axD ρ / 3|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ = (axR ρ) ^ 3 * |axQ0 ρ| + (axR ρ) ^ 3 * |axD ρ / 3| := mul_add _ _ _
        _ ≤ 11 + 1 := add_le_add hq3 hd3
        _ = 12 := by norm_num
    have hsq : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 144 := by
      have := pow_le_pow_left₀ (by positivity) hqd 2
      have h1 : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 12 ^ 2 := by
        simpa [mul_pow, sq_abs, ← pow_mul] using this
      linarith
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr_pos 3)]
    nlinarith
  -- Step 2: `axR ρ * (1 - (axRp ρ)^2) → 2 * axADM`
  have hr_1mrp2 : Tendsto (fun ρ : ℝ => axR ρ * (1 - (axRp ρ) ^ 2)) atTop (𝓝 (2 * axADM)) := by
    have hsub := h2M.sub hrem0
    rw [sub_zero] at hsub
    refine hsub.congr fun ρ => ?_
    unfold axHawkingMass; ring
  -- Step 3: `1 - (axRp ρ)^2 → 0`, hence `1 + axRp ρ → 2`
  have h1mrp2_0 : Tendsto (fun ρ : ℝ => 1 - (axRp ρ) ^ 2) atTop (𝓝 0) := by
    have hmul := hr_1mrp2.mul (tendsto_inv_atTop_zero.comp hr_top)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (7 / 2 : ℝ)] with ρ hρ
    have hr_ne : axR ρ ≠ 0 := by linarith [(ax_outer_tail_bounds hcore hρ).1]
    dsimp [Function.comp]
    field_simp [hr_ne]
  have hrp_one : Tendsto axRp atTop (𝓝 1) := by
    have hsq1 : Tendsto (fun ρ : ℝ => (axRp ρ) ^ 2) atTop (𝓝 1) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).sub h1mrp2_0
      simpa using this
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq1
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (7 / 2 : ℝ)] with ρ hρ
    have hv_nn : 0 ≤ axRp ρ := by linarith [(ax_outer_tail_bounds hcore hρ).2.1.1]
    exact Real.sqrt_sq hv_nn
  have h1prp_two : Tendsto (fun ρ : ℝ => 1 + axRp ρ) atTop (𝓝 2) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add hrp_one
    norm_num at this
    exact this
  -- Step 4: Divide `axR ρ * (1 - (axRp ρ)^2)` by `1 + axRp ρ`
  have hquot : Tendsto (fun ρ : ℝ => (axR ρ * (1 - (axRp ρ) ^ 2)) / (1 + axRp ρ))
      atTop (𝓝 axADM) := by
    have hq0 := hr_1mrp2.div h1prp_two two_ne_zero
    rwa [mul_div_cancel_left₀ axADM two_ne_zero] at hq0
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (7 / 2 : ℝ)] with ρ hρ
  have h1prp_ne : 1 + axRp ρ ≠ 0 := by linarith [(ax_outer_tail_bounds hcore hρ).2.1.1]
  field_simp [h1prp_ne]; ring

/-- Outer logarithmic asymptotic offset `axLOutLim` and isotropic scale `axCScale > 0`. -/
def axLOutFn (ρ : ℝ) : ℝ :=
  Real.log (axR ρ) - isoLogU axR ρ

def axLOutLim : ℝ :=
  sSup ((fun ρ : ℝ => axLOutFn ρ - 2 / axR ρ) '' Ici (7 / 2))

def axCScale : ℝ :=
  Real.exp axLOutLim

lemma axCScale_pos : 0 < axCScale :=
  Real.exp_pos axLOutLim

lemma ax_outer_mass_diff_le_one (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : 7 / 2 ≤ ρ) :
    |axR ρ * (axRp ρ - 1)| ≤ 1 := by
  obtain ⟨hr, hv, _, hd4, hq3, hM2⟩ := ax_outer_tail_bounds hcore hρ
  have hr_pos : 0 < axR ρ := by linarith
  have hqd : (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3| ≤ 12 := by
    have hd3 : (axR ρ) ^ 3 * |axD ρ / 3| ≤ 1 := by
      rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]
      nlinarith [abs_nonneg (axD ρ)]
    calc (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3|
        ≤ (axR ρ) ^ 3 * (|axQ0 ρ| + |axD ρ / 3|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = (axR ρ) ^ 3 * |axQ0 ρ| + (axR ρ) ^ 3 * |axD ρ / 3| := mul_add _ _ _
      _ ≤ 11 + 1 := add_le_add hq3 hd3
      _ = 12 := by norm_num
  have hsq : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 144 := by
    have := pow_le_pow_left₀ (by positivity) hqd 2
    have h1 : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 12 ^ 2 := by
      simpa [mul_pow, sq_abs, ← pow_mul] using this
    linarith
  have hr3_ge : (9 / 2 : ℝ) ^ 3 ≤ (axR ρ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hrem_le : ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 1 := by
    have h1 : (axR ρ) ^ 3 * (((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2) ≤ 36 := by
      nlinarith
    nlinarith
  have hrem_nn : 0 ≤ ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 := by positivity
  unfold axHawkingMass at hM2
  have hid : axR ρ * (1 - (axRp ρ) ^ 2) =
      2 * ((axR ρ / 2) * (1 - (axRp ρ) ^ 2 + ((axR ρ) ^ 2 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2)) -
        ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 := by ring
  -- Also `2 * M(ρ) ≥ 2 * M(7/2) > 0`: even simpler, `axRp ρ ≤ 21/20` gives
  -- `axR ρ * ((axRp ρ)^2 - 1)` bounded ONLY via `M ≥ 0`! Let's check `M(ρ) ≥ 0`:
  -- `M` is monotone on `[7/2, ∞)` and `M(7/2) > 0`!
  have hM_nn : 0 ≤ 2 * ((axR ρ / 2) *
      (1 - (axRp ρ) ^ 2 + ((axR ρ) ^ 2 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2)) := by
    have hode := ax_satisfiesVacuumODE hcore
    let M : ℝ → ℝ := fun s => axHawkingMass (axR s) (axRp s) (axD s) (axQ0 s)
    have hM_mono : MonotoneOn M (Ici (7 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (7 / 2))
      · unfold M axHawkingMass
        exact ((contDiff_axR.continuous.div_const 2).mul
          ((continuous_const.sub (contDiff_axRp.continuous.pow 2)).add
            (((contDiff_axR.continuous.pow 2).div_const 4).mul
              ((contDiff_axQ0.continuous.add
                (contDiff_axD.continuous.div_const 3)).pow 2)))).continuousOn
      · intro s _; exact (hasDerivAt_axHawkingMass hode s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hasDerivAt_axHawkingMass hode s).deriv]
        obtain ⟨hr_s, hv_s, _, _, _, _⟩ := ax_outer_tail_bounds hcore hs.le
        have : 0 ≤ axR s := by linarith
        have : 0 ≤ axRp s := by linarith [hv_s.1]
        positivity
    have hge0 : M (7 / 2) ≤ M ρ := hM_mono (le_rfl : (7 / 2 : ℝ) ≤ 7 / 2) hρ hρ
    have hM0_nn : 0 ≤ M (7 / 2) := by
      dsimp [M]; unfold axHawkingMass
      have hr0 := hcore.outer_r; have hv0 := hcore.outer_v
      have : 0 < 1 - (axRp (7 / 2)) ^ 2 := by nlinarith [hv0.1, hv0.2]
      have : 0 ≤ ((axR (7 / 2)) ^ 2 / 4) * (axQ0 (7 / 2) + axD (7 / 2) / 3) ^ 2 := by positivity
      nlinarith
    have hM_rho_nn : 0 ≤ M ρ := hM0_nn.trans hge0
    dsimp [M] at hM_rho_nn; unfold axHawkingMass at hM_rho_nn
    linarith
  have habs_sq : |axR ρ * (1 - (axRp ρ) ^ 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h1prp_pos : 0 < 1 + axRp ρ := by linarith [hv.1]
  have h1prp : 1 ≤ 1 + axRp ρ := by linarith [hv.1]
  have hfac : axR ρ * (1 - (axRp ρ) ^ 2) = -(axR ρ * (axRp ρ - 1)) * (1 + axRp ρ) := by ring
  have hprod_le : |axR ρ * (axRp ρ - 1)| * (1 + axRp ρ) ≤ 1 := by
    simpa [hfac, abs_mul, abs_neg, abs_of_pos h1prp_pos] using habs_sq
  nlinarith [abs_nonneg (axR ρ * (axRp ρ - 1))]

lemma ax_outer_radius_diff_le_eight (hcore : AxisymmetricCoreBounds)
    {ρ : ℝ} (hρ : 7 / 2 ≤ ρ) :
    |axR ρ - isoRadiusOfRho axCScale axR ρ| ≤ 8 := by
  have hode := ax_satisfiesVacuumODE hcore
  have hr_adm := hode.admissible_r
  have hdL : ∀ s : ℝ, HasDerivAt axLOutFn ((axRp s - 1) / axR s) s := by
    intro s
    unfold axLOutFn
    have h1 : HasDerivAt (fun u => Real.log (axR u)) (axRp s / axR s) s :=
      (hode.deriv_r s).log (hr_adm.ne_zero s)
    have h2 : HasDerivAt (isoLogU axR) ((axR s)⁻¹) s := hasDerivAt_isoLogU hr_adm s
    convert h1.sub h2 using 1
    rw [inv_eq_one_div]; ring
  have hcontL : Continuous axLOutFn :=
    (contDiff_axR.continuous.log fun s => hr_adm.ne_zero s).sub (contDiff_isoLogU hr_adm).continuous
  have hcontE : Continuous (fun s => 2 / axR s) :=
    continuous_const.div contDiff_axR.continuous fun s => hr_adm.ne_zero s
  have hdE : ∀ s : ℝ, HasDerivAt (fun u => 2 / axR u) (-2 * axRp s / (axR s) ^ 2) s := by
    intro s
    have h := ((hode.deriv_r s).inv (hr_adm.ne_zero s)).const_mul 2
    convert h using 1; simp [div_eq_mul_inv]; ring
  have hmono : MonotoneOn (fun s => axLOutFn s - 2 / axR s) (Ici (7 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (7 / 2))
    · exact (hcontL.sub hcontE).continuousOn
    · intro s _; exact ((hdL s).sub (hdE s)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd_sub : HasDerivAt (fun u => axLOutFn u - 2 / axR u)
          ((axRp s - 1) / axR s - (-2 * axRp s / (axR s) ^ 2)) s := (hdL s).sub (hdE s)
      rw [hd_sub.deriv]
      have hr_pos : 0 < axR s := hr_adm.pos s
      have hm := ax_outer_mass_diff_le_one hcore hs.le
      have hv := (ax_outer_tail_bounds hcore hs.le).2.1.1
      have hrew : (axRp s - 1) / axR s - (-2 * axRp s / (axR s) ^ 2) =
          (axR s * (axRp s - 1) + 2 * axRp s) / (axR s) ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]
      exact div_nonneg (by linarith [(abs_le.mp hm).1]) (sq_nonneg _)
  have hanti : AntitoneOn (fun s => axLOutFn s + 2 / axR s) (Ici (7 / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (7 / 2))
    · exact (hcontL.add hcontE).continuousOn
    · intro s _; exact ((hdL s).add (hdE s)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd_add : HasDerivAt (fun u => axLOutFn u + 2 / axR u)
          ((axRp s - 1) / axR s + (-2 * axRp s / (axR s) ^ 2)) s := (hdL s).add (hdE s)
      rw [hd_add.deriv]
      have hr_pos : 0 < axR s := hr_adm.pos s
      have hm := ax_outer_mass_diff_le_one hcore hs.le
      have hv := (ax_outer_tail_bounds hcore hs.le).2.1.1
      have hrew : (axRp s - 1) / axR s + (-2 * axRp s / (axR s) ^ 2) =
          (axR s * (axRp s - 1) - 2 * axRp s) / (axR s) ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp hm).2]) (sq_nonneg _)
  have hsand : |axLOutFn ρ - axLOutLim| ≤ 2 / axR ρ :=
    monotone_antitone_sandwich_bound
      (fun s _ => div_nonneg zero_le_two (hr_adm.pos s).le) hmono hanti ρ hρ
  have hr_ge : 9 / 2 ≤ axR ρ := (ax_outer_tail_bounds hcore hρ).1
  have hr_pos : 0 < axR ρ := by linarith
  have h2r_le : 2 / axR ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hr_pos]; linarith
  let u := isoRadiusOfRho axCScale axR ρ
  have hu_pos : 0 < u := isoRadiusOfRho_pos axCScale_pos axR ρ
  have hratio : axR ρ / u = Real.exp (axLOutFn ρ - axLOutLim) := by
    dsimp [u]; unfold isoRadiusOfRho axCScale axLOutFn
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hr_pos]
    field_simp [(Real.exp_pos _).ne']
  have hinv_ratio : u / axR ρ = Real.exp (axLOutLim - axLOutFn ρ) := by
    rw [← inv_div, hratio, ← Real.exp_neg, neg_sub]
  have habs_le_half : |axLOutFn ρ - axLOutLim| ≤ 1 / 2 := hsand.trans h2r_le
  have hexp_diff : |axR ρ / u - 1| ≤ 4 / axR ρ := by
    rw [hratio]
    calc |Real.exp (axLOutFn ρ - axLOutLim) - 1|
        ≤ 2 * |axLOutFn ρ - axLOutLim| := abs_exp_sub_one_le_two_abs habs_le_half
      _ ≤ 2 * (2 / axR ρ) := mul_le_mul_of_nonneg_left hsand zero_le_two
      _ = 4 / axR ρ := by ring
  have hu_le_2r : u ≤ 2 * axR ρ := by
    have h1 : |u / axR ρ - 1| ≤ 1 := by
      rw [hinv_ratio]
      have hneg_abs : |axLOutLim - axLOutFn ρ| ≤ 1 / 2 := by
        rwa [abs_sub_comm]
      calc |Real.exp (axLOutLim - axLOutFn ρ) - 1|
          ≤ 2 * |axLOutLim - axLOutFn ρ| := abs_exp_sub_one_le_two_abs hneg_abs
        _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hneg_abs zero_le_two
        _ = 1 := by norm_num
    have h2 : u / axR ρ ≤ 2 := by linarith [(abs_le.mp h1).2]
    rwa [div_le_iff₀ hr_pos] at h2
  have hrew : axR ρ - u = u * (axR ρ / u - 1) := by field_simp [hu_pos.ne']
  rw [hrew, abs_mul, abs_of_pos hu_pos]
  calc u * |axR ρ / u - 1|
      ≤ (2 * axR ρ) * (4 / axR ρ) :=
        mul_le_mul hu_le_2r hexp_diff (abs_nonneg _) (by positivity)
    _ = 8 := by field_simp [hr_pos.ne']; ring

/-- Inner logarithmic Kelvin product `axLInFn t = log (axR (-t) * isoRadiusOfRho axCScale axR (-t))`
and inner scale `axCIn := exp (axLInLim / 2) > 0`. -/
def axLInFn (t : ℝ) : ℝ :=
  Real.log (axR (-t)) + axLOutLim + isoLogU axR (-t)

def axLInLim : ℝ :=
  sSup ((fun t : ℝ => axLInFn t - 2 / axR (-t)) '' Ici 3)

def axCIn : ℝ :=
  Real.exp (axLInLim / 2)

lemma axCIn_pos : 0 < axCIn :=
  Real.exp_pos (axLInLim / 2)

lemma ax_inner_mass_sum_le_one (hcore : AxisymmetricCoreBounds) {ρ : ℝ} (hρ : ρ ≤ -3) :
    |axR ρ * (axRp ρ + 1)| ≤ 1 := by
  obtain ⟨hr, hv, _, hd4, hq3, hM2⟩ := ax_inner_tail_bounds hcore hρ
  have hr_pos : 0 < axR ρ := by linarith
  have hqd : (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3| ≤ 2 := by
    have hd3 : (axR ρ) ^ 3 * |axD ρ / 3| ≤ 1 := by
      rw [abs_div, show |(3 : ℝ)| = 3 by norm_num]
      have hr1 : 1 ≤ axR ρ := by linarith
      nlinarith [abs_nonneg (axD ρ)]
    calc (axR ρ) ^ 3 * |axQ0 ρ + axD ρ / 3|
        ≤ (axR ρ) ^ 3 * (|axQ0 ρ| + |axD ρ / 3|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = (axR ρ) ^ 3 * |axQ0 ρ| + (axR ρ) ^ 3 * |axD ρ / 3| := mul_add _ _ _
      _ ≤ 1 + 1 := add_le_add hq3 hd3
      _ = 2 := by norm_num
  have hsq : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (by positivity) hqd 2
    have h1 : (axR ρ) ^ 6 * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 2 ^ 2 := by
      simpa [mul_pow, sq_abs, ← pow_mul] using this
    linarith
  have hr3_ge : (23 / 10 : ℝ) ^ 3 ≤ (axR ρ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
  have hrem_le : ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 ≤ 1 := by
    have h1 : (axR ρ) ^ 3 * (((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2) ≤ 1 := by
      nlinarith
    nlinarith
  have hrem_nn : 0 ≤ ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 := by positivity
  unfold axHawkingMass at hM2
  have hid : axR ρ * (1 - (axRp ρ) ^ 2) =
      2 * ((axR ρ / 2) * (1 - (axRp ρ) ^ 2 + ((axR ρ) ^ 2 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2)) -
        ((axR ρ) ^ 3 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2 := by ring
  have hM_nn : 0 ≤ 2 * ((axR ρ / 2) *
      (1 - (axRp ρ) ^ 2 + ((axR ρ) ^ 2 / 4) * (axQ0 ρ + axD ρ / 3) ^ 2)) := by
    have hode := ax_satisfiesVacuumODE hcore
    let M_in : ℝ → ℝ := fun t => axHawkingMass (axR (-t)) (axRp (-t)) (axD (-t)) (axQ0 (-t))
    have hM_mono : MonotoneOn M_in (Ici 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
      · unfold M_in axHawkingMass
        have hcr := contDiff_axR.continuous.comp continuous_neg
        have hcv := contDiff_axRp.continuous.comp continuous_neg
        have hcd := contDiff_axD.continuous.comp continuous_neg
        have hcq := contDiff_axQ0.continuous.comp continuous_neg
        exact ((hcr.div_const 2).mul
          ((continuous_const.sub (hcv.pow 2)).add
            (((hcr.pow 2).div_const 4).mul ((hcq.add (hcd.div_const 3)).pow 2)))).continuousOn
      · intro t _
        exact (hasDerivAt_comp_neg
          (hasDerivAt_axHawkingMass hode (-t))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht_gt : (3 : ℝ) < t := ht
        have hd : HasDerivAt M_in
            (-((2 * (axB (-t)) ^ 2 + (axS (-t)) ^ 2) * (axD (-t)) ^ 2 *
              (axR (-t)) ^ 2 * axRp (-t) / 18)) t :=
          hasDerivAt_comp_neg (hasDerivAt_axHawkingMass hode (-t))
        rw [hd.deriv]
        obtain ⟨_, hv_s, _, _, _, _⟩ := ax_inner_tail_bounds hcore (ρ := -t) (by linarith)
        have h1 : 0 ≤ (2 * (axB (-t)) ^ 2 + (axS (-t)) ^ 2) * (axD (-t)) ^ 2 * (axR (-t)) ^ 2 := by
          positivity
        have h2 : 0 ≤ -axRp (-t) := by linarith [hv_s.1]
        have hrew : -((2 * (axB (-t)) ^ 2 + (axS (-t)) ^ 2) * (axD (-t)) ^ 2 *
            (axR (-t)) ^ 2 * axRp (-t) / 18) =
            ((2 * (axB (-t)) ^ 2 + (axS (-t)) ^ 2) * (axD (-t)) ^ 2 *
              (axR (-t)) ^ 2) * (-axRp (-t)) / 18 := by ring
        rw [hrew]; positivity
    have ht3 : (3 : ℝ) ≤ -ρ := by linarith
    have hge0 : M_in 3 ≤ M_in (-ρ) := hM_mono (le_rfl : (3 : ℝ) ≤ 3) ht3 ht3
    have hM0_nn : 0 ≤ M_in 3 := by
      dsimp [M_in]; unfold axHawkingMass
      have hr0 := hcore.inner_r; have hv0 := hcore.inner_v
      have : 0 < 1 - (axRp (-3)) ^ 2 := by nlinarith [hv0.1, hv0.2]
      have : 0 ≤ ((axR (-3)) ^ 2 / 4) * (axQ0 (-3) + axD (-3) / 3) ^ 2 := by positivity
      nlinarith
    have hM_rho_nn : 0 ≤ M_in (-ρ) := hM0_nn.trans hge0
    dsimp [M_in] at hM_rho_nn; rw [neg_neg] at hM_rho_nn
    unfold axHawkingMass at hM_rho_nn
    linarith
  have habs_sq : |axR ρ * (1 - (axRp ρ) ^ 2)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have h1mrp_pos : 0 < 1 - axRp ρ := by linarith [hv.1]
  have h1mrp : 1 ≤ 1 - axRp ρ := by linarith [hv.1]
  have hfac : axR ρ * (1 - (axRp ρ) ^ 2) = (axR ρ * (axRp ρ + 1)) * (1 - axRp ρ) := by ring
  have hprod_le : |axR ρ * (axRp ρ + 1)| * (1 - axRp ρ) ≤ 1 := by
    simpa [hfac, abs_mul, abs_of_pos h1mrp_pos] using habs_sq
  nlinarith [abs_nonneg (axR ρ * (axRp ρ + 1))]

lemma ax_inner_radius_prod_le_eight (hcore : AxisymmetricCoreBounds)
    {ρ : ℝ} (hρ : ρ ≤ -5) :
    |axR ρ * isoRadiusOfRho axCScale axR ρ - axCIn ^ 2| ≤
      8 * isoRadiusOfRho axCScale axR ρ := by
  have hode := ax_satisfiesVacuumODE hcore
  have hr_adm := hode.admissible_r
  have hdL : ∀ t : ℝ, HasDerivAt axLInFn (-(axRp (-t) + 1) / axR (-t)) t := by
    intro t
    unfold axLInFn
    have h1 : HasDerivAt (fun u => Real.log (axR (-u))) (-axRp (-t) / axR (-t)) t :=
      (hasDerivAt_comp_neg ((hode.deriv_r (-t)).log (hr_adm.ne_zero (-t)))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u => isoLogU axR (-u)) (-(axR (-t))⁻¹) t :=
      hasDerivAt_comp_neg (hasDerivAt_isoLogU hr_adm (-t))
    have h3 := (h1.add_const axLOutLim).add h2
    convert h3 using 1
    rw [inv_eq_one_div]; ring
  have hcontL : Continuous axLInFn :=
    (((contDiff_axR.continuous.comp continuous_neg).log fun t => hr_adm.ne_zero (-t)).add
      continuous_const).add ((contDiff_isoLogU hr_adm).continuous.comp continuous_neg)
  have hcontE : Continuous (fun t => 2 / axR (-t)) :=
    continuous_const.div (contDiff_axR.continuous.comp continuous_neg) fun t => hr_adm.ne_zero (-t)
  have hdE : ∀ t : ℝ, HasDerivAt (fun u => 2 / axR (-u)) (2 * axRp (-t) / (axR (-t)) ^ 2) t := by
    intro t
    have h_pos : HasDerivAt (fun s => 2 / axR s) (-2 * axRp (-t) / (axR (-t)) ^ 2) (-t) := by
      have h := ((hode.deriv_r (-t)).inv (hr_adm.ne_zero (-t))).const_mul 2
      convert h using 1; simp [div_eq_mul_inv]; ring
    exact (hasDerivAt_comp_neg h_pos).congr_deriv (by ring)
  have hmono : MonotoneOn (fun t => axLInFn t - 2 / axR (-t)) (Ici 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
    · exact (hcontL.sub hcontE).continuousOn
    · intro t _; exact ((hdL t).sub (hdE t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_gt : (3 : ℝ) < t := ht
      have hd_sub : HasDerivAt (fun u => axLInFn u - 2 / axR (-u))
          (-(axRp (-t) + 1) / axR (-t) - 2 * axRp (-t) / (axR (-t)) ^ 2) t :=
        (hdL t).sub (hdE t)
      rw [hd_sub.deriv]
      have hr_pos : 0 < axR (-t) := hr_adm.pos (-t)
      have hm := ax_inner_mass_sum_le_one hcore (ρ := -t) (by linarith)
      have hv := (ax_inner_tail_bounds hcore (ρ := -t) (by linarith)).2.1.1
      have hrew : -(axRp (-t) + 1) / axR (-t) - 2 * axRp (-t) / (axR (-t)) ^ 2 =
          (-(axR (-t) * (axRp (-t) + 1)) + 2 * (-axRp (-t))) / (axR (-t)) ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]
      exact div_nonneg (by linarith [(abs_le.mp hm).2]) (sq_nonneg _)
  have hanti : AntitoneOn (fun t => axLInFn t + 2 / axR (-t)) (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
    · exact (hcontL.add hcontE).continuousOn
    · intro t _; exact ((hdL t).add (hdE t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_gt : (3 : ℝ) < t := ht
      have hd_add : HasDerivAt (fun u => axLInFn u + 2 / axR (-u))
          (-(axRp (-t) + 1) / axR (-t) + 2 * axRp (-t) / (axR (-t)) ^ 2) t :=
        (hdL t).add (hdE t)
      rw [hd_add.deriv]
      have hr_pos : 0 < axR (-t) := hr_adm.pos (-t)
      have hm := ax_inner_mass_sum_le_one hcore (ρ := -t) (by linarith)
      have hv := (ax_inner_tail_bounds hcore (ρ := -t) (by linarith)).2.1.1
      have hrew : -(axRp (-t) + 1) / axR (-t) + 2 * axRp (-t) / (axR (-t)) ^ 2 =
          (-(axR (-t) * (axRp (-t) + 1)) - 2 * (-axRp (-t))) / (axR (-t)) ^ 2 := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp hm).1]) (sq_nonneg _)
  have ht3 : (3 : ℝ) ≤ -ρ := by linarith
  have hsand : |axLInFn (-ρ) - axLInLim| ≤ 2 / axR ρ := by
    unfold axLInLim
    have h1 := monotone_antitone_sandwich_bound
      (fun t _ => div_nonneg zero_le_two (hr_adm.pos (-t)).le) hmono hanti (-ρ) ht3
    simpa [neg_neg] using h1
  have hr_ge4 : 4 ≤ axR ρ := by
    have hlin := axR_inner_linear_lower hcore (by linarith : ρ ≤ -3)
    linarith
  have hr_pos : 0 < axR ρ := by linarith
  have h2r_le : 2 / axR ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hr_pos]; linarith
  let u := isoRadiusOfRho axCScale axR ρ
  have hu_pos : 0 < u := isoRadiusOfRho_pos axCScale_pos axR ρ
  have hc2_eq : axCIn ^ 2 = Real.exp axLInLim := by
    unfold axCIn
    rw [← Real.exp_nat_mul]
    ring_nf
  have hc2_pos : 0 < axCIn ^ 2 := pow_pos axCIn_pos 2
  have hprod_ratio : (axR ρ * u) / axCIn ^ 2 = Real.exp (axLInFn (-ρ) - axLInLim) := by
    rw [hc2_eq]
    dsimp [u]; unfold isoRadiusOfRho axCScale axLInFn
    rw [neg_neg, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hr_pos]
    ring
  have hinv_ratio : axCIn ^ 2 / (axR ρ * u) = Real.exp (axLInLim - axLInFn (-ρ)) := by
    rw [← inv_div, hprod_ratio, ← Real.exp_neg, neg_sub]
  have habs_le_half : |axLInFn (-ρ) - axLInLim| ≤ 1 / 2 := hsand.trans h2r_le
  have hexp_diff : |(axR ρ * u) / axCIn ^ 2 - 1| ≤ 4 / axR ρ := by
    rw [hprod_ratio]
    calc |Real.exp (axLInFn (-ρ) - axLInLim) - 1|
        ≤ 2 * |axLInFn (-ρ) - axLInLim| := abs_exp_sub_one_le_two_abs habs_le_half
      _ ≤ 2 * (2 / axR ρ) := mul_le_mul_of_nonneg_left hsand zero_le_two
      _ = 4 / axR ρ := by ring
  have hc2_le_2ru : axCIn ^ 2 ≤ 2 * (axR ρ * u) := by
    have h1 : |axCIn ^ 2 / (axR ρ * u) - 1| ≤ 1 := by
      rw [hinv_ratio]
      have hneg_abs : |axLInLim - axLInFn (-ρ)| ≤ 1 / 2 := by rwa [abs_sub_comm]
      calc |Real.exp (axLInLim - axLInFn (-ρ)) - 1|
          ≤ 2 * |axLInLim - axLInFn (-ρ)| := abs_exp_sub_one_le_two_abs hneg_abs
        _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hneg_abs zero_le_two
        _ = 1 := by norm_num
    have h2 : axCIn ^ 2 / (axR ρ * u) ≤ 2 := by linarith [(abs_le.mp h1).2]
    rwa [div_le_iff₀ (mul_pos hr_pos hu_pos)] at h2
  have hrew : axR ρ * u - axCIn ^ 2 = axCIn ^ 2 * ((axR ρ * u) / axCIn ^ 2 - 1) := by
    have hc_ne : axCIn ≠ 0 := axCIn_pos.ne'
    field_simp [hc_ne]
  rw [hrew, abs_mul, abs_of_pos hc2_pos]
  calc axCIn ^ 2 * |(axR ρ * u) / axCIn ^ 2 - 1|
      ≤ (2 * (axR ρ * u)) * (4 / axR ρ) :=
        mul_le_mul hc2_le_2ru hexp_diff (abs_nonneg _) (by positivity)
    _ = 8 * u := by field_simp [hr_pos.ne']; ring

lemma ax_outer_dS_bound (hcore : AxisymmetricCoreBounds) (ρ : ℝ) (hρ : 7 / 2 ≤ ρ) :
    |axR ρ * deriv axS ρ| ≤ 1000 := by
  have hode := ax_satisfiesVacuumODE hcore
  obtain ⟨hr, hv, hb, _, _, _⟩ := ax_outer_tail_bounds hcore hρ
  have hr_pos : 0 < axR ρ := by linarith
  have hev : axS =ᶠ[𝓝 ρ] fun s => 36 / 25 + 14 / 5 * axB s := by
    have hb_lt : axB ρ < -11 / 5 := by linarith [hb.2]
    have hρ_gt : -7 / 50 < ρ := by linarith
    filter_upwards [contDiff_axB.continuous.continuousAt.eventually (gt_mem_nhds hb_lt),
      lt_mem_nhds hρ_gt] with s hs_b hs_ρ
    exact axSCtrl_eq_outer_tail hs_ρ.le hs_b.le
  have hdS : HasDerivAt axS ((14 / 5) *
      (((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) / axR ρ)) ρ :=
    (((hode.deriv_B ρ).const_mul (14 / 5)).const_add (36 / 25)).congr_of_eventuallyEq hev
  rw [hdS.deriv]
  have hrew : axR ρ * ((14 / 5) *
      (((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) / axR ρ)) =
      (14 / 5) * ((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) := by
    field_simp [hr_pos.ne']
  rw [hrew]
  have hS_eq : axS ρ = 36 / 25 + 14 / 5 * axB ρ :=
    axSCtrl_eq_outer_tail (by linarith) (by linarith [hb.2])
  have hb2 : (axB ρ) ^ 2 ≤ 9 := by nlinarith [hb.1, hb.2]
  have hb_abs : |axB ρ| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hb3 : |axB ρ| ^ 3 ≤ 27 := by
    calc |axB ρ| ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hb_abs 3
      _ = 27 := by norm_num
  have hb3_le : |(axB ρ) ^ 3| ≤ 27 := by simpa [abs_pow] using hb3
  have hS_abs : |axS ρ| ≤ 7 := by rw [hS_eq, abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hS2 : (axS ρ) ^ 2 ≤ 49 := by nlinarith [sq_abs (axS ρ)]
  have hbs2_le : |axB ρ * (axS ρ) ^ 2| ≤ 147 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (axS ρ))]
    nlinarith [hb_abs, hS2, abs_nonneg (axB ρ), sq_nonneg (axS ρ)]
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp hb3_le).1, (abs_le.mp hb3_le).2,
    (abs_le.mp hbs2_le).1, (abs_le.mp hbs2_le).2,
    (abs_le.mp hS_abs).1, (abs_le.mp hS_abs).2, hb.1, hb.2, hv.1, hv.2,
    sq_nonneg (axB ρ), sq_nonneg (axS ρ)]

lemma ax_inner_dS_bound (hcore : AxisymmetricCoreBounds) (ρ : ℝ) (hρ : ρ ≤ -5) :
    |axR ρ * deriv axS ρ| ≤ 1000 := by
  have hode := ax_satisfiesVacuumODE hcore
  obtain ⟨hr, hv, hb, _, _, _⟩ := ax_inner_tail_bounds hcore (by linarith)
  have hr_pos : 0 < axR ρ := by linarith
  have hev : axS =ᶠ[𝓝 ρ] fun s => 36 / 25 - 14 / 5 * axB s := by
    have hb_gt : (39 / 20 : ℝ) < axB ρ := by linarith [hb.2]
    have hρ_lt : ρ < -11 / 50 := by linarith
    filter_upwards [contDiff_axB.continuous.continuousAt.eventually (lt_mem_nhds hb_gt),
      gt_mem_nhds hρ_lt] with s hs_b hs_ρ
    exact axSCtrl_eq_inner_tail hs_ρ.le hs_b.le
  have hdS : HasDerivAt axS (-(14 / 5) *
      (((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) / axR ρ)) ρ := by
    have h1 := ((hasDerivAt_const ρ (36 / 25 : ℝ)).sub
      ((hode.deriv_B ρ).const_mul (14 / 5))).congr_of_eventuallyEq hev
    convert h1 using 1; ring
  rw [hdS.deriv]
  have hrew : axR ρ * (-(14 / 5) *
      (((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) / axR ρ)) =
      -(14 / 5) * ((2 * (axB ρ) ^ 3 - axB ρ * (axS ρ) ^ 2 / 2 - 3 * axB ρ / 2) * axRp ρ -
        (axB ρ) ^ 2 - (axS ρ) ^ 2 / 2 - 2 * axS ρ - 1 / 2) := by
    field_simp [hr_pos.ne']
  rw [hrew]
  have hS_eq : axS ρ = 36 / 25 - 14 / 5 * axB ρ :=
    axSCtrl_eq_inner_tail (by linarith) (by linarith [hb.2])
  have hb2 : (axB ρ) ^ 2 ≤ 9 := by nlinarith [hb.1, hb.2]
  have hb_abs : |axB ρ| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hb3 : |axB ρ| ^ 3 ≤ 27 := by
    calc |axB ρ| ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hb_abs 3
      _ = 27 := by norm_num
  have hb3_le : |(axB ρ) ^ 3| ≤ 27 := by simpa [abs_pow] using hb3
  have hS_abs : |axS ρ| ≤ 7 := by rw [hS_eq, abs_le]; constructor <;> linarith [hb.1, hb.2]
  have hS2 : (axS ρ) ^ 2 ≤ 49 := by nlinarith [sq_abs (axS ρ)]
  have hbs2_le : |axB ρ * (axS ρ) ^ 2| ≤ 147 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (axS ρ))]
    nlinarith [hb_abs, hS2, abs_nonneg (axB ρ), sq_nonneg (axS ρ)]
  rw [abs_le]
  constructor <;> nlinarith [(abs_le.mp hb3_le).1, (abs_le.mp hb3_le).2,
    (abs_le.mp hbs2_le).1, (abs_le.mp hbs2_le).2,
    (abs_le.mp hS_abs).1, (abs_le.mp hS_abs).2, hb.1, hb.2, hv.1, hv.2,
    sq_nonneg (axB ρ), sq_nonneg (axS ρ)]

/-- Full `HasAxisymmetricTwoEndedAFAsymptotics` bundle for `(axR, axRp, axD, axQ0, axB, axS)`. -/
def ax_hasTwoEndedAFAsymptotics (hcore : AxisymmetricCoreBounds) :
    HasAxisymmetricTwoEndedAFAsymptotics axCScale axADM axR axRp axD axQ0 axB axS := by
  have hADM := axADM_pos_and_bound hcore
  refine
    { c_scale_pos := axCScale_pos
      m_ADM_nonneg := hADM.1.le
      ρ_out := 7 / 2
      C_out := 1000
      C_out_pos := by norm_num
      outer_radius_diff := fun ρ hρ =>
        (ax_outer_radius_diff_le_eight hcore hρ).trans (by norm_num)
      outer_rp_bound := fun ρ hρ => by
        obtain ⟨_, hv, _, _, _, _⟩ := ax_outer_tail_bounds hcore hρ
        rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      outer_mass_bound := fun ρ hρ =>
        (ax_outer_mass_diff_le_one hcore hρ).trans (by norm_num)
      outer_tendsto_mass := tendsto_outer_mass_axADM hcore
      outer_B_bound := fun ρ hρ => by
        obtain ⟨_, _, hb, _, _, _⟩ := ax_outer_tail_bounds hcore hρ
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
      outer_S_bound := fun ρ hρ => by
        obtain ⟨_, _, hb, _, _, _⟩ := ax_outer_tail_bounds hcore hρ
        have hS_eq : axS ρ = 36 / 25 + 14 / 5 * axB ρ :=
          axSCtrl_eq_outer_tail (by linarith) (by linarith [hb.2])
        rw [hS_eq, abs_le]; constructor <;> linarith [hb.1, hb.2]
      outer_dS_bound := ax_outer_dS_bound hcore
      outer_d_decay := fun ρ hρ => by
        obtain ⟨hr, _, _, hd4, _, _⟩ := ax_outer_tail_bounds hcore hρ
        have hr_pos : 0 < axR ρ := by linarith
        rw [le_div_iff₀ (pow_pos hr_pos 3)]
        have hr1 : 1 ≤ axR ρ := by linarith
        nlinarith [abs_nonneg (axD ρ)]
      outer_q0_decay := fun ρ hρ => by
        obtain ⟨hr, _, _, _, hq3, _⟩ := ax_outer_tail_bounds hcore hρ
        have hr_pos : 0 < axR ρ := by linarith
        rw [le_div_iff₀ (pow_pos hr_pos 3)]
        linarith [mul_comm ((axR ρ) ^ 3) |axQ0 ρ|]
      ρ_in := -5
      c_in := axCIn
      C_in := 1000
      c_in_pos := axCIn_pos
      C_in_pos := by norm_num
      inner_radius_prod := fun ρ hρ =>
        (ax_inner_radius_prod_le_eight hcore hρ).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (isoRadiusOfRho_pos axCScale_pos axR ρ).le)
      inner_rp_bound := fun ρ hρ => by
        obtain ⟨_, hv, _, _, _, _⟩ := ax_inner_tail_bounds hcore (by linarith)
        rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      inner_mass_bound := fun ρ hρ =>
        (ax_inner_mass_sum_le_one hcore (by linarith)).trans (by norm_num)
      inner_B_bound := fun ρ hρ => by
        obtain ⟨_, _, hb, _, _, _⟩ := ax_inner_tail_bounds hcore (by linarith)
        rw [abs_le]; constructor <;> linarith [hb.1, hb.2]
      inner_S_bound := fun ρ hρ => by
        obtain ⟨_, _, hb, _, _, _⟩ := ax_inner_tail_bounds hcore (by linarith)
        have hS_eq : axS ρ = 36 / 25 - 14 / 5 * axB ρ :=
          axSCtrl_eq_inner_tail (by linarith) (by linarith [hb.2])
        rw [hS_eq, abs_le]; constructor <;> linarith [hb.1, hb.2]
      inner_dS_bound := ax_inner_dS_bound hcore
      inner_d_decay := fun ρ hρ => by
        obtain ⟨hr, _, _, hd4, _, _⟩ := ax_inner_tail_bounds hcore (by linarith)
        have hr_pos : 0 < axR ρ := by linarith
        rw [le_div_iff₀ (pow_pos hr_pos 3)]
        have hr1 : 1 ≤ axR ρ := by linarith
        nlinarith [abs_nonneg (axD ρ)]
      inner_q0_decay := fun ρ hρ => by
        obtain ⟨hr, _, _, _, hq3, _⟩ := ax_inner_tail_bounds hcore (by linarith)
        have hr_pos : 0 < axR ρ := by linarith
        rw [le_div_iff₀ (pow_pos hr_pos 3)]
        linarith [mul_comm ((axR ρ) ^ 3) |axQ0 ρ|] }

/-- Complete two-ended asymptotically flat pure-vacuum 3-initial-data theorem for the globally
integrated axisymmetric solution `(axisymmetricG3 axCScale axR, axisymmetricK3 ...)`. -/
theorem ax_isCompleteTwoEndedAFVacuumData3 (hcore : AxisymmetricCoreBounds) :
    IsCompleteTwoEndedAFVacuumData3
      (axisymmetricG3 axCScale axR)
      (axisymmetricK3 axCScale axR axD axQ0 axB axS)
      axADM 0 axADM :=
  isCompleteTwoEndedAFVacuumData3_axisymmetric
    (ax_satisfiesVacuumODE hcore) (ax_hasTwoEndedAFAsymptotics hcore)

end TruthMines.VacuumApparentHorizonPenrose
