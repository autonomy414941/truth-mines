/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Results.StationaryProperTimeMass.CoreTimeSeparationBridge

/-!
# Extremal Reissner–Nordström (Majumdar–Papapetrou, `M = 1`) Satisfiability Witness

Constructs the four-dimensional `M = 1` Majumdar–Papapetrou extremal Reissner–Nordström black hole
exterior on `E = ℝ × (ℝ³ \ {0})` (`Q = exteriorBall3 0 = {y ∈ ℝ³ | 0 < ‖y‖}`, with an infinite
cylindrical `κ = 0` degenerate throat as `r = ‖y‖ → 0⁺`):
$$g(t, y) = \mathrm{diag}\!\left(-\left(\frac{r}{r + 1}\right)^2,\ \left(\frac{r + 1}{r}\right)^2,
  \ \left(\frac{r + 1}{r}\right)^2,\ \left(\frac{r + 1}{r}\right)^2\right), \qquad r = \|y\| > 0,$$
as an explicit inhabitant of `SmoothStationaryMassDOC4`, machine-checking non-vacuity and joint
satisfiability of all 26 fields of `SmoothStationaryMassDOC4` (including `Ric_g(u, u) ≥ 0` on
timelike vectors, `M = 1 > 0` `O₂` end decay, compact causal diamonds via the pure-rational
tortoise barrier `r - 1 / r`, and two-way domain-of-outer-communications visibility).
-/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section

open Finset Filter Matrix Set
open scoped ContDiff Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryProperTimeMass

/-! ### 1. Radial Calculus on `E₀ = ℝ × (ℝ³ \ {0})` -/

/-- Spatial Euclidean radius `r(x) = ‖spatialProj4 x‖` on `ℝ⁴`. -/
def spatialRadius4 (x : Vec4) : ℝ :=
  ‖spatialProj4 x‖

/-- Spatial squared Euclidean radius `r²(x) = x₁² + x₂² + x₃²` on `ℝ⁴`. -/
def spatialRadSq4 (x : Vec4) : ℝ :=
  (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2

/-- Punctured stationary cylinder `E₀ = ℝ × (ℝ³ \ {0}) = stationaryCylinder4 (exteriorBall3 0)`. -/
abbrev puncturedCylinder4 : Set Vec4 :=
  stationaryCylinder4 (exteriorBall3 0)

private lemma basisVec4_apply (μ ν : Fin 4) :
    (basisVec4 μ : Vec4) ν = if ν = μ then 1 else 0 := by
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

private lemma spatialProj4_continuous : Continuous spatialProj4 := by
  unfold spatialProj4
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
  exact continuous_pi fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).continuous

private lemma isOpen_exteriorBall3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_norm

private lemma isOpen_puncturedCylinder4 : IsOpen puncturedCylinder4 :=
  (isOpen_exteriorBall3 0).preimage spatialProj4_continuous

private lemma spatialRadius4_eq_sqrt_radSq (x : Vec4) :
    spatialRadius4 x = Real.sqrt (spatialRadSq4 x) := by
  have hsq : ‖spatialProj4 x‖ ^ 2 = spatialRadSq4 x := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold spatialProj4 spatialRadSq4
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  unfold spatialRadius4
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma spatialRadSq4_eq_radius_sq (x : Vec4) :
    spatialRadSq4 x = (spatialRadius4 x) ^ 2 := by
  rw [spatialRadius4_eq_sqrt_radSq, Real.sq_sqrt]
  unfold spatialRadSq4
  positivity

private lemma spatialRadius4_pos_of_mem {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    0 < spatialRadius4 x := hx

private lemma spatialRadSq4_pos_of_mem {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    0 < spatialRadSq4 x := by
  rw [spatialRadSq4_eq_radius_sq]
  exact sq_pos_of_pos (spatialRadius4_pos_of_mem hx)

private lemma abs_spatial_coord_le_radius (x : Vec4) (i : Fin 3) :
    |x i.succ| ≤ spatialRadius4 x := by
  have hle : (x i.succ) ^ 2 ≤ (spatialRadius4 x) ^ 2 := by
    rw [← spatialRadSq4_eq_radius_sq]
    unfold spatialRadSq4
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h1 := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (show 0 ≤ spatialRadius4 x from norm_nonneg _)] at h1

private lemma contDiff_coord4 (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff

private lemma pderiv4_coord (μ ν : Fin 4) (x : Vec4) :
    pderiv4 μ (fun z : Vec4 => z ν) x = if ν = μ then 1 else 0 := by
  unfold pderiv4
  change fderiv ℝ (vec4CoordCLM ν) x (basisVec4 μ) = if ν = μ then 1 else 0
  rw [(vec4CoordCLM ν).fderiv]
  exact basisVec4_apply μ ν

private lemma pderiv4_const (μ : Fin 4) (c : ℝ) (x : Vec4) :
    pderiv4 μ (fun _ : Vec4 => c) x = 0 := by
  unfold pderiv4
  rw [fderiv_const_apply]
  simp

private lemma pderiv4_eq_of_eventuallyEq {f g : Vec4 → ℝ} {x : Vec4}
    (h : f =ᶠ[𝓝 x] g) (μ : Fin 4) :
    pderiv4 μ f x = pderiv4 μ g x := by
  unfold pderiv4
  rw [h.fderiv_eq]

private lemma contDiff_spatialRadSq4 : ContDiff ℝ (⊤ : ℕ∞) spatialRadSq4 := by
  unfold spatialRadSq4
  exact (((contDiff_coord4 1).pow 2).add ((contDiff_coord4 2).pow 2)).add ((contDiff_coord4 3).pow 2)

private lemma contDiffOn_spatialRadius4 : ContDiffOn ℝ (⊤ : ℕ∞) spatialRadius4 puncturedCylinder4 := by
  have heq : spatialRadius4 = Real.sqrt ∘ spatialRadSq4 := by
    funext x; exact spatialRadius4_eq_sqrt_radSq x
  rw [heq]
  intro x hx
  exact (contDiff_spatialRadSq4.contDiffAt.sqrt
    (ne_of_gt (spatialRadSq4_pos_of_mem hx))).contDiffWithinAt

private lemma hasFDerivAt_spatialRadSq4 (x : Vec4) :
    HasFDerivAt spatialRadSq4
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ) +
       (2 * x 2) • (EuclideanSpace.proj (2 : Fin 4) : Vec4 →L[ℝ] ℝ) +
       (2 * x 3) • (EuclideanSpace.proj (3 : Fin 4) : Vec4 →L[ℝ] ℝ)) x := by
  have hcoord : ∀ μ : Fin 4,
      HasFDerivAt (fun z : Vec4 => (z μ) ^ 2)
        ((2 * x μ) • (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ)) x := by
    intro μ
    have hp := ((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
    convert hp using 1
    · rfl
    · ext v
      change (2 * x μ) * v μ = ((2 : ℕ) • (x μ) ^ (2 - 1)) * v μ
      simp
  exact (((hcoord 1).add (hcoord 2)).add (hcoord 3)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)

private lemma pderiv4_spatialRadius4_zero {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    pderiv4 0 spatialRadius4 x = 0 := by
  have hsq_pos : 0 < spatialRadSq4 x := spatialRadSq4_pos_of_mem hx
  have hf : HasFDerivAt spatialRadius4
      ((1 / (2 * Real.sqrt (spatialRadSq4 x))) • fderiv ℝ spatialRadSq4 x) x := by
    have heq : spatialRadius4 = Real.sqrt ∘ spatialRadSq4 := by
      funext z; exact spatialRadius4_eq_sqrt_radSq z
    rw [heq]
    have h1 := (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).hasFDerivAt
    have h2 := contDiff_spatialRadSq4.differentiable (by simp) x |>.hasFDerivAt
    convert h1.comp x h2 using 1
    ext v; simp [ContinuousLinearMap.smulRight_apply]; ring
  unfold pderiv4
  rw [hf.fderiv, (hasFDerivAt_spatialRadSq4 x).fderiv]
  simp [basisVec4_apply]

private lemma pderiv4_spatialRadius4_succ {x : Vec4} (hx : x ∈ puncturedCylinder4) (i : Fin 3) :
    pderiv4 i.succ spatialRadius4 x = x i.succ / spatialRadius4 x := by
  have hr_pos : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have hsq_pos : 0 < spatialRadSq4 x := spatialRadSq4_pos_of_mem hx
  have hf : HasFDerivAt spatialRadius4
      ((1 / (2 * Real.sqrt (spatialRadSq4 x))) • fderiv ℝ spatialRadSq4 x) x := by
    have heq : spatialRadius4 = Real.sqrt ∘ spatialRadSq4 := by
      funext z; exact spatialRadius4_eq_sqrt_radSq z
    rw [heq]
    have h1 := (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).hasFDerivAt
    have h2 := contDiff_spatialRadSq4.differentiable (by simp) x |>.hasFDerivAt
    convert h1.comp x h2 using 1
    ext v; simp [ContinuousLinearMap.smulRight_apply]; ring
  unfold pderiv4
  rw [hf.fderiv, (hasFDerivAt_spatialRadSq4 x).fderiv, ← spatialRadius4_eq_sqrt_radSq]
  fin_cases i <;>
    simp [basisVec4_apply] <;>
    field_simp [ne_of_gt hr_pos]

private lemma pderiv4_radial_zero {φ : ℝ → ℝ} {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (hφ : DifferentiableAt ℝ φ (spatialRadius4 x)) :
    pderiv4 0 (fun z => φ (spatialRadius4 z)) x = 0 := by
  have hr_diff : DifferentiableAt ℝ spatialRadius4 x :=
    ((contDiffOn_spatialRadius4.contDiffAt (isOpen_puncturedCylinder4.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  unfold pderiv4
  have hcomp := (hφ.hasFDerivAt.comp x hr_diff.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ spatialRadius4) x (basisVec4 0) = 0
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change fderiv ℝ φ (spatialRadius4 x) (pderiv4 0 spatialRadius4 x) = 0
  rw [pderiv4_spatialRadius4_zero hx, map_zero]

private lemma pderiv4_radial_succ {φ : ℝ → ℝ} {d : ℝ} {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (hφ : HasDerivAt φ d (spatialRadius4 x)) (i : Fin 3) :
    pderiv4 i.succ (fun z => φ (spatialRadius4 z)) x = d * (x i.succ / spatialRadius4 x) := by
  have hr_diff : DifferentiableAt ℝ spatialRadius4 x :=
    ((contDiffOn_spatialRadius4.contDiffAt (isOpen_puncturedCylinder4.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  unfold pderiv4
  have hcomp := (hφ.hasFDerivAt.comp x hr_diff.hasFDerivAt).fderiv
  change fderiv ℝ (φ ∘ spatialRadius4) x (basisVec4 i.succ) = _
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change (ContinuousLinearMap.toSpanSingleton ℝ d) (pderiv4 i.succ spatialRadius4 x) = _
  rw [pderiv4_spatialRadius4_succ hx i]
  simp [ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-! ### 2. Majumdar–Papapetrou Metric (`M = 1`), Christoffel Symbols, and Timelike Convergence -/

private def mpF0 (r : ℝ) : ℝ :=
  (r / (r + 1)) ^ 2

private def mpF1 (r : ℝ) : ℝ :=
  ((r + 1) / r) ^ 2

/-- 4D `M = 1` Majumdar–Papapetrou extremal Reissner–Nordström metric field on `ℝ⁴`. -/
def extremalRNG4 (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := spatialRadius4 x
  Matrix.diagonal ![-mpF0 r, mpF1 r, mpF1 r, mpF1 r]

/-- Global time coordinate `ϑ(x) = x₀` on `E₀ = ℝ × (ℝ³ \ {0})`. -/
def extremalRNTheta4 (x : Vec4) : ℝ :=
  x 0

private lemma mpF0_pos {r : ℝ} (hr : 0 < r) : 0 < mpF0 r := by
  unfold mpF0; positivity

private lemma mpF1_pos {r : ℝ} (hr : 0 < r) : 0 < mpF1 r := by
  unfold mpF1; positivity

private lemma mpF0_mul_mpF1 {r : ℝ} (hr : 0 < r) : mpF0 r * mpF1 r = 1 := by
  unfold mpF0 mpF1
  have hr1 : r + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hr, hr1]

private lemma hasDerivAt_mpF0 {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpF0 (2 * r / (r + 1) ^ 3) r := by
  unfold mpF0
  have hr1 : r + 1 ≠ 0 := by linarith
  have hq : HasDerivAt (fun u : ℝ => u / (u + 1))
      ((1 * (r + 1) - r * 1) / (r + 1) ^ 2) r :=
    (hasDerivAt_id r).div ((hasDerivAt_id r).add_const 1) hr1
  convert hq.pow 2 using 1
  push_cast
  field_simp [hr1]
  ring

private lemma hasDerivAt_mpF1 {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpF1 (-2 * (r + 1) / r ^ 3) r := by
  unfold mpF1
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hq : HasDerivAt (fun u : ℝ => (u + 1) / u)
      ((1 * r - (r + 1) * 1) / r ^ 2) r :=
    ((hasDerivAt_id r).add_const 1).div (hasDerivAt_id r) hr0
  convert hq.pow 2 using 1
  push_cast
  field_simp [hr0]
  ring

private lemma extremalRNG4_inv_of_mem {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    (extremalRNG4 x)⁻¹ =
      Matrix.diagonal ![-mpF1 (spatialRadius4 x), mpF0 (spatialRadius4 x),
        mpF0 (spatialRadius4 x), mpF0 (spatialRadius4 x)] := by
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have hprod := mpF0_mul_mpF1 hr
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extremalRNG4, Matrix.mul_apply, Matrix.diagonal_apply] <;>
    nlinarith [hprod]

private lemma quadForm4_extremalRNG4 (x : Vec4) (v : Vec4) :
    quadForm4 (extremalRNG4 x) v =
      -mpF0 (spatialRadius4 x) * (v 0) ^ 2 +
        mpF1 (spatialRadius4 x) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
  unfold quadForm4 bilinForm4 extremalRNG4
  simp [Fin.sum_univ_four, Matrix.diagonal_apply]
  ring

private lemma extremalRNG4_apply_succ_succ (x : Vec4) (i : Fin 3) :
    extremalRNG4 x i.succ i.succ = mpF1 (spatialRadius4 x) := by
  fin_cases i <;> rfl

private lemma extremalRNG4_apply_of_ne (x : Vec4) {μ ν : Fin 4} (h : μ ≠ ν) :
    extremalRNG4 x μ ν = 0 := by
  simp [extremalRNG4, Matrix.diagonal_apply, h]

private lemma extremalRNG4_smooth :
    ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => extremalRNG4 x μ ν) puncturedCylinder4 := by
  have hf0_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => mpF0 (spatialRadius4 x)) puncturedCylinder4 := by
    unfold mpF0
    exact (contDiffOn_spatialRadius4.div (contDiffOn_spatialRadius4.add contDiffOn_const)
      fun x hx => by linarith [spatialRadius4_pos_of_mem hx]).pow 2
  have hf1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => mpF1 (spatialRadius4 x)) puncturedCylinder4 := by
    unfold mpF1
    exact ((contDiffOn_spatialRadius4.add contDiffOn_const).div contDiffOn_spatialRadius4
      fun x hx => ne_of_gt (spatialRadius4_pos_of_mem hx)).pow 2
  intro μ ν
  by_cases h : μ = ν
  · subst h
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact hf0_sm.neg
    · simp_rw [extremalRNG4_apply_succ_succ]
      exact hf1_sm
  · simp_rw [extremalRNG4_apply_of_ne _ h]
    exact contDiffOn_const

private lemma extremalRNG4_lorentzian :
    IsLorentzianMetric4 extremalRNG4 puncturedCylinder4 := by
  intro x hx
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have hf0 : 0 < mpF0 (spatialRadius4 x) := mpF0_pos hr
  have hf1 : 0 < mpF1 (spatialRadius4 x) := mpF1_pos hr
  refine ⟨Matrix.isSymm_diagonal _, ?_, ?_, ?_⟩
  · rw [extremalRNG4, Matrix.det_diagonal, Fin.prod_univ_four]
    change (-mpF0 (spatialRadius4 x)) * mpF1 (spatialRadius4 x) *
      mpF1 (spatialRadius4 x) * mpF1 (spatialRadius4 x) < 0
    have hpos : 0 < mpF0 (spatialRadius4 x) * (mpF1 (spatialRadius4 x)) ^ 3 := by positivity
    nlinarith
  · refine ⟨basisVec4 0, ?_⟩
    rw [quadForm4_extremalRNG4]
    simp only [basisVec4_apply]
    norm_num
    exact hf0
  · refine ⟨basisVec4 1, basisVec4 2, basisVec4 3, ?_⟩
    intro c₁ c₂ c₃ hor
    let w : Vec4 := c₁ • basisVec4 1 + c₂ • basisVec4 2 + c₃ • basisVec4 3
    change 0 < quadForm4 (extremalRNG4 x) w
    have hw0 : w 0 = 0 := by
      change c₁ * (basisVec4 1 : Vec4) 0 + c₂ * (basisVec4 2 : Vec4) 0 +
        c₃ * (basisVec4 3 : Vec4) 0 = 0
      simp [basisVec4_apply]
    have hw1 : w 1 = c₁ := by
      change c₁ * (basisVec4 1 : Vec4) 1 + c₂ * (basisVec4 2 : Vec4) 1 +
        c₃ * (basisVec4 3 : Vec4) 1 = c₁
      simp [basisVec4_apply]
    have hw2 : w 2 = c₂ := by
      change c₁ * (basisVec4 1 : Vec4) 2 + c₂ * (basisVec4 2 : Vec4) 2 +
        c₃ * (basisVec4 3 : Vec4) 2 = c₂
      simp [basisVec4_apply]
    have hw3 : w 3 = c₃ := by
      change c₁ * (basisVec4 1 : Vec4) 3 + c₂ * (basisVec4 2 : Vec4) 3 +
        c₃ * (basisVec4 3 : Vec4) 3 = c₃
      simp [basisVec4_apply]
    rw [quadForm4_extremalRNG4, hw0, hw1, hw2, hw3]
    have hcsq : 0 < c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
      rcases hor with h1 | h2 | h3
      · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg c₂, sq_nonneg c₃]
      · have := sq_pos_of_ne_zero h2; nlinarith [sq_nonneg c₁, sq_nonneg c₃]
      · have := sq_pos_of_ne_zero h3; nlinarith [sq_nonneg c₁, sq_nonneg c₂]
    nlinarith

private def mpAlpha (r : ℝ) : ℝ :=
  1 / (r ^ 2 * (r + 1))

private def mpBeta (r : ℝ) : ℝ :=
  r ^ 2 / (r + 1) ^ 5

private lemma hasDerivAt_mpAlpha {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpAlpha (-(3 * r + 2) / (r ^ 3 * (r + 1) ^ 2)) r := by
  unfold mpAlpha
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : r + 1 ≠ 0 := by linarith
  have hden_ne : r ^ 2 * (r + 1) ≠ 0 := by positivity
  have hden : HasDerivAt (fun u : ℝ => u ^ 2 * (u + 1))
      ((2 * r ^ 1 * 1) * (r + 1) + r ^ 2 * 1) r :=
    ((hasDerivAt_id r).pow 2).mul ((hasDerivAt_id r).add_const 1)
  have hq := (hasDerivAt_const r (1 : ℝ)).div hden hden_ne
  convert hq using 1
  field_simp [hr0, hr1]
  ring

private lemma hasDerivAt_mpBeta {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpBeta (r * (2 - 3 * r) / (r + 1) ^ 6) r := by
  unfold mpBeta
  have hr1 : r + 1 ≠ 0 := by linarith
  have hden_ne : (r + 1) ^ 5 ≠ 0 := pow_ne_zero 5 hr1
  have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r ^ 1 * 1) r := (hasDerivAt_id r).pow 2
  have hden : HasDerivAt (fun u : ℝ => (u + 1) ^ 5) (5 * (r + 1) ^ 4 * 1) r :=
    ((hasDerivAt_id r).add_const 1).pow 5
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hr1]
  ring

private lemma pderiv4_extremalRNG4_zero {x : Vec4} (hx : x ∈ puncturedCylinder4) (μ ν : Fin 4) :
    pderiv4 0 (fun z => extremalRNG4 z μ ν) x = 0 := by
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  by_cases h : μ = ν
  · subst h
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact pderiv4_radial_zero (φ := fun u => -mpF0 u) hx
        (hasDerivAt_mpF0 hr).neg.differentiableAt
    · simp_rw [extremalRNG4_apply_succ_succ]
      exact pderiv4_radial_zero hx (hasDerivAt_mpF1 hr).differentiableAt
  · simp_rw [extremalRNG4_apply_of_ne _ h]
    exact pderiv4_const 0 0 x

private lemma extremalRNG4_killing_T :
    IsKillingField4 stationaryVec4 extremalRNG4 puncturedCylinder4 := by
  intro x hx μ ν
  unfold lieDerivMetric4 stationaryVec4
  have hp_const : ∀ α σ : Fin 4, pderiv4 α (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) x = 0 :=
    fun α σ => pderiv4_const α _ x
  simp only [hp_const, mul_zero, Finset.sum_const_zero, add_zero]
  simp [Fin.sum_univ_four, basisVec4_apply, pderiv4_extremalRNG4_zero hx μ ν]

private lemma pderiv4_extremalRNG4_00_succ {x : Vec4} (hx : x ∈ puncturedCylinder4) (i : Fin 3) :
    pderiv4 i.succ (fun z => extremalRNG4 z 0 0) x =
      -2 * x i.succ / (spatialRadius4 x + 1) ^ 3 := by
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have heq : (fun z => extremalRNG4 z 0 0) = fun z => (-mpF0 (spatialRadius4 z)) := by
    funext z; simp [extremalRNG4]
  rw [heq]
  have hd := pderiv4_radial_succ (φ := fun u => -mpF0 u) hx (hasDerivAt_mpF0 hr).neg i
  dsimp only at hd
  rw [hd]
  have hr1 : spatialRadius4 x + 1 ≠ 0 := by linarith
  field_simp [ne_of_gt hr, hr1]

private lemma pderiv4_extremalRNG4_diag_succ {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (j i : Fin 3) :
    pderiv4 i.succ (fun z => extremalRNG4 z j.succ j.succ) x =
      -2 * (spatialRadius4 x + 1) * x i.succ / (spatialRadius4 x) ^ 4 := by
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have heq : (fun z => extremalRNG4 z j.succ j.succ) = fun z => mpF1 (spatialRadius4 z) := by
    funext z; fin_cases j <;> simp [extremalRNG4]
  rw [heq, pderiv4_radial_succ hx (hasDerivAt_mpF1 hr) i]
  field_simp [ne_of_gt hr]

private def mpGammaFormula (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  let r := spatialRadius4 x
  if σ = 0 then
    if μ = 0 ∧ ν ≠ 0 then x ν * mpAlpha r
    else if μ ≠ 0 ∧ ν = 0 then x μ * mpAlpha r
    else 0
  else
    if μ = 0 ∧ ν = 0 then x σ * mpBeta r
    else if μ ≠ 0 ∧ ν ≠ 0 then
      (-(if σ = ν then x μ else 0) -
       (if σ = μ then x ν else 0) +
       (if μ = ν then x σ else 0)) * mpAlpha r
    else 0

private lemma pderiv4_extremalRNG4_succ_succ {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (a b c : Fin 3) :
    pderiv4 a.succ (fun z => extremalRNG4 z b.succ c.succ) x =
      (if b = c then x a.succ else 0) *
        (-2 * (spatialRadius4 x + 1) / (spatialRadius4 x) ^ 4) := by
  by_cases hbc : b = c
  · subst hbc
    rw [pderiv4_extremalRNG4_diag_succ hx b a]
    simp only [↓reduceIte]
    ring
  · have hne : b.succ ≠ c.succ := fun h => hbc (Fin.succ_inj.mp h)
    have hfn : (fun z => extremalRNG4 z b.succ c.succ) = fun _ => 0 := by
      funext z; simp [extremalRNG4, hne]
    rw [hfn, pderiv4_const]
    simp [hbc]

private lemma vec4_cons_succ (a b : ℝ) (k : Fin 3) :
    (![a, b, b, b] : Fin 4 → ℝ) k.succ = b := by
  fin_cases k <;> rfl

private lemma christoffel4_extremalRNG4_eq {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (σ μ ν : Fin 4) :
    christoffel4 extremalRNG4 x σ μ ν = mpGammaFormula x σ μ ν := by
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have hr0 : spatialRadius4 x ≠ 0 := ne_of_gt hr
  have hr1 : spatialRadius4 x + 1 ≠ 0 := by linarith
  have pd0 := pderiv4_extremalRNG4_zero hx
  have pd00 := pderiv4_extremalRNG4_00_succ hx
  have pdss := pderiv4_extremalRNG4_succ_succ hx
  have pd_0s : ∀ (c : Fin 4) (k : Fin 3),
      pderiv4 c (fun z => extremalRNG4 z 0 k.succ) x = 0 := by
    intro c k
    have hfn : (fun z => extremalRNG4 z 0 k.succ) = fun _ => 0 := by
      funext z; simp [extremalRNG4, (Fin.succ_ne_zero k).symm]
    rw [hfn]; exact pderiv4_const c 0 x
  have pd_s0 : ∀ (c : Fin 4) (k : Fin 3),
      pderiv4 c (fun z => extremalRNG4 z k.succ 0) x = 0 := by
    intro c k
    have hfn : (fun z => extremalRNG4 z k.succ 0) = fun _ => 0 := by
      funext z; simp [extremalRNG4, Fin.succ_ne_zero k]
    rw [hfn]; exact pderiv4_const c 0 x
  unfold christoffel4
  rw [extremalRNG4_inv_of_mem hx, Finset.sum_eq_single σ
    (fun ρ _ hρ => by simp [Matrix.diagonal_apply, Ne.symm hρ])
    (fun h => absurd (Finset.mem_univ σ) h)]
  refine Fin.cases ?_ (fun k => ?_) σ
  · refine Fin.cases ?_ (fun i => ?_) μ
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp [Matrix.diagonal_apply, mpGammaFormula, pd0]
      · simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
          mpGammaFormula, Fin.succ_ne_zero, ne_eq, not_false_eq_true, and_self,
          pd0, pd_s0, pd00, mpF1, mpAlpha]
        field_simp [hr0, hr1]; ring
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.cons_val_zero,
          mpGammaFormula, Fin.succ_ne_zero, ne_eq, not_false_eq_true, not_true_eq_false,
          and_false, and_self, pd0, pd_s0, pd00, mpF1, mpAlpha]
        field_simp [hr0, hr1]; ring
      · simp [Matrix.diagonal_apply, mpGammaFormula, Fin.succ_ne_zero, pd0, pd_s0]
  · refine Fin.cases ?_ (fun i => ?_) μ
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp only [Matrix.diagonal_apply, ↓reduceIte, vec4_cons_succ,
          mpGammaFormula, Fin.succ_ne_zero, ne_eq, not_true_eq_false, and_self, and_false,
          pd_0s, pd00, mpF0, mpBeta]
        field_simp [hr0, hr1]; ring
      · simp [Matrix.diagonal_apply, mpGammaFormula, Fin.succ_ne_zero, pd0, pd_0s]
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp [Matrix.diagonal_apply, mpGammaFormula, Fin.succ_ne_zero, pd0, pd_0s, pd_s0]
      · simp only [Matrix.diagonal_apply, ↓reduceIte, vec4_cons_succ,
          mpGammaFormula, Fin.succ_ne_zero, ne_eq, not_false_eq_true, and_self,
          Fin.succ_inj, pdss, mpF0, mpAlpha]
        have hkj : (if k = j then x i.succ else 0) = (if j = k then x i.succ else 0) := by
          by_cases h : k = j <;> simp [h, eq_comm]
        have hki : (if k = i then x j.succ else 0) = (if i = k then x j.succ else 0) := by
          by_cases h : k = i <;> simp [h, eq_comm]
        rw [hkj, hki]
        field_simp [hr0, hr1]; ring

private lemma pderiv4_neg (μ : Fin 4) {f : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x) :
    pderiv4 μ (fun z => -f z) x = -pderiv4 μ f x := by
  unfold pderiv4
  have hneg : HasFDerivAt (fun z => -f z) (-fderiv ℝ f x) x := hf.hasFDerivAt.neg
  rw [hneg.fderiv]
  simp

private lemma pderiv4_coord_mul_radial_zero (i : Fin 3) {φ : ℝ → ℝ} {x : Vec4}
    (hx : x ∈ puncturedCylinder4) (hφ : DifferentiableAt ℝ φ (spatialRadius4 x)) :
    pderiv4 0 (fun z => z i.succ * φ (spatialRadius4 z)) x = 0 := by
  have hr_diff : DifferentiableAt ℝ spatialRadius4 x :=
    ((contDiffOn_spatialRadius4.contDiffAt (isOpen_puncturedCylinder4.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun z : Vec4 => z i.succ) x :=
    (contDiff_coord4 i.succ).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun z : Vec4 => φ (spatialRadius4 z)) x :=
    hφ.comp x hr_diff
  have hm : HasFDerivAt (fun z => z i.succ * φ (spatialRadius4 z))
      (x i.succ • fderiv ℝ (fun z => φ (spatialRadius4 z)) x +
        φ (spatialRadius4 x) • fderiv ℝ (fun z : Vec4 => z i.succ) x) x :=
    h1.hasFDerivAt.mul h2.hasFDerivAt
  unfold pderiv4
  rw [hm.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change x i.succ * pderiv4 0 (fun z => φ (spatialRadius4 z)) x +
      φ (spatialRadius4 x) * pderiv4 0 (fun z : Vec4 => z i.succ) x = 0
  rw [pderiv4_radial_zero hx hφ, pderiv4_coord]
  simp

private lemma pderiv4_coord_mul_radial_succ (m i : Fin 3) {φ : ℝ → ℝ} {d : ℝ} {x : Vec4}
    (hx : x ∈ puncturedCylinder4) (hφ : HasDerivAt φ d (spatialRadius4 x)) :
    pderiv4 m.succ (fun z => z i.succ * φ (spatialRadius4 z)) x =
      (if i = m then 1 else 0) * φ (spatialRadius4 x) +
        x i.succ * (d * (x m.succ / spatialRadius4 x)) := by
  have hr_diff : DifferentiableAt ℝ spatialRadius4 x :=
    ((contDiffOn_spatialRadius4.contDiffAt (isOpen_puncturedCylinder4.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have h1 : DifferentiableAt ℝ (fun z : Vec4 => z i.succ) x :=
    (contDiff_coord4 i.succ).differentiable (by simp) x
  have h2 : DifferentiableAt ℝ (fun z : Vec4 => φ (spatialRadius4 z)) x :=
    hφ.differentiableAt.comp x hr_diff
  have hm : HasFDerivAt (fun z => z i.succ * φ (spatialRadius4 z))
      (x i.succ • fderiv ℝ (fun z => φ (spatialRadius4 z)) x +
        φ (spatialRadius4 x) • fderiv ℝ (fun z : Vec4 => z i.succ) x) x :=
    h1.hasFDerivAt.mul h2.hasFDerivAt
  unfold pderiv4
  rw [hm.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  change x i.succ * pderiv4 m.succ (fun z => φ (spatialRadius4 z)) x +
      φ (spatialRadius4 x) * pderiv4 m.succ (fun z : Vec4 => z i.succ) x = _
  rw [pderiv4_radial_succ hx hφ m, pderiv4_coord]
  by_cases him : i = m
  · subst him; simp; ring
  · have hne : i.succ ≠ m.succ := fun h => him (Fin.succ_inj.mp h)
    simp [him, hne]

private lemma diffAt_coord_mul_mpAlpha (i : Fin 3) {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    DifferentiableAt ℝ (fun z : Vec4 => z i.succ * mpAlpha (spatialRadius4 z)) x := by
  have hr := spatialRadius4_pos_of_mem hx
  have hr_diff : DifferentiableAt ℝ spatialRadius4 x :=
    ((contDiffOn_spatialRadius4.contDiffAt (isOpen_puncturedCylinder4.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  exact ((contDiff_coord4 i.succ).differentiable (by simp) x).mul
    ((hasDerivAt_mpAlpha hr).differentiableAt.comp x hr_diff)

private lemma pderiv4_christoffel4_extremalRNG4_eq {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (α σ μ ν : Fin 4) :
    pderiv4 α (fun z => christoffel4 extremalRNG4 z σ μ ν) x =
      pderiv4 α (fun z => mpGammaFormula z σ μ ν) x := by
  refine pderiv4_eq_of_eventuallyEq ?_ α
  filter_upwards [isOpen_puncturedCylinder4.mem_nhds hx] with z hz
  exact christoffel4_extremalRNG4_eq hz σ μ ν

private def mpRicciFormula (x : Vec4) (μ ν : Fin 4) : ℝ :=
  let r := spatialRadius4 x
  if μ = 0 ∧ ν = 0 then r ^ 2 / (r + 1) ^ 6
  else if μ ≠ 0 ∧ ν ≠ 0 then
    ((if μ = ν then r ^ 2 else 0) - 2 * x μ * x ν) / (r ^ 4 * (r + 1) ^ 2)
  else 0

private lemma fin4_ne_iff :
    ((1 : Fin 4) = 0 ↔ False) ∧ ((2 : Fin 4) = 0 ↔ False) ∧ ((3 : Fin 4) = 0 ↔ False) ∧
    ((0 : Fin 4) = 1 ↔ False) ∧ ((0 : Fin 4) = 2 ↔ False) ∧ ((0 : Fin 4) = 3 ↔ False) ∧
    ((1 : Fin 4) = 2 ↔ False) ∧ ((2 : Fin 4) = 1 ↔ False) ∧ ((1 : Fin 4) = 3 ↔ False) ∧
    ((3 : Fin 4) = 1 ↔ False) ∧ ((2 : Fin 4) = 3 ↔ False) ∧ ((3 : Fin 4) = 2 ↔ False) := by
  decide

private lemma fin3_ne_iff :
    ((0 : Fin 3) = 1 ↔ False) ∧ ((1 : Fin 3) = 0 ↔ False) ∧
    ((0 : Fin 3) = 2 ↔ False) ∧ ((2 : Fin 3) = 0 ↔ False) ∧
    ((1 : Fin 3) = 2 ↔ False) ∧ ((2 : Fin 3) = 1 ↔ False) := by
  decide

private lemma pderiv4_neg_sub_add (α : Fin 4) {f₁ f₂ f₃ : Vec4 → ℝ} {x : Vec4}
    (h1 : DifferentiableAt ℝ f₁ x) (h2 : DifferentiableAt ℝ f₂ x) (h3 : DifferentiableAt ℝ f₃ x) :
    pderiv4 α (fun z => -f₁ z - f₂ z + f₃ z) x =
      -pderiv4 α f₁ x - pderiv4 α f₂ x + pderiv4 α f₃ x := by
  unfold pderiv4
  have hfd : HasFDerivAt (fun z => -f₁ z - f₂ z + f₃ z)
      (-fderiv ℝ f₁ x - fderiv ℝ f₂ x + fderiv ℝ f₃ x) x :=
    ((h1.hasFDerivAt.neg).sub h2.hasFDerivAt).add h3.hasFDerivAt
  rw [hfd.fderiv]
  simp

private lemma diffAt_ite_coord_mul_mpAlpha (P : Prop) [Decidable P] (i : Fin 3)
    {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    DifferentiableAt ℝ
      (fun z : Vec4 => if P then z i.succ * mpAlpha (spatialRadius4 z) else 0) x := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]; exact diffAt_coord_mul_mpAlpha i hx
  · simp only [hP, ↓reduceIte]; exact differentiableAt_const 0

private def mpAlpha1 (r : ℝ) : ℝ :=
  -(3 * r + 2) / (r ^ 4 * (r + 1) ^ 2)

private def mpBeta1 (r : ℝ) : ℝ :=
  (2 - 3 * r) / (r + 1) ^ 6

private def mpDCoordRadial (x : Vec4) (α c : Fin 4) (val val1 : ℝ) : ℝ :=
  if α = 0 then 0
  else (if c = α then 1 else 0) * val + x c * x α * val1

private lemma pderiv4_ite_coord_mul_mpAlpha (P : Prop) [Decidable P] (α : Fin 4) (i : Fin 3)
    {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    pderiv4 α (fun z : Vec4 => if P then z i.succ * mpAlpha (spatialRadius4 z) else 0) x =
      if P then
        mpDCoordRadial x α i.succ (mpAlpha (spatialRadius4 x)) (mpAlpha1 (spatialRadius4 x))
      else 0 := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte, mpDCoordRadial]
    refine Fin.cases ?_ (fun m => ?_) α
    · simp only [↓reduceIte]
      exact pderiv4_coord_mul_radial_zero i hx
        (hasDerivAt_mpAlpha (spatialRadius4_pos_of_mem hx)).differentiableAt
    · simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
      have hr := spatialRadius4_pos_of_mem hx
      rw [pderiv4_coord_mul_radial_succ m i hx (hasDerivAt_mpAlpha hr)]
      unfold mpAlpha1
      field_simp [ne_of_gt hr]
  · simp only [hP, ↓reduceIte]
    exact pderiv4_const α 0 x

private lemma pderiv4_coord_mul_mpBeta (α : Fin 4) (i : Fin 3)
    {x : Vec4} (hx : x ∈ puncturedCylinder4) :
    pderiv4 α (fun z : Vec4 => z i.succ * mpBeta (spatialRadius4 z)) x =
      mpDCoordRadial x α i.succ (mpBeta (spatialRadius4 x)) (mpBeta1 (spatialRadius4 x)) := by
  unfold mpDCoordRadial
  refine Fin.cases ?_ (fun m => ?_) α
  · simp only [↓reduceIte]
    exact pderiv4_coord_mul_radial_zero i hx
      (hasDerivAt_mpBeta (spatialRadius4_pos_of_mem hx)).differentiableAt
  · simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    have hr := spatialRadius4_pos_of_mem hx
    have hr1 : spatialRadius4 x + 1 ≠ 0 := by linarith
    rw [pderiv4_coord_mul_radial_succ m i hx (hasDerivAt_mpBeta hr)]
    unfold mpBeta1
    field_simp [ne_of_gt hr, hr1]

private def mpDGammaFormula (x : Vec4) (α σ μ ν : Fin 4) : ℝ :=
  let r := spatialRadius4 x
  let fα := mpAlpha r
  let fα1 := mpAlpha1 r
  let fβ := mpBeta r
  let fβ1 := mpBeta1 r
  if σ = 0 then
    if μ = 0 ∧ ν ≠ 0 then mpDCoordRadial x α ν fα fα1
    else if μ ≠ 0 ∧ ν = 0 then mpDCoordRadial x α μ fα fα1
    else 0
  else
    if μ = 0 ∧ ν = 0 then mpDCoordRadial x α σ fβ fβ1
    else if μ ≠ 0 ∧ ν ≠ 0 then
      -(if σ = ν then mpDCoordRadial x α μ fα fα1 else 0) -
       (if σ = μ then mpDCoordRadial x α ν fα fα1 else 0) +
       (if μ = ν then mpDCoordRadial x α σ fα fα1 else 0)
    else 0

private lemma pderiv4_mpGammaFormula_eq {x : Vec4} (hx : x ∈ puncturedCylinder4)
    (α σ μ ν : Fin 4) :
    pderiv4 α (fun z => mpGammaFormula z σ μ ν) x = mpDGammaFormula x α σ μ ν := by
  refine Fin.cases ?_ (fun k => ?_) σ
  · refine Fin.cases ?_ (fun i => ?_) μ
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp [mpGammaFormula, mpDGammaFormula, pderiv4_const]
      · simp only [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, ne_eq,
          not_false_eq_true, and_self, ↓reduceIte]
        simpa using pderiv4_ite_coord_mul_mpAlpha True α j hx
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp only [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, ne_eq,
          not_false_eq_true, not_true_eq_false, and_false, and_self, ↓reduceIte]
        simpa using pderiv4_ite_coord_mul_mpAlpha True α i hx
      · simp [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, pderiv4_const]
  · refine Fin.cases ?_ (fun i => ?_) μ
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp only [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, ↓reduceIte]
        exact pderiv4_coord_mul_mpBeta α k hx
      · simp [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, pderiv4_const]
    · refine Fin.cases ?_ (fun j => ?_) ν
      · simp [mpGammaFormula, mpDGammaFormula, Fin.succ_ne_zero, pderiv4_const]
      · have hfn : (fun z : Vec4 => mpGammaFormula z k.succ i.succ j.succ) =
            fun z : Vec4 =>
              -(if k.succ = j.succ then z i.succ * mpAlpha (spatialRadius4 z) else 0) -
               (if k.succ = i.succ then z j.succ * mpAlpha (spatialRadius4 z) else 0) +
               (if i.succ = j.succ then z k.succ * mpAlpha (spatialRadius4 z) else 0) := by
          funext z
          simp only [mpGammaFormula, Fin.succ_ne_zero, ne_eq, not_false_eq_true, and_self,
            ↓reduceIte, add_mul, sub_mul, neg_mul, ite_mul, zero_mul]
        rw [hfn]
        have hd1 := diffAt_ite_coord_mul_mpAlpha (k.succ = j.succ) i hx
        have hd2 := diffAt_ite_coord_mul_mpAlpha (k.succ = i.succ) j hx
        have hd3 := diffAt_ite_coord_mul_mpAlpha (i.succ = j.succ) k hx
        rw [pderiv4_neg_sub_add α hd1 hd2 hd3,
          pderiv4_ite_coord_mul_mpAlpha _ α i hx,
          pderiv4_ite_coord_mul_mpAlpha _ α j hx,
          pderiv4_ite_coord_mul_mpAlpha _ α k hx]
        simp only [mpDGammaFormula, Fin.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

private lemma ricci4_extremalRNG4_eq {x : Vec4} (hx : x ∈ puncturedCylinder4) (μ ν : Fin 4) :
    ricci4 extremalRNG4 x μ ν = mpRicciFormula x μ ν := by
  have hr_orig : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  have hrad_orig : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = (spatialRadius4 x) ^ 2 :=
    spatialRadSq4_eq_radius_sq x
  unfold ricci4 riemann4
  simp only [pderiv4_christoffel4_extremalRNG4_eq hx, pderiv4_mpGammaFormula_eq hx,
    christoffel4_extremalRNG4_eq hx]
  dsimp only [mpDGammaFormula, mpDCoordRadial, mpGammaFormula, mpRicciFormula]
  fin_cases μ <;> fin_cases ν
  all_goals
    simp only [Fin.sum_univ_four, Fin.zero_eta,
      show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
      show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
      eq_self, fin4_ne_iff,
      ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
      true_and, and_true, one_mul, zero_mul, mul_zero, zero_sub, sub_zero, zero_add, add_zero]
    generalize spatialRadius4 x = r at hr_orig hrad_orig ⊢
    generalize x 1 = x1 at hrad_orig ⊢
    generalize x 2 = x2 at hrad_orig ⊢
    generalize x 3 = x3 at hrad_orig ⊢
    generalize hα_g : mpAlpha r = α
    generalize hβ_g : mpBeta r = β
    generalize hα1_g : mpAlpha1 r = α1
    generalize hβ1_g : mpBeta1 r = β1
    have hr0 : r ≠ 0 := ne_of_gt hr_orig
    have hr1 : r + 1 ≠ 0 := by linarith
    have hx3_sq : x3 ^ 2 = r ^ 2 - x1 ^ 2 - x2 ^ 2 := by linarith [hrad_orig]
    have hx3_mul : 2 * x3 * x3 = 2 * x3 ^ 2 := by ring
    conv_lhs => ring_nf
    try rw [hx3_mul]
    try rw [hx3_sq]
    try (
      subst hα_g; subst hβ_g; subst hα1_g; subst hβ1_g
      dsimp only [mpAlpha, mpBeta, mpAlpha1, mpBeta1]
      field_simp [hr0, hr1]
      try ring)

private lemma extremalRNG4_timelike_convergence :
    SatisfiesTimelikeConvergence4 extremalRNG4 puncturedCylinder4 where
  open_domain := isOpen_puncturedCylinder4
  smooth := extremalRNG4_smooth
  lorentzian := extremalRNG4_lorentzian
  timelike_ricci_nonneg := by
    intro x hx u hu_tl
    have hr_orig : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
    have hrad_orig : (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 = (spatialRadius4 x) ^ 2 :=
      spatialRadSq4_eq_radius_sq x
    have hric_eq : ricciQuadForm4 extremalRNG4 x u =
        -quadForm4 (extremalRNG4 x) u / (spatialRadius4 x + 1) ^ 4 +
          2 * ((x 1 * u 2 - x 2 * u 1) ^ 2 +
               (x 2 * u 3 - x 3 * u 2) ^ 2 +
               (x 3 * u 1 - x 1 * u 3) ^ 2) /
            ((spatialRadius4 x) ^ 4 * (spatialRadius4 x + 1) ^ 2) := by
      unfold ricciQuadForm4
      simp only [ricci4_extremalRNG4_eq hx, quadForm4_extremalRNG4, Fin.sum_univ_four,
        mpRicciFormula, mpF0, mpF1, eq_self, fin4_ne_iff, ne_eq, not_true_eq_false,
        not_false_eq_true, and_self, and_false, false_and, ↓reduceIte]
      generalize spatialRadius4 x = r at hr_orig hrad_orig ⊢
      generalize x 1 = x1 at hrad_orig ⊢
      generalize x 2 = x2 at hrad_orig ⊢
      generalize x 3 = x3 at hrad_orig ⊢
      generalize u 0 = u0
      generalize u 1 = u1
      generalize u 2 = u2
      generalize u 3 = u3
      have hr0 : r ≠ 0 := ne_of_gt hr_orig
      have hr1 : r + 1 ≠ 0 := by linarith
      have hx3_sq : x3 ^ 2 = r ^ 2 - x1 ^ 2 - x2 ^ 2 := by linarith [hrad_orig]
      field_simp [hr0, hr1]
      ring_nf
      rw [hx3_sq]
      ring
    rw [hric_eq]
    have h1 : 0 < -quadForm4 (extremalRNG4 x) u / (spatialRadius4 x + 1) ^ 4 :=
      div_pos (neg_pos.mpr hu_tl) (by positivity)
    have h2 : 0 ≤ 2 * ((x 1 * u 2 - x 2 * u 1) ^ 2 +
        (x 2 * u 3 - x 3 * u 2) ^ 2 +
        (x 3 * u 1 - x 1 * u 3) ^ 2) /
          ((spatialRadius4 x) ^ 4 * (spatialRadius4 x + 1) ^ 2) := by
      positivity
    linarith

/-! ### 3. `O₂` Asymptotic Mass Decay (`M = 1`), Diamond Compactness, and Two-Way DOC Visibility -/

private lemma stationaryEndMap4_zero_id_eq :
    stationaryEndMap4 (fun _ => 0) id = id := by
  set_option backward.isDefEq.respectTransparency false in
  funext x
  set_option backward.isDefEq.respectTransparency false in
  ext μ
  unfold stationaryEndMap4 spacetimePoint4 spatialProj4
  set_option backward.isDefEq.respectTransparency false in
  change (Fin.cases (x 0 + 0) (fun i : Fin 3 => x i.succ) : Fin 4 → ℝ) μ = x μ
  fin_cases μ
  · simp
  · rfl
  · rfl
  · rfl

private lemma jacobianMat4_id_eq_one (x : Vec4) :
    jacobianMat4 id x = 1 := by
  ext m a
  unfold jacobianMat4 pderiv4
  have hfn : (fun z : Vec4 => (id z).ofLp m) = fun z : Vec4 => vec4CoordCLM m z := rfl
  rw [hfn, (vec4CoordCLM m).fderiv]
  change (basisVec4 a : Vec4) m = (1 : Matrix (Fin 4) (Fin 4) ℝ) m a
  rw [basisVec4_apply, Matrix.one_apply]

private lemma pullbackSym2_4_zero_id_extremalRNG4 :
    pullbackSym2_4 (stationaryEndMap4 (fun _ => 0) id) extremalRNG4 = extremalRNG4 := by
  rw [stationaryEndMap4_zero_id_eq]
  funext x
  unfold pullbackSym2_4
  rw [jacobianMat4_id_eq_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rfl

private def mpH00Radial (r : ℝ) : ℝ :=
  -(3 * r + 2) / (r * (r + 1) ^ 2)

private def mpH00D1Radial (r : ℝ) : ℝ :=
  2 * (3 * r ^ 2 + 3 * r + 1) / (r ^ 3 * (r + 1) ^ 3)

private lemma hasDerivAt_mpH00Radial {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpH00Radial (mpH00D1Radial r * r) r := by
  unfold mpH00Radial mpH00D1Radial
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : r + 1 ≠ 0 := by linarith
  have hden_ne : r * (r + 1) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun u : ℝ => -(3 * u + 2)) (-3) r := by
    have h1 := (((hasDerivAt_id' r).const_mul 3).add_const 2).neg
    convert h1 using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u * (u + 1) ^ 2)
      (1 * (r + 1) ^ 2 + r * (2 * (r + 1) ^ 1 * 1)) r :=
    (hasDerivAt_id' r).mul (((hasDerivAt_id' r).add_const 1).pow 2)
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hr0, hr1]
  ring

private lemma hasDerivAt_mpH00D1Radial {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpH00D1Radial
      (-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) / (r ^ 4 * (r + 1) ^ 4)) r := by
  unfold mpH00D1Radial
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr1 : r + 1 ≠ 0 := by linarith
  have hden_ne : r ^ 3 * (r + 1) ^ 3 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun u : ℝ => 2 * (3 * u ^ 2 + 3 * u + 1)) (2 * (6 * r + 3)) r := by
    have h1 : HasDerivAt (fun u : ℝ => 3 * u ^ 2) (3 * (2 * r ^ 1 * 1)) r :=
      ((hasDerivAt_id' r).pow 2).const_mul 3
    have h2 : HasDerivAt (fun u : ℝ => 3 * u) (3 * 1) r := (hasDerivAt_id' r).const_mul 3
    convert ((h1.add h2).add_const 1).const_mul 2 using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u ^ 3 * (u + 1) ^ 3)
      ((3 * r ^ 2 * 1) * (r + 1) ^ 3 + r ^ 3 * (3 * (r + 1) ^ 2 * 1)) r :=
    ((hasDerivAt_id' r).pow 3).mul (((hasDerivAt_id' r).add_const 1).pow 3)
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hr0, hr1]
  ring

private def mpHijRadial (r : ℝ) : ℝ :=
  (2 * r + 1) / r ^ 2

private def mpHijD1Radial (r : ℝ) : ℝ :=
  -2 * (r + 1) / r ^ 4

private lemma hasDerivAt_mpHijRadial {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpHijRadial (mpHijD1Radial r * r) r := by
  unfold mpHijRadial mpHijD1Radial
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hden_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hnum : HasDerivAt (fun u : ℝ => 2 * u + 1) 2 r := by
    have h1 := ((hasDerivAt_id' r).const_mul 2).add_const 1
    convert h1 using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u ^ 2) (2 * r ^ 1 * 1) r := (hasDerivAt_id' r).pow 2
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hr0]
  ring

private lemma hasDerivAt_mpHijD1Radial {r : ℝ} (hr : 0 < r) :
    HasDerivAt mpHijD1Radial (2 * (3 * r + 4) / r ^ 5) r := by
  unfold mpHijD1Radial
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hden_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr0
  have hnum : HasDerivAt (fun u : ℝ => -2 * (u + 1)) (-2) r := by
    have h1 := ((hasDerivAt_id' r).add_const 1).const_mul (-2)
    convert h1 using 1
    ring
  have hden : HasDerivAt (fun u : ℝ => u ^ 4) (4 * r ^ 3 * 1) r := (hasDerivAt_id' r).pow 4
  have hq := hnum.div hden hden_ne
  convert hq using 1
  field_simp [hr0]
  ring

private lemma extremalRNG4_asymptotic_mass_decay :
    let g_end : Sym2Field4 := pullbackSym2_4 (stationaryEndMap4 (fun _ => 0) id) extremalRNG4
    let h₀₀ : Vec4 → ℝ := fun z => g_end z 0 0 - newtonianTimeComponent4 1 z
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 1),
      let r : ℝ := ‖spatialProj4 x‖
      |h₀₀ x| ≤ 200 / r ^ 2 ∧
      (∀ k : Fin 3, |pderiv4 k.succ h₀₀ x| ≤ 200 / r ^ 3) ∧
      (∀ j k : Fin 3, |pderiv4 j.succ (pderiv4 k.succ h₀₀) x| ≤ 200 / r ^ 4) ∧
      (∀ i : Fin 3, |g_end x 0 i.succ| ≤ 200 / r ^ 2) ∧
      (∀ k i : Fin 3, |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ 200 / r ^ 3) ∧
      (∀ j k i : Fin 3,
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ 200 / r ^ 4) ∧
      (∀ i l : Fin 3, |g_end x i.succ l.succ - minkowskiMat4 i.succ l.succ| ≤ 200 / r) ∧
      (∀ k i l : Fin 3,
        |pderiv4 k.succ (fun z => g_end z i.succ l.succ) x| ≤ 200 / r ^ 2) ∧
      (∀ j k i l : Fin 3,
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z i.succ l.succ)) x| ≤ 200 / r ^ 3) := by
  dsimp only
  rw [pullbackSym2_4_zero_id_extremalRNG4]
  have hsub : stationaryCylinder4 (exteriorBall3 1) ⊆ puncturedCylinder4 := by
    intro z hz
    change 0 < ‖spatialProj4 z‖
    have hz' : 1 < ‖spatialProj4 z‖ := hz
    exact lt_trans zero_lt_one hz'
  have h00_eq : ∀ z ∈ puncturedCylinder4,
      extremalRNG4 z 0 0 - newtonianTimeComponent4 1 z = mpH00Radial (spatialRadius4 z) := by
    intro z hz
    have hrz : 0 < spatialRadius4 z := spatialRadius4_pos_of_mem hz
    have hr1 : spatialRadius4 z + 1 ≠ 0 := by linarith
    unfold extremalRNG4 newtonianTimeComponent4 mpF0 mpH00Radial
    unfold spatialRadius4 at hrz hr1 ⊢
    simp only [Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, ↓reduceIte]
    field_simp [ne_of_gt hrz, hr1]
    ring
  have h00_d1_eq : ∀ z ∈ puncturedCylinder4, ∀ k : Fin 3,
      pderiv4 k.succ (fun w => extremalRNG4 w 0 0 - newtonianTimeComponent4 1 w) z =
        z k.succ * mpH00D1Radial (spatialRadius4 z) := by
    intro z hz k
    have hrz : 0 < spatialRadius4 z := spatialRadius4_pos_of_mem hz
    have hev : (fun w => extremalRNG4 w 0 0 - newtonianTimeComponent4 1 w) =ᶠ[𝓝 z]
        (fun w => mpH00Radial (spatialRadius4 w)) := by
      filter_upwards [isOpen_puncturedCylinder4.mem_nhds hz] with w hw
      exact h00_eq w hw
    rw [pderiv4_eq_of_eventuallyEq hev k.succ, pderiv4_radial_succ hz (hasDerivAt_mpH00Radial hrz) k]
    field_simp [ne_of_gt hrz]
  have hij_d1_eq : ∀ z ∈ puncturedCylinder4, ∀ k i : Fin 3,
      pderiv4 k.succ (fun w => extremalRNG4 w i.succ i.succ) z =
        z k.succ * mpHijD1Radial (spatialRadius4 z) := by
    intro z hz k i
    have hrz : 0 < spatialRadius4 z := spatialRadius4_pos_of_mem hz
    rw [pderiv4_extremalRNG4_diag_succ hz i k]
    unfold mpHijD1Radial
    ring
  intro x hx
  have hx0 : x ∈ puncturedCylinder4 := hsub hx
  set r : ℝ := ‖spatialProj4 x‖
  have hr_sr : spatialRadius4 x = r := rfl
  have hr1_gt : 1 < r := hx
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1_gt
  have hr0 : r ≠ 0 := ne_of_gt hr_pos
  have hrp1_pos : 0 < r + 1 := by linarith
  have hr2_gt : 1 < r ^ 2 := by nlinarith [hr1_gt]
  have hr3_gt : 1 < r ^ 3 := by nlinarith [hr1_gt, hr2_gt]
  have hoff0 : ∀ i : Fin 3, (fun z : Vec4 => extremalRNG4 z 0 i.succ) = fun _ => 0 := by
    intro i; funext z; fin_cases i <;> simp [extremalRNG4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `|h₀₀ x| ≤ 200 / r^2`
    rw [h00_eq x hx0, hr_sr]
    unfold mpH00Radial
    rw [abs_div, abs_of_neg (show -(3 * r + 2) < 0 by linarith), neg_neg,
      abs_of_pos (show 0 < r * (r + 1) ^ 2 by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hr1_gt]
  · -- `|∂_k h₀₀ x| ≤ 200 / r^3`
    intro k
    rw [h00_d1_eq x hx0 k, hr_sr]
    unfold mpH00D1Radial
    have hk_abs : |x k.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x k
    have hnum_pos : 0 < 2 * (3 * r ^ 2 + 3 * r + 1) := by nlinarith [hr_pos]
    rw [abs_mul, abs_div, abs_of_pos hnum_pos,
      abs_of_pos (show 0 < r ^ 3 * (r + 1) ^ 3 by positivity),
      mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_le : |x k.succ| * (2 * (3 * r ^ 2 + 3 * r + 1)) ≤ r * (2 * (3 * r ^ 2 + 3 * r + 1)) :=
      mul_le_mul_of_nonneg_right hk_abs (le_of_lt hnum_pos)
    have hpoly : r * (2 * (3 * r ^ 2 + 3 * r + 1)) * r ^ 3 ≤ 200 * (r ^ 3 * (r + 1) ^ 3) := by
      nlinarith [hr2_gt, hr3_gt]
    nlinarith [show 0 < r ^ 3 by positivity]
  · -- `|∂_j ∂_k h₀₀ x| ≤ 200 / r^4`
    intro j k
    have hev : pderiv4 k.succ (fun w => extremalRNG4 w 0 0 - newtonianTimeComponent4 1 w) =ᶠ[𝓝 x]
        (fun w => w k.succ * mpH00D1Radial (spatialRadius4 w)) := by
      filter_upwards [isOpen_puncturedCylinder4.mem_nhds hx0] with w hw
      exact h00_d1_eq w hw k
    have hd_h00 : HasDerivAt mpH00D1Radial
        (-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) / (r ^ 4 * (r + 1) ^ 4))
        (spatialRadius4 x) := by
      rw [hr_sr]; exact hasDerivAt_mpH00D1Radial hr_pos
    rw [pderiv4_eq_of_eventuallyEq hev j.succ,
      pderiv4_coord_mul_radial_succ j k hx0 hd_h00,
      hr_sr]
    have hj_abs : |x j.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x j
    have hk_abs : |x k.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x k
    have hterm1 : |(if k = j then (1 : ℝ) else 0) * mpH00D1Radial r| ≤ 14 / r ^ 4 := by
      have hif : |(if k = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      rw [abs_mul]
      have hm_pos : 0 < mpH00D1Radial r := by
        unfold mpH00D1Radial
        exact div_pos (by nlinarith [hr_pos]) (by positivity)
      rw [abs_of_pos hm_pos]
      calc |(if k = j then (1 : ℝ) else 0)| * mpH00D1Radial r
          ≤ 1 * mpH00D1Radial r := mul_le_mul_of_nonneg_right hif (le_of_lt hm_pos)
        _ = 2 * (3 * r ^ 2 + 3 * r + 1) / (r ^ 3 * (r + 1) ^ 3) := by unfold mpH00D1Radial; ring
        _ ≤ 14 / r ^ 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hr2_gt, hr3_gt]
    have hterm2 : |x k.succ * ((-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) /
        (r ^ 4 * (r + 1) ^ 4)) * (x j.succ / r))| ≤ 90 / r ^ 4 := by
      have heq_t : x k.succ * ((-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) /
          (r ^ 4 * (r + 1) ^ 4)) * (x j.succ / r)) =
        -(x k.succ * x j.succ * (6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1)) /
          (r ^ 5 * (r + 1) ^ 4)) := by
        field_simp [hr0]
      have hnum2_pos : 0 < 6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) := by
        have : 0 < 2 * r ^ 2 + 2 * r + 1 := by nlinarith [hr_pos]
        positivity
      rw [heq_t, abs_neg, abs_div, abs_mul, abs_mul,
        abs_of_pos hnum2_pos,
        abs_of_pos (show 0 < r ^ 5 * (r + 1) ^ 4 by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hjk : |x k.succ| * |x j.succ| ≤ r ^ 2 := by nlinarith [abs_nonneg (x k.succ), abs_nonneg (x j.succ)]
      have hmul1 : |x k.succ| * |x j.succ| * (6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1)) ≤
          r ^ 2 * (6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1)) :=
        mul_le_mul_of_nonneg_right hjk (le_of_lt hnum2_pos)
      have hpoly : r ^ 2 * (6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1)) * r ^ 4 ≤
          90 * (r ^ 5 * (r + 1) ^ 4) := by
        have hr4_gt : 1 < r ^ 4 := by nlinarith [hr1_gt, hr3_gt]
        have hr5_gt : 1 < r ^ 5 := by nlinarith [hr1_gt, hr4_gt]
        nlinarith [hr2_gt, hr3_gt, hr4_gt, hr5_gt]
      nlinarith [show 0 < r ^ 4 by positivity]
    calc |(if k = j then (1 : ℝ) else 0) * mpH00D1Radial r +
            x k.succ * ((-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) /
              (r ^ 4 * (r + 1) ^ 4)) * (x j.succ / r))|
        ≤ |(if k = j then (1 : ℝ) else 0) * mpH00D1Radial r| +
            |x k.succ * ((-6 * (2 * r + 1) * (2 * r ^ 2 + 2 * r + 1) /
              (r ^ 4 * (r + 1) ^ 4)) * (x j.succ / r))| := abs_add_le _ _
      _ ≤ 14 / r ^ 4 + 90 / r ^ 4 := add_le_add hterm1 hterm2
      _ ≤ 200 / r ^ 4 := by
          have : 0 < r ^ 4 := by positivity
          linarith [show (14 : ℝ) / r ^ 4 + 90 / r ^ 4 = 104 / r ^ 4 by ring,
            div_le_div_of_nonneg_right (show (104 : ℝ) ≤ 200 by norm_num) (le_of_lt this)]
  · -- `|g_end x 0 i.succ| ≤ 200 / r^2`
    intro i; rw [congr_fun (hoff0 i) x, abs_zero]; positivity
  · -- `|∂_k g_end x 0 i.succ| ≤ 200 / r^3`
    intro k i; rw [hoff0 i, pderiv4_const, abs_zero]; positivity
  · -- `|∂_j ∂_k g_end x 0 i.succ| ≤ 200 / r^4`
    intro j k i
    have hfn : pderiv4 k.succ (fun z => extremalRNG4 z 0 i.succ) = fun _ => 0 := by
      funext z; rw [hoff0 i, pderiv4_const]
    rw [hfn, pderiv4_const, abs_zero]; positivity
  · -- `|g_end x i.succ l.succ - δ_{il}| ≤ 200 / r`
    intro i l
    by_cases hil : i = l
    · subst hil
      have hdiag : extremalRNG4 x i.succ i.succ - minkowskiMat4 i.succ i.succ = (2 * r + 1) / r ^ 2 := by
        fin_cases i <;>
          simp [extremalRNG4, minkowskiMat4, mpF1, Matrix.diagonal_apply] <;>
          (change ((r + 1) / r) ^ 2 - 1 = (2 * r + 1) / r ^ 2; field_simp [hr0]; ring)
      rw [hdiag, abs_div, abs_of_pos (show 0 < 2 * r + 1 by linarith),
        abs_of_pos (show 0 < r ^ 2 by positivity), div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    · have hne : i.succ ≠ l.succ := fun h => hil (Fin.succ_inj.mp h)
      simp only [extremalRNG4, minkowskiMat4, Matrix.diagonal_apply, hne, ↓reduceIte, sub_zero,
        abs_zero]
      positivity
  · -- `|∂_k g_end x i.succ l.succ| ≤ 200 / r^2`
    intro k i l
    by_cases hil : i = l
    · subst hil
      rw [hij_d1_eq x hx0 k i, hr_sr]
      unfold mpHijD1Radial
      have hk_abs : |x k.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x k
      rw [abs_mul, abs_div, abs_of_neg (show -2 * (r + 1) < 0 by linarith),
        abs_of_pos (show 0 < r ^ 4 by positivity), mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1_le : |x k.succ| * -(-2 * (r + 1)) ≤ r * (2 * (r + 1)) := by
        have h1 : -(-2 * (r + 1)) = 2 * (r + 1) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right hk_abs (by positivity)
      have h2_le : r * (2 * (r + 1)) * r ^ 2 ≤ 200 * r ^ 4 := by
        nlinarith [hr3_gt]
      nlinarith [show 0 < r ^ 2 by positivity, h1_le, h2_le]
    · have hne : i.succ ≠ l.succ := fun h => hil (Fin.succ_inj.mp h)
      have hfn : (fun z => extremalRNG4 z i.succ l.succ) = fun _ => 0 := by
        funext z; simp [extremalRNG4, hne]
      rw [hfn, pderiv4_const, abs_zero]; positivity
  · -- `|∂_j ∂_k g_end x i.succ l.succ| ≤ 200 / r^3`
    intro j k i l
    by_cases hil : i = l
    · subst hil
      have hev : pderiv4 k.succ (fun w => extremalRNG4 w i.succ i.succ) =ᶠ[𝓝 x]
          (fun w => w k.succ * mpHijD1Radial (spatialRadius4 w)) := by
        filter_upwards [isOpen_puncturedCylinder4.mem_nhds hx0] with w hw
        exact hij_d1_eq w hw k i
      rw [pderiv4_eq_of_eventuallyEq hev j.succ,
        pderiv4_coord_mul_radial_succ j k hx0 (by simpa [hr_sr] using hasDerivAt_mpHijD1Radial hr_pos),
        hr_sr]
      have hj_abs : |x j.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x j
      have hk_abs : |x k.succ| ≤ r := by simpa [hr_sr] using abs_spatial_coord_le_radius x k
      have hterm1 : |(if k = j then (1 : ℝ) else 0) * mpHijD1Radial r| ≤ 4 / r ^ 3 := by
        have hif : |(if k = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        rw [abs_mul]
        have hm_neg : mpHijD1Radial r < 0 := by
          unfold mpHijD1Radial
          exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        rw [abs_of_neg hm_neg]
        calc |(if k = j then (1 : ℝ) else 0)| * -mpHijD1Radial r
            ≤ 1 * -mpHijD1Radial r := mul_le_mul_of_nonneg_right hif (by linarith)
          _ = 2 * (r + 1) / r ^ 4 := by unfold mpHijD1Radial; ring
          _ ≤ 4 / r ^ 3 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : r ^ 3 > 0 := by positivity
              nlinarith
      have hterm2 : |x k.succ * ((2 * (3 * r + 4) / r ^ 5) * (x j.succ / r))| ≤ 14 / r ^ 3 := by
        have heq_t : x k.succ * ((2 * (3 * r + 4) / r ^ 5) * (x j.succ / r)) =
            x k.succ * x j.succ * (2 * (3 * r + 4)) / r ^ 6 := by
          field_simp [hr0]
        rw [heq_t, abs_div, abs_mul, abs_mul,
          abs_of_pos (show 0 < 2 * (3 * r + 4) by linarith),
          abs_of_pos (show 0 < r ^ 6 by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hjk : |x k.succ| * |x j.succ| ≤ r ^ 2 := by
          nlinarith [abs_nonneg (x k.succ), abs_nonneg (x j.succ)]
        have hmul1 : |x k.succ| * |x j.succ| * (2 * (3 * r + 4)) ≤ r ^ 2 * (2 * (3 * r + 4)) :=
          mul_le_mul_of_nonneg_right hjk (by linarith)
        have hpoly : r ^ 2 * (2 * (3 * r + 4)) * r ^ 3 ≤ 14 * r ^ 6 := by
          have : r ^ 5 > 0 := by positivity
          nlinarith
        nlinarith [show 0 < r ^ 3 by positivity]
      calc |(if k = j then (1 : ℝ) else 0) * mpHijD1Radial r +
              x k.succ * ((2 * (3 * r + 4) / r ^ 5) * (x j.succ / r))|
          ≤ |(if k = j then (1 : ℝ) else 0) * mpHijD1Radial r| +
              |x k.succ * ((2 * (3 * r + 4) / r ^ 5) * (x j.succ / r))| := abs_add_le _ _
        _ ≤ 4 / r ^ 3 + 14 / r ^ 3 := add_le_add hterm1 hterm2
        _ ≤ 200 / r ^ 3 := by
            have : 0 < r ^ 3 := by positivity
            linarith [show (4 : ℝ) / r ^ 3 + 14 / r ^ 3 = 18 / r ^ 3 by ring,
              div_le_div_of_nonneg_right (show (18 : ℝ) ≤ 200 by norm_num) (le_of_lt this)]
    · have hne : i.succ ≠ l.succ := fun h => hil (Fin.succ_inj.mp h)
      have hfn : pderiv4 k.succ (fun z => extremalRNG4 z i.succ l.succ) = fun _ => 0 := by
        funext z
        have h0 : (fun w => extremalRNG4 w i.succ l.succ) = fun _ => 0 := by
          funext w; simp [extremalRNG4, hne]
        rw [h0, pderiv4_const]
      rw [hfn, pderiv4_const, abs_zero]; positivity

private lemma extremalRNTheta4_smooth :
    ContDiffOn ℝ (⊤ : ℕ∞) extremalRNTheta4 puncturedCylinder4 :=
  (contDiff_coord4 0).contDiffOn

private lemma pderiv4_extremalRNTheta4 (μ : Fin 4) (x : Vec4) :
    pderiv4 μ extremalRNTheta4 x = if μ = 0 then 1 else 0 := by
  unfold extremalRNTheta4
  rw [pderiv4_coord]
  by_cases hμ : μ = 0
  · subst hμ; simp
  · have h0 : (0 : Fin 4) ≠ μ := Ne.symm hμ
    simp [hμ, h0]

private lemma dirDeriv4_extremalRNTheta4 (x v : Vec4) :
    dirDeriv4 extremalRNTheta4 x v = v 0 := by
  unfold dirDeriv4
  simp_rw [pderiv4_extremalRNTheta4]
  simp

private lemma extremalRNTheta4_stationary_rate :
    ∀ x ∈ puncturedCylinder4, dirDeriv4 extremalRNTheta4 x (stationaryVec4 x) = 1 := by
  intro x _
  rw [dirDeriv4_extremalRNTheta4]
  unfold stationaryVec4
  exact basisVec4_apply 0 0

private lemma extremalRNTheta4_timelike_gradient :
    ∀ x ∈ puncturedCylinder4, gradNormSq4 extremalRNG4 extremalRNTheta4 x < 0 := by
  intro x hx
  have hr : 0 < spatialRadius4 x := spatialRadius4_pos_of_mem hx
  unfold gradNormSq4
  rw [extremalRNG4_inv_of_mem hx]
  simp_rw [pderiv4_extremalRNTheta4]
  simp [Fin.sum_univ_four, Matrix.diagonal_apply, mpF1_pos hr]

/-- Pure-rational radial tortoise coordinate `B_*(x) = r(x) - 1 / r(x)` on `E₀`. -/
private def mpTortoiseRadial (x : Vec4) : ℝ :=
  spatialRadius4 x - 1 / spatialRadius4 x

private lemma mpTortoiseRadial_diff_le_time_of_piece {a b : ℝ} {c : ℝ → Vec4}
    (hpc : IsFutureCausalPieceOn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4 a b c) :
    |mpTortoiseRadial (c b) - mpTortoiseRadial (c a)| ≤ (c b) 0 - (c a) 0 := by
  rcases hpc with ⟨hab, hmaps, hsm, hfc⟩
  let φ_plus : ℝ → ℝ := fun s => (c s) 0 - mpTortoiseRadial (c s)
  let φ_minus : ℝ → ℝ := fun s => (c s) 0 + mpTortoiseRadial (c s)
  have hderiv_step : ∀ s ∈ Icc a b,
      ∃ dB : ℝ, HasDerivAt (mpTortoiseRadial ∘ c) dB s ∧
        HasDerivAt (fun u => (c u) 0) (deriv c s 0) s ∧
        |dB| ≤ deriv c s 0 := by
    intro s hs
    have hcs : c s ∈ puncturedCylinder4 := hmaps hs
    let r := spatialRadius4 (c s)
    have hr : 0 < r := spatialRadius4_pos_of_mem hcs
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hc_diff : DifferentiableAt ℝ c s :=
      ((hsm s hs).of_le (by simp)).differentiableAt one_ne_zero
    have hc0_hd : HasDerivAt (fun u => (c u) 0) (deriv c s 0) s := by
      have hproj := (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := c s)
      exact hproj.comp_hasDerivAt s hc_diff.hasDerivAt
    -- Differentiate `r(c(u)) = √(spatialRadSq4 (c u))`
    have hsq_pos : 0 < spatialRadSq4 (c s) := spatialRadSq4_pos_of_mem hcs
    let v := deriv c s
    have hradSq_hd : HasDerivAt (spatialRadSq4 ∘ c)
        (2 * (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3)) s := by
      have h1 := (hasFDerivAt_spatialRadSq4 (c s)).comp_hasDerivAt s hc_diff.hasDerivAt
      convert h1 using 1
      simp [v]
      ring
    have hr_hd : HasDerivAt (spatialRadius4 ∘ c)
        ((c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) / r) s := by
      have heq : spatialRadius4 ∘ c = Real.sqrt ∘ (spatialRadSq4 ∘ c) := by
        funext u; exact spatialRadius4_eq_sqrt_radSq (c u)
      rw [heq]
      have h1 := (Real.hasDerivAt_sqrt (ne_of_gt hsq_pos)).comp s hradSq_hd
      convert h1 using 1
      dsimp only [r]
      rw [← spatialRadius4_eq_sqrt_radSq (c s)]
      field_simp [hr0]
    let dr : ℝ := (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) / r
    have hB_hd : HasDerivAt (mpTortoiseRadial ∘ c) ((1 + 1 / r ^ 2) * dr) s := by
      have h1d : HasDerivAt (fun u : ℝ => u - 1 / u) (1 + 1 / r ^ 2) r := by
        have hsub := (hasDerivAt_id' r).sub (hasDerivAt_inv hr0)
        convert hsub using 1
        · funext u; simp [one_div]
        · field_simp [hr0]; ring
      exact h1d.comp s hr_hd
    refine ⟨(1 + 1 / r ^ 2) * dr, hB_hd, hc0_hd, ?_⟩
    have ⟨hq, hdir⟩ := hfc s hs
    rw [dirDeriv4_extremalRNTheta4] at hdir
    rw [quadForm4_extremalRNG4] at hq
    -- Cauchy-Schwarz: `(x₁ v₁ + x₂ v₂ + x₃ v₃)² ≤ r² (v₁² + v₂² + v₃²)`
    have hcs_ineq : (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) ^ 2 ≤
        r ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
      have hrad : (c s 1) ^ 2 + (c s 2) ^ 2 + (c s 3) ^ 2 = r ^ 2 :=
        spatialRadSq4_eq_radius_sq (c s)
      have hsos : r ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) -
          (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) ^ 2 =
        (c s 1 * v 2 - c s 2 * v 1) ^ 2 +
        (c s 2 * v 3 - c s 3 * v 2) ^ 2 +
        (c s 3 * v 1 - c s 1 * v 3) ^ 2 := by
        rw [← hrad]; ring
      nlinarith [sq_nonneg (c s 1 * v 2 - c s 2 * v 1),
        sq_nonneg (c s 2 * v 3 - c s 3 * v 2),
        sq_nonneg (c s 3 * v 1 - c s 1 * v 3)]
    have hdr_sq : dr ^ 2 ≤ (r ^ 2 / (r + 1) ^ 2 * v 0) ^ 2 := by
      dsimp only [dr]
      have hv_sp : ((r + 1) / r) ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) ≤
          (r / (r + 1)) ^ 2 * (v 0) ^ 2 := by
        dsimp only [mpF0, mpF1] at hq
        linarith
      have hrp1 : r + 1 ≠ 0 := by linarith
      have hv_sp' : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (r ^ 2 / (r + 1) ^ 2 * v 0) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hv_sp (show 0 ≤ (r / (r + 1)) ^ 2 by positivity)
        have hl : (r / (r + 1)) ^ 2 * (((r + 1) / r) ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2)) =
            (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
          field_simp [hr0, hrp1]
        have hr_rhs : (r / (r + 1)) ^ 2 * ((r / (r + 1)) ^ 2 * (v 0) ^ 2) =
            (r ^ 2 / (r + 1) ^ 2 * v 0) ^ 2 := by
          field_simp [hrp1]
        linarith [hl, hr_rhs, hmul]
      rw [div_pow]
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      calc (c s 1 * v 1 + c s 2 * v 2 + c s 3 * v 3) ^ 2
          ≤ r ^ 2 * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := hcs_ineq
        _ ≤ r ^ 2 * (r ^ 2 / (r + 1) ^ 2 * v 0) ^ 2 :=
            mul_le_mul_of_nonneg_left hv_sp' (sq_nonneg r)
        _ = (r ^ 2 / (r + 1) ^ 2 * v 0) ^ 2 * r ^ 2 := by ring
    have hdr_abs : |dr| ≤ r ^ 2 / (r + 1) ^ 2 * v 0 := by
      have hpos_rhs : 0 ≤ r ^ 2 / (r + 1) ^ 2 * v 0 := by positivity
      have h1 := Real.sqrt_le_sqrt hdr_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hpos_rhs] at h1
    rw [abs_mul, abs_of_pos (show 0 < 1 + 1 / r ^ 2 by positivity)]
    calc (1 + 1 / r ^ 2) * |dr|
        ≤ (1 + 1 / r ^ 2) * (r ^ 2 / (r + 1) ^ 2 * v 0) :=
          mul_le_mul_of_nonneg_left hdr_abs (by positivity)
      _ = ((r ^ 2 + 1) / (r + 1) ^ 2) * v 0 := by
          have hrp1 : r + 1 ≠ 0 := by linarith
          field_simp [hr0, hrp1]
      _ ≤ 1 * v 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hdir)
          rw [div_le_one (by positivity)]
          nlinarith
      _ = v 0 := one_mul _
  have hmono_plus : MonotoneOn φ_plus (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro s hs
      obtain ⟨dB, hB, hc0, _⟩ := hderiv_step s hs
      exact (hc0.sub hB).continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨dB, hB, hc0, _⟩ := hderiv_step s (interior_subset hs)
      exact (hc0.sub hB).differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨dB, hB, hc0, hbd⟩ := hderiv_step s (interior_subset hs)
      have hφ : HasDerivAt φ_plus (deriv c s 0 - dB) s := hc0.sub hB
      rw [hφ.deriv]
      linarith [(abs_le.mp hbd).2]
  have hmono_minus : MonotoneOn φ_minus (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro s hs
      obtain ⟨dB, hB, hc0, _⟩ := hderiv_step s hs
      exact (hc0.add hB).continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨dB, hB, hc0, _⟩ := hderiv_step s (interior_subset hs)
      exact (hc0.add hB).differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨dB, hB, hc0, hbd⟩ := hderiv_step s (interior_subset hs)
      have hφ : HasDerivAt φ_minus (deriv c s 0 + dB) s := hc0.add hB
      rw [hφ.deriv]
      linarith [(abs_le.mp hbd).1]
  have ha : a ∈ Icc a b := ⟨le_rfl, le_of_lt hab⟩
  have hb : b ∈ Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have h1 := hmono_plus ha hb (le_of_lt hab)
  have h2 := hmono_minus ha hb (le_of_lt hab)
  dsimp only [φ_plus, φ_minus] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma mpTortoiseRadial_diff_le_time_of_causal {p q : Vec4}
    (hpq : CausalIn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4 p q) :
    |mpTortoiseRadial q - mpTortoiseRadial p| ≤ q 0 - p 0 := by
  have hrel := hpq.2.2
  clear hpq
  induction hrel with
  | refl => simp
  | @tail u w _ huw ih =>
    rcases huw with ⟨a, b, c, hpc, hca, hcb⟩
    have hstep := mpTortoiseRadial_diff_le_time_of_piece hpc
    rw [hca, hcb] at hstep
    calc |mpTortoiseRadial w - mpTortoiseRadial p|
        = |(mpTortoiseRadial w - mpTortoiseRadial u) +
            (mpTortoiseRadial u - mpTortoiseRadial p)| := by ring_nf
      _ ≤ |mpTortoiseRadial w - mpTortoiseRadial u| +
            |mpTortoiseRadial u - mpTortoiseRadial p| := abs_add_le _ _
      _ ≤ (w 0 - u 0) + (u 0 - p 0) := add_le_add hstep ih
      _ = w 0 - p 0 := by ring

private lemma extremalRN_causalDiamond4_isCompact :
    ∀ p ∈ puncturedCylinder4, ∀ q ∈ puncturedCylinder4,
      IsCompact (causalDiamond4 extremalRNG4 extremalRNTheta4 puncturedCylinder4 p q) := by
  refine isCompact_causalDiamond4_of_precompact
    isOpen_puncturedCylinder4 extremalRNG4_smooth extremalRNG4_lorentzian
    extremalRNTheta4_smooth extremalRNTheta4_timelike_gradient ?_
  intro p _ q _
  let T_span : ℝ := max 0 (q 0 - p 0)
  let B_hi : ℝ := mpTortoiseRadial p + T_span
  let B_lo : ℝ := mpTortoiseRadial p - T_span
  let R_hi : ℝ := max 1 (|B_hi| + 1)
  let R_lo : ℝ := (R_hi + |B_lo| + 1)⁻¹
  have hR_hi_ge_one : 1 ≤ R_hi := le_max_left _ _
  have hR_lo_pos : 0 < R_lo := inv_pos.mpr (by positivity)
  let K : Set Vec4 :=
    {z : Vec4 | p 0 ≤ z 0 ∧ z 0 ≤ max (p 0) (q 0) ∧
      R_lo ≤ spatialRadius4 z ∧ spatialRadius4 z ≤ R_hi}
  have hK_closed : IsClosed K := by
    have hc0 : Continuous (fun z : Vec4 => z 0) := (contDiff_coord4 0).continuous
    have hcr : Continuous spatialRadius4 := spatialProj4_continuous.norm
    exact (isClosed_le continuous_const hc0).inter
      ((isClosed_le hc0 continuous_const).inter
        ((isClosed_le continuous_const hcr).inter (isClosed_le hcr continuous_const)))
  have hK_bdd : Bornology.IsBounded K := by
    let M₀ : ℝ := max |p 0| |max (p 0) (q 0)|
    refine (Metric.isBounded_closedBall (x := (0 : Vec4)) (r := M₀ + R_hi)).subset ?_
    intro z ⟨hz1, hz2, _, hz4⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz0_abs : |z 0| ≤ M₀ := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have : -M₀ ≤ -|p 0| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (p 0)]
      · exact le_trans hz2 (le_trans (le_abs_self _) (le_max_right _ _))
    have hnorm_sq : ‖z‖ ^ 2 ≤ (M₀ + R_hi) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      have hsp : (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 = (spatialRadius4 z) ^ 2 :=
        spatialRadSq4_eq_radius_sq z
      have h0_sq : (z 0) ^ 2 ≤ M₀ ^ 2 := by
        nlinarith [hz0_abs, abs_nonneg (z 0), sq_abs (z 0)]
      have hr_sq : (spatialRadius4 z) ^ 2 ≤ R_hi ^ 2 := by
        nlinarith [hz4, norm_nonneg (spatialProj4 z)]
      have hM0_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (le_max_left _ _)
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hnorm_sq
    have hM_nn : 0 ≤ M₀ + R_hi := by
      have : 0 ≤ M₀ := le_trans (abs_nonneg _) (le_max_left _ _)
      linarith
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hM_nn] at hsqrt
  refine ⟨K, Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩, ?_, ?_⟩
  · intro z ⟨_, _, hz3, _⟩
    exact lt_of_lt_of_le hR_lo_pos hz3
  · intro z ⟨hzE, hpz, hzq⟩
    have hpz_t : p 0 ≤ z 0 := by
      simpa [extremalRNTheta4] using
        temporal_le_of_causalIn4 isOpen_puncturedCylinder4 extremalRNTheta4_smooth hpz
    have hzq_t : z 0 ≤ q 0 := by
      simpa [extremalRNTheta4] using
        temporal_le_of_causalIn4 isOpen_puncturedCylinder4 extremalRNTheta4_smooth hzq
    have hB_diff := mpTortoiseRadial_diff_le_time_of_causal hpz
    have hspan : z 0 - p 0 ≤ T_span := le_trans (by linarith) (le_max_right 0 (q 0 - p 0))
    have hB_upper : mpTortoiseRadial z ≤ B_hi := by
      have := (abs_le.mp hB_diff).2
      dsimp only [B_hi]
      linarith
    have hB_lower : B_lo ≤ mpTortoiseRadial z := by
      have := (abs_le.mp hB_diff).1
      dsimp only [B_lo]
      linarith
    let r := spatialRadius4 z
    have hr : 0 < r := spatialRadius4_pos_of_mem hzE
    have hr_le_hi : r ≤ R_hi := by
      by_contra hgt
      push Not at hgt
      have hr_gt_one : 1 < r := lt_of_le_of_lt hR_hi_ge_one hgt
      have hinv_lt_one : 1 / r < 1 := (div_lt_one hr).mpr hr_gt_one
      have hr_gt_B : |B_hi| + 1 < r := lt_of_le_of_lt (le_max_right _ _) hgt
      have hB_hi_le : B_hi ≤ |B_hi| := le_abs_self B_hi
      unfold mpTortoiseRadial at hB_upper
      change r - 1 / r ≤ B_hi at hB_upper
      linarith
    have hr_ge_lo : R_lo ≤ r := by
      unfold mpTortoiseRadial at hB_lower
      change B_lo ≤ r - 1 / r at hB_lower
      have hinv_le : 1 / r ≤ R_hi + |B_lo| + 1 := by
        have : -|B_lo| ≤ B_lo := neg_abs_le B_lo
        linarith
      have hpos_den : 0 < R_hi + |B_lo| + 1 := by positivity
      rw [show R_lo = 1 / (R_hi + |B_lo| + 1) by simp [R_lo, one_div]]
      exact (one_div_le hr hpos_den).mp hinv_le
    exact ⟨hpz_t, le_trans hzq_t (le_max_right _ _), hr_ge_lo, hr_le_hi⟩

private lemma spatialProj4_spacetimePoint4_eq (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i; rfl

private lemma spacetimePoint4_eta (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ
  fin_cases μ <;> rfl

/-- Pure-rational radial future/past causal curves in `E₀` connecting any radius `r₁ > 0` to any
radius `r₂ > 0` along a unit spatial ray `u_dir ∈ unitSphere2`. -/
private lemma extremalRN_radial_connector {t₀ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {u_dir : Vec3} (hu_dir : ‖u_dir‖ = 1) :
    (∃ t₂ : ℝ, CausalIn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4
      (spacetimePoint4 t₀ (r₁ • u_dir)) (spacetimePoint4 t₂ (r₂ • u_dir))) ∧
    (∃ t₁ : ℝ, CausalIn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4
      (spacetimePoint4 t₁ (r₂ • u_dir)) (spacetimePoint4 t₀ (r₁ • u_dir))) := by
  have hpoint_mem : ∀ (t u : ℝ), 0 < u → spacetimePoint4 t (u • u_dir) ∈ puncturedCylinder4 := by
    intro t u hu
    change 0 < ‖spatialProj4 (spacetimePoint4 t (u • u_dir))‖
    rw [spatialProj4_spacetimePoint4_eq, norm_smul, hu_dir, mul_one, Real.norm_of_nonneg (le_of_lt hu)]
    exact hu
  have hseg : ∀ (u_a u_b : ℝ), 0 < u_a → u_a < u_b →
      (∀ t_start : ℝ,
        CausalIn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4
          (spacetimePoint4 t_start (u_a • u_dir))
          (spacetimePoint4 (t_start + 3 * ((u_b - 1 / u_b) - (u_a - 1 / u_a))) (u_b • u_dir))) ∧
      (∀ t_end : ℝ,
        CausalIn4 extremalRNG4 extremalRNTheta4 puncturedCylinder4
          (spacetimePoint4 (t_end - 3 * ((u_b - 1 / u_b) - (u_a - 1 / u_a))) (u_b • u_dir))
          (spacetimePoint4 t_end (u_a • u_dir))) := by
    intro u_a u_b hua hub
    have hub_pos : 0 < u_b := lt_trans hua hub
    have hu_dir_sq : (u_dir 0) ^ 2 + (u_dir 1) ^ 2 + (u_dir 2) ^ 2 = 1 := by
      have h1 : ‖u_dir‖ ^ 2 = 1 := by rw [hu_dir]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
    constructor
    · -- Outgoing radial curve `u ∈ [u_a, u_b]`
      intro t_start
      let c : ℝ → Vec4 := fun u =>
        spacetimePoint4 (t_start + 3 * ((u - 1 / u) - (u_a - 1 / u_a))) (u • u_dir)
      refine ⟨hpoint_mem _ _ hua, hpoint_mem _ _ hub_pos,
        Relation.ReflTransGen.single ⟨u_a, u_b, c, ⟨hub, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro u hu
        exact hpoint_mem _ u (lt_of_lt_of_le hua hu.1)
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hua hu.1
        have ht_sm : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun s : ℝ => t_start + 3 * ((s - 1 / s) - (u_a - 1 / u_a))) u := by
          refine contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_id.sub ?_).sub contDiffAt_const))
          exact contDiffAt_const.div contDiffAt_id (ne_of_gt hu_pos)
        have hvec_sm : ∀ μ : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun s => (c s) μ) u := by
          intro μ
          fin_cases μ
          · exact ht_sm
          · exact contDiffAt_id.mul contDiffAt_const
          · exact contDiffAt_id.mul contDiffAt_const
          · exact contDiffAt_id.mul contDiffAt_const
        have hpi := contDiffAt_pi.mpr hvec_sm
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp u hpi
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hua hu.1
        have hu0 : u ≠ 0 := ne_of_gt hu_pos
        have hr_cu : spatialRadius4 (c u) = u := by
          unfold spatialRadius4 c
          rw [spatialProj4_spacetimePoint4_eq, norm_smul, hu_dir, mul_one,
            Real.norm_of_nonneg (le_of_lt hu_pos)]
        -- Compute coordinates of `deriv c u`
        have hd0 : deriv c u 0 = 3 * (1 + 1 / u ^ 2) := by
          have h1 : HasDerivAt (fun s : ℝ => t_start + 3 * ((s - 1 / s) - (u_a - 1 / u_a)))
              (3 * (1 + 1 / u ^ 2)) u := by
            have hinv : HasDerivAt (fun s : ℝ => 1 / s) (-1 / u ^ 2) u := by
              have hsub := hasDerivAt_inv hu0
              convert hsub using 1
              · funext s; simp [one_div]
              · ring
            convert ((((hasDerivAt_id' u).sub hinv).sub_const (u_a - 1 / u_a)).const_mul 3).const_add
              t_start using 1
            ring
          have hc_d : DifferentiableAt ℝ c u := by
            have ht_d := h1.differentiableAt
            have hpi : DifferentiableAt ℝ (fun s => fun μ : Fin 4 => (c s) μ) u := by
              rw [differentiableAt_pi]
              intro μ; fin_cases μ
              · exact ht_d
              · exact differentiableAt_id.mul (differentiableAt_const _)
              · exact differentiableAt_id.mul (differentiableAt_const _)
              · exact differentiableAt_id.mul (differentiableAt_const _)
            exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.differentiableAt.comp u hpi
          have hproj := ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := c u)).comp_hasDerivAt
            u hc_d.hasDerivAt
          exact hproj.unique h1
        have hdi : ∀ i : Fin 3, deriv c u i.succ = u_dir i := by
          intro i
          have h1 : HasDerivAt (fun s : ℝ => s * u_dir i) (u_dir i) u := by
            simpa using (hasDerivAt_id' u).mul_const (u_dir i)
          have hc_d : DifferentiableAt ℝ c u := by
            have hinv : DifferentiableAt ℝ (fun s : ℝ => 1 / s) u :=
              (differentiableAt_const _).div differentiableAt_id hu0
            have ht_d : DifferentiableAt ℝ
                (fun s : ℝ => t_start + 3 * ((s - 1 / s) - (u_a - 1 / u_a))) u :=
              (differentiableAt_const _).add
                ((differentiableAt_const _).mul (((differentiableAt_id.sub hinv).sub (differentiableAt_const _))))
            have hpi : DifferentiableAt ℝ (fun s => fun μ : Fin 4 => (c s) μ) u := by
              rw [differentiableAt_pi]
              intro μ; fin_cases μ
              · exact ht_d
              · exact differentiableAt_id.mul (differentiableAt_const _)
              · exact differentiableAt_id.mul (differentiableAt_const _)
              · exact differentiableAt_id.mul (differentiableAt_const _)
            exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.differentiableAt.comp u hpi
          have hproj := ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := c u)).comp_hasDerivAt
            u hc_d.hasDerivAt
          exact hproj.unique h1
        refine ⟨?_, ?_⟩
        · rw [quadForm4_extremalRNG4, hr_cu, hd0,
            show deriv c u 1 = u_dir 0 from hdi 0,
            show deriv c u 2 = u_dir 1 from hdi 1,
            show deriv c u 3 = u_dir 2 from hdi 2,
            hu_dir_sq]
          unfold mpF0 mpF1
          have hu1 : u + 1 ≠ 0 := by linarith
          have hhalf : (1 / 2 : ℝ) ≤ (u ^ 2 + 1) / (u + 1) ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [sq_nonneg (u - 1)]
          have hcalc : -((u / (u + 1)) ^ 2) * (3 * (1 + 1 / u ^ 2)) ^ 2 + ((u + 1) / u) ^ 2 * 1 =
              ((u + 1) / u) ^ 2 * (1 - 9 * ((u ^ 2 + 1) / (u + 1) ^ 2) ^ 2) := by
            field_simp [hu0, hu1]; ring
          rw [hcalc]
          have hbr : 1 - 9 * ((u ^ 2 + 1) / (u + 1) ^ 2) ^ 2 ≤ -5 / 4 := by
            nlinarith [hhalf]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        · rw [dirDeriv4_extremalRNTheta4, hd0]
          positivity
      · dsimp [c]; congr 1; ring
      · rfl
    · -- Ingoing radial curve `s ∈ [0, u_b - u_a]`, `u(s) = u_b - s`
      intro t_end
      let L_u : ℝ := u_b - u_a
      have hLu_pos : 0 < L_u := sub_pos.mpr hub
      let c : ℝ → Vec4 := fun s =>
        let u := u_b - s
        spacetimePoint4
          (t_end - 3 * ((u - 1 / u) - (u_a - 1 / u_a)))
          (u • u_dir)
      refine ⟨hpoint_mem _ _ hub_pos, hpoint_mem _ _ hua,
        Relation.ReflTransGen.single ⟨0, L_u, c, ⟨hLu_pos, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
      · intro s hs
        exact hpoint_mem _ (u_b - s) (by dsimp [L_u] at hs; linarith [hs.2])
      · intro s hs
        have hu_pos : 0 < u_b - s := by dsimp [L_u] at hs; linarith [hs.2]
        have hu_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => u_b - w) s :=
          contDiffAt_const.sub contDiffAt_id
        have ht_sm : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun w : ℝ => t_end - 3 * (((u_b - w) - 1 / (u_b - w)) - (u_a - 1 / u_a))) s := by
          refine contDiffAt_const.sub (contDiffAt_const.mul ((hu_sm.sub ?_).sub contDiffAt_const))
          exact contDiffAt_const.div hu_sm (ne_of_gt hu_pos)
        have hvec_sm : ∀ μ : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun w => (c w) μ) s := by
          intro μ
          fin_cases μ
          · exact ht_sm
          · exact hu_sm.mul contDiffAt_const
          · exact hu_sm.mul contDiffAt_const
          · exact hu_sm.mul contDiffAt_const
        have hpi := contDiffAt_pi.mpr hvec_sm
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp s hpi
      · intro s hs
        let u := u_b - s
        have hu_pos : 0 < u := by dsimp [u, L_u] at hs ⊢; linarith [hs.2]
        have hu0 : u ≠ 0 := ne_of_gt hu_pos
        have hr_cu : spatialRadius4 (c s) = u := by
          unfold spatialRadius4 c
          dsimp only
          rw [spatialProj4_spacetimePoint4_eq, norm_smul, hu_dir, mul_one,
            Real.norm_of_nonneg (le_of_lt hu_pos)]
        have ht_hd : HasDerivAt
            (fun w : ℝ => t_end - 3 * (((u_b - w) - 1 / (u_b - w)) - (u_a - 1 / u_a)))
            (3 * (1 + 1 / u ^ 2)) s := by
          have hu_hd : HasDerivAt (fun w : ℝ => u_b - w) (-1) s := by
            convert (hasDerivAt_const s u_b).sub (hasDerivAt_id' s) using 1; ring
          have hinv : HasDerivAt (fun w : ℝ => 1 / (u_b - w)) (1 / u ^ 2) s := by
            have h1 : HasDerivAt (fun y : ℝ => 1 / y) (-1 / u ^ 2) u := by
              have hsub := hasDerivAt_inv hu0
              convert hsub using 1
              · funext y; simp [one_div]
              · ring
            convert h1.comp s hu_hd using 1
            · rfl
            · ring
          convert (hasDerivAt_const s t_end).sub
            ((((hu_hd.sub hinv).sub_const (u_a - 1 / u_a)).const_mul 3)) using 1
          ring
        have hc_d : DifferentiableAt ℝ c s := by
          have hu_d : DifferentiableAt ℝ (fun w : ℝ => u_b - w) s :=
            (differentiableAt_const _).sub differentiableAt_id
          have hpi : DifferentiableAt ℝ (fun w => fun μ : Fin 4 => (c w) μ) s := by
            rw [differentiableAt_pi]
            intro μ; fin_cases μ
            · exact ht_hd.differentiableAt
            · exact hu_d.mul (differentiableAt_const _)
            · exact hu_d.mul (differentiableAt_const _)
            · exact hu_d.mul (differentiableAt_const _)
          exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.differentiableAt.comp s hpi
        have hd0 : deriv c s 0 = 3 * (1 + 1 / u ^ 2) := by
          have hproj := ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := c s)).comp_hasDerivAt
            s hc_d.hasDerivAt
          exact hproj.unique ht_hd
        have hdi : ∀ i : Fin 3, deriv c s i.succ = -u_dir i := by
          intro i
          have h1 : HasDerivAt (fun w : ℝ => (u_b - w) * u_dir i) (-u_dir i) s := by
            convert (((hasDerivAt_const s u_b).sub (hasDerivAt_id' s)).mul_const (u_dir i)) using 1
            ring
          have hproj := ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := c s)).comp_hasDerivAt
            s hc_d.hasDerivAt
          exact hproj.unique h1
        refine ⟨?_, ?_⟩
        · rw [quadForm4_extremalRNG4, hr_cu, hd0,
            show deriv c s 1 = -u_dir 0 from hdi 0,
            show deriv c s 2 = -u_dir 1 from hdi 1,
            show deriv c s 3 = -u_dir 2 from hdi 2]
          have hu_dir_neg_sq : (-u_dir 0) ^ 2 + (-u_dir 1) ^ 2 + (-u_dir 2) ^ 2 = 1 := by
            linarith [hu_dir_sq]
          rw [hu_dir_neg_sq]
          unfold mpF0 mpF1
          have hu1 : u + 1 ≠ 0 := by linarith
          have hhalf : (1 / 2 : ℝ) ≤ (u ^ 2 + 1) / (u + 1) ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [sq_nonneg (u - 1)]
          have hcalc : -((u / (u + 1)) ^ 2) * (3 * (1 + 1 / u ^ 2)) ^ 2 + ((u + 1) / u) ^ 2 * 1 =
              ((u + 1) / u) ^ 2 * (1 - 9 * ((u ^ 2 + 1) / (u + 1) ^ 2) ^ 2) := by
            field_simp [hu0, hu1]; ring
          rw [hcalc]
          have hbr : 1 - 9 * ((u ^ 2 + 1) / (u + 1) ^ 2) ^ 2 ≤ -5 / 4 := by
            nlinarith [hhalf]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        · rw [dirDeriv4_extremalRNTheta4, hd0]
          positivity
      · dsimp [c]; simp
      · dsimp [c, L_u]
        have hsub_u : u_b - (u_b - u_a) = u_a := by ring
        rw [hsub_u]
        congr 1; ring
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ⟨⟨_, (hseg r₁ r₂ hr₁ hlt).1 t₀⟩, ⟨_, (hseg r₁ r₂ hr₁ hlt).2 t₀⟩⟩
  · exact ⟨⟨t₀, hpoint_mem t₀ r₁ hr₁, hpoint_mem t₀ r₁ hr₁, Relation.ReflTransGen.refl⟩,
      ⟨t₀, hpoint_mem t₀ r₁ hr₁, hpoint_mem t₀ r₁ hr₁, Relation.ReflTransGen.refl⟩⟩
  · let Δ : ℝ := 3 * ((r₁ - 1 / r₁) - (r₂ - 1 / r₂))
    refine ⟨⟨t₀ + Δ, ?_⟩, ⟨t₀ - Δ, ?_⟩⟩
    · have hin := (hseg r₂ r₁ hr₂ hgt).2 (t₀ + Δ)
      have hsub : t₀ + Δ - Δ = t₀ := by ring
      dsimp only [Δ] at hin hsub ⊢
      rwa [hsub] at hin
    · have hout := (hseg r₂ r₁ hr₂ hgt).1 (t₀ - Δ)
      have hadd : t₀ - Δ + Δ = t₀ := by ring
      dsimp only [Δ] at hout hadd ⊢
      rwa [hadd] at hout

/-- Explicit `SmoothStationaryMassDOC4` instance given by the 4D `M = 1` Majumdar–Papapetrou
extremal Reissner–Nordström black hole exterior on `E₀ = ℝ × (ℝ³ \ {0})`. -/
def extremalRNStationaryMassDOC4 : SmoothStationaryMassDOC4 where
  Q := exteriorBall3 0
  Q_open := isOpen_exteriorBall3 0
  g := extremalRNG4
  timelike_convergence := extremalRNG4_timelike_convergence
  killing_T := extremalRNG4_killing_T
  M := 1
  M_pos := zero_lt_one
  R_end := 1
  R_end_pos := zero_lt_one
  Q_end := exteriorBall3 1
  Q_end_open := isOpen_exteriorBall3 1
  Q_end_sub_Q := fun y hy => show 0 < ‖y‖ from lt_trans zero_lt_one (hy : 1 < ‖y‖)
  Φ_end := id
  Φ_end_inv := id
  τ_end := fun _ => 0
  Φ_end_smooth := contDiff_id.contDiffOn
  Φ_end_inv_smooth := contDiff_id.contDiffOn
  τ_end_smooth := contDiffOn_const
  Φ_end_maps := mapsTo_id _
  Φ_end_inv_maps := mapsTo_id _
  Φ_end_left_inv := fun _ _ => rfl
  Φ_end_right_inv := fun _ _ => rfl
  C_af := 200
  C_af_pos := by norm_num
  asymptotic_mass_decay := extremalRNG4_asymptotic_mass_decay
  ϑ := extremalRNTheta4
  ϑ_smooth := extremalRNTheta4_smooth
  ϑ_stationary_rate := extremalRNTheta4_stationary_rate
  ϑ_timelike_gradient := extremalRNTheta4_timelike_gradient
  exterior_causal_diamonds_compact := extremalRN_causalDiamond4_isCompact
  exterior_in_doc := by
    intro R hR p hp
    let r_p : ℝ := ‖spatialProj4 p‖
    have hr_p : 0 < r_p := hp
    let u_dir : Vec3 := r_p⁻¹ • spatialProj4 p
    have hu_dir : ‖u_dir‖ = 1 := by
      dsimp [u_dir, r_p]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_p)),
        inv_mul_cancel₀ (ne_of_gt hr_p)]
    have hp_eq : spacetimePoint4 (p 0) (r_p • u_dir) = p := by
      have hsm : r_p • u_dir = spatialProj4 p := by
        dsimp [u_dir]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_p), one_smul]
      rw [hsm, spacetimePoint4_eta]
    let r₂ : ℝ := R + 1
    have hr₂_gt_R : R < r₂ := by dsimp [r₂]; linarith
    have hr₂_pos : 0 < r₂ := lt_trans (lt_trans zero_lt_one hR) hr₂_gt_R
    obtain ⟨⟨t₂, hfut⟩, ⟨t₁, hpast⟩⟩ := extremalRN_radial_connector hr_p hr₂_pos hu_dir
    rw [hp_eq] at hfut hpast
    have hmem_R : ∀ t : ℝ,
        spacetimePoint4 t (r₂ • u_dir) ∈ stationaryCylinder4 (id '' exteriorBall3 R) := by
      intro t
      rw [Set.image_id]
      change R < ‖spatialProj4 (spacetimePoint4 t (r₂ • u_dir))‖
      rw [spatialProj4_spacetimePoint4_eq, norm_smul, hu_dir, mul_one,
        Real.norm_of_nonneg (le_of_lt hr₂_pos)]
      exact hr₂_gt_R
    exact ⟨spacetimePoint4 t₁ (r₂ • u_dir), hmem_R t₁,
      spacetimePoint4 t₂ (r₂ • u_dir), hmem_R t₂, hpast, hfut⟩

/-- Non-vacuity and joint satisfiability of `SmoothStationaryMassDOC4`. -/
theorem smoothStationaryMassDOC4_nonempty : Nonempty SmoothStationaryMassDOC4 :=
  ⟨extremalRNStationaryMassDOC4⟩

end TruthMines.Results.StationaryProperTimeMass
