/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The absolute invariant differential on real Weierstrass points

In the two real affine half-graphs with nonzero vertical differential
denominator, the density is the inverse square root of the native
two-division polynomial. These charts define a measure on the existing
ambient Borel space of the native elliptic point group. Its total mass
has the usual real-period integral normalization, and it has no atoms.
The measure is attached to the chosen equation and its differential;
it is a BSD real factor when that differential is the Néron differential.
For rational curves the scalar convention is the one in the existing
`UniversalBsdRegulatorAndPeriods.realPeriod`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

open Polynomial WeierstrassCurve MeasureTheory Set
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped ENNReal

noncomputable section

private abbrev den (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ := affineGradientY W x y

private abbrev num (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ := -affineGradientX W x y

private theorem chord_derivative_at_source (W : WeierstrassCurve ℝ) {x y r s : ℝ}
    (hP : W.toAffine.Equation x y) (hQ : W.toAffine.Equation r s) (hx : x ≠ r) :
    let m := (y-s)/(x-r)
    num W x y - den W x y*m = (x-r)*(x-W.toAffine.addX x r m) := by
  let m := (y-s)/(x-r)
  change num W x y - den W x y*m = (x-r)*(x-W.toAffine.addX x r m)
  have hp := congrArg (fun p : ℝ[X] ↦ p.eval x)
    (W.toAffine.derivative_addPolynomial_slope hP hQ (fun h ↦ hx h.1))
  rw [W.toAffine.slope_of_X_ne hx] at hp
  change ((W.toAffine.addPolynomial x y m).derivative).eval x =
    (-((X - C x) * (X - C r) + (X - C x) * (X - C (W.toAffine.addX x r m)) +
          (X - C r) * (X - C (W.toAffine.addX x r m)))).eval x at hp
  rw [Affine.addPolynomial_eq] at hp
  simp [Cubic.toPoly, Polynomial.derivative_mul, Polynomial.derivative_pow, num, den,
    affineGradientX, affineGradientY] at hp ⊢
  linear_combination -hp

/-- The signed ratio in the invariant differential, using Mathlib's actual affine addition. -/
private theorem native_addX_hasDerivAt (W : WeierstrassCurve ℝ) (Y : ℝ → ℝ) {x r s : ℝ}
    (hP : W.toAffine.Equation x (Y x)) (hQ : W.toAffine.Equation r s)
    (hx : x ≠ r) (hy : den W x (Y x) ≠ 0)
    (hY : HasDerivAt Y (num W x (Y x) / den W x (Y x)) x) :
    let M : ℝ → ℝ := fun t ↦ (Y t-s)/(t-r)
    let U := W.toAffine.addX x r (M x)
    let V := W.toAffine.addY x r (Y x) (M x)
    HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (den W U V / den W x (Y x)) x := by
  let M : ℝ → ℝ := fun t ↦ (Y t-s)/(t-r)
  let U := W.toAffine.addX x r (M x)
  let V := W.toAffine.addY x r (Y x) (M x)
  change HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (den W U V / den W x (Y x)) x
  have hxr : x-r ≠ 0 := sub_ne_zero.mpr hx
  have hC : num W x (Y x) - den W x (Y x)*M x = (x-r)*(x-U) :=
    chord_derivative_at_source W hP hQ hx
  have h0 : HasDerivAt M
      ((num W x (Y x) / den W x (Y x) * (x-r) - (Y x-s)*1) / (x-r)^2) x :=
    HasDerivAt.div (hY.sub_const s) ((hasDerivAt_id x).sub_const r) hxr
  have hMeq : (num W x (Y x) / den W x (Y x) * (x-r) - (Y x-s)*1) / (x-r)^2 =
      (x-U)/den W x (Y x) := by
    calc
      _ = (num W x (Y x) - den W x (Y x)*M x) / (den W x (Y x)*(x-r)) := by
        unfold M
        field_simp [hxr,hy]
      _ = _ := by rw [hC]; field_simp [hxr,hy]
  rw [hMeq] at h0
  have h2 : HasDerivAt (fun t ↦ M t^2) (2*M x*((x-U)/den W x (Y x))) x := by
    convert HasDerivAt.mul h0 h0 using 1
    · ext t; simp [pow_two]
    · ring
  have ha := HasDerivAt.const_mul W.a₁ h0
  have hU₁ := HasDerivAt.sub (HasDerivAt.add h2 ha) (hasDerivAt_const x W.a₂)
  have hU₂ := HasDerivAt.sub hU₁ (hasDerivAt_id x)
  have hU : HasDerivAt (fun t ↦ M t^2 + W.a₁*M t - W.a₂ - t - r)
      (2*M x*((x-U)/den W x (Y x)) + W.a₁*((x-U)/den W x (Y x)) - 1) x := by
    convert HasDerivAt.sub hU₂ (hasDerivAt_const x r) using 1
    · funext t; rfl
    · ring
  have hV : den W U V = (2*M x + W.a₁)*(x-U) - den W x (Y x) := by
    unfold den affineGradientY V
    simp only [Affine.addY,Affine.negY,Affine.negAddY]
    change 2 * (-(M x * (U-x) + Y x) - W.a₁ * U - W.a₃) + W.a₁ * U + W.a₃ = _
    ring
  have hvd : den W U V / den W x (Y x) =
      2*M x*((x-U)/den W x (Y x)) + W.a₁*((x-U)/den W x (Y x)) - 1 := by
    rw [hV]
    field_simp [hy]
  rw [hvd]
  exact hU

/-- The square of the vertical denominator on an actual affine point. -/
private abbrev branchDisc (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ := W.Ψ₂Sq.eval x

private theorem branchDisc_eq (W : WeierstrassCurve ℝ) (x : ℝ) :
    branchDisc W x = 4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆ := by
  simp [branchDisc,WeierstrassCurve.Ψ₂Sq]

/-- The affine ordinate of one sign chart of the vertical differential denominator. -/
def realGaugeBranchY (W : WeierstrassCurve ℝ) (σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (W.Ψ₂Sq.eval x) - W.a₁*x - W.a₃) / 2

private theorem den_branchY (W : WeierstrassCurve ℝ) (σ x : ℝ) :
    den W x (realGaugeBranchY W σ x) = σ * Real.sqrt (branchDisc W x) := by
  unfold den affineGradientY realGaugeBranchY
  ring

/-- Both signs give actual points of the affine equation where the radicand is nonnegative. -/
theorem realGaugeBranchY_equation (W : WeierstrassCurve ℝ) (σ x : ℝ)
    (hσ : σ^2 = 1) (hx : 0 ≤ W.Ψ₂Sq.eval x) :
    W.toAffine.Equation x (realGaugeBranchY W σ x) := by
  rw [Affine.equation_iff]
  let z := Real.sqrt (branchDisc W x)
  let y := (σ*z - W.a₁*x - W.a₃)/2
  change y^2 + W.a₁*x*y + W.a₃*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆
  calc
    _ = ((σ*z)^2 - (W.a₁*x+W.a₃)^2)/4 := by unfold y; ring
    _ = _ := by
      rw [mul_pow, hσ, one_mul, show z^2=branchDisc W x from Real.sq_sqrt hx]
      simp [branchDisc_eq,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      ring

private theorem branchY_hasDerivAt (W : WeierstrassCurve ℝ) (σ x : ℝ)
    (hσ : σ^2 = 1) (hx : 0 < branchDisc W x) :
    HasDerivAt (realGaugeBranchY W σ) (num W x (realGaugeBranchY W σ x) / den W x (realGaugeBranchY W σ x)) x := by
  let Z := Real.sqrt (branchDisc W x)
  let D := 12*x^2 + 2*W.b₂*x + 2*W.b₄
  have hZ : 0 < Z := Real.sqrt_pos.2 hx
  have hσn : σ ≠ 0 := by intro h; simp [h] at hσ
  have hη : den W x (realGaugeBranchY W σ x) ≠ 0 := by
    rw [den_branchY]
    exact mul_ne_zero hσn hZ.ne'
  have h3 : HasDerivAt (fun t : ℝ ↦ t^3) (3*x^2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ ↦ t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have hp : HasDerivAt (branchDisc W) D x := by
    rw [show branchDisc W = fun t ↦ 4*t^3+W.b₂*t^2+2*W.b₄*t+W.b₆ from funext (branchDisc_eq W)]
    have hfirst := HasDerivAt.add (HasDerivAt.const_mul 4 h3) (HasDerivAt.const_mul W.b₂ h2)
    have hsecond := HasDerivAt.add hfirst (HasDerivAt.const_mul (2*W.b₄) (hasDerivAt_id x))
    convert HasDerivAt.add hsecond (hasDerivAt_const x W.b₆) using 1
    · funext t; rfl
    · dsimp [D]; ring
  have hRoot := (Real.hasDerivAt_sqrt hx.ne').comp x hp
  have hY0 := HasDerivAt.sub
    (HasDerivAt.sub (HasDerivAt.const_mul σ hRoot) (HasDerivAt.const_mul W.a₁ (hasDerivAt_id x)))
    (hasDerivAt_const x W.a₃)
  have hY1 : HasDerivAt (realGaugeBranchY W σ) ((1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁)) x := by
    convert HasDerivAt.const_mul (1/2 : ℝ) hY0 using 1
    · funext t
      simp [realGaugeBranchY]
      ring
    · simp [Z]
  have hP : D - 2*(σ*Z)*W.a₁ = 4*num W x (realGaugeBranchY W σ x) := by
    simp [D,Z,num,affineGradientX,realGaugeBranchY,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  have hD : (1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁) =
      num W x (realGaugeBranchY W σ x) / den W x (realGaugeBranchY W σ x) := by
    apply (eq_div_iff hη).2
    rw [den_branchY]
    change (1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁)*(σ*Z) = num W x (realGaugeBranchY W σ x)
    calc
      _ = (σ^2*D - 2*(σ*Z)*W.a₁)/4 := by field_simp [hZ.ne']; ring
      _ = _ := by rw [hσ,one_mul,hP]; ring
  exact hD ▸ hY1

private theorem native_branch_translation_derivative (W : WeierstrassCurve ℝ) (σ x r s : ℝ)
    (hσ : σ^2=1) (hpos : 0 < branchDisc W x) (hr : x ≠ r)
    (hR : W.toAffine.Equation r s) :
    let Y := realGaugeBranchY W σ
    let M : ℝ → ℝ := fun t ↦ (Y t-s)/(t-r)
    let U := W.toAffine.addX x r (M x)
    let V := W.toAffine.addY x r (Y x) (M x)
    HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (den W U V / den W x (Y x)) x := by
  have hσn : σ ≠ 0 := by intro h; simp [h] at hσ
  have hη : den W x (realGaugeBranchY W σ x) ≠ 0 := by
    rw [den_branchY]
    exact mul_ne_zero hσn (Real.sqrt_pos.2 hpos).ne'
  exact native_addX_hasDerivAt W (realGaugeBranchY W σ) (realGaugeBranchY_equation W σ x hσ hpos.le)
    hR hr hη (branchY_hasDerivAt W σ x hσ hpos)

/-- The common open domain of the two nonvertical real x-charts. -/
def realGaugeAbscissas (W : WeierstrassCurve ℝ) : Set ℝ :=
  {x | 0 < W.Ψ₂Sq.eval x}

private theorem measurableSet_regularAbscissas (W : WeierstrassCurve ℝ) :
    MeasurableSet (realGaugeAbscissas W) := by
  exact (isOpen_lt continuous_const W.Ψ₂Sq.continuous).measurableSet

private theorem continuous_branchY (W : WeierstrassCurve ℝ) (σ : ℝ) :
    Continuous (realGaugeBranchY W σ) := by
  unfold realGaugeBranchY
  simp_rw [branchDisc_eq]
  fun_prop

/-- One sign chart, extended by the identity off the positive abscissas. -/
def realGaugeBranchPoint (W : WeierstrassCurve ℝ) [W.IsElliptic] (σ : ℝ) (hσ : σ^2 = 1)
    (x : ℝ) : W.toAffine.Point :=
  if hx : 0 < W.Ψ₂Sq.eval x then
    .some x (realGaugeBranchY W σ x) (Affine.equation_iff_nonsingular.mp (realGaugeBranchY_equation W σ x hσ hx.le))
  else 0

private theorem measurable_branchPoint (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ : ℝ) (hσ : σ^2 = 1) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (realGaugeBranchPoint W σ hσ) := by
  classical
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  refine measurable_comap_iff.mpr ?_
  change Measurable (nativePointAffineBorelCoordinates W ∘ realGaugeBranchPoint W σ hσ)
  let f : ℝ → PUnit.{1} ⊕ (ℝ × ℝ) := fun x ↦ Sum.inr (x, realGaugeBranchY W σ x)
  let g : ℝ → PUnit.{1} ⊕ (ℝ × ℝ) := fun _ ↦ Sum.inl PUnit.unit
  have hf : Measurable f := measurable_inr.comp (measurable_id.prodMk (continuous_branchY W σ).measurable)
  have hg : Measurable g := measurable_const
  have h : nativePointAffineBorelCoordinates W ∘ realGaugeBranchPoint W σ hσ =
      (realGaugeAbscissas W).piecewise f g := by
    ext x
    by_cases hx : 0 < branchDisc W x
    · simp [realGaugeBranchPoint,realGaugeAbscissas,Set.piecewise,f,hx,nativePointAffineBorelCoordinates]
    · simp [realGaugeBranchPoint,realGaugeAbscissas,Set.piecewise,g,hx,nativePointAffineBorelCoordinates]
  rw [h]
  exact Measurable.piecewise (measurableSet_regularAbscissas W) hf hg

/-- The coordinate measure on one sign chart, including its support restriction. -/
def realGaugeXMeasure (W : WeierstrassCurve ℝ) : Measure ℝ :=
  (volume.restrict (realGaugeAbscissas W)).withDensity
    (fun x ↦ ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹)

/-- The absolute invariant differential, charted on the genuine real point group. -/
def realGaugeMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    @Measure W.toAffine.Point (nativePointAmbientBorel W) :=
  letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  Measure.map (realGaugeBranchPoint W 1 (by norm_num)) (realGaugeXMeasure W) +
    Measure.map (realGaugeBranchPoint W (-1) (by norm_num)) (realGaugeXMeasure W)

/-- Evaluate the measure of any Borel set by both native affine x-charts. -/
theorem realGaugeMeasure_apply (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {s : Set W.toAffine.Point}, MeasurableSet s →
      realGaugeMeasure W s =
        realGaugeXMeasure W (realGaugeBranchPoint W 1 (by norm_num) ⁻¹' s) +
        realGaugeXMeasure W (realGaugeBranchPoint W (-1) (by norm_num) ⁻¹' s) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro s hs
  rw [realGaugeMeasure,Measure.add_apply,
    Measure.map_apply (measurable_branchPoint W 1 (by norm_num)) hs,
    Measure.map_apply (measurable_branchPoint W (-1) (by norm_num)) hs]

theorem realGaugeMeasure_univ (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    realGaugeMeasure W univ =
      2 * ∫⁻ x in {x : ℝ | 0 < W.Ψ₂Sq.eval x}, ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [realGaugeMeasure_apply W MeasurableSet.univ, preimage_univ, preimage_univ, ← two_mul]
  rw [realGaugeXMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [realGaugeAbscissas]

private theorem den_sq_eq_branchDisc (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) : den W x y ^ 2 = branchDisc W x := by
  rw [branchDisc_eq]
  exact (Affine.den_duplication_eq hP).symm

private theorem branchY_recover_pos (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) (hy : 0 < den W x y) :
    realGaugeBranchY W 1 x = y := by
  unfold realGaugeBranchY
  have hD : W.Ψ₂Sq.eval x = den W x y ^ 2 := (den_sq_eq_branchDisc W hP).symm
  rw [hD, Real.sqrt_sq_eq_abs, abs_of_pos hy]
  unfold den affineGradientY
  ring

private theorem branchY_recover_neg (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) (hy : den W x y < 0) :
    realGaugeBranchY W (-1) x = y := by
  unfold realGaugeBranchY
  have hD : W.Ψ₂Sq.eval x = den W x y ^ 2 := (den_sq_eq_branchDisc W hP).symm
  rw [hD, Real.sqrt_sq_eq_abs, abs_of_neg hy]
  unfold den affineGradientY
  ring

private theorem xGauge_preimage_singleton (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ : ℝ) (hσ : σ^2 = 1) (P : W.toAffine.Point) :
    realGaugeXMeasure W (realGaugeBranchPoint W σ hσ ⁻¹' {P}) = 0 := by
  unfold realGaugeXMeasure
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' (measurableSet_regularAbscissas W)]
  cases P with
  | zero =>
    have hempty : (realGaugeBranchPoint W σ hσ ⁻¹' {0}) ∩ realGaugeAbscissas W = ∅ := by
      ext x
      constructor
      · intro hx
        have heq : realGaugeBranchPoint W σ hσ x = 0 := hx.1
        have hc := congrArg (nativePointAffineBorelCoordinates W) heq
        have hx0 : 0 < branchDisc W x := hx.2
        simp [realGaugeBranchPoint, hx0, nativePointAffineBorelCoordinates] at hc
      · simp
    change volume ((realGaugeBranchPoint W σ hσ ⁻¹' {0}) ∩ realGaugeAbscissas W) = 0
    rw [hempty,measure_empty]
  | some z v h =>
    refine measure_mono_null (t := {z}) ?_ (measure_singleton z)
    intro x hx
    have heq : realGaugeBranchPoint W σ hσ x = .some z v h := hx.1
    have hc := congrArg (nativePointAffineBorelCoordinates W) heq
    have hx0 : 0 < branchDisc W x := hx.2
    have hc' : (x,realGaugeBranchY W σ x) = (z,v) := by
      simpa [realGaugeBranchPoint, hx0, nativePointAffineBorelCoordinates] using hc
    exact congrArg Prod.fst hc'

private theorem measurableSet_realPointSingleton (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet ({P} : Set W.toAffine.Point) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  have hC : Measurable (nativePointAffineBorelCoordinates W) := comap_measurable _
  have hset : nativePointAffineBorelCoordinates W ⁻¹' {nativePointAffineBorelCoordinates W P} =
      {P} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_singleton_iff,
      (nativePointAffineBorelCoordinates_injective W).eq_iff]
  rw [← hset]
  apply MeasurableSet.preimage _ hC
  generalize nativePointAffineBorelCoordinates W P = p
  rw [measurableSet_sum_iff]
  cases p with
  | inl a =>
    cases a
    have hl : Sum.inl ⁻¹' ({Sum.inl PUnit.unit} : Set (PUnit.{1} ⊕ ℝ × ℝ)) = univ := by
      ext t; cases t; simp
    have hr : Sum.inr ⁻¹' ({Sum.inl PUnit.unit} : Set (PUnit.{1} ⊕ ℝ × ℝ)) = ∅ := by
      ext t; simp
    rw [hl,hr]
    exact ⟨MeasurableSet.univ,MeasurableSet.empty⟩
  | inr q =>
    have hl : Sum.inl ⁻¹' ({Sum.inr q} : Set (PUnit.{1} ⊕ ℝ × ℝ)) = ∅ := by
      ext t; simp
    have hr : Sum.inr ⁻¹' ({Sum.inr q} : Set (PUnit.{1} ⊕ ℝ × ℝ)) = {q} := by
      ext t; simp
    rw [hl,hr]
    exact ⟨MeasurableSet.empty,measurableSet_singleton q⟩

theorem realGaugeMeasure_singleton (W : WeierstrassCurve ℝ) [W.IsElliptic] (P : W.toAffine.Point) :
    realGaugeMeasure W {P} = 0 := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [realGaugeMeasure_apply W (measurableSet_realPointSingleton W P),
    xGauge_preimage_singleton, xGauge_preimage_singleton, zero_add]

instance (W : WeierstrassCurve ℝ) [W.IsElliptic] : NullSingletonClass (realGaugeMeasure W) :=
  ⟨realGaugeMeasure_singleton W⟩

private def pointDen (W : WeierstrassCurve ℝ) : W.toAffine.Point → ℝ :=
  Sum.elim (fun _ : PUnit.{1} ↦ 0) (fun q : ℝ × ℝ ↦ den W q.1 q.2) ∘
    nativePointAffineBorelCoordinates W

private theorem measurable_pointDen (W : WeierstrassCurve ℝ) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (pointDen W) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  have hg : Continuous (fun q : ℝ × ℝ ↦ den W q.1 q.2) := by unfold den affineGradientY; fun_prop
  exact ((measurable_const (a := (0:ℝ)) : Measurable (fun _ : PUnit.{1} ↦ (0:ℝ))).sumElim
    hg.measurable).comp (comap_measurable _)

private theorem branchPoint_recover_pos (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) (hP : 0 < pointDen W P) :
    ∃ x ∈ realGaugeAbscissas W, realGaugeBranchPoint W 1 (by norm_num) x = P := by
  cases P with
  | zero => simp [pointDen,nativePointAffineBorelCoordinates] at hP
  | some x y h =>
    have hpos : 0 < den W x y := hP
    have hx : 0 < branchDisc W x := by
      rw [← den_sq_eq_branchDisc W h.1]
      exact pow_pos hpos _
    refine ⟨x,hx,?_⟩
    apply nativePointAffineBorelCoordinates_injective W
    simp [realGaugeBranchPoint,hx,nativePointAffineBorelCoordinates,branchY_recover_pos W h.1 hpos]

private theorem branchPoint_recover_neg (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) (hP : pointDen W P < 0) :
    ∃ x ∈ realGaugeAbscissas W, realGaugeBranchPoint W (-1) (by norm_num) x = P := by
  cases P with
  | zero => simp [pointDen,nativePointAffineBorelCoordinates] at hP
  | some x y h =>
    have hneg : den W x y < 0 := hP
    have hx : 0 < branchDisc W x := by
      rw [← den_sq_eq_branchDisc W h.1]
      exact sq_pos_of_ne_zero hneg.ne
    refine ⟨x,hx,?_⟩
    apply nativePointAffineBorelCoordinates_injective W
    simp [realGaugeBranchPoint,hx,nativePointAffineBorelCoordinates,branchY_recover_neg W h.1 hneg]

private theorem branchPoint_injOn (W : WeierstrassCurve ℝ) [W.IsElliptic] (σ : ℝ) (hσ : σ^2=1) :
    InjOn (realGaugeBranchPoint W σ hσ) (realGaugeAbscissas W) := by
  intro x hx t ht h
  have hx0 : 0 < branchDisc W x := hx
  have ht0 : 0 < branchDisc W t := ht
  have hc : (x, realGaugeBranchY W σ x) = (t, realGaugeBranchY W σ t) := by
    simpa [realGaugeBranchPoint,hx0,ht0,nativePointAffineBorelCoordinates] using
      congrArg (nativePointAffineBorelCoordinates W) h
  exact congrArg Prod.fst hc

private def branchShiftX (W : WeierstrassCurve ℝ) (σ r s x : ℝ) : ℝ :=
  W.toAffine.addX x r ((realGaugeBranchY W σ x-s)/(x-r))

private def branchShiftY (W : WeierstrassCurve ℝ) (σ r s x : ℝ) : ℝ :=
  W.toAffine.addY x r (realGaugeBranchY W σ x) ((realGaugeBranchY W σ x-s)/(x-r))

private theorem coords_branchShiftAdd (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ : ℝ) (hσ : σ^2 = 1) {x r s : ℝ}
    (hx : 0 < branchDisc W x) (hr : x ≠ r) (hR : W.toAffine.Nonsingular r s) :
    nativePointAffineBorelCoordinates W (realGaugeBranchPoint W σ hσ x + .some r s hR) =
      Sum.inr (branchShiftX W σ r s x,branchShiftY W σ r s x) := by
  rw [realGaugeBranchPoint,dite_eq_left hx,Affine.Point.add_some (fun h ↦ hr h.1)]
  simp [nativePointAffineBorelCoordinates,branchShiftX,branchShiftY,Affine.slope_of_X_ne hr]

private def xDensity (W : WeierstrassCurve ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (branchDisc W x))⁻¹

private theorem xDensity_eq_inv_abs_den (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hQ : W.toAffine.Equation x y) :
    xDensity W x = ENNReal.ofReal |den W x y|⁻¹ := by
  rw [xDensity,← den_sq_eq_branchDisc W hQ,Real.sqrt_sq_eq_abs]

private theorem absJac_xDensity_cancel {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ENNReal.ofReal |b/a| * ENNReal.ofReal |b|⁻¹ = ENNReal.ofReal |a|⁻¹ := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_div]
  field_simp [abs_ne_zero.mpr ha,abs_ne_zero.mpr hb]

private theorem branchTranslationArea (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ τ : ℝ) (hσ : σ^2=1) (hτ : τ^2=1) {r s : ℝ} (hR : W.toAffine.Nonsingular r s)
    {A : Set ℝ} (hA : MeasurableSet A)
    (hreg : ∀ x ∈ A, 0 < branchDisc W x ∧ x ≠ r ∧ 0 < branchDisc W (branchShiftX W σ r s x))
    (hmatch : ∀ x ∈ A, realGaugeBranchPoint W σ hσ x + .some r s hR =
      realGaugeBranchPoint W τ hτ (branchShiftX W σ r s x)) :
    MeasurableSet (branchShiftX W σ r s '' A) ∧
      ((∫⁻ y in branchShiftX W σ r s '' A, xDensity W y) = ∫⁻ x in A, xDensity W x) := by
  let u := branchShiftX W σ r s
  let v := branchShiftY W σ r s
  let d := fun x ↦ den W (u x) (v x) / den W x (realGaugeBranchY W σ x)
  have hder (x : ℝ) (hx : x ∈ A) : HasDerivWithinAt u (d x) A x :=
    HasDerivAt.hasDerivWithinAt
      (native_branch_translation_derivative W σ x r s hσ (hreg x hx).1 (hreg x hx).2.1 hR.1)
  have hu : InjOn u A := by
    intro x hx z hz h
    have hsum : realGaugeBranchPoint W σ hσ x + .some r s hR = realGaugeBranchPoint W σ hσ z + .some r s hR :=
      (hmatch x hx).trans ((congrArg (realGaugeBranchPoint W τ hτ) h).trans (hmatch z hz).symm)
    exact branchPoint_injOn W σ hσ (hreg x hx).1 (hreg z hz).1 (add_right_cancel hsum)
  refine ⟨hA.image_of_continuousOn_injOn (fun x hx ↦ (hder x hx).continuousWithinAt) hu, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hA hder hu]
  refine setLIntegral_congr_fun hA ?_
  intro x hx
  have hX : 0 < branchDisc W x := (hreg x hx).1
  have hU : 0 < branchDisc W (u x) := (hreg x hx).2.2
  have hc := (coords_branchShiftAdd W σ hσ hX (hreg x hx).2.1 hR).symm.trans
    (congrArg (nativePointAffineBorelCoordinates W) (hmatch x hx))
  have hc' : (u x,v x) = (u x,realGaugeBranchY W τ (u x)) := by
    simpa [u,v,realGaugeBranchPoint,hU,nativePointAffineBorelCoordinates] using hc
  have hv : v x = realGaugeBranchY W τ (u x) := congrArg Prod.snd hc'
  have hσ0 : σ ≠ 0 := by intro h; simp [h] at hσ
  have hτ0 : τ ≠ 0 := by intro h; simp [h] at hτ
  have hn₁ : den W x (realGaugeBranchY W σ x) ≠ 0 := by
    rw [den_branchY]
    exact mul_ne_zero hσ0 (Real.sqrt_pos.2 hX).ne'
  have hn₂ : den W (u x) (v x) ≠ 0 := by
    rw [hv,den_branchY]
    exact mul_ne_zero hτ0 (Real.sqrt_pos.2 hU).ne'
  have hEq₁ := realGaugeBranchY_equation W σ x hσ hX.le
  have hEq₂ : W.toAffine.Equation (u x) (v x) := by
    rw [hv]
    exact realGaugeBranchY_equation W τ (u x) hτ hU.le
  change ENNReal.ofReal |d x| * xDensity W (u x) = xDensity W x
  rw [xDensity_eq_inv_abs_den W hEq₁,xDensity_eq_inv_abs_den W hEq₂]
  exact absJac_xDensity_cancel hn₁ hn₂

private def chartSign (b : Bool) : ℝ := if b then 1 else -1

private theorem chartSign_sq (b : Bool) : chartSign b ^ 2 = 1 := by
  cases b <;> norm_num [chartSign]

private def signedChart (W : WeierstrassCurve ℝ) [W.IsElliptic] (b : Bool) (x : ℝ) :
    W.toAffine.Point :=
  realGaugeBranchPoint W (chartSign b) (chartSign_sq b) x

private def signRegion (W : WeierstrassCurve ℝ) (b : Bool) : Set W.toAffine.Point :=
  {P | 0 < chartSign b * pointDen W P}

private theorem measurableSet_signRegion (W : WeierstrassCurve ℝ) (b : Bool) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet (signRegion W b) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  exact measurableSet_lt measurable_const (measurable_const.mul (measurable_pointDen W))

private theorem measurable_signedChart (W : WeierstrassCurve ℝ) [W.IsElliptic] (b : Bool) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (signedChart W b) :=
  measurable_branchPoint W (chartSign b) (chartSign_sq b)

private theorem signedChart_mem_signRegion (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (b : Bool) {x : ℝ} (hx : x ∈ realGaugeAbscissas W) : signedChart W b x ∈ signRegion W b := by
  have h : 0 < W.Ψ₂Sq.eval x := hx
  have hC : pointDen W (signedChart W b x) = chartSign b * Real.sqrt (W.Ψ₂Sq.eval x) := by
    unfold signedChart
    rw [realGaugeBranchPoint,dite_eq_left h]
    exact den_branchY W (chartSign b) x
  change 0 < chartSign b * pointDen W (signedChart W b x)
  rw [hC,← mul_assoc,← pow_two,chartSign_sq,one_mul]
  exact Real.sqrt_pos.2 h

private theorem signedChart_recover (W : WeierstrassCurve ℝ) [W.IsElliptic] (b : Bool)
    (P : W.toAffine.Point) (hP : P ∈ signRegion W b) :
    ∃ x ∈ realGaugeAbscissas W, signedChart W b x = P := by
  cases b with
  | false =>
    have h : pointDen W P < 0 := by simpa [signRegion,chartSign] using hP
    obtain ⟨x,hx,hP'⟩ := branchPoint_recover_neg W P h
    exact ⟨x,hx,by simpa [signedChart,chartSign] using hP'⟩
  | true =>
    have h : 0 < pointDen W P := by simpa [signRegion,chartSign] using hP
    obtain ⟨x,hx,hP'⟩ := branchPoint_recover_pos W P h
    exact ⟨x,hx,by simpa [signedChart,chartSign] using hP'⟩

private theorem signRegions_disjoint (W : WeierstrassCurve ℝ) :
    Disjoint (signRegion W false) (signRegion W true) := by
  rw [Set.disjoint_left]
  intro P h₁ h₂
  have h₁' : pointDen W P < 0 := by simpa [signRegion,chartSign] using h₁
  have h₂' : 0 < pointDen W P := by simpa [signRegion,chartSign] using h₂
  exact h₁'.not_ge h₂'.le

private def irregularPoints (W : WeierstrassCurve ℝ) : Set W.toAffine.Point :=
  {P | pointDen W P = 0}

private def pointAbscissaTag (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) :
    PUnit.{1} ⊕ ℝ :=
  Sum.map id Prod.fst (nativePointAffineBorelCoordinates W P)

private theorem irregularPoints_finite (W : WeierstrassCurve ℝ) :
    (irregularPoints W).Finite := by
  have hi : InjOn (pointAbscissaTag W) (irregularPoints W) := by
    rintro (_ | ⟨x,y,h⟩) hP (_ | ⟨z,v,h'⟩) hQ he
    · rfl
    · cases he
    · cases he
    · have hX : x=z := by simpa [pointAbscissaTag,nativePointAffineBorelCoordinates] using he
      subst z
      have h₁ : den W x y = 0 := hP
      have h₂ : den W x v = 0 := hQ
      have hY : y=v := by
        unfold den affineGradientY at h₁ h₂
        linarith only [h₁,h₂]
      subst v
      rfl
  have hr : {x : ℝ | W.Ψ₂Sq.IsRoot x}.Finite :=
    Polynomial.finite_setOfPred_isRoot (W.Ψ₂Sq_ne_zero (by norm_num))
  have hf : ({Sum.inl PUnit.unit} ∪ Sum.inr '' {x : ℝ | W.Ψ₂Sq.IsRoot x} :
      Set (PUnit.{1} ⊕ ℝ)).Finite :=
    (Set.finite_singleton _).union (hr.image Sum.inr)
  refine Set.Finite.of_finite_image (hf.subset ?_) hi
  rintro _ ⟨P,hP,rfl⟩
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    refine Or.inr ⟨x, ?_, rfl⟩
    have h0 : den W x y=0 := hP
    change branchDisc W x = 0
    rw [← den_sq_eq_branchDisc W h.1,h0,zero_pow (by decide)]

private def sourceExceptions (W : WeierstrassCurve ℝ) [W.IsElliptic] (r : ℝ) :
    Set W.toAffine.Point :=
  irregularPoints W ∪ {signedChart W false r, signedChart W true r}

private theorem sourceExceptions_finite (W : WeierstrassCurve ℝ) [W.IsElliptic] (r : ℝ) :
    (sourceExceptions W r).Finite :=
  (irregularPoints_finite W).union ((Set.finite_singleton _).insert _)

private theorem realGaugeMeasure_finiteSet_null (W : WeierstrassCurve ℝ) [W.IsElliptic]
    {S : Set W.toAffine.Point} (hS : S.Finite) : realGaugeMeasure W S = 0 :=
  hS.countable.measure_zero _

private theorem measurableSet_finite_realPoints (W : WeierstrassCurve ℝ)
    {S : Set W.toAffine.Point} (hS : S.Finite) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    MeasurableSet S := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let : MeasurableSingletonClass W.toAffine.Point := ⟨measurableSet_realPointSingleton W⟩
  exact hS.measurableSet

private def gaugeLintegral (W : WeierstrassCurve ℝ) (A : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x in A, xDensity W x

private theorem gaugeXMeasure_apply (W : WeierstrassCurve ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    realGaugeXMeasure W A = gaugeLintegral W (realGaugeAbscissas W ∩ A) := by
  rw [realGaugeXMeasure, withDensity_apply _ hA, Measure.restrict_restrict hA, inter_comm A]; rfl

private def signedPreimage (W : WeierstrassCurve ℝ) [W.IsElliptic] (b : Bool)
    (S : Set W.toAffine.Point) : Set ℝ :=
  realGaugeAbscissas W ∩ signedChart W b ⁻¹' S

private theorem measurableSet_signedPreimage (W : WeierstrassCurve ℝ) [W.IsElliptic] (b : Bool) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {S : Set W.toAffine.Point}, MeasurableSet S → MeasurableSet (signedPreimage W b S) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro S hS
  exact (measurableSet_regularAbscissas W).inter (hS.preimage (measurable_signedChart W b))

private theorem realGaugeMeasure_as_sum (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {S : Set W.toAffine.Point}, MeasurableSet S →
      realGaugeMeasure W S =
        gaugeLintegral W (signedPreimage W true S) + gaugeLintegral W (signedPreimage W false S) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro S hS
  rw [realGaugeMeasure_apply W hS,
    gaugeXMeasure_apply W (hS.preimage (measurable_branchPoint W 1 (by norm_num))),
    gaugeXMeasure_apply W (hS.preimage (measurable_branchPoint W (-1) (by norm_num)))]; rfl

private theorem signedShift_recovers (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (b c : Bool) {x r s : ℝ} (hX : x ∈ realGaugeAbscissas W) (hx : x ≠ r)
    (hR : W.toAffine.Nonsingular r s)
    (hSign : signedChart W b x + .some r s hR ∈ signRegion W c) :
    branchShiftX W (chartSign b) r s x ∈ realGaugeAbscissas W ∧
      signedChart W b x + .some r s hR =
        signedChart W c (branchShiftX W (chartSign b) r s x) := by
  obtain ⟨y,hy,hyQ⟩ := signedChart_recover W c _ hSign
  have hleft := coords_branchShiftAdd W (chartSign b) (chartSign_sq b) hX hx hR
  have hright : nativePointAffineBorelCoordinates W (signedChart W c y) =
      Sum.inr (y, realGaugeBranchY W (chartSign c) y) := by
    have hyv : 0 < W.Ψ₂Sq.eval y := hy
    unfold signedChart
    rw [realGaugeBranchPoint,dite_eq_left hyv]
    rfl
  have hc := hleft.symm.trans ((congrArg (nativePointAffineBorelCoordinates W) hyQ.symm).trans hright)
  have hy' : branchShiftX W (chartSign b) r s x = y := congrArg Prod.fst (Sum.inr.inj hc)
  rw [hy']
  exact ⟨hy,hyQ.symm⟩

private theorem realGaugeMeasure_map_add_right_le (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measure.map (fun Q : W.toAffine.Point ↦ Q+P) (realGaugeMeasure W) ≤ realGaugeMeasure W := by
  classical
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  cases P with
  | zero =>
    rw [show (fun Q : W.toAffine.Point ↦ Q + (Affine.Point.zero : W.toAffine.Point)) = id from
      funext (fun Q ↦ by change Q + 0 = Q; exact add_zero Q), Measure.map_id]
  | some r s hR =>
    let R : W.toAffine.Point := .some r s hR
    let T : W.toAffine.Point → W.toAffine.Point := fun Q ↦ Q+R
    have hT : Measurable T := by
      rw [show T = (fun Q : W.toAffine.Point ↦ R+Q) from funext (fun Q ↦ add_comm Q R)]
      exact measurable_nativePointAmbientTranslate W R
    change Measure.map T (realGaugeMeasure W) ≤ realGaugeMeasure W
    refine Measure.le_iff.2 ?_
    intro B hB
    let E := irregularPoints W ∪ T '' sourceExceptions W r
    have hE : E.Finite := (irregularPoints_finite W).union ((sourceExceptions_finite W r).image T)
    let B₀ := B \ E
    have hB₀ : MeasurableSet B₀ := hB.diff (measurableSet_finite_realPoints W hE)
    let U (b : Bool) := branchShiftX W (chartSign b) r s
    let S (b : Bool) := signedPreimage W b (T ⁻¹' B₀)
    let A (b c : Bool) := S b ∩ (T ∘ signedChart W b) ⁻¹' signRegion W c
    have hA (b c : Bool) : MeasurableSet (A b c) :=
      (measurableSet_signedPreimage W b (hB₀.preimage hT)).inter
        ((measurableSet_signRegion W c).preimage (hT.comp (measurable_signedChart W b)))
    have hSplit (b : Bool) : S b = A b true ∪ A b false := by
      ext x
      constructor
      · intro hx
        have hB₀x : T (signedChart W b x) ∈ B₀ := hx.2
        have hn : pointDen W (T (signedChart W b x)) ≠ 0 := by
          intro hz
          exact hB₀x.2 (Or.inl hz)
        rcases lt_or_gt_of_ne hn with hn | hn
        · exact Or.inr ⟨hx,by simpa [signRegion,chartSign,Function.comp_def] using hn⟩
        · exact Or.inl ⟨hx,by simpa [signRegion,chartSign,Function.comp_def] using hn⟩
      · rintro (hx | hx) <;> exact hx.1
    have hRowDisjoint (b : Bool) : Disjoint (A b true) (A b false) := by
      rw [Set.disjoint_left]
      intro x hx hz
      exact Set.disjoint_left.mp (signRegions_disjoint W) hz.2 hx.2
    have hCase (b c : Bool) (x : ℝ) (hx : x ∈ A b c) :
        0 < branchDisc W x ∧ x ≠ r ∧ 0 < branchDisc W (U b x) ∧
          T (signedChart W b x) = signedChart W c (U b x) := by
      have hxD : x ∈ realGaugeAbscissas W := hx.1.1
      have hxB : T (signedChart W b x) ∈ B₀ := hx.1.2
      have hne : x ≠ r := by
        intro he
        subst x
        have hrE : signedChart W b r ∈ sourceExceptions W r := by
          cases b <;> simp [sourceExceptions]
        exact hxB.2 (Or.inr ⟨_,hrE,rfl⟩)
      obtain ⟨hy,heq⟩ := signedShift_recovers W b c hxD hne hR hx.2
      exact ⟨hxD,hne,hy,heq⟩
    have hArea (b c : Bool) :
        MeasurableSet (U b '' A b c) ∧
          gaugeLintegral W (U b '' A b c) = gaugeLintegral W (A b c) :=
      branchTranslationArea W (chartSign b) (chartSign c) (chartSign_sq b) (chartSign_sq c)
        hR (hA b c) (fun x hx ↦ ⟨(hCase b c x hx).1,(hCase b c x hx).2.1,(hCase b c x hx).2.2.1⟩)
        (fun x hx ↦ (hCase b c x hx).2.2.2)
    have hSub (b c : Bool) : U b '' A b c ⊆ signedPreimage W c B₀ := by
      rintro _ ⟨x,hx,rfl⟩
      have h := hCase b c x hx
      refine ⟨h.2.2.1,?_⟩
      change signedChart W c (U b x) ∈ B₀
      rw [← h.2.2.2]
      exact hx.1.2
    have hDisjoint (c : Bool) : Disjoint (U true '' A true c) (U false '' A false c) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
      have hEq : T (signedChart W true x) = T (signedChart W false z) :=
        (hCase true c x hx).2.2.2.trans
          ((congrArg (signedChart W c) he.symm).trans (hCase false c z hz).2.2.2.symm)
      have hsame : signedChart W true x = signedChart W false z := add_right_cancel hEq
      have h₁ := signedChart_mem_signRegion W true (hCase true c x hx).1
      have h₂ := signedChart_mem_signRegion W false (hCase false c z hz).1
      rw [hsame] at h₁
      exact Set.disjoint_left.mp (signRegions_disjoint W) h₂ h₁
    have hCol (c : Bool) :
        gaugeLintegral W (A true c) + gaugeLintegral W (A false c) ≤
          gaugeLintegral W (signedPreimage W c B₀) := by
      rw [← (hArea true c).2,← (hArea false c).2]
      unfold gaugeLintegral
      rw [← lintegral_union (hArea false c).1 (hDisjoint c)]
      exact lintegral_mono_set (union_subset (hSub true c) (hSub false c))
    have hRow (b : Bool) :
        gaugeLintegral W (S b) = gaugeLintegral W (A b true) + gaugeLintegral W (A b false) := by
      unfold gaugeLintegral
      rw [hSplit b,lintegral_union (hA b false) (hRowDisjoint b)]
    have h₀ : realGaugeMeasure W (T ⁻¹' B₀) ≤ realGaugeMeasure W B₀ := by
      rw [realGaugeMeasure_as_sum W (hB₀.preimage hT),realGaugeMeasure_as_sum W hB₀]
      change gaugeLintegral W (S true) + gaugeLintegral W (S false) ≤ _
      rw [hRow true,hRow false]
      calc
        _ = (gaugeLintegral W (A true true) + gaugeLintegral W (A false true)) +
            (gaugeLintegral W (A true false) + gaugeLintegral W (A false false)) := by ac_rfl
        _ ≤ _ := add_le_add (hCol true) (hCol false)
    have hTi : Function.Injective T := fun _ _ h ↦ add_right_cancel h
    have hPreE : (T ⁻¹' E).Finite := Set.Finite.preimage hTi.injOn hE
    have heq : realGaugeMeasure W (T ⁻¹' B₀) = realGaugeMeasure W (T ⁻¹' B) := by
      change realGaugeMeasure W (T ⁻¹' (B \ E)) = _
      rw [Set.preimage_sdiff,measure_sdiff_null (realGaugeMeasure_finiteSet_null W hPreE)]
    rw [Measure.map_apply hT hB,← heq]
    exact h₀.trans (measure_mono sdiff_subset)

private theorem realGaugeMeasure_map_add_right (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measure.map (fun Q : W.toAffine.Point ↦ Q+P) (realGaugeMeasure W) = realGaugeMeasure W := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  let T : W.toAffine.Point → W.toAffine.Point := fun Q ↦ Q+P
  let U : W.toAffine.Point → W.toAffine.Point := fun Q ↦ Q+(-P)
  have hT : Measurable T := by
    rw [show T = (fun Q : W.toAffine.Point ↦ P+Q) from funext (fun Q ↦ add_comm Q P)]
    exact measurable_nativePointAmbientTranslate W P
  have hU : Measurable U := by
    rw [show U = (fun Q : W.toAffine.Point ↦ (-P)+Q) from funext (fun Q ↦ add_comm Q (-P))]
    exact measurable_nativePointAmbientTranslate W (-P)
  have h : Measure.map U (realGaugeMeasure W) ≤ realGaugeMeasure W :=
    realGaugeMeasure_map_add_right_le W (-P)
  have hh := Measure.map_mono h hT
  rw [Measure.map_map hT hU,show T ∘ U = id from funext (fun Q ↦ by simp [T,U,add_assoc]),
    Measure.map_id] at hh
  exact le_antisymm (realGaugeMeasure_map_add_right_le W P) hh

/-- Every translation of the native real elliptic point group preserves the
Borel measure of the chosen Weierstrass invariant differential. -/
theorem realGaugeMeasure_map_add_left (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measure.map (fun Q : W.toAffine.Point ↦ P+Q) (realGaugeMeasure W) = realGaugeMeasure W := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [show (fun Q : W.toAffine.Point ↦ P+Q) = (fun Q ↦ Q+P) from funext (fun Q ↦ add_comm P Q)]
  exact realGaugeMeasure_map_add_right W P

instance (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    (realGaugeMeasure W).IsAddLeftInvariant := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  exact ⟨realGaugeMeasure_map_add_left W⟩

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

end
