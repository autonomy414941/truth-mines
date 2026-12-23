/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.TamagawaHaar
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.WithDensity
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
-/

public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

open Polynomial WeierstrassCurve MeasureTheory Set
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped ENNReal

noncomputable section

private def den (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ :=
  2*y + W.a₁*x + W.a₃

private def num (W : WeierstrassCurve ℝ) (x y : ℝ) : ℝ :=
  3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y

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
  simp [Cubic.toPoly, Polynomial.derivative_mul, Polynomial.derivative_pow, num, den] at hp ⊢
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
    unfold den V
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

private def branchY (W : WeierstrassCurve ℝ) (σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (branchDisc W x) - W.a₁*x - W.a₃) / 2

private theorem den_branchY (W : WeierstrassCurve ℝ) (σ x : ℝ) :
    den W x (branchY W σ x) = σ * Real.sqrt (branchDisc W x) := by
  unfold den branchY
  ring

private theorem branchY_equation (W : WeierstrassCurve ℝ) (σ x : ℝ)
    (hσ : σ^2 = 1) (hx : 0 ≤ branchDisc W x) :
    W.toAffine.Equation x (branchY W σ x) := by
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
    HasDerivAt (branchY W σ) (num W x (branchY W σ x) / den W x (branchY W σ x)) x := by
  let Z := Real.sqrt (branchDisc W x)
  let D := 12*x^2 + 2*W.b₂*x + 2*W.b₄
  have hZ : 0 < Z := Real.sqrt_pos.2 hx
  have hσn : σ ≠ 0 := by intro h; simp [h] at hσ
  have hη : den W x (branchY W σ x) ≠ 0 := by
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
  have hY1 : HasDerivAt (branchY W σ) ((1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁)) x := by
    convert HasDerivAt.const_mul (1/2 : ℝ) hY0 using 1
    · funext t
      simp [branchY]
      ring
    · simp [Z]
  have hP : D - 2*(σ*Z)*W.a₁ = 4*num W x (branchY W σ x) := by
    simp [D,Z,num,branchY,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  have hD : (1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁) =
      num W x (branchY W σ x) / den W x (branchY W σ x) := by
    apply (eq_div_iff hη).2
    rw [den_branchY]
    change (1/2 : ℝ)*(σ*(1/(2*Z)*D)-W.a₁)*(σ*Z) = num W x (branchY W σ x)
    calc
      _ = (σ^2*D - 2*(σ*Z)*W.a₁)/4 := by field_simp [hZ.ne']; ring
      _ = _ := by rw [hσ,one_mul,hP]; ring
  exact hD ▸ hY1

private theorem native_branch_translation_derivative (W : WeierstrassCurve ℝ) (σ x r s : ℝ)
    (hσ : σ^2=1) (hpos : 0 < branchDisc W x) (hr : x ≠ r)
    (hR : W.toAffine.Equation r s) :
    let Y := branchY W σ
    let M : ℝ → ℝ := fun t ↦ (Y t-s)/(t-r)
    let U := W.toAffine.addX x r (M x)
    let V := W.toAffine.addY x r (Y x) (M x)
    HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (den W U V / den W x (Y x)) x := by
  have hσn : σ ≠ 0 := by intro h; simp [h] at hσ
  have hη : den W x (branchY W σ x) ≠ 0 := by
    rw [den_branchY]
    exact mul_ne_zero hσn (Real.sqrt_pos.2 hpos).ne'
  exact native_addX_hasDerivAt W (branchY W σ) (branchY_equation W σ x hσ hpos.le)
    hR hr hη (branchY_hasDerivAt W σ x hσ hpos)

private def regularAbscissas (W : WeierstrassCurve ℝ) : Set ℝ :=
  {x | 0 < branchDisc W x}

private theorem measurableSet_regularAbscissas (W : WeierstrassCurve ℝ) :
    MeasurableSet (regularAbscissas W) := by
  exact (isOpen_lt continuous_const W.Ψ₂Sq.continuous).measurableSet

private theorem continuous_branchY (W : WeierstrassCurve ℝ) (σ : ℝ) :
    Continuous (branchY W σ) := by
  unfold branchY
  simp_rw [branchDisc_eq]
  fun_prop

private def branchPoint (W : WeierstrassCurve ℝ) [W.IsElliptic] (σ : ℝ) (hσ : σ^2 = 1)
    (x : ℝ) : W.toAffine.Point :=
  if hx : 0 < branchDisc W x then
    .some x (branchY W σ x) (Affine.equation_iff_nonsingular.mp (branchY_equation W σ x hσ hx.le))
  else 0

private theorem measurable_branchPoint (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ : ℝ) (hσ : σ^2 = 1) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (branchPoint W σ hσ) := by
  classical
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  refine measurable_comap_iff.mpr ?_
  change Measurable (nativePointAffineBorelCoordinates W ∘ branchPoint W σ hσ)
  let f : ℝ → PUnit.{1} ⊕ (ℝ × ℝ) := fun x ↦ Sum.inr (x, branchY W σ x)
  let g : ℝ → PUnit.{1} ⊕ (ℝ × ℝ) := fun _ ↦ Sum.inl PUnit.unit
  have hf : Measurable f := measurable_inr.comp (measurable_id.prodMk (continuous_branchY W σ).measurable)
  have hg : Measurable g := measurable_const
  have h : nativePointAffineBorelCoordinates W ∘ branchPoint W σ hσ =
      (regularAbscissas W).piecewise f g := by
    ext x
    by_cases hx : 0 < branchDisc W x
    · simp [branchPoint,regularAbscissas,Set.piecewise,f,hx,nativePointAffineBorelCoordinates]
    · simp [branchPoint,regularAbscissas,Set.piecewise,g,hx,nativePointAffineBorelCoordinates]
  rw [h]
  exact Measurable.piecewise (measurableSet_regularAbscissas W) hf hg

private def xGauge (W : WeierstrassCurve ℝ) : Measure ℝ :=
  (volume.restrict (regularAbscissas W)).withDensity
    (fun x ↦ ENNReal.ofReal (Real.sqrt (branchDisc W x))⁻¹)

/-- The absolute invariant differential, charted on the genuine real point group. -/
def realGaugeMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    @Measure W.toAffine.Point (nativePointAmbientBorel W) :=
  letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  Measure.map (branchPoint W 1 (by norm_num)) (xGauge W) +
    Measure.map (branchPoint W (-1) (by norm_num)) (xGauge W)

private theorem realGaugeMeasure_apply (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {s : Set W.toAffine.Point}, MeasurableSet s →
      realGaugeMeasure W s =
        xGauge W (branchPoint W 1 (by norm_num) ⁻¹' s) +
        xGauge W (branchPoint W (-1) (by norm_num) ⁻¹' s) := by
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
  rw [xGauge,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  simp only [regularAbscissas, branchDisc]

private theorem den_sq_eq_branchDisc (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) : den W x y ^ 2 = branchDisc W x := by
  rw [branchDisc_eq]
  exact (Affine.den_duplication_eq hP).symm

private theorem branchY_recover_pos (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) (hy : 0 < den W x y) :
    branchY W 1 x = y := by
  unfold branchY
  rw [← den_sq_eq_branchDisc W hP, Real.sqrt_sq_eq_abs, abs_of_pos hy]
  unfold den
  ring

private theorem branchY_recover_neg (W : WeierstrassCurve ℝ) {x y : ℝ}
    (hP : W.toAffine.Equation x y) (hy : den W x y < 0) :
    branchY W (-1) x = y := by
  unfold branchY
  rw [← den_sq_eq_branchDisc W hP, Real.sqrt_sq_eq_abs, abs_of_neg hy]
  unfold den
  ring

private theorem xGauge_preimage_singleton (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (σ : ℝ) (hσ : σ^2 = 1) (P : W.toAffine.Point) :
    xGauge W (branchPoint W σ hσ ⁻¹' {P}) = 0 := by
  unfold xGauge
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply' (measurableSet_regularAbscissas W)]
  cases P with
  | zero =>
    have hempty : (branchPoint W σ hσ ⁻¹' {0}) ∩ regularAbscissas W = ∅ := by
      ext x
      constructor
      · intro hx
        have heq : branchPoint W σ hσ x = 0 := hx.1
        have hc := congrArg (nativePointAffineBorelCoordinates W) heq
        have hx0 : 0 < branchDisc W x := hx.2
        simp [branchPoint, hx0, nativePointAffineBorelCoordinates] at hc
      · simp
    change volume ((branchPoint W σ hσ ⁻¹' {0}) ∩ regularAbscissas W) = 0
    rw [hempty,measure_empty]
  | some z v h =>
    refine measure_mono_null (t := {z}) ?_ (measure_singleton z)
    intro x hx
    have heq : branchPoint W σ hσ x = .some z v h := hx.1
    have hc := congrArg (nativePointAffineBorelCoordinates W) heq
    have hx0 : 0 < branchDisc W x := hx.2
    have hc' : (x,branchY W σ x) = (z,v) := by
      simpa [branchPoint, hx0, nativePointAffineBorelCoordinates] using hc
    exact congrArg Prod.fst hc'

theorem realGaugeMeasure_singleton (W : WeierstrassCurve ℝ) [W.IsElliptic] (P : W.toAffine.Point) :
    realGaugeMeasure W {P} = 0 := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  have hC : Measurable (nativePointAffineBorelCoordinates W) := comap_measurable _
  have hs : MeasurableSet ({P} : Set W.toAffine.Point) := by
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
  rw [realGaugeMeasure_apply W hs, xGauge_preimage_singleton, xGauge_preimage_singleton, zero_add]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

end
