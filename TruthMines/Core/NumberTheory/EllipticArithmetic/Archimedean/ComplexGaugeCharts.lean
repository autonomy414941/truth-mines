/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.InvariantDifferentialChord
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PointAdditionTopology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PointCompactificationBorel
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two complex affine gauge sheets

The density of the absolute invariant differential is twice the reciprocal
complex norm of the two-division polynomial on each sheet. The factor two is
the local normalization of `|ω ∧ ω̄|`. Two analytic cuts give measurable
global sheets and the same native point topology and Borel space.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial WeierstrassCurve MeasureTheory Set
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical Topology ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

noncomputable section

private abbrev den (W : WeierstrassCurve ℂ) (x y : ℂ) : ℂ := affineGradientY W x y

/-- The principal and opposite slit planes used for the two analytic charts. -/
def complexStrip (i : Bool) : Set ℂ :=
  {z | (if i then -z else z) ∈ Complex.slitPlane}

/-- The square root on the chosen complex slit-plane chart. -/
def complexStripRoot (i : Bool) (z : ℂ) : ℂ :=
  if i then Complex.I * Complex.sqrt (-z) else Complex.sqrt z

/-- Both complex square-root formulas square to the original value. -/
theorem complexStripRoot_square (i : Bool) (z : ℂ) : complexStripRoot i z ^ 2 = z := by
  cases i <;> simp [complexStripRoot, Complex.sqrt, mul_pow, Complex.I_sq]

private theorem complexStripRoot_differentiableAt {i : Bool} {z : ℂ} (hz : z ∈ complexStrip i) :
    DifferentiableAt ℂ (complexStripRoot i) z := by
  cases i with
  | false => exact Complex.differentiableAt_sqrt hz
  | true =>
    change DifferentiableAt ℂ (fun z : ℂ ↦ Complex.I * Complex.sqrt (-z)) z
    have h : -z ∈ Complex.slitPlane := hz
    have hn : DifferentiableAt ℂ (fun w : ℂ ↦ -w) z := differentiableAt_id.neg
    exact ((Complex.differentiableAt_sqrt h).comp z hn).const_mul Complex.I

private theorem complexSqrt_measurable : Measurable Complex.sqrt := by
  let f (z : ℂ) : ℂ := (Real.sqrt ((‖z‖ + z.re) / 2) : ℂ)
  let g (z : ℂ) : ℂ := (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ)
  let e (z : ℂ) : ℂ := if 0 ≤ z.im then 1 else -1
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.comp ((continuous_norm.add Complex.continuous_re).div_const 2)).measurable
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.comp ((continuous_norm.sub Complex.continuous_re).div_const 2)).measurable
  have he : Measurable e :=
    Measurable.ite (measurableSet_le measurable_const Complex.continuous_im.measurable)
      measurable_const measurable_const
  have hs : Complex.sqrt = (fun z : ℂ ↦ f z + e z * g z * Complex.I) :=
    funext (fun _ ↦ Complex.sqrt_eq_real_add_ite)
  rw [hs]
  exact hf.add ((he.mul hg).mul measurable_const)

/-- Ordinate of a signed branch in one of the two square-root charts. -/
def complexGaugeBranchY (W : WeierstrassCurve ℂ) (i : Bool) (e x : ℂ) : ℂ :=
  (e * complexStripRoot i (W.Ψ₂Sq.eval x) - W.a₁*x - W.a₃) / 2

/-- The signed branch lies on the actual affine Weierstrass equation. -/
theorem complexGaugeBranch_equation (W : WeierstrassCurve ℂ) (i : Bool) {e x : ℂ} (he : e^2=1) :
    W.toAffine.Equation x (complexGaugeBranchY W i e x) := by
  rw [Affine.equation_iff]
  let z := complexStripRoot i (W.Ψ₂Sq.eval x)
  let y := (e*z - W.a₁*x - W.a₃)/2
  change y^2 + W.a₁*x*y + W.a₃*y = x^3+W.a₂*x^2+W.a₄*x+W.a₆
  calc
    _ = ((e*z)^2 - (W.a₁*x+W.a₃)^2)/4 := by unfold y; ring
    _ = _ := by
      rw [mul_pow, he, one_mul, show z^2 = W.Ψ₂Sq.eval x from complexStripRoot_square i _]
      simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      ring

private theorem complexGaugeBranch_differentiableAt (W : WeierstrassCurve ℂ) {i : Bool} {e x : ℂ}
    (hx : W.Ψ₂Sq.eval x ∈ complexStrip i) :
    DifferentiableAt ℂ (complexGaugeBranchY W i e) x := by
  have h := (complexStripRoot_differentiableAt hx).comp x (Polynomial.hasDerivAt W.Ψ₂Sq x).differentiableAt
  unfold complexGaugeBranchY
  exact ((h.const_mul e).sub (differentiableAt_id.const_mul W.a₁) |>.sub_const W.a₃).div_const 2

/-- The native complex points form a topological additive group in the
ordinary affine one-point compactification. -/
theorem complexPointTopologicalAddGroup (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    IsTopologicalAddGroup W.toAffine.Point := by
  have ha : W.toAffine.Nonsingular 0 (complexGaugeBranchY W false 1 0) :=
    Affine.equation_iff_nonsingular.mp (complexGaugeBranch_equation W false (by norm_num))
  have hb : W.toAffine.Nonsingular 1 (complexGaugeBranchY W false 1 1) :=
    Affine.equation_iff_nonsingular.mp (complexGaugeBranch_equation W false (by norm_num))
  exact nativePointTopologicalAddGroup_of_distinct_abscissas W ha hb zero_ne_one

/-- Native secant Jacobian in a valid analytic branch. -/
theorem complexGaugeTranslateX_hasDerivAt (W : WeierstrassCurve ℂ)
    {i : Bool} {e x r s : ℂ} (hE : e^2=1) (hP : W.Ψ₂Sq.eval x ∈ complexStrip i)
    (hR : W.toAffine.Equation r s) (hxr : x ≠ r) :
    let Y := complexGaugeBranchY W i e
    let M : ℂ → ℂ := fun t ↦ (Y t-s)/(t-r)
    let U := W.toAffine.addX x r (M x)
    let V := W.toAffine.addY x r (Y x) (M x)
    HasDerivAt (fun t ↦ W.toAffine.addX t r (M t)) (affineGradientY W U V / affineGradientY W x (Y x)) x := by
  let Y := complexGaugeBranchY W i e
  have he (t : ℂ) : W.toAffine.Equation t (Y t) := complexGaugeBranch_equation W i hE
  have hP0 : W.Ψ₂Sq.eval x ≠ 0 := by
    cases i
    · exact Complex.slitPlane_ne_zero hP
    · exact neg_ne_zero.mp (Complex.slitPlane_ne_zero hP)
  have hd : den W x (Y x) ≠ 0 := by
    intro hh
    change affineGradientY W x (Y x) = 0 at hh
    apply hP0
    rw [← nativeAffineDen_sq_eq_twoDivision W (he x), hh]
    norm_num
  have hY := nativeAffineOrdinate_hasDerivAt_of_equation W
    (complexGaugeBranch_differentiableAt W (e := e) hP).hasDerivAt (Filter.Eventually.of_forall he) hd
  exact nativeAffineAddX_hasDerivAt W Y (he x) hR hxr hd hY

/-- Choose a fixed analytic square-root cut measurably at each abscissa. -/
def complexPatchIndex (W : WeierstrassCurve ℂ) (x : ℂ) : Bool :=
  if W.Ψ₂Sq.eval x ∈ Complex.slitPlane then false else true

/-- The selected cut is valid at every regular abscissa. -/
theorem complexPatchIndex_mem (W : WeierstrassCurve ℂ) {x : ℂ} (hx : W.Ψ₂Sq.eval x ≠ 0) :
    W.Ψ₂Sq.eval x ∈ complexStrip (complexPatchIndex W x) := by
  by_cases h : W.Ψ₂Sq.eval x ∈ Complex.slitPlane
  · simp [complexPatchIndex, complexStrip, h]
  · have hn := (Complex.mem_slitPlane_or_neg_mem_slitPlane hx).resolve_left h
    simpa [complexPatchIndex, complexStrip, h] using hn

/-- The global ordinate made from the two cuts is Borel. -/
theorem complexGaugeBranchY_measurable (W : WeierstrassCurve ℂ) (e : ℂ) :
    Measurable (fun x ↦ complexGaugeBranchY W (complexPatchIndex W x) e x) := by
  have hD := W.Ψ₂Sq.continuous.measurable
  have hy (i : Bool) : Measurable (complexGaugeBranchY W i e) := by
    have hi : Measurable (fun x ↦ complexStripRoot i (W.Ψ₂Sq.eval x)) := by
      cases i with
      | false => exact complexSqrt_measurable.comp hD
      | true =>
        exact measurable_const.mul (complexSqrt_measurable.comp hD.neg)
    exact ((measurable_const.mul hi).sub
      (measurable_const.mul measurable_id)).sub measurable_const |>.div_const 2
  have hop : MeasurableSet {x : ℂ | W.Ψ₂Sq.eval x ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.measurableSet.preimage hD
  have ee : (fun x ↦ complexGaugeBranchY W (complexPatchIndex W x) e x) =
      (fun x ↦ if W.Ψ₂Sq.eval x ∈ Complex.slitPlane then complexGaugeBranchY W false e x
        else complexGaugeBranchY W true e x) := by
    funext x
    unfold complexPatchIndex
    split <;> rfl
  rw [ee]
  exact Measurable.ite hop (hy false) (hy true)

/-- The actual affine point in a signed global gauge sheet. -/
def complexGaugeBranch (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (e : ℂ) (he : e^2=1) (x : ℂ) : W.toAffine.Point :=
  .some x (complexGaugeBranchY W (complexPatchIndex W x) e x)
    (Affine.equation_iff_nonsingular.mp (complexGaugeBranch_equation W _ he))

/-- The actual signed sheet is Borel measurable. -/
theorem complexGaugeBranch_measurable (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (e : ℂ) (he : e^2=1) :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    Measurable (complexGaugeBranch W e he) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  refine measurable_comap_iff.mpr ?_
  change Measurable (fun x : ℂ ↦ (Sum.inr
    (x, complexGaugeBranchY W (complexPatchIndex W x) e x) : PUnit.{1} ⊕ (ℂ × ℂ)))
  exact measurable_inr.comp (measurable_id.prodMk (complexGaugeBranchY_measurable W e))

/-- Complex-place differential density of one affine sheet. -/
def complexGaugeDensity (W : WeierstrassCurve ℂ) (x : ℂ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal (‖W.Ψ₂Sq.eval x‖⁻¹)

/-- One sheet's weighted measure in the complex abscissa coordinate. -/
def complexGaugeXMeasure (W : WeierstrassCurve ℂ) : Measure ℂ :=
  volume.withDensity (complexGaugeDensity W)

/-- Absolute invariant-differential measure on the actual complex elliptic
point group, in the complex-place normalization. -/
def complexGaugeMeasure (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    @Measure W.toAffine.Point (nativePointAmbientBorel W) :=
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  Measure.map (complexGaugeBranch W 1 (by norm_num)) (complexGaugeXMeasure W) +
    Measure.map (complexGaugeBranch W (-1) (by norm_num)) (complexGaugeXMeasure W)

/-- Evaluation of the differential measure on any native Borel set,
as the sum of its two genuine affine-sheet preimages. -/
theorem complexGaugeMeasure_apply (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ {S : Set W.toAffine.Point}, MeasurableSet S →
      complexGaugeMeasure W S =
        complexGaugeXMeasure W (complexGaugeBranch W 1 (by norm_num) ⁻¹' S) +
        complexGaugeXMeasure W (complexGaugeBranch W (-1) (by norm_num) ⁻¹' S) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  intro S hS
  rw [complexGaugeMeasure, Measure.add_apply,
    Measure.map_apply (complexGaugeBranch_measurable W 1 (by norm_num)) hS,
    Measure.map_apply (complexGaugeBranch_measurable W (-1) (by norm_num)) hS]

/-- The two affine sheets and the complex normalization give the factor four. -/
theorem complexGaugeMeasure_univ (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    complexGaugeMeasure W univ = 4 * ∫⁻ x : ℂ, ENNReal.ofReal (‖W.Ψ₂Sq.eval x‖⁻¹) := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [complexGaugeMeasure_apply W MeasurableSet.univ, preimage_univ, preimage_univ, ← two_mul]
  rw [complexGaugeXMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm : Measurable (fun x : ℂ ↦ ENNReal.ofReal (‖W.Ψ₂Sq.eval x‖⁻¹)) :=
    W.Ψ₂Sq.continuous.measurable.norm.inv.ennreal_ofReal
  change (2 : ℝ≥0∞) * (∫⁻ x : ℂ, (2 : ℝ≥0∞) * ENNReal.ofReal (‖W.Ψ₂Sq.eval x‖⁻¹)) = _
  rw [lintegral_const_mul _ hm, ← mul_assoc]
  norm_num

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
