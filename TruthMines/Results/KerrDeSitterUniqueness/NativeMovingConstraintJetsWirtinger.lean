/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMovingConstraintJets
import Mathlib.Tactic

/-! # Actual parameter rates of the moving Wirtinger operators -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily

variable (F : JointRegularFamily)

/-- Complex combination of the two actual real horizontal derivatives. -/
def complexX (g : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (dxConformal (fun q => (g q).re) p : ℂ) + I*(dxConformal (fun q => (g q).im) p : ℂ)
private def complexY (g : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (dyConformal (fun q => (g q).re) p : ℂ) + I*(dyConformal (fun q => (g q).im) p : ℂ)

private theorem complexX_rate {U : Set JointPoint} (ho : IsOpen U)
    {g : JointPoint → ℂ} (hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U)
    (hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) :
    HasDerivAt (fun s => complexX (fun q => g (s,q)) p)
      (complexX (complexParameterRate g t) p) t := by
  have R := parameter_space_rate 1 0 ho hr hp
  have I' := parameter_space_rate 1 0 ho hi hp
  simp only [d0,inv_one,one_mul] at R I'
  have H := R.ofReal_comp.add (I'.ofReal_comp.const_mul Complex.I)
  unfold complexX
  simp_rw [complexParameterRate_re,complexParameterRate_im]
  exact H

private theorem complexY_rate {U : Set JointPoint} (ho : IsOpen U)
    {g : JointPoint → ℂ} (hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U)
    (hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) :
    HasDerivAt (fun s => complexY (fun q => g (s,q)) p)
      (complexY (complexParameterRate g t) p) t := by
  have R := parameter_space_rate 1 1 ho hr hp
  have I' := parameter_space_rate 1 1 ho hi hp
  simp only [d1] at R I'
  have H := R.ofReal_comp.add (I'.ofReal_comp.const_mul Complex.I)
  unfold complexY
  simp_rw [complexParameterRate_re,complexParameterRate_im]
  exact H

private def scaledWirtinger (σ : ℂ) (μ : ℝ) (g : OrbitPlane → ℂ) (p : OrbitPlane) : ℂ :=
  (1/2:ℂ)*((μ⁻¹:ℂ)*complexX g p+σ*complexY g p)

private theorem scaledWirtinger_rate (σ : ℂ) (μ₀ : ℝ)
    {U : Set JointPoint} (ho : IsOpen U) {g : JointPoint → ℂ}
    (hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U)
    (hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) (hs : F.scale t = 1) :
    HasDerivAt (fun s => scaledWirtinger σ (μ₀/F.scale s) (fun q => g (s,q)) p)
      (scaledWirtinger σ μ₀ (complexParameterRate g t) p +
        (1/2:ℂ)*((deriv F.scale t*μ₀⁻¹:ℝ):ℂ)*complexX (fun q => g (t,q)) p) t := by
  have X := complexX_rate ho hr hi hp
  have Y := complexY_rate ho hr hi hp
  have S := (((F.scale_smooth.differentiable (by simp) t).hasDerivAt).mul_const μ₀⁻¹).ofReal_comp
  have H := ((S.mul X).add (Y.const_mul σ)).const_mul (1/2:ℂ)
  convert H using 1
  · funext s
    unfold scaledWirtinger
    rw [show ((μ₀/F.scale s:ℝ):ℂ)⁻¹ = (F.scale s*μ₀⁻¹:ℝ) by push_cast; simp [div_eq_mul_inv,mul_comm]]
    rfl
  · unfold scaledWirtinger
    rw [hs,one_mul]
    push_cast
    ring

/-- The varying modulus contributes precisely its inverse-weight rate
to the antiholomorphic Wirtinger derivative. -/
theorem dbar_moving_rate (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {g : JointPoint → ℂ} (hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U)
    (hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) (hs : F.scale t = 1) :
    HasDerivAt (fun s => dbarConformal (μ₀/F.scale s) (fun q => g (s,q)) p)
      (dbarConformal μ₀ (complexParameterRate g t) p +
        (1/2:ℂ)*((deriv F.scale t*μ₀⁻¹:ℝ):ℂ)*complexX (fun q => g (t,q)) p) t :=
  F.scaledWirtinger_rate Complex.I μ₀ ho hr hi hp hs

/-- The same chain rule for the holomorphic Wirtinger derivative. -/
theorem dz_moving_rate (μ₀ : ℝ) {U : Set JointPoint} (ho : IsOpen U)
    {g : JointPoint → ℂ} (hr : ContDiffOn ℝ ∞ (fun z => (g z).re) U)
    (hi : ContDiffOn ℝ ∞ (fun z => (g z).im) U)
    {t : ℝ} {p : OrbitPlane} (hp : (t,p) ∈ U) (hs : F.scale t = 1) :
    HasDerivAt (fun s => dzConformal (μ₀/F.scale s) (fun q => g (s,q)) p)
      (dzConformal μ₀ (complexParameterRate g t) p +
        (1/2:ℂ)*((deriv F.scale t*μ₀⁻¹:ℝ):ℂ)*complexX (fun q => g (t,q)) p) t := by
  have H := F.scaledWirtinger_rate (-Complex.I) μ₀ ho hr hi hp hs
  simpa only [scaledWirtinger,complexX,complexY,dzConformal,sub_eq_add_neg,neg_mul] using H

theorem complexX_zero_of_vanishes {g : OrbitPlane → ℂ} {p : OrbitPlane} (hp : p ∈ Exterior)
    (h : ∀ q ∈ Exterior, g q = 0) : complexX g p = 0 := by
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  have hr : (fun q => (g q).re) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    simp [h q hq]
  have hi : (fun q => (g q).im) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [ho.mem_nhds hp] with q hq
    simp [h q hq]
  unfold complexX dxConformal
  rw [directional_congr _ hr,directional_congr _ hi]
  simp [directional]

theorem dz_zero_of_vanishes (μ : ℝ) {g : OrbitPlane → ℂ} {p : OrbitPlane}
    (hp : p ∈ Exterior) (h : ∀ q ∈ Exterior, g q = 0) : dzConformal μ g p = 0 := by
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  rw [dzConformal_congr (Filter.eventually_of_mem (ho.mem_nhds hp) h),dzConformal_const]

theorem dbar_zero_of_vanishes (μ : ℝ) {g : OrbitPlane → ℂ} {p : OrbitPlane}
    (hp : p ∈ Exterior) (h : ∀ q ∈ Exterior, g q = 0) : dbarConformal μ g p = 0 := by
  have ho : IsOpen (Exterior : Set OrbitPlane) := isOpen_Ioo.prod isOpen_Ioo
  rw [dbarConformal_congr (Filter.eventually_of_mem (ho.mem_nhds hp) h),dbarConformal_const]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation.JointRegularFamily
