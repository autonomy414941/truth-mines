module

public import TruthMines.Results.KerrDeSitterUniqueness.EinsteinFrameDefectBridge
public import TruthMines.Results.KerrDeSitterUniqueness.RawCircularRicci
import Mathlib.Tactic

/-! # Complex quotient transport on the open orbit rectangle -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness

theorem ComplexDiffAt.inv_complex {f:OrbitPlane→ℂ}{p:OrbitPlane}
    (hf:ComplexDiffAt f p)(h0:f p≠0):ComplexDiffAt (fun q=>(f q)⁻¹) p:=by
  have d:DifferentiableAt ℝ (fun q=>Complex.normSq (f q)) p:=by
    simp only [Complex.normSq_apply]
    exact (hf.1.fun_mul hf.1).fun_add (hf.2.fun_mul hf.2)
  have h:(Complex.normSq (f p))≠0:=fun h=>h0 (Complex.normSq_eq_zero.mp h)
  constructor
  · simp only [Complex.inv_re]
    exact diffAt_div_fd hf.1 d h
  · simp only [Complex.inv_im]
    exact diffAt_div_fd hf.2.fun_neg d h

theorem dz_inv_complex {μ:ℝ}{f:OrbitPlane→ℂ}{p:OrbitPlane}
    (hf:ComplexDiffAt f p)(hne:∀ᶠ q in 𝓝 p,f q≠0):
    dzConformal μ (fun q=>(f q)⁻¹) p=
      -dzConformal μ f p/(f p)^2:=by
  have h0:f p≠0:=hne.self_of_nhds
  have D:=hf.inv_complex h0
  have ev:(fun q=>f q*(f q)⁻¹)=ᶠ[𝓝 p] fun _=>1:=
    hne.mono fun q hq=>mul_inv_cancel₀ hq
  have z:=dzConformal_congr (μ:=μ) ev
  rw [dzConformal_mul μ hf D,dzConformal_const] at z
  apply (mul_left_cancel₀ h0)
  calc _= -dzConformal μ f p*(f p)⁻¹:=by linear_combination z
    _=_:=by field_simp [h0]

theorem dbar_inv_complex {μ:ℝ}{f:OrbitPlane→ℂ}{p:OrbitPlane}
    (hf:ComplexDiffAt f p)(hne:∀ᶠ q in 𝓝 p,f q≠0):
    dbarConformal μ (fun q=>(f q)⁻¹) p=
      -dbarConformal μ f p/(f p)^2:=by
  have h0:f p≠0:=hne.self_of_nhds
  have D:=hf.inv_complex h0
  have ev:(fun q=>f q*(f q)⁻¹)=ᶠ[𝓝 p] fun _=>1:=
    hne.mono fun q hq=>mul_inv_cancel₀ hq
  have z:=dbarConformal_congr (μ:=μ) ev
  rw [dbarConformal_mul μ hf D,dbarConformal_const] at z
  apply (mul_left_cancel₀ h0)
  calc _= -dbarConformal μ f p*(f p)⁻¹:=by linear_combination z
    _=_:=by field_simp [h0]

theorem chiral_const_on {Ω:Set OrbitPlane}(hc:Convex ℝ Ω)(ho:IsOpen Ω)
    {μ:ℝ}(hm:μ≠0){g:OrbitPlane→ℂ}
    (gd:∀p∈Ω,ComplexDiffAt g p)
    (gz:∀p∈Ω,dzConformal μ g p=0)
    (gb:∀p∈Ω,dbarConformal μ g p=0):
    ∀p∈Ω,∀q∈Ω,g p=g q:=by
  have deriv0 (p:OrbitPlane)(hp:p∈Ω):
      fderiv ℝ (fun r=>(g r).re) p=0 ∧ fderiv ℝ (fun r=>(g r).im) p=0:=by
    have Zr:=congrArg Complex.re (gz p hp)
    have Zi:=congrArg Complex.im (gz p hp)
    have Br:=congrArg Complex.re (gb p hp)
    have Bi:=congrArg Complex.im (gb p hp)
    rw [dzConformal_re] at Zr
    rw [dzConformal_im] at Zi
    rw [dbarConformal_re] at Br
    rw [dbarConformal_im] at Bi
    simp only [Complex.zero_re,Complex.zero_im] at Zr Zi Br Bi
    have xr:dxConformal (fun q=>(g q).re) p=0:=
      (mul_eq_zero.mp (by linarith only [Zr,Br] : μ⁻¹*dxConformal (fun q=>(g q).re) p=0)).resolve_left (inv_ne_zero hm)
    have yr:dyConformal (fun q=>(g q).re) p=0:=by linarith only [Zi,Bi]
    have xi:dxConformal (fun q=>(g q).im) p=0:=
      (mul_eq_zero.mp (by linarith only [Zi,Bi] : μ⁻¹*dxConformal (fun q=>(g q).im) p=0)).resolve_left (inv_ne_zero hm)
    have yi:dyConformal (fun q=>(g q).im) p=0:=by linarith only [Zr,Br]
    have finish (f:OrbitPlane→ℝ)(x:dxConformal f p=0)(y:dyConformal f p=0):fderiv ℝ f p=0:=by
      apply ContinuousLinearMap.ext
      intro u
      have sp:u=u.1 • planarBasis 0+u.2 • planarBasis 1:=by ext <;> simp [planarBasis]
      nth_rw 1 [sp]
      rw [map_add,map_smul,map_smul]
      change u.1*dxConformal f p+u.2*dyConformal f p=0
      rw [x,y]
      ring
    exact ⟨finish _ xr yr,finish _ xi yi⟩
  intro p hp q hq
  apply Complex.ext
  · exact hc.is_const_of_fderivWithin_eq_zero
      (fun r hr=>(gd r hr).1.differentiableWithinAt)
      (fun r hr=>by rw [fderivWithin_of_isOpen ho hr,(deriv0 r hr).1]) hp hq
  · exact hc.is_const_of_fderivWithin_eq_zero
      (fun r hr=>(gd r hr).2.differentiableWithinAt)
      (fun r hr=>by rw [fderivWithin_of_isOpen ho hr,(deriv0 r hr).2]) hp hq

/-- Equal chiral logarithmic transport implies constant quotient,
even when the numerator vanishes. The denominator alone is
nonvanishing. -/
theorem chiral_ratio_const {Ω:Set OrbitPlane}(hc:Convex ℝ Ω)(ho:IsOpen Ω)
    {μ:ℝ}(hm:μ≠0){f g A B:OrbitPlane→ℂ}
    (fd:∀p∈Ω,ComplexDiffAt f p)(gd:∀p∈Ω,ComplexDiffAt g p)
    (g0:∀p∈Ω,g p≠0)
    (fz:∀p∈Ω,dzConformal μ f p=A p*f p)
    (gz:∀p∈Ω,dzConformal μ g p=A p*g p)
    (fb:∀p∈Ω,dbarConformal μ f p=B p*f p)
    (gb:∀p∈Ω,dbarConformal μ g p=B p*g p):
    ∀p∈Ω,∀q∈Ω,f p/g p=f q/g q:=by
  let w:=fun p=>f p*(g p)⁻¹
  have wd(p:OrbitPlane)(hp:p∈Ω):ComplexDiffAt w p:=(fd p hp).mul ((gd p hp).inv_complex (g0 p hp))
  have Wz(p:OrbitPlane)(hp:p∈Ω):dzConformal μ w p=0:=by
    have hn:∀ᶠ q in 𝓝 p,g q≠0:=by filter_upwards [ho.mem_nhds hp] with q hq using g0 q hq
    unfold w
    rw [dzConformal_mul μ (fd p hp) ((gd p hp).inv_complex (g0 p hp)),
      dz_inv_complex (gd p hp) hn,fz p hp,gz p hp]
    field_simp [g0 p hp] <;> ring
  have Wb(p:OrbitPlane)(hp:p∈Ω):dbarConformal μ w p=0:=by
    have hn:∀ᶠ q in 𝓝 p,g q≠0:=by filter_upwards [ho.mem_nhds hp] with q hq using g0 q hq
    unfold w
    rw [dbarConformal_mul μ (fd p hp) ((gd p hp).inv_complex (g0 p hp)),
      dbar_inv_complex (gd p hp) hn,fb p hp,gb p hp]
    field_simp [g0 p hp] <;> ring
  simpa only [div_eq_mul_inv] using chiral_const_on hc ho hm wd Wz Wb

end TruthMines.Results.KerrDeSitterUniqueness
