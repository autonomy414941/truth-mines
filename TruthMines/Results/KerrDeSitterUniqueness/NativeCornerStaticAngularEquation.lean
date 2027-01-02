/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0StaticPLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRetainedDiskScaling
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # The actual inhomogeneous angular equation of the static limit

For a positive separated density H(t) sin(2θ), the genuine
weighted axial equation becomes the angular equation for
h = p - log(sin θ). The logarithmic angular term produces the
nonhomogeneous source +2 sin(2θ). All statements are interior;
no regularity at an edge or modal conclusion is assumed.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The real angular interior in orbital product coordinates. -/
def cornerStaticAngularDomain : Set OrbitPlane :=
  (univ:Set ℝ) ×ˢ Ioo 0 (Real.pi/2)

theorem cornerStaticAngularDomain_open : IsOpen cornerStaticAngularDomain :=
  isOpen_univ.prod isOpen_Ioo

/-- The actual axial correction obtained by subtracting the
angular logarithm, with no assertion at either edge. -/
def cornerStaticAngularH (p:E₂→ℝ)(w:OrbitPlane):ℝ :=
  p (microscopicEuclidean w)-Real.log (Real.sin w.2)

private theorem logSin_smoothAt {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    ContDiffAt ℝ ∞ (fun w:OrbitPlane=>Real.log (Real.sin w.2)) w :=
  (Real.contDiff_sin.comp contDiff_snd).contDiffAt.log
    (Real.sin_pos_of_pos_of_lt_pi hw.2.1 (by linarith [hw.2.2,Real.pi_pos])).ne'

theorem cornerStaticAngularH_smoothOn {p:E₂→ℝ}
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2))):
    ContDiffOn ℝ ∞ (cornerStaticAngularH p) cornerStaticAngularDomain:=by
  intro w hw
  have hz:microscopicEuclidean w∈nativeCornerStrip 0 (Real.pi/2):=hw.2
  exact (((hp.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).comp w
    microscopicEuclidean_smooth.contDiffAt).sub (logSin_smoothAt hw)).contDiffWithinAt

private theorem logSin_first {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    orbD 0 (fun w:OrbitPlane=>Real.log (Real.sin w.2)) w=0∧
      orbD 1 (fun w:OrbitPlane=>Real.log (Real.sin w.2)) w=Real.cos w.2/Real.sin w.2:=by
  let g:=fun w:OrbitPlane=>Real.sin w.2
  have gs:ContDiff ℝ ∞ g:=Real.contDiff_sin.comp contDiff_snd
  have hn:g w≠0:=(Real.sin_pos_of_pos_of_lt_pi hw.2.1 (by linarith [hw.2.2,Real.pi_pos])).ne'
  have h0:orbD 0 g w=0:=(sliceX_hasDeriv gs w.1 w.2).unique (hasDerivAt_const w.1 (Real.sin w.2))
  have h1:orbD 1 g w=Real.cos w.2:=(sliceY_hasDeriv gs w.1 w.2).unique (Real.hasDerivAt_sin w.2)
  change orbD 0 (fun w=>Real.log (g w)) w=0∧orbD 1 (fun w=>Real.log (g w)) w=_
  rw [orbD_log_at (gs.differentiable (by simp) w) hn 0,
    orbD_log_at (gs.differentiable (by simp) w) hn 1,h0,h1,zero_div]
  exact ⟨rfl,rfl⟩

private theorem orbD_sub_local {f g:OrbitPlane→ℝ}{w:OrbitPlane}
    (hf:DifferentiableAt ℝ f w)(hg:DifferentiableAt ℝ g w)(i:Fin 2):
    orbD i (fun z=>f z-g z) w=orbD i f w-orbD i g w:=by
  change (fderiv ℝ (f-g) w) (planarBasis i)=_
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

/-- The actual first angular derivative of the corrected axial field. -/
theorem cornerStaticAngularH_theta {p:E₂→ℝ}
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    orbD 1 (cornerStaticAngularH p) w=
      partialDeriv 1 p (microscopicEuclidean w)-Real.cos w.2/Real.sin w.2:=by
  have hz:microscopicEuclidean w∈nativeCornerStrip 0 (Real.pi/2):=hw.2
  have hp':DifferentiableAt ℝ p (microscopicEuclidean w):=
    (hp.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).differentiableAt (by simp)
  change orbD 1 (fun w=>(p∘microscopicEuclidean) w-Real.log (Real.sin w.2)) w=_
  rw [orbD_sub_local (hp'.comp w (microscopicEuclidean_smooth.differentiable (by simp) w))
    ((logSin_smoothAt hw).differentiableAt (by simp)),retainedPacked_orbD_at hp' 1,
    (logSin_first hw).2]

theorem cornerStaticAngularH_time {p:E₂→ℝ}
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    orbD 0 (cornerStaticAngularH p) w=partialDeriv 0 p (microscopicEuclidean w):=by
  have hz:microscopicEuclidean w∈nativeCornerStrip 0 (Real.pi/2):=hw.2
  have hp':DifferentiableAt ℝ p (microscopicEuclidean w):=
    (hp.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).differentiableAt (by simp)
  change orbD 0 (fun w=>(p∘microscopicEuclidean) w-Real.log (Real.sin w.2)) w=_
  rw [orbD_sub_local (hp'.comp w (microscopicEuclidean_smooth.differentiable (by simp) w))
    ((logSin_smoothAt hw).differentiableAt (by simp)),retainedPacked_orbD_at hp' 0,
    (logSin_first hw).1,sub_zero]

private theorem logSin_laplacian {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    conformalLaplacian 1 (fun w:OrbitPlane=>Real.log (Real.sin w.2)) w= -1/(Real.sin w.2)^2:=by
  let f:=fun w:OrbitPlane=>Real.log (Real.sin w.2)
  have ev:∀ᶠ v in 𝓝 w,v∈cornerStaticAngularDomain:=cornerStaticAngularDomain_open.mem_nhds hw
  have E0:orbD 0 f=ᶠ[𝓝 w] fun _=>0:=ev.mono fun v hv=>(logSin_first hv).1
  have E1:orbD 1 f=ᶠ[𝓝 w] fun v=>Real.cos v.2/Real.sin v.2:=ev.mono fun v hv=>(logSin_first hv).2
  have D0:orbD 0 (orbD 0 f) w=0:=by
    change (fderiv ℝ (orbD 0 f) w) (planarBasis 0)=_
    rw [E0.fderiv_eq]
    simp
  let g:=fun v:OrbitPlane=>Real.cos v.2
  let s:=fun v:OrbitPlane=>Real.sin v.2
  have gs:ContDiff ℝ ∞ g:=Real.contDiff_cos.comp contDiff_snd
  have ss:ContDiff ℝ ∞ s:=Real.contDiff_sin.comp contDiff_snd
  have sn:0<s w:=Real.sin_pos_of_pos_of_lt_pi hw.2.1 (by linarith [hw.2.2,Real.pi_pos])
  have g1:orbD 1 g w= -Real.sin w.2:=(sliceY_hasDeriv gs w.1 w.2).unique (Real.hasDerivAt_cos w.2)
  have s1:orbD 1 s w=Real.cos w.2:=(sliceY_hasDeriv ss w.1 w.2).unique (Real.hasDerivAt_sin w.2)
  have D1:orbD 1 (orbD 1 f) w= -1/(Real.sin w.2)^2:=by
    have H:orbD 1 (orbD 1 f) w=orbD 1 (fun v=>g v/s v) w:=by
      change (fderiv ℝ (orbD 1 f) w) (planarBasis 1)=
        (fderiv ℝ (fun v=>g v/s v) w) (planarBasis 1)
      rw [E1.fderiv_eq]
    rw [H,orbD_div_at (gs.differentiable (by simp) w) (ss.differentiable (by simp) w) sn.ne',g1,s1]
    dsimp [g,s]
    have hs:Real.sin w.2≠0:=sn.ne'
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq w.2]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) w+orbD 1 (orbD 1 f) w=_
  rw [D0,D1]
  ring

private theorem separated_density_derivatives {q:E₂→ℝ}{H:ℝ→ℝ}
    (hq:ContDiffOn ℝ ∞ q (nativeCornerStrip 0 (Real.pi/2)))(hH:ContDiff ℝ ∞ H)
    (hpos:∀t,0<H t)
    (hsep:∀z∈nativeCornerStrip 0 (Real.pi/2),q z=H (z 0)*Real.sin (2*z 1))
    {w:OrbitPlane}(hw:w∈cornerStaticAngularDomain):
    partialDeriv 0 q (microscopicEuclidean w)/q (microscopicEuclidean w)=deriv H w.1/H w.1∧
    partialDeriv 1 q (microscopicEuclidean w)/q (microscopicEuclidean w)=
      2*Real.cos (2*w.2)/Real.sin (2*w.2):=by
  let z:=microscopicEuclidean w
  have hz:z∈nativeCornerStrip 0 (Real.pi/2):=hw.2
  let Q:=q∘microscopicEuclidean
  let F:=fun v:OrbitPlane=>H v.1*Real.sin (2*v.2)
  have hF:ContDiff ℝ ∞ F:=(hH.comp contDiff_fst).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  have hG:Q=ᶠ[𝓝 w]F:=by
    filter_upwards [cornerStaticAngularDomain_open.mem_nhds hw] with v hv
    exact hsep (microscopicEuclidean v) hv.2
  have hq':DifferentiableAt ℝ q z:=(hq.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)).differentiableAt (by simp)
  have D(i:Fin 2):partialDeriv i q z=orbD i F w:=by
    rw [←retainedPacked_orbD_at hq' i]
    change orbD i Q w=orbD i F w
    unfold orbD
    rw [hG.fderiv_eq]
  have D0:orbD 0 F w=deriv H w.1*Real.sin (2*w.2):=by
    apply (sliceX_hasDeriv hF w.1 w.2).unique
    change HasDerivAt (fun s=>H s*Real.sin (2*w.2)) (deriv H w.1*Real.sin (2*w.2)) w.1
    exact (hH.differentiable (by simp) w.1).hasDerivAt.mul_const _
  have D1:orbD 1 F w=H w.1*(2*Real.cos (2*w.2)):=by
    have d:HasDerivAt (fun θ=>Real.sin (2*θ)) (2*Real.cos (2*w.2)) w.2:=by
      have d0:HasDerivAt (fun s:ℝ=>2*s) 2 w.2:=by
        simpa using (hasDerivAt_id w.2).const_mul 2
      simpa only [Function.comp_def,mul_comm] using (Real.hasDerivAt_sin (2*w.2)).comp w.2 d0
    apply (sliceY_hasDeriv hF w.1 w.2).unique
    change HasDerivAt (fun θ=>H w.1*Real.sin (2*θ)) (H w.1*(2*Real.cos (2*w.2))) w.2
    exact d.const_mul _
  have hval:q z=H w.1*Real.sin (2*w.2):=hsep z hz
  have sn:0<Real.sin (2*w.2):=Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.2.1]) (by linarith [hw.2.2])
  change partialDeriv 0 q z/q z=_∧partialDeriv 1 q z/q z=_
  rw [D 0,D 1,D0,D1,hval]
  constructor <;> field_simp [(hpos w.1).ne',sn.ne']

/-- The exact nonhomogeneous form of (7.2) in the original orbital
coordinates. In particular the source is +2 sin(2θ), not zero. -/
theorem cornerStaticAngularH_equation {q p:E₂→ℝ}{H:ℝ→ℝ}
    (hq:ContDiffOn ℝ ∞ q (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hH:ContDiff ℝ ∞ H)(hpos:∀t,0<H t)
    (hsep:∀z∈nativeCornerStrip 0 (Real.pi/2),q z=H (z 0)*Real.sin (2*z 1))
    (hEq:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift q p z):
    let h:=cornerStaticAngularH p
    ∀t θ,θ∈Ioo (0:ℝ) (Real.pi/2) →
      Real.sin (2*θ)*(orbD 0 (orbD 0 h) (t,θ)+(deriv H t/H t)*orbD 0 h (t,θ))+
        orbD 1 (fun w=>Real.sin (2*w.2)*orbD 1 h w) (t,θ)=2*Real.sin (2*θ):=by
  intro h t θ hθ
  let w:OrbitPlane:=(t,θ)
  let z:=microscopicEuclidean w
  have hw:w∈cornerStaticAngularDomain:=⟨mem_univ _,hθ⟩
  have hz:z∈nativeCornerStrip 0 (Real.pi/2):=hθ
  have ps:ContDiffAt ℝ ∞ p z:=hp.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)
  let P:=p∘microscopicEuclidean
  let L:=fun v:OrbitPlane=>Real.log (Real.sin v.2)
  have Ps:ContDiffAt ℝ ∞ P w:=ps.comp w microscopicEuclidean_smooth.contDiffAt
  have Ls:ContDiffAt ℝ ∞ L w:=logSin_smoothAt hw
  have hs:ContDiffAt ℝ ∞ h w:=(cornerStaticAngularH_smoothOn hp).contDiffAt
    (cornerStaticAngularDomain_open.mem_nhds hw)
  have hLap:conformalLaplacian 1 h w=Δ p z+1/(Real.sin θ)^2:=by
    change conformalLaplacian 1 (fun v=>P v-L v) w=_
    rw [flat_lap_sub 1 Ps Ls,logSin_laplacian hw,retainedPacked_laplacianOn
      (nativeCornerStrip_open _ _) hp hz]
    ring
  have D0:partialDeriv 0 q z/q z=deriv H t/H t:=(separated_density_derivatives hq hH hpos hsep hw).1
  have D1:partialDeriv 1 q z/q z=2*Real.cos (2*θ)/Real.sin (2*θ):=
    (separated_density_derivatives hq hH hpos hsep hw).2
  have E:=hEq z hz
  unfold cornerStaticDrift at E
  rw [Fin.sum_univ_two,D0,D1] at E
  have h0:orbD 0 h w=partialDeriv 0 p z:=cornerStaticAngularH_time hp hw
  have h1:orbD 1 h w=partialDeriv 1 p z-Real.cos θ/Real.sin θ:=cornerStaticAngularH_theta hp hw
  let g:=fun v:OrbitPlane=>Real.sin (2*v.2)
  have gs:ContDiff ℝ ∞ g:=Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  have g1:orbD 1 g w=2*Real.cos (2*θ):=by
    have d:HasDerivAt (fun s=>Real.sin (2*s)) (2*Real.cos (2*θ)) θ:=by
      have d0:HasDerivAt (fun s:ℝ=>2*s) 2 θ:=by
        simpa using (hasDerivAt_id θ).const_mul 2
      simpa only [Function.comp_def,mul_comm] using (Real.hasDerivAt_sin (2*θ)).comp θ d0
    exact (sliceY_hasDeriv gs t θ).unique d
  have dh:ContDiffAt ℝ ∞ (orbD 1 h) w:=
    (hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have Dprod:orbD 1 (fun v=>Real.sin (2*v.2)*orbD 1 h v) w=
      2*Real.cos (2*θ)*orbD 1 h w+Real.sin (2*θ)*orbD 1 (orbD 1 h) w:=by
    change orbD 1 (fun v=>g v*orbD 1 h v) w=_
    rw [orbD_mul_at (gs.differentiable (by simp) w) (dh.differentiableAt (by simp)),g1]
  have hL:orbD 0 (orbD 0 h) w+orbD 1 (orbD 1 h) w=Δ p z+1/(Real.sin θ)^2:=by
    change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 h) w+orbD 1 (orbD 1 h) w=_ at hLap
    simpa using hLap
  have sn:0<Real.sin θ:=Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have sn2:0<Real.sin (2*θ):=Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have trig:Real.sin (2*θ)/(Real.sin θ)^2-
      2*Real.cos (2*θ)*(Real.cos θ/Real.sin θ)=2*Real.sin (2*θ):=by
    rw [show Real.cos (2*θ)=1-2*Real.sin θ^2 by
      rw [Real.cos_two_mul];nlinarith [Real.sin_sq_add_cos_sq θ],Real.sin_two_mul]
    field_simp [sn.ne']
    ring
  change Real.sin (2*θ)*(orbD 0 (orbD 0 h) w+(deriv H t/H t)*orbD 0 h w)+
    orbD 1 (fun v=>Real.sin (2*v.2)*orbD 1 h v) w=_
  rw [Dprod,h0,h1]
  calc
    _=Real.sin (2*θ)*(orbD 0 (orbD 0 h) w+orbD 1 (orbD 1 h) w+(deriv H t/H t)*partialDeriv 0 p z)+
        2*Real.cos (2*θ)*(partialDeriv 1 p z-Real.cos θ/Real.sin θ):=by ring
    _=Real.sin (2*θ)/(Real.sin θ)^2-2*Real.cos (2*θ)*(Real.cos θ/Real.sin θ):=by
      rw [hL,E]
      field_simp [sn2.ne']
      ring
    _=_:=trig

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
