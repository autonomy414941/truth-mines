module

public import TruthMines.Results.KerrDeSitterUniqueness.DraggingFactors
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Smooth closed twist one-form on the entire reflected plane

The coefficients are not singular ratios chosen at the axis. They
are the sine-regularized true dragging fluxes. Their closedness on
the physical rectangle follows from the actual 4D Einstein equation
and extends by their exact reflected parity and periodicity. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

theorem SignedPeriodic.mul {f g:OrbitPlane→ℝ}{sx sy tx ty:ℝ}
    (hf:SignedPeriodic f sx sy)(hg:SignedPeriodic g tx ty):
    SignedPeriodic (fun p=>f p*g p) (sx*tx) (sy*ty) where
  smooth:=hf.smooth.mul hg.smooth
  px:=fun p=>by dsimp only; rw [hf.px p,hg.px p]
  py:=fun p=>by dsimp only; rw [hf.py p,hg.py p]
  signX:=fun x y=>by rw [hf.signX,hg.signX];ring
  signY:=fun x y=>by rw [hf.signY,hg.signY];ring

theorem SignedPeriodic.add {f g:OrbitPlane→ℝ}{sx sy:ℝ}
    (hf:SignedPeriodic f sx sy)(hg:SignedPeriodic g sx sy):
    SignedPeriodic (fun p=>f p+g p) sx sy where
  smooth:=hf.smooth.add hg.smooth
  px:=fun p=>by dsimp only; rw [hf.px p,hg.px p]
  py:=fun p=>by dsimp only; rw [hf.py p,hg.py p]
  signX:=fun x y=>by rw [hf.signX,hg.signX];ring
  signY:=fun x y=>by rw [hf.signY,hg.signY];ring

theorem SignedPeriodic.sub {f g:OrbitPlane→ℝ}{sx sy:ℝ}
    (hf:SignedPeriodic f sx sy)(hg:SignedPeriodic g sx sy):
    SignedPeriodic (fun p=>f p-g p) sx sy where
  smooth:=hf.smooth.sub hg.smooth
  px:=fun p=>by dsimp only; rw [hf.px p,hg.px p]
  py:=fun p=>by dsimp only; rw [hf.py p,hg.py p]
  signX:=fun x y=>by rw [hf.signX,hg.signX];ring
  signY:=fun x y=>by rw [hf.signY,hg.signY];ring

theorem SignedPeriodic.div {f g:OrbitPlane→ℝ}{sx sy tx ty:ℝ}
    (hf:SignedPeriodic f sx sy)(hg:SignedPeriodic g tx ty)(hn:∀p,g p≠0):
    SignedPeriodic (fun p=>f p/g p) (sx/tx) (sy/ty) where
  smooth:=hf.smooth.div hg.smooth hn
  px:=fun p=>by dsimp only; rw [hf.px p,hg.px p]
  py:=fun p=>by dsimp only; rw [hf.py p,hg.py p]
  signX:=fun x y=>by rw [hf.signX,hg.signX];ring
  signY:=fun x y=>by rw [hf.signY,hg.signY];ring

theorem SignedPeriodic.pow {f:OrbitPlane→ℝ}{sx sy:ℝ}
    (hf:SignedPeriodic f sx sy)(n:ℕ):
    SignedPeriodic (fun p=>f p^n) (sx^n) (sy^n) where
  smooth:=hf.smooth.pow n
  px:=fun p=>by dsimp only; rw [hf.px p]
  py:=fun p=>by dsimp only; rw [hf.py p]
  signX:=fun x y=>by rw [hf.signX,mul_pow]
  signY:=fun x y=>by rw [hf.signY,mul_pow]

theorem SignedPeriodic.const (c:ℝ):SignedPeriodic (fun _=>c) 1 1 where
  smooth:=contDiff_const
  px:=fun _=>rfl
  py:=fun _=>rfl
  signX:=fun _ _=>by simp
  signY:=fun _ _=>by simp

theorem sinX_signed:SignedPeriodic (fun p=>Real.sin p.1) (-1) 1 where
  smooth:=Real.contDiff_sin.comp contDiff_fst
  px:=fun p=>by change Real.sin (p.1+2*Real.pi)=_;exact Real.sin_add_two_pi _
  py:=fun p=>by change Real.sin (p.1+0)=_;rw [add_zero]
  signX:=fun x _=>by simp
  signY:=fun _ _=>by simp

theorem sinY_signed:SignedPeriodic (fun p=>Real.sin p.2) 1 (-1):=
  sinX_signed.swap

theorem cosY_signed:SignedPeriodic (fun p=>Real.cos p.2) 1 1 where
  smooth:=Real.contDiff_cos.comp contDiff_snd
  px:=fun p=>by change Real.cos (p.2+0)=_;rw [add_zero]
  py:=fun p=>by change Real.cos (p.2+2*Real.pi)=_;exact Real.cos_add_two_pi _
  signX:=fun _ _=>by simp
  signY:=fun _ _=>by simp

theorem signed_zero_extension {f:OrbitPlane→ℝ}{sx sy:ℝ}(h:SignedPeriodic f sx sy)
    (hx:|sx|=1)(hy:|sy|=1)(zero:∀p∈closedOrbitRect2,f p=0)(p:OrbitPlane): f p=0:=by
  have foldRef:IsReflectedEven2D (fun p=>|f p|):=by
    intro x y
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only; rw [h.signX,abs_mul,hx,one_mul]
    · have E:=h.px (-x,y)
      change f (-x+2*Real.pi,y+0)=f (-x,y) at E
      rw [add_zero,show -x+2*Real.pi=2*Real.pi-x by ring] at E
      dsimp only
      rw [E,h.signX,abs_mul,hx,one_mul]
    · dsimp only; rw [h.signY,abs_mul,hy,one_mul]
    · have E:=h.py (x,-y)
      change f (x+0,-y+2*Real.pi)=f (x,-y) at E
      rw [add_zero,show -y+2*Real.pi=2*Real.pi-y by ring] at E
      dsimp only
      rw [E,h.signY,abs_mul,hy,one_mul]
  obtain ⟨x,xm,Ex⟩:=reflected_fold (f:=fun x=>|f (x,p.2)|)
    (fun x=>(foldRef x p.2).1) (fun x=>(foldRef x p.2).2.1) p.1
  obtain ⟨y,ym,Ey⟩:=reflected_fold (f:=fun y=>|f (x,y)|)
    (fun y=>(foldRef x y).2.2.1) (fun y=>(foldRef x y).2.2.2) p.2
  have E:|f p|=0:=by rw [←Ex,←Ey,zero (x,y) ⟨xm,ym⟩,abs_zero]
  exact abs_eq_zero.mp E

def jX (S:Space)(p:OrbitPlane) := S.μ*(S.v₀ p/S.u₀ p)*dragYQuotient S p
def jY (S:Space)(p:OrbitPlane) := -S.μ⁻¹*(S.v₀ p/S.u₀ p)*dragXQuotient S p

theorem jX_signed (S:Space):SignedPeriodic (jX S) 1 1:=by
  have h := (SignedPeriodic.const S.μ).mul
    (((SignedPeriodic.of_reflected S.v₀_smooth S.v₀_reflected).div
      (SignedPeriodic.of_reflected S.u₀_smooth S.u₀_reflected) (fun p=>(uProfile_pos S p).ne')))
  have H:=h.mul (dragYQuotient_signed S)
  change SignedPeriodic (fun p=>S.μ*(S.v₀ p/S.u₀ p)*dragYQuotient S p) 1 1
  simpa only [one_mul,one_div,inv_one] using H

theorem jY_signed (S:Space):SignedPeriodic (jY S) 1 1:=by
  have h := (SignedPeriodic.const (-S.μ⁻¹)).mul
    (((SignedPeriodic.of_reflected S.v₀_smooth S.v₀_reflected).div
      (SignedPeriodic.of_reflected S.u₀_smooth S.u₀_reflected) (fun p=>(uProfile_pos S p).ne')))
  have H:=h.mul (dragXQuotient_signed S)
  change SignedPeriodic (fun p=>-S.μ⁻¹*(S.v₀ p/S.u₀ p)*dragXQuotient S p) 1 1
  simpa only [one_mul,one_div,inv_one] using H

def twistX (S:Space)(p:OrbitPlane):ℝ :=
  S.V p^2*(Real.sin p.1*Real.sin p.2^2*jX S p)

def twistY (S:Space)(p:OrbitPlane):ℝ :=
  S.V p^2*(Real.sin p.2*jY S p)

private theorem V_signed (S:Space):SignedPeriodic S.V 1 (-1):=by
  have E:=sinY_signed.mul (SignedPeriodic.of_reflected S.v₀_smooth S.v₀_reflected)
  change SignedPeriodic (fun p=>Real.sin p.2*S.v₀ p) 1 (-1)
  simpa only [one_mul,mul_one] using E

theorem twistX_signed (S:Space):SignedPeriodic (twistX S) (-1) 1:=by
  have H:=((V_signed S).pow 2).mul ((sinX_signed.mul (sinY_signed.pow 2)).mul (jX_signed S))
  change SignedPeriodic (fun p=>S.V p^2*(Real.sin p.1*Real.sin p.2^2*jX S p)) (-1) 1
  simpa only [neg_one_sq,one_pow,mul_one,one_mul] using H

theorem twistY_signed (S:Space):SignedPeriodic (twistY S) 1 (-1):=by
  have H:=((V_signed S).pow 2).mul (sinY_signed.mul (jY_signed S))
  change SignedPeriodic (fun p=>S.V p^2*(Real.sin p.2*jY S p)) 1 (-1)
  simpa only [neg_one_sq,one_pow,mul_one,one_mul] using H

theorem twistX_eq (S:Space){p:OrbitPlane}(hs:Real.sin p.1≠0):
    twistX S p=S.μ*weight S p*orbD 1 S.drag p:=by
  rw [dragY_factor]
  unfold twistX jX weight TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  field_simp [hs,(uProfile_pos S p).ne']

theorem twistY_eq (S:Space){p:OrbitPlane}(hs:Real.sin p.1≠0):
    twistY S p=-(S.μ⁻¹*weight S p)*orbD 0 S.drag p:=by
  rw [dragX_factor]
  unfold twistY jY weight TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  field_simp [hs,(uProfile_pos S p).ne',S.μ_pos.ne']

theorem twist_closed (S:Space)(p:OrbitPlane):
    orbD 0 (twistY S) p=orbD 1 (twistX S) p:=by
  let F:=fun z=>orbD 0 (twistY S) z-orbD 1 (twistX S) z
  have hF:SignedPeriodic F (-1) (-1):=
    ((twistY_signed S).derivX).sub ((twistX_signed S).derivY)
  have E:EqOn F (fun _=>0) Exterior:=by
    intro q hq
    have nx(z:OrbitPlane)(hz:z∈Exterior):Real.sin z.1≠0:=
      (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
    have X:twistX S=ᶠ[𝓝 q] fun z=>S.μ*(weight S z*orbD 1 S.drag z):=by
      filter_upwards [(regularBlocks S).isOpen.mem_nhds hq] with z hz
      rw [twistX_eq S (nx z hz)];ring
    have Y:twistY S=ᶠ[𝓝 q] fun z=>-S.μ⁻¹*(weight S z*orbD 0 S.drag z):=by
      filter_upwards [(regularBlocks S).isOpen.mem_nhds hq] with z hz
      rw [twistY_eq S (nx z hz)];ring
    have dX:=congrArg (fun D:OrbitPlane→L[ℝ]ℝ=>D (planarBasis 1)) X.fderiv_eq
    have dY:=congrArg (fun D:OrbitPlane→L[ℝ]ℝ=>D (planarBasis 0)) Y.fderiv_eq
    change orbD 1 (twistX S) q=orbD 1 (fun z=>S.μ*(weight S z*orbD 1 S.drag z)) q at dX
    change orbD 0 (twistY S) q=orbD 0 (fun z=>-S.μ⁻¹*(weight S z*orbD 0 S.drag z)) q at dY
    have hd(a:OrbitSlot):DifferentiableAt ℝ (fun z=>weight S z*orbD a S.drag z) q:=
      (weight_diff S hq).mul ((orbD_smooth S.drag_smooth a).differentiable (by simp) q)
    rw [orbD_mul_at (F:=fun _=>S.μ) (H:=fun z=>weight S z*orbD 1 S.drag z)
      (differentiableAt_const _) (hd 1)] at dX
    rw [orbD_mul_at (F:=fun _=>-S.μ⁻¹) (H:=fun z=>weight S z*orbD 0 S.drag z)
      (differentiableAt_const _) (hd 0)] at dY
    have KX : orbD 1 (fun _=>S.μ) q=0:=by simp [orbD]
    have KY : orbD 0 (fun _=>-S.μ⁻¹) q=0:=by simp [orbD]
    rw [KX,zero_mul,zero_add] at dX
    rw [KY,zero_mul,zero_add] at dY
    change orbD 0 (twistY S) q-orbD 1 (twistX S) q=0
    rw [dX,dY]
    have D:=dragging_divergence S hq
    calc _= -S.μ*(S.μ⁻¹^2*orbD 0 (fun z=>weight S z*orbD 0 S.drag z) q+
        orbD 1 (fun z=>weight S z*orbD 1 S.drag z) q):=by
          field_simp [S.μ_pos.ne'];ring
         _=0:=by rw [D,mul_zero]
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have H:=E.of_subset_closure hF.smooth.continuous.continuousOn continuous_const.continuousOn
    (show Exterior⊆closedOrbitRect2 from by rw [←cl];exact subset_closure) (by rw [cl])
  exact sub_eq_zero.mp (signed_zero_extension hF (by norm_num) (by norm_num) (fun p hp=>H hp) p)

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
