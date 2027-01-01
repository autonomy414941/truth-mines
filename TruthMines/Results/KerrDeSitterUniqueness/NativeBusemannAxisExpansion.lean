/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxisSliceJets
import Mathlib.Tactic

/-! # The genuine second derivative of the regular polar expression

The vertical scalar jets below are those of the actual numerator,
both actual target weights, and their normalized denominator.
The second derivative of the opposite-pole weight supplies the
nonzero-spin coefficient. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

-- A private bookkeeping proposition for the actual scalar value and
-- derivatives used below; all rules are the native product and chain laws.
private structure AxisTwoJet (f:ℝ→ℝ)(y v d dd:ℝ):Prop where
  reg : ContDiffAt ℝ 2 f y
  value : f y=v
  first : deriv f y=d
  second : iteratedDeriv 2 f y=dd

private theorem AxisTwoJet.cast {f:ℝ→ℝ}{y v d dd v' d' dd':ℝ}
    (h:AxisTwoJet f y v d dd)(hv:v=v')(hd:d=d')(hdd:dd=dd'):
    AxisTwoJet f y v' d' dd':=
  ⟨h.reg,h.value.trans hv,h.first.trans hd,h.second.trans hdd⟩

private theorem axisJet_const (y c:ℝ):AxisTwoJet (fun _=>c) y c 0 0:=by
  exact ⟨contDiffAt_const,rfl,by simp,by simp [iteratedDeriv_succ]⟩

private theorem axisJet_from {f:ℝ→ℝ}{y:ℝ}(h:ContDiffAt ℝ 2 f y):
    AxisTwoJet f y (f y) (deriv f y) (iteratedDeriv 2 f y):=⟨h,rfl,rfl,rfl⟩

private theorem axisJet_add {f g:ℝ→ℝ}{y v d dd w e ee:ℝ}
    (hf:AxisTwoJet f y v d dd)(hg:AxisTwoJet g y w e ee):
    AxisTwoJet (fun t=>f t+g t) y (v+w) (d+e) (dd+ee):=by
  refine ⟨hf.reg.add hg.reg,?_,?_,?_⟩
  · simp only [hf.value,hg.value]
  · rw [deriv_fun_add (hf.reg.differentiableAt (by norm_num)) (hg.reg.differentiableAt (by norm_num)),
      hf.first,hg.first]
  · rw [iteratedDeriv_fun_add hf.reg hg.reg,hf.second,hg.second]

private theorem axisJet_mul {f g:ℝ→ℝ}{y v d dd w e ee:ℝ}
    (hf:AxisTwoJet f y v d dd)(hg:AxisTwoJet g y w e ee):
    AxisTwoJet (fun t=>f t*g t) y (v*w) (d*w+v*e) (dd*w+2*d*e+v*ee):=by
  refine ⟨hf.reg.mul hg.reg,?_,?_,?_⟩
  · simp only [hf.value,hg.value]
  · rw [deriv_fun_mul (hf.reg.differentiableAt (by norm_num)) (hg.reg.differentiableAt (by norm_num)),
      hf.value,hg.value,hf.first,hg.first]
  · rw [iteratedDeriv_fun_mul hf.reg hg.reg]
    norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,
      hf.value,hg.value,hf.first,hg.first,hf.second,hg.second]
    ring

private theorem axisJet_const_mul {f:ℝ→ℝ}{y v d dd:ℝ}(c:ℝ)(h:AxisTwoJet f y v d dd):
    AxisTwoJet (fun t=>c*f t) y (c*v) (c*d) (c*dd):=
  (axisJet_mul (axisJet_const y c) h).cast rfl (by ring) (by ring)

private theorem axisJet_sq {f:ℝ→ℝ}{y v d dd:ℝ}(h:AxisTwoJet f y v d dd):
    AxisTwoJet (fun t=>(f t)^2) y (v^2) (2*v*d) (2*d^2+2*v*dd):=by
  have H:AxisTwoJet (fun t=>f t*f t) y (v^2) (2*v*d) (2*d^2+2*v*dd):=
    (axisJet_mul h h).cast (by ring) (by ring) (by ring)
  simpa only [pow_two] using H

private theorem axisJet_comp {f g:ℝ→ℝ}{y v d dd w e ee:ℝ}
    (hf:AxisTwoJet f y v d dd)(hg:AxisTwoJet g v w e ee):
    AxisTwoJet (g∘f) y w (e*d) (ee*d^2+e*dd):=by
  have H:ContDiffAt ℝ 2 g (f y):=hf.value.symm ▸ hg.reg
  refine ⟨H.comp y hf.reg,?_,?_,?_⟩
  · simp only [Function.comp_apply,hf.value,hg.value]
  · rw [deriv_comp y (H.differentiableAt (by norm_num)) (hf.reg.differentiableAt (by norm_num)),
      hf.value,hg.first,hf.first]
  · rw [iteratedDeriv_comp_two H hf.reg,hf.value,hg.second,hg.first,hf.first,hf.second]

private theorem axisJet_flat_comp {f g:ℝ→ℝ}{y v:ℝ}(hf:AxisTwoJet f y v 0 0)
    (hg:ContDiffAt ℝ 2 g v):AxisTwoJet (g∘f) y (g v) 0 0:=
  (axisJet_comp hf (axisJet_from hg)).cast rfl (by ring) (by ring)

private theorem axisSlice_contDiffAt {f:OrbitPlane→ℝ}{x y:ℝ}{n:ℕ∞ω}
    (h:ContDiffAt ℝ n f (x,y)):ContDiffAt ℝ n (axisSlice f x) y:=
  h.comp y (contDiffAt_const.prodMk contDiffAt_id)

private theorem axisReflection_deriv_zero {g:ℝ→ℝ}{y:ℝ}
    (hg:DifferentiableAt ℝ g y)(he:∀t,g (2*y-t)=g t):deriv g y=0:=by
  have h:HasDerivAt (fun t:ℝ=>2*y-t) (-1) y:=by
    simpa using (hasDerivAt_id y).const_sub (2*y)
  have H:HasDerivAt (g∘(fun t:ℝ=>2*y-t)) (deriv g y*(-1)) y:=by
    have hg':HasDerivAt g (deriv g y) ((fun t:ℝ=>2*y-t) y):=by
      have E:2*y-y=y:=by ring
      change HasDerivAt g (deriv g y) (2*y-y)
      rw [E]
      exact hg.hasDerivAt
    exact hg'.comp y h
  have E:g∘(fun t:ℝ=>2*y-t)=g:=funext he
  rw [E] at H
  linarith only [H.unique hg.hasDerivAt]

private theorem axisCurrentTwist_zero (S:Space)(T:GlobalTwist S)(i:Fin 2){p:OrbitPlane}(hs:Real.sin p.2=0):
    nativeCurrentTwist S T i p=0:=by
  fin_cases i <;> simp [nativeCurrentTwist,compactnessTwistX,compactnessTwistY,
    RegularTrialFields.Bx,RegularTrialFields.By,hs]

private theorem axisExpJet (b:ℝ→ℝ)(y σ B:ℝ)(h:AxisTwoJet b y σ 0 B):
    AxisTwoJet (fun t=>Real.exp (-2*b t)) y (Real.exp (-2*σ)) 0
      (-2*Real.exp (-2*σ)*B):=by
  let g:=fun t:ℝ=>Real.exp (-2*t)
  have hs:ContDiffAt ℝ 2 g σ:=Real.contDiff_exp.comp_contDiffAt σ (contDiffAt_const.mul contDiffAt_id)
  have hd:deriv g σ=(-2)*Real.exp (-2*σ):=by
    rw [←iteratedDeriv_one,iteratedDeriv_exp_const_mul 1 (-2)]
    simp
  have h2:iteratedDeriv 2 g σ=(-2)^2*Real.exp (-2*σ):=by
    rw [iteratedDeriv_exp_const_mul 2 (-2)]
  exact (axisJet_comp h ⟨hs,rfl,hd,h2⟩).cast rfl (by ring) (by ring)

/-- Genuine value, first derivative and quadratic coefficient of the
axis-regular extension, at either polar rod. -/
theorem nativeBusemannRegularF_axis_slice_jets (S:Space)(T:GlobalTwist S)(north:Bool)
    (hJ:T.J≠0){x:ℝ}(hx:x∈Icc 0 Real.pi):
    let y:=if north then 0 else Real.pi
    let F:=nativeRegularFields S T
    let p:OrbitPlane:=(x,y)
    let f:=axisSlice (nativeBusemannRegularF S T north) x
    f y=4 ∧ deriv f y=0 ∧
      iteratedDeriv 2 f y=
        8*(3*orbD 1 (orbD 1 F.a) p-1-orbD 1 (orbD 1 F.b) p+
          S.μ⁻¹^2*(orbD 0 F.a p)^2-Real.exp (2*F.b p)/(2*|T.J|)):=by
  let y:=if north then 0 else Real.pi
  let F:=nativeRegularFields S T
  let p:OrbitPlane:=(x,y)
  let e:=Real.exp (F.b p)
  let A:=orbD 1 (orbD 1 F.a) p
  let B:=orbD 1 (orbD 1 F.b) p
  let ax:=orbD 0 F.a p
  let c:=Real.cos y
  let v:=axisSlice S.V x
  let vx:=axisSlice (orbD 0 S.V) x
  let vy:=axisSlice (orbD 1 S.V) x
  have hy:y=0∨y=Real.pi:=by cases north <;> simp [y]
  have hsin:Real.sin y=0:=by rcases hy with h|h <;>simp [h]
  have hc:c^2=1:=by dsimp only [c];nlinarith [Real.sin_sq_add_cos_sq y]
  have he:0<e:=Real.exp_pos _
  obtain ⟨v0,v1,v2,v3,vx0,vx1⟩:=nativeAxisV_slice_jets S T hx hy
  have vreg:ContDiff ℝ ∞ v:=axisSlice_smooth (V_smooth S) x
  have vxreg:ContDiff ℝ ∞ vx:=axisSlice_smooth (orbD_smooth (V_smooth S) 0) x
  have vyreg:ContDiff ℝ ∞ vy:=axisSlice_smooth (orbD_smooth (V_smooth S) 1) x
  have Jv:AxisTwoJet v y 0 (c*e) 0:=⟨vreg.contDiffAt.of_le (by simp),v0,v1,v2⟩
  have Jvx:AxisTwoJet vx y 0 (c*e*ax) (iteratedDeriv 2 vx y):=
    ⟨vxreg.contDiffAt.of_le (by simp),vx0,vx1,rfl⟩
  have vD:deriv v=vy:=axisSlice_deriv (V_smooth S) x
  have vy0:vy y=c*e:=by rw [←vD];exact v1
  have vy1:deriv vy y=0:=by rw [←vD,←iteratedDeriv_one,←iteratedDeriv_succ' (n:=1)];exact v2
  have vy2:iteratedDeriv 2 vy y=c*e*(3*A-1):=by rw [←vD,←iteratedDeriv_succ' (n:=2)];exact v3
  have Jvy:AxisTwoJet vy y (c*e) 0 (c*e*(3*A-1)):=
    ⟨vyreg.contDiffAt.of_le (by simp),vy0,vy1,vy2⟩
  have Jv2:AxisTwoJet (fun t=>(v t)^2) y 0 0 (2*e^2):=
    (axisJet_sq Jv).cast (by norm_num) (by ring) (by
      calc _=c^2*(2*e^2):=by ring
           _=_:=by rw [hc,one_mul])
  have Jvx2:AxisTwoJet (fun t=>(vx t)^2) y 0 0 (2*e^2*ax^2):=
    (axisJet_sq Jvx).cast (by norm_num) (by ring) (by
      calc _=c^2*(2*e^2*ax^2):=by ring
           _=_:=by rw [hc,one_mul])
  have Jvy2:AxisTwoJet (fun t=>(vy t)^2) y (e^2) 0 (2*e^2*(3*A-1)):=
    (axisJet_sq Jvy).cast (by rw [mul_pow,hc,one_mul]) (by ring)
      (by calc _=c^2*(2*e^2*(3*A-1)):=by ring
               _=_:=by rw [hc,one_mul])
  let spin:=fun t=>∑i:Fin 2,(nativeCurrentTwist S T i (x,t))^2
  have sp_s:ContDiff ℝ ∞ spin:=by
    apply ContDiff.sum
    intro i _
    exact (axisSlice_smooth (nativeCurrentTwist_smooth S T i) x).pow 2
  have spin0:spin y=0:=by simp [spin,axisCurrentTwist_zero S T (p:=(x,y)) 0 hsin,
    axisCurrentTwist_zero S T (p:=(x,y)) 1 hsin]
  have Jspin:AxisTwoJet spin y 0 (deriv spin y) (iteratedDeriv 2 spin y):=
    ⟨sp_s.contDiffAt.of_le (by simp),spin0,rfl,rfl⟩
  have Jvspin:AxisTwoJet (fun t=>(v t)^2*spin t) y 0 0 0:=
    (axisJet_mul Jv2 Jspin).cast (by ring) (by ring) (by ring)
  let G:=fun t=>conformalDot S.μ S.V S.V (x,t)+(v t)^2*spin t
  have JG:AxisTwoJet G y (e^2) 0 (2*e^2*(3*A-1+S.μ⁻¹^2*ax^2)):=by
    have h:AxisTwoJet (fun t=>S.μ⁻¹^2*(vx t)^2+(vy t)^2+(v t)^2*spin t)
        y (e^2) 0 (2*e^2*(3*A-1+S.μ⁻¹^2*ax^2)):=
      (axisJet_add (axisJet_add (axisJet_const_mul (S.μ⁻¹^2) Jvx2) Jvy2) Jvspin).cast
        (by ring) (by ring) (by ring)
    convert h using 1
    funext t
    change S.μ⁻¹^2*(vx t*vx t)+vy t*vy t+(v t)^2*spin t=_
    ring
  let b:=axisSlice F.b x
  have b1:deriv b y=0:=by
    rw [axisSlice_deriv F.b_smooth]
    exact reflected_derivativeY_zero F.b_smooth F.b_reflected hsin
  have b2:iteratedDeriv 2 b y=B:=by rw [axisSlice_second F.b_smooth];rfl
  have Jb:AxisTwoJet b y (F.b p) 0 B:=
    ⟨(axisSlice_smooth F.b_smooth x).contDiffAt.of_le (by simp),rfl,b1,b2⟩
  have Jexp:=axisExpJet b y (F.b p) B Jb
  have eInv:Real.exp (-2*F.b p)*e^2=1:=by
    dsimp only [e]
    rw [show -2*F.b p=-(F.b p+F.b p) by ring,Real.exp_neg,Real.exp_add,pow_two]
    exact inv_mul_cancel₀ (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
  let N:=fun t=>Real.exp (-2*b t)*G t
  have JN:AxisTwoJet N y 1 0 (2*(3*A-1-B+S.μ⁻¹^2*ax^2)):=by
    apply (axisJet_mul Jexp JG).cast eInv (by ring)
    calc _=Real.exp (-2*F.b p)*e^2*(2*(3*A-1-B+S.μ⁻¹^2*ax^2)):=by ring
         _=_:=by rw [eInv,one_mul]
  let bt:=axisSlice (nativeAxisNormalizedTwist S T north) x
  have hd:1+relativeAxisSign north*Real.cos y≠0:=by cases north <;> norm_num [relativeAxisSign,y]
  have bt_s:ContDiffAt ℝ 2 bt y:=axisSlice_contDiffAt
    ((nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S p).ne' hd).of_le (by simp))
  have bt0:bt y=0:=nativeAxisNormalizedTwist_axis S T north x
  have bt1:deriv bt y=0:=by
    apply axisReflection_deriv_zero (bt_s.differentiableAt (by norm_num))
    intro t
    have H:=nativeAxisNormalizedTwist_reflected S T north x t
    cases north
    · simpa [bt,axisSlice,y] using H.2.2.2
    · simpa [bt,axisSlice,y] using H.2.2.1
  have Jbt:AxisTwoJet bt y 0 0 (iteratedDeriv 2 bt y):=⟨bt_s,bt0,bt1,rfl⟩
  have Jbtsq:AxisTwoJet (fun t=>(bt t)^2) y 0 0 0:=
    (axisJet_sq Jbt).cast (by ring) (by ring) (by ring)
  have Jone:AxisTwoJet (fun t=>1+(bt t)^2) y 1 0 0:=
    (axisJet_add (axisJet_const y 1) Jbtsq).cast (by ring) (by ring) (by ring)
  let own:=fun t=>(Real.sqrt (1+(bt t)^2))⁻¹
  have rootInv_s:ContDiffAt ℝ 2 (fun u:ℝ=>(Real.sqrt u)⁻¹) 1:=
    (contDiffAt_id.sqrt (by norm_num: (1:ℝ)≠0)).inv (by simp)
  have Jown:AxisTwoJet own y 1 0 0:=
    (axisJet_flat_comp Jone rootInv_s).cast (by simp) rfl rfl
  let rad:=fun t=>(v t)^4+(T.Y (x,t)-relativeAxisTwistValue T (!north))^2
  have rad_s:ContDiff ℝ ∞ rad:=(vreg.pow 4).add (((axisSlice_smooth T.smooth x).sub contDiff_const).pow 2)
  have rad0:rad y=(8*T.J)^2:=by
    change v y^4+(T.Y (x,y)-relativeAxisTwistValue T (!north))^2=_
    rw [Jv.value]
    cases north
    · simp [y,T.axisRight,relativeAxisTwistValue,relativeAxisSign];ring
    · simp [y,T.axisLeft,relativeAxisTwistValue,relativeAxisSign];ring
  have radpos:0<rad y:=rad0.symm ▸ sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hJ)
  let Q:=fun t=>(Real.sqrt (rad t))⁻¹
  have Qs:ContDiffAt ℝ 2 Q y:=
    ((rad_s.contDiffAt.of_le (by simp)).sqrt radpos.ne').inv (Real.sqrt_pos.2 radpos).ne'
  have Q0:Q y=(8*|T.J|)⁻¹:=by
    dsimp only [Q]
    rw [rad0,Real.sqrt_sq_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(8:ℝ))]
  have JQ:AxisTwoJet Q y ((8*|T.J|)⁻¹) (deriv Q y) (iteratedDeriv 2 Q y):=
    ⟨Qs,Q0,rfl,rfl⟩
  let opp:=fun t=>(v t)^2*Q t
  have Jopp:AxisTwoJet opp y 0 0 (e^2/(4*|T.J|)):=
    (axisJet_mul Jv2 JQ).cast (by ring) (by ring)
      (by field_simp [abs_ne_zero.mpr hJ];ring)
  let den:=axisSlice (nativeBusemannSideDenom S T north) x
  have Jden:AxisTwoJet den y 1 0 (e^2/(4*|T.J|)):=by
    have H:AxisTwoJet (fun t=>own t+opp t) y 1 0 (e^2/(4*|T.J|)):=
      (axisJet_add Jown Jopp).cast (by ring) (by ring) (by ring)
    convert H using 1
    funext t
    simp [den,axisSlice,nativeBusemannSideDenom,own,opp,bt,Q,rad,v,div_eq_mul_inv]
  let invfour:=fun u:ℝ=>u⁻¹^4
  have invfour_s:ContDiffAt ℝ 2 invfour 1:=
    (contDiffAt_id.inv (by norm_num:(1:ℝ)≠0)).pow 4
  have invfour_d:deriv invfour 1= -4:=by
    have H:=((hasDerivAt_inv (by norm_num:(1:ℝ)≠0)).pow 4).deriv
    norm_num at H
    exact H
  have invfour_J:AxisTwoJet invfour 1 1 (-4) (iteratedDeriv 2 invfour 1):=
    ⟨invfour_s,by simp [invfour],invfour_d,rfl⟩
  have JD:AxisTwoJet (invfour∘den) y 1 0 (-e^2/|T.J|):=
    (axisJet_comp Jden invfour_J).cast rfl (by ring) (by field_simp [abs_ne_zero.mpr hJ];ring)
  have Jfinal:AxisTwoJet (axisSlice (nativeBusemannRegularF S T north) x) y 4 0
      (8*(3*A-1-B+S.μ⁻¹^2*ax^2-e^2/(2*|T.J|))):=by
    have H:AxisTwoJet (fun t=>4*(N t*(invfour∘den) t)) y 4 0
        (8*(3*A-1-B+S.μ⁻¹^2*ax^2-e^2/(2*|T.J|))):=
      (axisJet_const_mul 4 (axisJet_mul JN JD)).cast (by ring) (by ring)
        (by field_simp [abs_ne_zero.mpr hJ];ring)
    convert H using 1
    funext t
    simp only [axisSlice,nativeBusemannRegularF,N,G,b,v,spin,den,invfour,Function.comp_apply]
    rw [div_eq_mul_inv,inv_pow]
    dsimp only [F,nativeRegularFields]
    ring
  refine ⟨Jfinal.value,Jfinal.first,?_⟩
  rw [Jfinal.second]
  have E:e^2=Real.exp (2*F.b p):=by
    dsimp only [e]
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [E]

end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
