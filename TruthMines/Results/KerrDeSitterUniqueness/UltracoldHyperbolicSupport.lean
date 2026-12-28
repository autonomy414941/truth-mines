/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldHyperbolicAlgebra
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The first variation of the genuine hyperbolic energy along the
logarithmic displacement. The coincident-point case is included by
continuous extension of arsinh(r)/r. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic

theorem zero_factor_derivative {f g:ℝ→ℝ}{x f':ℝ}
    (hf:HasDerivAt f f' x)(h0:f x=0)(hg:ContinuousAt g x):
    HasDerivAt (fun y=>g y*f y) (g x*f') x:=by
  rw [hasDerivAt_iff_tendsto_slope]
  have hh:Tendsto g (𝓝[≠] x) (𝓝 (g x)):=hg.tendsto.mono_left nhdsWithin_le_nhds
  have h:=hh.mul hf.tendsto_slope
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [slope_def_field,h0,mul_div_assoc]

theorem ξa_cont {z v:ℝ→ℝ}{x:ℝ}(hz:ContinuousAt z x)(hv:ContinuousAt v x)(h0:z x≠0):
    ContinuousAt (fun y=>ξa (z y) (v y)) x:=by
  have c:ContinuousAt (fun y=>hc (z y) (v y)) x:=
    (((hz.pow 2).add (hv.pow 2)).add continuousAt_const).div (continuousAt_const.mul hz) (by positivity [h0])
  have a:ContinuousAt (fun y=>ha (z y) (v y)) x:=c.sub (hz.inv₀ h0)
  have b:ContinuousAt (fun y=>hb (z y) (v y)) x:=hv.div hz h0
  have r:ContinuousAt (fun y=>radius (z y) (v y)) x:=((a.pow 2).add (b.pow 2)).sqrt
  exact (gamma_cont.continuousAt.comp r).mul a
theorem ξb_cont {z v:ℝ→ℝ}{x:ℝ}(hz:ContinuousAt z x)(hv:ContinuousAt v x)(h0:z x≠0):
    ContinuousAt (fun y=>ξb (z y) (v y)) x:=by
  have c:ContinuousAt (fun y=>hc (z y) (v y)) x:=
    (((hz.pow 2).add (hv.pow 2)).add continuousAt_const).div (continuousAt_const.mul hz) (by positivity [h0])
  have a:ContinuousAt (fun y=>ha (z y) (v y)) x:=c.sub (hz.inv₀ h0)
  have b:ContinuousAt (fun y=>hb (z y) (v y)) x:=hv.div hz h0
  have r:ContinuousAt (fun y=>radius (z y) (v y)) x:=((a.pow 2).add (b.pow 2)).sqrt
  exact (gamma_cont.continuousAt.comp r).mul b

theorem coordinate_rates {z v:ℝ→ℝ}{x z' v':ℝ}
    (hz:HasDerivAt z z' x)(hv:HasDerivAt v v' x)(h0:z x≠0)(u j:ℝ):
    let U:=u+z'/z x
    let J:=(j+v'+u*v x)/z x
    let a:=ha (z x) (v x)
    let b:=hb (z x) (v x)
    let cd:=(a-v x*b)*U+v x*J-u*a-j*b
    let ad:=cd+(U-u)/z x
    let bd:=J-j/z x-b*U
    HasDerivAt (fun y=>hc (z y) (v y)) cd x ∧
      HasDerivAt (fun y=>ha (z y) (v y)) ad x ∧
      HasDerivAt (fun y=>hb (z y) (v y)) bd x:=by
  dsimp only
  have c:HasDerivAt (fun y=>hc (z y) (v y)) _ x:=
    (((hz.pow 2).add (hv.pow 2)).add_const 1).div (hz.const_mul 2) (by positivity [h0])
  have a:HasDerivAt (fun y=>ha (z y) (v y)) _ x:=c.sub (hz.inv h0)
  have b:HasDerivAt (fun y=>hb (z y) (v y)) _ x:=hv.div hz h0
  constructor
  · convert c using 1
    unfold ha hb hc
    norm_num [Pi.add_apply,Pi.pow_apply]
    field_simp [h0]
    ring
  constructor
  · convert a using 1
    unfold ha hb hc
    norm_num [Pi.add_apply,Pi.pow_apply]
    field_simp [h0]
    ring
  · convert b using 1
    unfold hb
    field_simp [h0]
    ring

/-- The derivative of the logarithmic displacement gives a supporting
hyperplane for the actual hyperbolic energy. -/
theorem support {z v:ℝ→ℝ}{x z' v':ℝ}
    (hz:HasDerivAt z z' x)(hv:HasDerivAt v v' x)(h0:0<z x)(u j:ℝ):
    let U:=u+z'/z x
    let J:=(j+v'+u*v x)/z x
    ∃ e f:ℝ,
      HasDerivAt (fun y=>ξa (z y) (v y)) e x ∧
      HasDerivAt (fun y=>ξb (z y) (v y)) f x ∧
      u^2+j^2+2*(u*(e+j*ξb (z x) (v x))+j*(f-j*ξa (z x) (v x)))≤U^2+J^2:=by
  let U:=u+z'/z x
  let J:=(j+v'+u*v x)/z x
  let C0:=fun y=>hc (z y) (v y)
  let a:=fun y=>ha (z y) (v y)
  let b:=fun y=>hb (z y) (v y)
  let R:=fun y=>radius (z y) (v y)
  let cd:=(a x-v x*b x)*U+v x*J-u*a x-j*b x
  let ad:=cd+(U-u)/z x
  let bd:=J-j/z x-b x*U
  obtain ⟨dC,da,db⟩:=coordinate_rates hz hv h0.ne' u j
  change HasDerivAt C0 cd x at dC
  change HasDerivAt a ad x at da
  change HasDerivAt b bd x at db
  have hc0:C0 x≥1:=hc_ge_one h0
  have hR0:0≤R x:=sqrt_nonneg _
  have hR2:R x^2=a x^2+b x^2:=radius_sq _ _
  have ce:C0 x^2=1+R x^2:=radius_identity h0.ne'
  have hRc:ContinuousAt R x:=((da.continuousAt.pow 2).add (db.continuousAt.pow 2)).sqrt
  by_cases er:R x=0
  · obtain ⟨ez,ev⟩:=coords_zero h0 er
    have a0:a x=0:=by unfold a ha hc;rw [ez,ev];norm_num
    have b0:b x=0:=by unfold b hb;rw [ez,ev];norm_num
    have cc:C0 x=1:=by unfold C0 hc;rw [ez,ev];norm_num
    have c0:cd=0:=by unfold cd;rw [a0,b0,ev];ring
    have ea:ad=U-u:=by unfold ad;rw [c0,ez];ring
    have eb:bd=J-j:=by unfold bd;rw [ez,b0];ring
    have g:ContinuousAt (gamma ∘ R) x:=gamma_cont.continuousAt.comp hRc
    have gz:gamma (R x)=1:=by rw [er,gamma_zero]
    have eaD:=zero_factor_derivative da a0 g
    have ebD:=zero_factor_derivative db b0 g
    change HasDerivAt (fun y=>ξa (z y) (v y)) (gamma (R x)*ad) x at eaD
    change HasDerivAt (fun y=>ξb (z y) (v y)) (gamma (R x)*bd) x at ebD
    rw [gz,one_mul,ea] at eaD
    rw [gz,one_mul,eb] at ebD
    refine ⟨U-u,J-j,eaD,ebD,?_⟩
    change u^2+j^2+2*(u*(U-u+j*(gamma (R x)*b x))+j*(J-j-j*(gamma (R x)*a x)))≤U^2+J^2
    rw [a0,b0];nlinarith [sq_nonneg (U-u),sq_nonneg (J-j)]
  have hr:0<R x:=lt_of_le_of_ne hR0 (Ne.symm er)
  let rd:ℝ:=(a x*ad+b x*bd)/R x
  have dR:HasDerivAt R rd x:=by
    have d:=((da.pow 2).add (db.pow 2)).sqrt (show a x^2+b x^2≠0 by rw [←hR2];exact (sq_pos_of_pos hr).ne')
    convert d using 1
    · rfl
    simp only [Pi.add_apply,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    change _=(2*a x*ad+2*b x*bd)/(2*R x)
    unfold rd
    field_simp [er]
  have hpos:∀ᶠ y in 𝓝 x,0<z y:=hz.continuousAt.eventually (lt_mem_nhds h0)
  have eC:(fun y=>C0 y^2)=ᶠ[𝓝 x] fun y=>1+R y^2:=by
    filter_upwards [hpos] with y hy using radius_identity hy.ne'
  have cdR:2*C0 x*cd=2*R x*rd:=by
    have d:HasDerivAt (fun y=>C0 y^2) _ x:=dC.pow 2
    have r:HasDerivAt (fun y=>1+R y^2) _ x:=(dR.pow 2).const_add 1
    have r':HasDerivAt (fun y=>C0 y^2) _ x:=r.congr_of_eventuallyEq eC
    simpa using d.unique r'
  have cne:C0 x≠0:=by linarith
  let l:=rd/C0 x
  have rdE:rd=C0 x*l:=by unfold l;field_simp [cne]
  have cdE:cd=R x*l:=by
    unfold l
    field_simp [cne]
    linarith
  let n:=fun y=>a y/R y
  let m:=fun y=>b y/R y
  let nd:ℝ:=(ad*R x-a x*rd)/(R x)^2
  let md:ℝ:=(bd*R x-b x*rd)/(R x)^2
  have dn:HasDerivAt n nd x:=da.div dR er
  have dm:HasDerivAt m md x:=db.div dR er
  have aE:a x=R x*n x:=by unfold n;field_simp [er]
  have bE:b x=R x*m x:=by unfold m;field_simp [er]
  have adE:ad=C0 x*l*n x+R x*nd:=by
    unfold n nd
    rw [←rdE]
    field_simp [er];ring
  have bdE:bd=C0 x*l*m x+R x*md:=by
    unfold m md
    rw [←rdE]
    field_simp [er];ring
  have norm : n x^2+m x^2=1:=by
    unfold n m
    field_simp [er]
    linear_combination -hR2
  have er' : ∀ᶠ y in 𝓝 x,R y≠0:=hRc.eventually (isOpen_ne.mem_nhds er)
  have ne : (fun y=>n y^2+m y^2)=ᶠ[𝓝 x] fun _=>1:=by
    filter_upwards [er'] with y hy
    unfold n m
    field_simp [hy]
    exact (radius_sq (z y) (v y)).symm
  have tang:n x*nd+m x*md=0:=by
    have d:HasDerivAt (fun y=>n y^2+m y^2) _ x:=(dn.pow 2).add (dm.pow 2)
    have d':HasDerivAt (fun y=>n y^2+m y^2) 0 x:=(hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ne
    have e:=d.unique d'
    norm_num at e
    linarith
  let d:=arsinh (R x)
  have d0:0≤d:=arsinh_nonneg_iff.mpr hR0
  have ccosh:C0 x=cosh d:=(hc_cosh h0).symm
  have daz:HasDerivAt (arsinh ∘ R) l x:=by
    have z: sqrt (1+R x^2)=C0 x:=by rw [←ce,sqrt_sq (by linarith : 0≤C0 x)]
    convert (hasDerivAt_arsinh (R x)).comp x dR using 1
    rw [z];unfold l;ring
  have ex:(fun y=>ξa (z y) (v y))=ᶠ[𝓝 x] fun y=>arsinh (R y)*n y:=by
    filter_upwards [er'] with y hy
    unfold ξa n
    rw [show radius (z y) (v y)=R y from rfl,gamma_formula hy]
    unfold a
    ring
  have ey:(fun y=>ξb (z y) (v y))=ᶠ[𝓝 x] fun y=>arsinh (R y)*m y:=by
    filter_upwards [er'] with y hy
    unfold ξb m
    rw [show radius (z y) (v y)=R y from rfl,gamma_formula hy]
    unfold b
    ring
  have eD:HasDerivAt (fun y=>ξa (z y) (v y)) (l*n x+d*nd) x:=
    (daz.mul dn).congr_of_eventuallyEq ex
  have fD:HasDerivAt (fun y=>ξb (z y) (v y)) (l*m x+d*md) x:=
    (daz.mul dm).congr_of_eventuallyEq ey
  refine ⟨_,_,eD,fD,?_⟩
  rw [ex.eq_of_nhds,ey.eq_of_nhds]
  have h1:=coordinate_energy (v x) u j U J h0.ne'
  change -(cd+u*a x+j*b x)^2+(ad+u*C0 x+j*b x)^2+(bd+j*C0 x-j*a x)^2=U^2+J^2 at h1
  rw [cdE,adE,bdE,aE,bE] at h1
  have h2:=moving_frame_energy (n x) (m x) nd md u j (C0 x) (R x) l norm tang (by linarith [ce])
  dsimp only at h2
  simp only [←mul_assoc] at h1
  rw [h2] at h1
  change u^2+j^2+2*(u*(l*n x+d*nd+j*(d*m x))+j*(l*m x+d*md-j*(d*n x)))≤U^2+J^2
  simp only [←mul_assoc]
  rw [←h1,tangent_first_variation _ _ _ _ _ _ _ _ norm tang,
    two_frame_norm (n x) (m x) u j norm]
  have h:=direction_energy (α:=u*n x+j*m x) (β:=-u*m x+j*n x)
    (ω:=n x*md-m x*nd-j) (l:=l) ccosh (sinh_arsinh _).symm d0
  convert h using 1 <;> ring


end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison.Hyperbolic
