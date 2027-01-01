/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadialProfile
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonConductivity3D
import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeTwistRange
import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import Mathlib.Tactic

/-! # Actual axisymmetric three-dimensional corner twist subsolution

The genuine odd density is divided by the inward normal coordinate;
that smooth even coefficient has a genuine radial lift to Euclidean
three-space. The actual even twist square is locally smooth on the
same lift. Its flux is the weighted planar flux divided by the
positive radius, and the lifted inequality extends to the axis by
continuity. The previously proved common-normalization density
comparison gives bounded uniformly elliptic coefficients.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem orbDiv1_eq {a u:OrbitPlane→ℝ}{p:OrbitPlane}
    (ha:ContDiffAt ℝ ∞ a p)(hu:ContDiffAt ℝ ∞ u p):
    conformalDiv 1 a u p=
      orbD 0 (fun w=>a w*orbD 0 u w) p+orbD 1 (fun w=>a w*orbD 1 u w) p:=by
  rw [div_eq_dsum 1 ha hu,Fin.sum_univ_two]
  simp [d0,d1,orbD,dxConformal,dyConformal,planarBasis,directions,radial,polar,directional]

private theorem radialLift3_weighted_flux {a u:OrbitPlane→ℝ}
    (as:ContDiff ℝ ∞ a)(us:ContDiff ℝ ∞ u)(ue:∀x y,u (-x,y)=u (x,y))
    {z:E₃}(hz:radialProj z≠0):
    conformalDiv 1 (fun p=>p.1*a p) u (radialPoint z)=
      ‖radialProj z‖*conductivityDiv (lift3 a) (lift3 u) z:=by
  obtain ⟨g,gs,_,gfac⟩:=even_normal_derivative_quotient us ue
  let p:=radialPoint z
  let b:=fun q=>a q*g q
  let c:=fun q=>a q*orbD 1 u q
  have bs:ContDiff ℝ ∞ b:=as.mul gs
  have cs:ContDiff ℝ ∞ c:=as.mul (orbD_smooth us 1)
  have hrad:0<‖radialProj z‖:=norm_pos_iff.mpr hz
  have rd:DifferentiableAt ℝ radialPoint z:=(radialPoint_hasFDerivAt hz).differentiableAt
  have b3:DifferentiableAt ℝ (lift3 b) z:=(bs.differentiable (by simp) p).comp z rd
  have c3:DifferentiableAt ℝ (lift3 c) z:=(cs.differentiable (by simp) p).comp z rd
  have flux(i:Fin 3){w:E₃}(hw:radialProj w≠0):
      lift3 a w*partialDeriv i (lift3 u) w=
        if i=2 then lift3 c w else w i*lift3 b w:=by
    rw [lift3_partial hw (us.differentiable (by simp) _) i]
    by_cases hi:i=2
    · rw [ite_eq_left hi,ite_eq_left hi]
      rfl
    · rw [ite_eq_right hi,ite_eq_right hi,gfac (radialPoint w)]
      change a (radialPoint w)*(w i/‖radialProj w‖*(‖radialProj w‖*g (radialPoint w)))=
        w i*(a (radialPoint w)*g (radialPoint w))
      field_simp [(norm_pos_iff.mpr hw).ne']
  have near:∀ᶠ w in 𝓝 z,radialProj w≠0:=
    ((isClosed_singleton (X:=E₂) (x:=0)).isOpen_compl.preimage radialProj.continuous).mem_nhds hz
  have H0:(fun w=>lift3 a w*partialDeriv 0 (lift3 u) w)=ᶠ[𝓝 z]
      fun w=>w 0*lift3 b w:=by
    filter_upwards [near] with w hw
    simpa using flux 0 hw
  have H1:(fun w=>lift3 a w*partialDeriv 1 (lift3 u) w)=ᶠ[𝓝 z]
      fun w=>w 1*lift3 b w:=by
    filter_upwards [near] with w hw
    simpa using flux 1 hw
  have H2:(fun w=>lift3 a w*partialDeriv 2 (lift3 u) w)=ᶠ[𝓝 z] lift3 c:=by
    filter_upwards [near] with w hw
    simpa using flux 2 hw
  have hDiv:conductivityDiv (lift3 a) (lift3 u) z=
      2*b p+p.1*orbD 0 b p+orbD 1 c p:=by
    unfold conductivityDiv
    rw [Fin.sum_univ_three,partial_eq_germ 0 H0,partial_eq_germ 1 H1,partial_eq_germ 2 H2,
      partial_coordinate_product 0 0 b3,partial_coordinate_product 1 1 b3,
      lift3_partial hz (bs.differentiable (by simp) p) 0,
      lift3_partial hz (bs.differentiable (by simp) p) 1,
      lift3_partial hz (cs.differentiable (by simp) p) 2]
    simp [stdBasis,lift3]
    change b p+z 0*(z 0/‖radialProj z‖*orbD 0 b p)+
      (b p+z 1*(z 1/‖radialProj z‖*orbD 0 b p))+orbD 1 c p=
      2*b p+‖radialProj z‖*orbD 0 b p+orbD 1 c p
    field_simp [hrad.ne']
    linear_combination -orbD 0 b p*radialNorm_sq z
  have hFb:(fun q:OrbitPlane=>q.1*a q*orbD 0 u q)=fun q=>q.1^2*b q:=by
    funext q;rw [gfac];unfold b;ring
  have hFc:(fun q:OrbitPlane=>q.1*a q*orbD 1 u q)=fun q=>q.1*c q:=by
    funext q;unfold c;ring
  have F0:orbD 0 (Prod.fst:OrbitPlane→ℝ) p=1:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have F1:orbD 1 (Prod.fst:OrbitPlane→ℝ) p=0:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 1)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have F2:orbD 0 (fun q:OrbitPlane=>q.1^2) p=2*p.1:=by
    rw [show (fun q:OrbitPlane=>q.1^2)=(fun q=>q.1*q.1) by funext q;ring,
      orbD_mul_at differentiableAt_fst differentiableAt_fst,F0]
    ring
  have ha:ContDiff ℝ ∞ (fun q:OrbitPlane=>q.1*a q):=contDiff_fst.mul as
  have hb2:ContDiff ℝ ∞ (fun q:OrbitPlane=>q.1^2):=contDiff_fst.pow 2
  rw [orbDiv1_eq ha.contDiffAt us.contDiffAt,hFb,hFc,
    orbD_mul_at (hb2.differentiable (by simp) p) (bs.differentiable (by simp) p),
    orbD_mul_at differentiableAt_fst (cs.differentiable (by simp) p),F2,F1,hDiv]
  change _ = p.1*(2*b p+p.1*orbD 0 b p+orbD 1 c p)
  ring

/-- The genuine radial lifting of a smooth even subsolution. The
axis is included by continuity, not excluded from the equation. -/
theorem radialLift3_weighted_nonneg {a u:OrbitPlane→ℝ}
    (as:ContDiff ℝ ∞ a)(ae:∀x y,a (-x,y)=a (x,y))
    (us:ContDiff ℝ ∞ u)(ue:∀x y,u (-x,y)=u (x,y))
    {V:Set OrbitPlane}(hV:IsOpen V)
    (hD:∀p∈V,0<p.1→0≤conformalDiv 1 (fun q=>q.1*a q) u p):
    ∀z:E₃,radialPoint z∈V→0≤conductivityDiv (lift3 a) (lift3 u) z:=by
  have ha(z:E₃)(hz:radialPoint z∈V)(hr:radialProj z≠0):
      0≤conductivityDiv (lift3 a) (lift3 u) z:=by
    have H:=hD (radialPoint z) hz (norm_pos_iff.mpr hr)
    rw [radialLift3_weighted_flux as us ue hr] at H
    exact nonneg_of_mul_nonneg_right H (norm_pos_iff.mpr hr)
  let W:=radialPoint ⁻¹' V
  have hW:IsOpen W:=hV.preimage radialPoint_continuous
  let D:=conductivityDiv (lift3 a) (lift3 u)
  have AS:ContDiff ℝ ∞ (lift3 a):=lift3_smooth as ae
  have US:ContDiff ℝ ∞ (lift3 u):=lift3_smooth us ue
  have DS:Continuous D:=by
    unfold D conductivityDiv partialDeriv
    apply continuous_finsetSum
    intro i _
    exact (((AS.mul ((US.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)).fderiv_right
      (m:=∞) (by simp)).clm_apply contDiff_const).continuous
  intro z hz
  by_cases hr:radialProj z=0
  · let path:ℝ→E₃:=fun t=>z+t•stdBasis (0:Fin 3)
    have pathc:Continuous path:=continuous_const.add (continuous_id.smul continuous_const)
    have path0:path 0=z:=by simp [path]
    have ht:Tendsto path (𝓝[>] (0:ℝ)) (𝓝 z):=by
      rw [←path0]
      exact pathc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad:∀t>0,radialProj (path t)≠0:=by
      intro t hpos hp
      have A:=(radialAxis_zero_iff z).mp hr
      have B:=((radialAxis_zero_iff (path t)).mp hp).1
      change (path t) 0=0 at B
      simp [path,A.1,stdBasis] at B
      linarith
    have H:∀ᶠ t in 𝓝[>] (0:ℝ),0≤D (path t):=by
      filter_upwards [ht.eventually (hW.mem_nhds hz),self_mem_nhdsWithin] with t h1 h2
      exact ha (path t) h1 (hrad t h2)
    exact ge_of_tendsto (DS.continuousAt.tendsto.comp ht) H
  · exact ha z hz hr

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def cornerEdgeRadialPlaneDomain : Set OrbitPlane :=
  Ioo (-(Real.pi/3)) (Real.pi/3) ×ˢ Ioo (-1/2:ℝ) (1/2)

def cornerEdgeRadialDomain3 : Set E₃ := radialPoint ⁻¹' cornerEdgeRadialPlaneDomain

theorem cornerEdgeRadialPlaneDomain_open : IsOpen cornerEdgeRadialPlaneDomain:=
  isOpen_Ioo.prod isOpen_Ioo

theorem cornerEdgeRadialDomain3_open : IsOpen cornerEdgeRadialDomain3:=
  cornerEdgeRadialPlaneDomain_open.preimage radialPoint_continuous

def cornerEdgeDensity3 (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t m:ℝ):E₃→ℝ :=
  lift3 (cornerEdgeDensityQuotient S T left north upper r0 t m)

def cornerEdgeTwistSquare3 (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t:ℝ):E₃→ℝ :=
  lift3 (cornerEdgeTwistSquareProfile S T left north upper r0 t)

theorem cornerEdgeDensity3_smooth (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t m:ℝ):
    ContDiff ℝ ∞ (cornerEdgeDensity3 S T left north upper r0 t m) := by
  obtain ⟨hs,he,_⟩:=cornerEdgeDensityQuotient_properties S T left north upper r0 t m
  exact lift3_smooth hs he

private theorem conductivityDiv_germ_congr3 (a:E₃→ℝ){u v:E₃→ℝ}{z:E₃}
    (h:u=ᶠ[𝓝 z]v):conductivityDiv a u z=conductivityDiv a v z:=by
  unfold conductivityDiv
  apply Finset.sum_congr rfl
  intro i _
  apply partial_eq_germ
  filter_upwards [h.eventuallyEq_nhds] with w hw
  rw [partial_eq_germ i hw]

/-- Smoothness and genuine elliptic weighted sign of the actual
corner twist square, on the whole radial chart including its axis. -/
theorem cornerEdgeTwistSquare3_subsolution (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 t:ℝ}(m:ℝ)(hr:0<r0)(hrx:r0<S.μ*Real.pi)
    (hry:r0≤Real.pi/2)(ht:2≤t):
    ContDiffOn ℝ ∞ (cornerEdgeTwistSquare3 S T left north upper r0 t) cornerEdgeRadialDomain3 ∧
    ∀z∈cornerEdgeRadialDomain3,0≤conductivityDiv (cornerEdgeDensity3 S T left north upper r0 t m)
      (cornerEdgeTwistSquare3 S T left north upper r0 t) z:=by
  let f:=cornerEdgeMatchedDensityProfile S T left north upper r0 t m
  let g:=cornerEdgeDensityQuotient S T left north upper r0 t m
  let u:=cornerEdgeTwistSquareProfile S T left north upper r0 t
  let V:=cornerEdgeRadialPlaneDomain
  let K:=Icc (-(Real.pi/3)) (Real.pi/3) ×ˢ Icc (-1/2:ℝ) (1/2)
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hKV:K⊆cornerEdgeSignedDomain:=by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1,Real.pi_pos],by linarith [hp.1.2,Real.pi_pos]⟩,
      ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  have hVK:V⊆K:=fun _ h=>⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have gs:ContDiff ℝ ∞ g:= (cornerEdgeDensityQuotient_properties S T left north upper r0 t m).1
  have ge:∀x y,g (-x,y)=g (x,y):=(cornerEdgeDensityQuotient_properties S T left north upper r0 t m).2.1
  have fac:∀p,f p=p.1*g p:=(cornerEdgeDensityQuotient_properties S T left north upper r0 t m).2.2
  obtain ⟨v,vs,_,hv⟩:=exists_compact_smooth_extension hK cornerEdgeSignedDomain_open hKV
    (f:=u) (fun p hp=>cornerEdgeTwistSquareProfile_smoothAt S T left north upper hr hry ht hp)
  let J:OrbitPlane→OrbitPlane:=fun p=>(-p.1,p.2)
  let U:=fun p=>(v p+v (J p))/2
  have Js:ContDiff ℝ ∞ J:=contDiff_fst.neg.prodMk contDiff_snd
  have Us:ContDiff ℝ ∞ U:=(vs.add (vs.comp Js)).div_const _
  have Ue:∀x y,U (-x,y)=U (x,y):=by
    intro x y
    simp [U,J,add_comm]
  have HU:∀p∈K,U=ᶠ[𝓝 p]u:=by
    intro p hp
    have hJ:J p∈K:=by
      exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,hp.2⟩
    filter_upwards [hv p hp,Js.continuous.continuousAt.tendsto.eventually (hv (J p) hJ)] with q hq hq'
    change v q=u q at hq
    change v (J q)=u (J q) at hq'
    have hU:u (J q)=u q:=cornerEdgeTwistSquareProfile_even S T left north upper r0 t q.1 q.2
    change (v q+v (J q))/2=u q
    rw [hq,hq',hU]
    ring
  have hEq:∀z∈cornerEdgeRadialDomain3,lift3 U=ᶠ[𝓝 z]lift3 u:=by
    intro z hz
    exact radialPoint_continuous.continuousAt.tendsto.eventually (HU (radialPoint z) (hVK hz))
  have hD:∀p∈V,0<p.1→0≤conformalDiv 1 (fun q=>q.1*g q) U p:=by
    intro p hp hp0
    have H:=cornerEdgeTwistSquare_weighted_nonneg S T left north upper m hr hrx hry ht (hKV (hVK hp)) hp0
    change 0≤conformalDiv 1 f u p at H
    rw [←show f=fun q=>q.1*g q from funext fac,
      conformalDiv_germ_congr 1 f (HU p (hVK hp))]
    exact H
  have H:=radialLift3_weighted_nonneg gs ge Us Ue cornerEdgeRadialPlaneDomain_open hD
  refine ⟨fun z hz=>((lift3_smooth Us Ue).contDiffAt.congr_of_eventuallyEq (hEq z hz).symm).contDiffWithinAt,?_⟩
  intro z hz
  change 0≤conductivityDiv (lift3 g) (lift3 u) z
  rw [←conductivityDiv_germ_congr3 (lift3 g) (hEq z hz)]
  exact H z hz

/-- The actual common-reference divided density has uniformly bounded
ellipticity constants in both inward radial windows. The two
normal windows overlap the middle angular neighborhood. -/
theorem nativeCornerEdgeDensity3_uniform_bounds {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃κ≥1,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀upper z,z∈cornerEdgeRadialDomain3→
      let m:=nativeCornerRetainedReference S T left north r0 t
      1/κ≤cornerEdgeDensity3 S T left north upper r0 t m z∧
        cornerEdgeDensity3 S T left north upper r0 t m z≤κ:=by
  obtain ⟨tmin,htmin,m0,hm0,C,hC,H⟩:=
    nativeCornerMatchedWindow_density_distance_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let κ:=max 1 (max (2/m0) C)
  have hκ:1≤κ:=le_max_left _ _
  refine ⟨tmin,htmin,κ,hκ,?_⟩
  intro S T t ht hS hrx hb hM upper z hz m
  let f:=cornerEdgeMatchedDensityProfile S T left north upper r0 t m
  let g:=cornerEdgeDensityQuotient S T left north upper r0 t m
  obtain ⟨gs,_,fac⟩:=cornerEdgeDensityQuotient_properties S T left north upper r0 t m
  have hklo:1/κ≤m0/2:=by
    have ha:2/m0≤κ:=(le_max_left _ _).trans (le_max_right _ _)
    apply (div_le_iff₀ (by linarith : 0<κ)).2
    have h:= (div_le_iff₀ hm0).mp ha
    linarith [show m0/2*κ=κ*m0/2 by ring]
  have hkhi:C≤κ:=(le_max_right _ _).trans (le_max_right _ _)
  have bounds(x s:ℝ)(hx:0<x)(hxmax:x<Real.pi/3)(hs:s∈Ioo (-1/2:ℝ) (1/2)):
      m0/2≤g (x,s)∧g (x,s)≤C:=by
    let θ:=cornerNormalOffset upper+cornerNormalSign upper*x
    have hθ:θ∈Icc (0:ℝ) (Real.pi/2):=by
      cases upper <;> simp [θ,cornerNormalOffset,cornerNormalSign] <;>
        constructor <;> linarith [Real.pi_pos]
    have hdist:x/2≤cornerAngularDistance θ∧cornerAngularDistance θ≤x:=by
      cases upper
      · have hθe:θ=x:=by simp [θ,cornerNormalOffset,cornerNormalSign]
        rw [hθe]
        unfold cornerAngularDistance
        exact ⟨le_min (by linarith) (by linarith),min_le_left _ _⟩
      · change x/2≤min (Real.pi/2+(-1)*x) (Real.pi/2-(Real.pi/2+(-1)*x))∧
          min (Real.pi/2+(-1)*x) (Real.pi/2-(Real.pi/2+(-1)*x))≤x
        rw [show Real.pi/2+(-1)*x=Real.pi/2-x by ring,show Real.pi/2-(Real.pi/2-x)=x by ring]
        exact ⟨le_min (by linarith) (by linarith),min_le_right _ _⟩
    obtain ⟨hl,hu,_⟩:=H S T t ht hS hrx hb hM s (Ioo_subset_Icc_self hs) θ hθ
    change m0*cornerAngularDistance θ≤logCornerMatchedR S T left north r0 m (t+s,θ) at hl
    change logCornerMatchedR S T left north r0 m (t+s,θ)≤C*cornerAngularDistance θ at hu
    have hval:f (x,s)=logCornerMatchedR S T left north r0 m (t+s,θ):=by
      change logCornerMatchedR S T left north r0 m (cornerEdgeOrbit upper t (x,s))=_
      rw [cornerEdgeOrbit_apply]
    have hfac:f (x,s)=x*g (x,s):=fac (x,s)
    rw [←hval,hfac] at hl hu
    have hl':m0*(x/2)≤x*g (x,s):=(mul_le_mul_of_nonneg_left hdist.1 hm0.le).trans hl
    have hu':x*g (x,s)≤C*x:=hu.trans (mul_le_mul_of_nonneg_left hdist.2 hC)
    constructor
    · apply le_of_mul_le_mul_left _ hx
      linarith only [hl',show x*(m0/2)=m0*(x/2) by ring]
    · exact le_of_mul_le_mul_left (by simpa [mul_comm] using hu') hx
  let p:=radialPoint z
  have hp:p∈cornerEdgeRadialPlaneDomain:=hz
  have hp0:0≤p.1:=norm_nonneg _
  have G:m0/2≤g p∧g p≤C:=by
    rcases hp0.eq_or_lt with he|he
    · have E:p=(0,p.2):=Prod.ext he.symm rfl
      rw [E]
      have T:Tendsto (fun x:ℝ=>(x,p.2)) (𝓝[>] 0) (𝓝 (0,p.2)):=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hnear:∀ᶠ x:ℝ in 𝓝[>] 0,x<Real.pi/3:=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0:ℝ)<Real.pi/3 by positivity))
      have hB:∀ᶠ x:ℝ in 𝓝[>] 0,m0/2≤g (x,p.2)∧g (x,p.2)≤C:=by
        filter_upwards [hnear,self_mem_nhdsWithin] with x h1 h2
        exact bounds x p.2 h2 h1 hp.2
      have T':Tendsto (fun x:ℝ=>g (x,p.2)) (𝓝[>] 0) (𝓝 (g (0,p.2))):=
        gs.continuous.continuousAt.tendsto.comp T
      exact ⟨ge_of_tendsto T' (hB.mono fun _ h=>h.1),le_of_tendsto T' (hB.mono fun _ h=>h.2)⟩
    · exact bounds p.1 p.2 he hp.1.2 hp.2
  exact ⟨hklo.trans G.1,G.2.trans hkhi⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
