/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualHorizonAxialHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
import Mathlib.Tactic

/-! Theorem H in the genuine physical interior. The normal-first
coordinates agree exactly with the translated ordinary physical
density. The nonsingular product identity is pulled through the
actual coordinate interchange, and the planar fields are lifted
constantly in one extra Euclidean coordinate for the same p=20
estimate. The sine cutoff affects only the omitted chart exterior. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Filter Function
open scoped Topology ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private def interiorSwapPull (f:E₂→ℝ)(p:OrbitPlane):ℝ:=f (microscopicEuclidean (p.2,p.1))

private theorem interiorSwapPull_smooth {f:E₂→ℝ}(fs:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (interiorSwapPull f):=
  (fs.comp microscopicEuclidean_smooth).comp (contDiff_snd.prodMk contDiff_fst)

private theorem interiorSwapPull_partial {f:E₂→ℝ}(fs:ContDiff ℝ ∞ f)
    (i:Fin 2)(p:OrbitPlane):
    orbD i (interiorSwapPull f) p=partialDeriv (if i=0 then 1 else 0) f (microscopicEuclidean (p.2,p.1)):=by
  change orbD i (fun w=>(f∘microscopicEuclidean) (w.2,w.1)) p=_
  rw [meridianSwap_orbD (fs.comp microscopicEuclidean_smooth),
    retainedPacked_orbD_at (fs.differentiable (by simp) _)]

private theorem interiorSwapPull_lap {f:E₂→ℝ}(fs:ContDiff ℝ ∞ f)(p:OrbitPlane):
    flatRadialLaplacian false false (interiorSwapPull f) p=Δ f (microscopicEuclidean (p.2,p.1)):=by
  have E(i:Fin 2):orbD i (interiorSwapPull f)=interiorSwapPull (partialDeriv (if i=0 then 1 else 0) f):=
    funext (interiorSwapPull_partial fs i)
  unfold flatRadialLaplacian conformalLaplacian
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (interiorSwapPull f)) p+
    orbD 1 (orbD 1 (interiorSwapPull f)) p+
    flatRadialCoefficientX false p*orbD 0 (interiorSwapPull f) p+
    flatRadialCoefficientY false p*orbD 1 (interiorSwapPull f) p=_
  rw [E 0,E 1]
  simp only [Fin.isValue,one_ne_zero,ite_true,ite_false]
  rw [interiorSwapPull_partial (partialDeriv_smooth fs 1),
    interiorSwapPull_partial (partialDeriv_smooth fs 0),
    euclidean_laplacian_eq_sum fs,Fin.sum_univ_two]
  simp [flatRadialCoefficientX,flatRadialCoefficientY]
  ring

private theorem interiorSwapPull_div {f g:E₂→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(p:OrbitPlane):
    flatRadialDivGradient false false (interiorSwapPull f) (interiorSwapPull g) p=
      conductivityDiv f g (microscopicEuclidean (p.2,p.1)):=by
  have E(i:Fin 2):(fun z=>interiorSwapPull f z*orbD i (interiorSwapPull g) z)=
      interiorSwapPull (fun z=>f z*partialDeriv (if i=0 then 1 else 0) g z):=by
    funext z
    rw [interiorSwapPull_partial gs]
    rfl
  unfold flatRadialDivGradient conductivityDiv
  rw [E 0,E 1]
  simp only [Fin.isValue,one_ne_zero,ite_true,ite_false]
  rw [interiorSwapPull_partial (fs.mul (partialDeriv_smooth gs 1)),
    interiorSwapPull_partial (fs.mul (partialDeriv_smooth gs 0)),Fin.sum_univ_two]
  simp [flatRadialCoefficientX,flatRadialCoefficientY]
  ring

/-- The actual physical centered normal-first interior chart. -/
def interiorAxialChart (S:Space)(c:E₂)(z:E₂):OrbitPlane:=
  nativeOpenAxisNormalChart S true 0 (z+c)

def interiorAxialDensity (S:Space)(c:E₂)(z:E₂):ℝ:=
  nativeOpenAxisNormalDensity S true 0 (z+c)

/-- A globally smooth local logarithm, equal to log V on the
admitted centered angular interval. -/
def interiorAxialVLog (S:Space)(c:E₂)(r:ℝ)(z:E₂):ℝ:=
  Real.log (horizonPositiveSine (c 0) r (z 0)*S.v₀ (interiorAxialChart S c z))

theorem interiorAxialVLog_smooth (S:Space)(c:E₂){r:ℝ}
    (hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi):
    ContDiff ℝ ∞ (interiorAxialVLog S c r):=by
  have hc:ContDiff ℝ ∞ (interiorAxialChart S c):=
    (nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have hp:ContDiff ℝ ∞ (fun z:E₂=>horizonPositiveSine (c 0) r (z 0)):=
    (horizonPositiveSine_smooth _ _).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  exact (hp.mul (S.v₀_smooth.comp hc)).log (fun z=>
    (mul_pos (horizonPositiveSine_pos hr hd hd' _) (vProfile_pos S _)).ne')

theorem interiorAxialVLog_eq (S:Space)(c:E₂){r:ℝ}(hr:0<r){z:E₂}(hz:|z 0|≤r):
    interiorAxialVLog S c r z=Real.log (S.V (interiorAxialChart S c z)):=by
  unfold interiorAxialVLog TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [horizonPositiveSine_eq hr hz,interiorAxialChart,nativeOpenAxisNormalChart_coords]
  simp only [PiLp.add_apply,ite_true]
  rw [add_comm (z 0)]

/-- Actual nonsingular product identity on the admissible
interior ball, before any extra constant-coordinate lift. -/
theorem interiorAxial_product_equation (S:Space)(T:GlobalTwist S)(c:E₂){r:ℝ}
    (hr:0<r)(hd:2*r<c 0)(hd':c 0+2*r<Real.pi){z:E₂}
    (hz:|z 0|<r)(hphys:interiorAxialChart S c z∈Exterior):
    let q:=interiorAxialDensity S c
    let v:=interiorAxialVLog S c r
    let A:=interiorAxialChart S c z
    Δ (fun w=>q w*v w) z=conductivityDiv v q z-q z*(2*S.Λ*Real.exp (2*S.a A))/2-
      2*q z*twistEnergy S T A:=by
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r
  let A:=interiorAxialChart S c
  let p:OrbitPlane:=(z 1,z 0)
  let chart:=unitPhysicalChart S false false false true (c 1) (c 0)
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr hd hd'
  have hA(w:OrbitPlane):chart w=A (microscopicEuclidean (w.2,w.1)):=by
    unfold chart A interiorAxialChart
    rw [unitPhysicalChart_coords,nativeOpenAxisNormalChart_coords]
    simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,PiLp.add_apply]
    change ((c 1+w.1)/S.μ,c 0+w.2)=((w.1+c 1)/S.μ,w.2+c 0)
    rw [add_comm (c 1),add_comm (c 0)]
  have hp:microscopicEuclidean (p.2,p.1)=z:=by
    exact microscopicEuclidean_leftInv z
  have hqo:interiorSwapPull q=unitPhysicalQ S false false false true (c 1) (c 0):=by
    funext w
    change S.U (A (microscopicEuclidean (w.2,w.1)))*S.V (A (microscopicEuclidean (w.2,w.1)))=_
    rw [←hA w]
    rfl
  have hv:interiorSwapPull v=ᶠ[𝓝 p]unitPhysicalVLog S false false false true (c 1) (c 0):=by
    have O:IsOpen {w:OrbitPlane | |w.2|<r}:=isOpen_lt continuous_snd.abs continuous_const
    filter_upwards [O.mem_nhds (show |p.2|<r from hz)] with w hw
    change interiorAxialVLog S c r (microscopicEuclidean (w.2,w.1))=_
    rw [interiorAxialVLog_eq S c hr (z:=microscopicEuclidean (w.2,w.1)) hw.le]
    change Real.log (S.V (A (microscopicEuclidean (w.2,w.1))))=_
    rw [←hA w]
    rfl
  have hp':chart p∈Exterior:=by rw [hA p,hp];exact hphys
  have Eq:=(unitPhysical_regular_equations S T false false false true (c 1) (c 0) hp'
    (by simp) (by simp)).2.1
  rw [←hqo] at Eq
  have hprod:interiorSwapPull (fun w=>q w*v w)=ᶠ[𝓝 p]
      (fun w=>interiorSwapPull q w*unitPhysicalVLog S false false false true (c 1) (c 0) w):=
    Filter.EventuallyEq.rfl.mul hv
  rw [←flatLap_germ false false hprod,←flatDiv_germ' false false hv,
    interiorSwapPull_lap (qs.mul vs),interiorSwapPull_div vs qs,hp] at Eq
  change Δ (fun w=>q w*v w) z=conductivityDiv v q z-q z*(2*S.Λ*Real.exp (2*S.a (A z)))/2-
    2*q z*twistEnergy S T (A z)
  have E:interiorSwapPull q p=q z:=by unfold interiorSwapPull;rw [hp]
  have hA':unitPhysicalChart S false false false true (c 1) (c 0) p=A (microscopicEuclidean (p.2,p.1)):=hA p
  rw [E,hA',hp] at Eq
  simpa [flatRadialCoefficientY] using Eq

private theorem constantLift_conductivity {q v:E₂→ℝ}
    (qs:ContDiff ℝ ∞ q)(vs:ContDiff ℝ ∞ v)(z:E₃):
    conductivityDiv (v∘radialProj) (q∘radialProj) z=conductivityDiv v q (radialProj z):=by
  unfold conductivityDiv
  rw [Fin.sum_univ_three,Fin.sum_univ_two,
    show (0:Fin 3)=(0:Fin 2).castSucc from rfl,show (1:Fin 3)=(1:Fin 2).castSucc from rfl,
    constantLift_partial qs 0,constantLift_partial qs 1,constantLift_last qs]
  have E(i:Fin 2):(fun y:E₃=>(v∘radialProj) y*(partialDeriv i q∘radialProj) y)=
      (fun y:E₂=>v y*partialDeriv i q y)∘radialProj:=rfl
  rw [E 0,E 1,constantLift_partial (vs.mul (partialDeriv_smooth qs 0)) 0,
    constantLift_partial (vs.mul (partialDeriv_smooth qs 1)) 1]
  simp [partialDeriv]

theorem fixedSpin_interior_physical_axial_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤δ/8∧r≤1∧∃K:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      PhysicalAxialC1Data (interiorAxialDensity S c) (interiorAxialVLog S c r) (r/32) K:=by
  obtain ⟨margin,hm,hmc,R0,hR0,hRm,hRδ,hR1,Kq,hKq,Cq,L,Hq⟩:=
    fixedSpin_interior_physical_density_C1_p96_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨Mv,hMv,Hv⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ
    (show 0<δ/2 by positivity) (by linarith:δ/2<Real.pi/2)
  obtain ⟨Ms,hMs,Hs⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Mt,hMt,Ht⟩:=fixedSpin_global_twistEnergy_sine_bound (A:=A) hΛ hJ hδ hδπ
  let Pcap:=2*Λ*Real.exp (2*Ms)
  have hPcap:0≤Pcap:=by dsimp [Pcap];positivity
  let r:=min (R0/32) (δ/8)
  have hr:0<r:=lt_min (by positivity) (by positivity)
  have hr0:r≤R0/32:=min_le_left _ _
  have hrδ:r≤δ/8:=min_le_right _ _
  have hr1:r≤1:=by linarith
  obtain ⟨C,HC⟩:=axialProduct_noNormal_holder_twenty (n:=3) (by norm_num) (by norm_num)
    hr hMv L.coe_nonneg hPcap hMt
  refine ⟨margin,hm,hmc,r,hr,by linarith,hrδ,hr1,C+L,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r
  let Aorb:=interiorAxialChart S c
  let Q:=fun z:E₃=>2*S.Λ*Real.exp (2*S.a (Aorb (radialProj z)))
  let Tw:=fun z:E₃=>twistEnergy S T (Aorb (radialProj z))
  have h2d:2*r<c 0:=by linarith [hc.1]
  have h2d':c 0+2*r<Real.pi:=by linarith [hc.2]
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr h2d h2d'
  obtain ⟨hdom,hpc,_,_,Hp⟩:=Hq S T hS hT hAl hAr c hc hc1 hc2
  obtain ⟨hlog,hHolder⟩:=physicalDensity_log_derivative_data (nativeOpenAxisNormalDensity_smooth S true 0)
    hpc (by linarith) Hp
  obtain ⟨hq2,hQ2⟩:=physicalDensity_log_derivative_recenter hr0 hlog hHolder
  have hLift(z:E₃)(hz:z∈closedBall 0 r):radialProj z∈closedBall (0:E₂) r:=
    mem_closedBall_zero_iff.mpr ((radialProj_norm_le z).trans (mem_closedBall_zero_iff.mp hz))
  have hGeom(z:E₂)(hz:z∈closedBall 0 r):
      Aorb z∈Exterior∧ |z 0|≤r∧Aorb z∈Icc 0 Real.pi×ˢIcc (δ/2) (Real.pi-δ/2):=by
    have hM:z+c∈closedBall c R0:=by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
      exact (mem_closedBall_zero_iff.mp hz).trans (by linarith)
    have hdome:Aorb z∈Exterior:=hdom _ hM
    have hx:|z 0|≤r:=(show |z 0|≤‖z‖ from by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z (0:Fin 2)).trans (mem_closedBall_zero_iff.mp hz)
    have e:(Aorb z).2=z 0+c 0:=by
      change (nativeOpenAxisNormalChart S true 0 (z+c)).2=_
      rw [nativeOpenAxisNormalChart_coords]
      rfl
    refine ⟨hdome,hx,Ioo_subset_Icc_self hdome.1,?_⟩
    rw [e]
    exact ⟨by linarith [(abs_le.mp hx).1,hc.1],by linarith [(abs_le.mp hx).2,hc.2]⟩
  have hV(z:E₃)(hz:z∈closedBall 0 r):|(v∘radialProj) z|≤Mv:=by
    have hb:=hGeom _ (hLift z hz)
    have hv:=Hv S T hS hT hAl hAr _ hb.2.2
    have hpos:0<S.V (Aorb (radialProj z)):=V_pos S hb.1
    change |interiorAxialVLog S c r (radialProj z)|≤_
    rw [interiorAxialVLog_eq S c hr hb.2.1,abs_le]
    exact ⟨hv.1,by linarith [Real.log_le_sub_one_of_pos hpos,hv.2]⟩
  have hQT(z:E₃)(hz:z∈ball 0 r):|Q z|≤Pcap∧|Tw z|≤Mt:=by
    have hb:=hGeom _ (hLift z (ball_subset_closedBall hz))
    have hc':Aorb (radialProj z)∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hb.1.1,Ioo_subset_Icc_self hb.1.2⟩
    have hss:=Hs S T hS hT hAl hAr _ hc'
    have ht:=Ht S T hS hT hAl hAr _ hc'
    have hsi:(Real.sin (Aorb (radialProj z)).2)^2≤1:=by
      nlinarith [Real.sin_le_one (Aorb (radialProj z)).2,Real.neg_one_le_sin (Aorb (radialProj z)).2]
    refine ⟨?_,?_⟩
    · dsimp [Q,Pcap]
      rw [hS,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hss).2])) (by positivity)
    · change |twistEnergy S T (Aorb (radialProj z))|≤Mt
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsi hMt)
  have hProj:‖radialProj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun z=>by rw [one_mul];exact radialProj_norm_le z)
  have hqL(z:E₃)(hz:z∈ball 0 r):0<(q∘radialProj) z∧
      ‖fderiv ℝ (q∘radialProj) z‖/(q∘radialProj) z≤L:=by
    have hb:=hq2 _ (hLift z (ball_subset_closedBall hz))
    have hp:0<q (radialProj z):=hb.1
    refine ⟨hp,?_⟩
    have hdq:‖fderiv ℝ (q∘radialProj) z‖≤‖fderiv ℝ q (radialProj z)‖:=by
      rw [((qs.differentiable (by simp) _).hasFDerivAt.comp z radialProj.hasFDerivAt).fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hProj)
    have he:‖fderiv ℝ (fun w=>Real.log (q w)) (radialProj z)‖=
        ‖fderiv ℝ q (radialProj z)‖/q (radialProj z):=by
      rw [((qs.differentiable (by simp) _).hasFDerivAt.log hp.ne').fderiv,
        norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      ring
    exact (div_le_div_of_nonneg_right hdq hp.le).trans (he ▸ hb.2)
  have hEq(z:E₃)(hz:z∈ball 0 r):Δ (fun w=>(q∘radialProj) w*(v∘radialProj) w) z=
      conductivityDiv (v∘radialProj) (q∘radialProj) z-
      (q∘radialProj) z*Q z/2-2*(q∘radialProj) z*Tw z:=by
    have hproj:radialProj z∈ball (0:E₂) r:=mem_ball_zero_iff.mpr
      ((radialProj_norm_le z).trans_lt (mem_ball_zero_iff.mp hz))
    have hb:=hGeom _ (ball_subset_closedBall hproj)
    have hx:|(radialProj z) 0|<r:=(show |(radialProj z) 0|≤‖radialProj z‖ from
      by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (radialProj z) (0:Fin 2)).trans_lt (mem_ball_zero_iff.mp hproj)
    change Δ ((fun w=>q w*v w)∘radialProj) z=_
    rw [constantLift_laplacian (qs.mul vs),constantLift_conductivity qs vs]
    exact interiorAxial_product_equation S T c hr h2d h2d' hx hb.1
  obtain ⟨hb,hHold⟩:=HC 0 (q∘radialProj) (v∘radialProj) Q Tw
    (qs.comp radialProj.contDiff) (vs.comp radialProj.contDiff) hqL hV hQT hEq
  have hExp:Real.toNNReal (1-((3:ℕ):ℝ)/20)=(17/20:ℝ≥0):=by ext;norm_num
  rw [hExp] at hHold
  obtain ⟨hvb,hvh⟩:=physicalC1_section planarDensitySection3 planarDensitySection3_norm
    (vs.comp radialProj.contDiff) hb (axial_holder_weaken (by linarith:r/32≤1/2) hHold)
  have E:(v∘radialProj)∘planarDensitySection3=v:=by
    funext z
    simp only [Function.comp_apply,planarDensitySection3_projection]
  rw [E] at hvb hvh
  exact physicalAxialC1Data_of_bounds (by linarith:r/32≤1/2) qs vs
    (fun z hz=>hq2 z (closedBall_subset_closedBall (by linarith) hz))
    (hQ2.mono (closedBall_subset_closedBall (by linarith))) hvb hvh

theorem fixedSpin_interior_physical_axial_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃r>0,r≤margin∧r≤δ/8∧r≤1∧∃K:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      PhysicalAxialC1Data (interiorAxialDensity S c) (interiorAxialVLog S c r) (r/32) K:=by
  obtain ⟨margin,hm,_,r,hr,hrm,hrδ,hr1,K,H⟩:=
    fixedSpin_interior_physical_axial_C1_with_margin_cap (A:=A) (Rcap:=1) hΛ hJ hδ hδπ (by norm_num)
  exact ⟨margin,hm,r,hr,hrm,hrδ,hr1,K,H⟩


end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
