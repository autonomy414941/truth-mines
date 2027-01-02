/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalAxialC1Data
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxialNoNormalHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisHorizonAxialProduct3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatLiftGradientGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeGlobalTwistSineCap
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
import Mathlib.Tactic

/-! Theorem H, regular horizon charts. The actual local axial
logarithm has no normal-quotient term in its product equation.
The signed meridian estimate follows from the true one-radius
lift, the global conformal and twist caps and the H1 density data.
No normalization of the axial logarithm itself is made. -/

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

/-- Translate actual density logarithm data without a gauge change. -/
theorem physicalDensity_log_derivative_recenter {q:E₂→ℝ}{c:E₂}{R r:ℝ}{L α:ℝ≥0}
    (hr:r≤R)
    (hq:∀z∈closedBall c R,0<q z∧‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤L)
    (hQ:HolderOnWith L α (fderiv ℝ (fun x=>Real.log (q x))) (closedBall c R)):
    (∀z∈closedBall 0 r,0<q (z+c)∧‖fderiv ℝ (fun x=>Real.log (q (x+c))) z‖≤L)∧
    HolderOnWith L α (fderiv ℝ (fun x=>Real.log (q (x+c)))) (closedBall 0 r):=by
  have hmem(z:E₂)(hz:z∈closedBall 0 r):z+c∈closedBall c R:=by
    rw [mem_closedBall]
    have E:dist (z+c) c=‖z‖:=by rw [dist_eq_norm,add_sub_cancel_right]
    rw [E]
    exact (mem_closedBall_zero_iff.mp hz).trans hr
  have he(z:E₂):fderiv ℝ (fun x=>Real.log (q (x+c))) z=
      fderiv ℝ (fun x=>Real.log (q x)) (z+c):=fderiv_comp_add_right (f:=fun x=>Real.log (q x)) (x:=z) c
  refine ⟨?_,?_⟩
  · intro z hz
    rw [he]
    exact hq _ (hmem z hz)
  · intro x hx y hy
    rw [he,he]
    simpa only [edist_add_right] using hQ (x+c) (hmem x hx) (y+c) (hmem y hy)

/-- On signed small balls the stronger three-dimensional exponent
17/20 can be weakened to the common H2 exponent 4/5. -/
theorem axial_holder_weaken {n:ℕ}{r:ℝ}{C:ℝ≥0}{u:Euclidean n→ℝ}
    (hr:r≤1/2)
    (H:HolderOnWith C (17/20:ℝ≥0) (fderiv ℝ u) (closedBall 0 r)):
    HolderOnWith C (4/5:ℝ≥0) (fderiv ℝ u) (closedBall 0 r):=by
  apply holder_of_dist
  intro x hx y hy
  by_cases he:x=y
  · subst y;simp
  · have hd:dist x y≤1:=by
      have h:=dist_triangle x (0:Euclidean n) y
      rw [dist_comm 0 y] at h
      linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
    have h:=H.dist_le hx hy
    have e:((17/20:ℝ≥0):ℝ)=17/20:=by norm_num
    have e':((4/5:ℝ≥0):ℝ)=4/5:=by norm_num
    rw [e] at h
    rw [e']
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd (by norm_num)) C.coe_nonneg)

theorem fixedSpin_horizon_physical_axial_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤1∧∃K:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
      PhysicalAxialC1Data (horizonTranslatedDensity S right d∘euclideanPlane)
        (horizonTranslatedVLog S right d r∘euclideanPlane) (r/32) K:=by
  obtain ⟨margin,hm,hmc,R0,hR0,hRm,hR1,Cq,L,Hq⟩:=
    fixedSpin_horizon_physical_density_C1_p96_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  let δa:=min margin (Real.pi/8)
  have hδa:0<δa:=lt_min hm (by positivity)
  have hδaπ:δa<Real.pi/2:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨Mv,hMv,Hv⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδa hδaπ
  obtain ⟨Ms,hMs,Hs⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Mt,hMt,Ht⟩:=fixedSpin_global_twistEnergy_sine_bound (A:=A) hΛ hJ hδ hδπ
  let Pcap:=2*Λ*Real.exp (2*Ms)
  have hPcap:0≤Pcap:=by dsimp [Pcap];positivity
  let r:=min (R0/32) (min (margin/4) (ε/4))
  have hr:0<r:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr0:r≤R0/32:=min_le_left _ _
  have hrm:r≤margin/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hre:r≤ε/4:=(min_le_right _ _).trans (min_le_right _ _)
  have hr1:r≤1:=by linarith
  obtain ⟨C,HC⟩:=axialProduct_noNormal_holder_twenty (n:=3) (by norm_num) (by norm_num)
    hr hMv L.coe_nonneg hPcap hMt
  refine ⟨margin,hm,hmc,r,hr,by linarith,hr1,C+L,?_⟩
  intro S T hS hT hAl hAr right d hd hd'
  let q:=horizonTranslatedDensity S right d
  let v:=horizonTranslatedVLog S right d r
  let Aorb:=horizonTranslatedOrbit S right d
  let Q:=fun z:E₃=>2*S.Λ*Real.exp (2*S.a (Aorb (radialPoint z)))
  let Tw:=fun z:E₃=>twistEnergy S T (Aorb (radialPoint z))
  have hw:ε≤S.μ*Real.pi:=Hε S hS ((T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT)
  have h2d:2*r<d:=by linarith
  have h2d':d+2*r<Real.pi:=by linarith
  have qs:=horizonTranslatedDensity_smooth S right d
  have qe:∀x y,q (-x,y)=q (x,y):=fun x y=>horizonDensityProfile_even S right x (d+y)
  have vs:=horizonTranslatedVLog_smooth S right hr h2d h2d'
  have ve:=horizonTranslatedVLog_even S right d r
  let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
  let c:=microscopicEuclidean (0,d)
  have ps:ContDiff ℝ ∞ p:=(horizonDensityProfile_smooth S right).comp euclideanPlane.contDiff
  obtain ⟨_,_,hp,_,Hp⟩:=Hq S T hS hT hAl hAr right d hd hd'
  obtain ⟨hlog,hHolder⟩:=physicalDensity_log_derivative_data ps hp (euclideanNewtonHarnackConstant_pos 2) Hp
  have he:(q∘euclideanPlane)=(fun z:E₂=>p (z+c)):=by
    funext z
    simp [q,horizonTranslatedDensity,p,c,euclideanPlane_apply,PiLp.add_apply]
    congr 2
    · change z 0=z 0+0;ring
    · change d+z 1=z 1+d;ring
  obtain ⟨hq2',hQ2'⟩:=physicalDensity_log_derivative_recenter hr0 hlog hHolder
  have hq2:∀z∈closedBall (0:E₂) r,0<(q∘euclideanPlane) z∧
      ‖fderiv ℝ (fun x=>Real.log ((q∘euclideanPlane) x)) z‖≤L:=by
    rw [he]
    exact hq2'
  have hQ2:HolderOnWith L (15/16:ℝ≥0) (fderiv ℝ (fun x=>Real.log ((q∘euclideanPlane) x)))
      (closedBall 0 r):=by rw [he];exact hQ2'
  have hLift(z:E₃)(hz:z∈closedBall 0 r):microscopicEuclidean (radialPoint z)∈closedBall (0:E₂) r:=by
    rw [mem_closedBall_zero_iff,←radialSignedFlatProjection3_eq,radialSignedFlatProjection3_norm]
    exact mem_closedBall_zero_iff.mp hz
  have hGeom(z:E₃)(hz:z∈closedBall 0 r):
      (radialPoint z).1∈Icc 0 (S.μ*Real.pi) ∧
      (radialPoint z).2∈Icc (-r) r ∧
      Aorb (radialPoint z)∈Icc 0 Real.pi×ˢIcc δa (Real.pi-δa):=by
    have hN:=mem_closedBall_zero_iff.mp (hLift z hz)
    have hx:|(radialPoint z).1|≤r:=(show |(microscopicEuclidean (radialPoint z)) 0|≤_ from
      by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (microscopicEuclidean (radialPoint z)) (0:Fin 2)).trans hN
    have hy:|(radialPoint z).2|≤r:=(show |(microscopicEuclidean (radialPoint z)) 1|≤_ from
      by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (microscopicEuclidean (radialPoint z)) (1:Fin 2)).trans hN
    have hx0:0≤(radialPoint z).1:=norm_nonneg _
    have hx1:(radialPoint z).1≤S.μ*Real.pi:=by linarith [abs_le.mp hx]
    have hy':d+(radialPoint z).2∈Icc δa (Real.pi-δa):=by
      have hm':δa≤margin:=min_le_left _ _
      exact ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
    have hcl:=horizonOrbit_closed S right (p:=((radialPoint z).1,d+(radialPoint z).2))
      ⟨hx0,hx1⟩ ⟨hδa.le.trans hy'.1,by linarith [hy'.2]⟩
    exact ⟨⟨hx0,hx1⟩,abs_le.mp hy,hcl.1,hy'⟩
  have hVeq(z:E₃)(hz:z∈closedBall 0 r):lift3 v z=Real.log (S.V (Aorb (radialPoint z))):=by
    change horizonTranslatedVLog S right d r (radialPoint z)=_
    unfold horizonTranslatedVLog TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rw [horizonPositiveSine_eq hr (abs_le.mpr (hGeom z hz).2.1)]
    rfl
  have hV(z:E₃)(hz:z∈closedBall 0 r):|lift3 v z|≤Mv:=by
    have hB:=hGeom z hz
    have hcl:Aorb (radialPoint z)∈closedOrbitRect2:=⟨hB.2.2.1,
      hδa.le.trans hB.2.2.2.1,by linarith [hB.2.2.2.2]⟩
    have hpos:0<S.V (Aorb (radialPoint z)):=mul_pos
      (Real.sin_pos_of_pos_of_lt_pi (hδa.trans_le hB.2.2.2.1) (by linarith [hB.2.2.2.2]))
      (S.quotient_pos _ hcl).2
    have hb:=Hv S T hS hT hAl hAr _ hB.2.2
    rw [hVeq z hz,abs_le]
    exact ⟨hb.1,by linarith [Real.log_le_sub_one_of_pos hpos,hb.2]⟩
  have hQT(z:E₃)(hz:z∈ball 0 r):|Q z|≤Pcap∧|Tw z|≤Mt:=by
    have hb:=hGeom z (ball_subset_closedBall hz)
    have hc:Aorb (radialPoint z)∈closedOrbitRect2:=⟨hb.2.2.1,
      hδa.le.trans hb.2.2.2.1,by linarith [hb.2.2.2.2]⟩
    have hss:|S.a (Aorb (radialPoint z))|≤Ms:=Hs S T hS hT hAl hAr _ hc
    have ht:=Ht S T hS hT hAl hAr _ hc
    have hsi:(Real.sin (Aorb (radialPoint z)).2)^2≤1:=by nlinarith [Real.sin_le_one (Aorb (radialPoint z)).2,Real.neg_one_le_sin (Aorb (radialPoint z)).2]
    refine ⟨?_,?_⟩
    · dsimp [Q,Pcap]
      rw [hS,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hss).2])) (by positivity)
    · change |twistEnergy S T (Aorb (radialPoint z))|≤Mt
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsi hMt)
  have hqL(z:E₃)(hz:z∈ball 0 r):0<lift3 q z∧‖fderiv ℝ (lift3 q) z‖/lift3 q z≤L:=by
    have hb:=hq2 _ (hLift z (ball_subset_closedBall hz))
    simp only [Function.comp_apply,microscopicEuclidean_plane] at hb
    have hpos:0<q (radialPoint z):=hb.1
    refine ⟨hpos,?_⟩
    rw [lift3_fderiv_norm qs qe,radialSignedFlatProjection3_eq]
    change ‖fderiv ℝ (q∘euclideanPlane) (microscopicEuclidean (radialPoint z))‖/q (radialPoint z)≤_
    rw [←packed_logDensity_norm qs hpos]
    exact hq2 _ (hLift z (ball_subset_closedBall hz)) |>.2
  have hEq:=horizonPhysical_axialProduct_lift3 S T right hr h2d h2d'
  obtain ⟨hb,hHold⟩:=HC 0 (lift3 q) (lift3 v) Q Tw (lift3_smooth qs qe) (lift3_smooth vs ve)
    hqL hV hQT (fun z hz=>by
      have hg:=hGeom z (ball_subset_closedBall hz)
      exact hEq z hg.1.2 hg.2.1)
  have hExp:Real.toNNReal (1-((3:ℕ):ℝ)/20)=(17/20:ℝ≥0):=by ext;norm_num
  rw [hExp] at hHold
  have heV:lift3 v∘staticRegularSection3=v∘euclideanPlane:=by
    funext z
    change v (radialPoint (staticRegularSection3 z))=v (euclideanPlane z)
    rw [staticRegularSection3_radialPoint,euclideanPlane_apply]
    rcases le_total 0 (z 0) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h];exact ve _ _
  obtain ⟨hvb,hvh⟩:=physicalC1_section staticRegularSection3 staticRegularSection3_norm
    (lift3_smooth vs ve) hb (axial_holder_weaken (by linarith: r/32≤1/2) hHold)
  rw [heV] at hvb hvh
  exact physicalAxialC1Data_of_bounds (by linarith:r/32≤1/2)
    (qs.comp euclideanPlane.contDiff) (vs.comp euclideanPlane.contDiff)
    (fun z hz=>hq2 z (closedBall_subset_closedBall (by linarith) hz))
    (hQ2.mono (closedBall_subset_closedBall (by linarith))) hvb hvh

theorem fixedSpin_horizon_physical_axial_C1 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃r>0,r≤margin∧r≤1∧∃K:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
      PhysicalAxialC1Data (horizonTranslatedDensity S right d∘euclideanPlane)
        (horizonTranslatedVLog S right d r∘euclideanPlane) (r/32) K:=by
  obtain ⟨margin,hm,_,r,hr,hrm,hr1,K,H⟩:=
    fixedSpin_horizon_physical_axial_C1_with_margin_cap (A:=A) (Rcap:=1) hΛ hJ hδ hδπ (by norm_num)
  exact ⟨margin,hm,r,hr,hrm,hr1,K,H⟩


end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
