/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAxisAxialValueBound
import Mathlib.Tactic

/-! # Length-independent actual regular axial value bound

Choose the corner ball radius first, then the open-axis Harnack cap.
A single fixed angular width is covered by these actual chart balls,
including both longitudinal ends. Outside that width the previously
verified away-axis axial bound applies. All profile changes are literal.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_regularLogV_uniform_bound {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃K≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc 0 Real.pi,|regularLogV S p|≤K:=by
  obtain ⟨Rc,hRc,hRcδ,Kc,hKc,HC⟩:=fixedSpin_corner_physical_axial_value_bound (A:=A) hΛ hJ hδ hδπ
  obtain ⟨m,hm,hmcap,Ra,hRa,hRaδ,Ka,hKa,HA⟩:=fixedSpin_axis_physical_axial_value_bound
    (A:=A) hΛ hJ hδ hδπ (Rcap:=Rc/64) (by positivity)
  let d0:=min (Ra/4) (min (Rc/8) (min δ (1/4)))
  have hd0:0<d0:=by dsimp[d0];positivity
  have hd0a:d0≤Ra/4:=min_le_left _ _
  have hd0c:d0≤Rc/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hd0δ:d0≤δ:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd0π:d0<Real.pi/2:=hd0δ.trans_lt hδπ
  have hd0q:d0≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRatio:Continuous (fun x=>Real.log (cornerPositiveSineRatio x)):=
    (cornerPositiveSineRatio_smooth.log (fun x=>(cornerPositiveSineRatio_pos x).ne')).continuous
  obtain ⟨B,hB⟩:=isCompact_Icc (a:=(0:ℝ)) (b:=1/4) |>.exists_bound_of_continuousOn hRatio.continuousOn
  have hSin:ContinuousOn (fun y:ℝ=>Real.log (Real.sin y)) (Icc d0 (Real.pi-d0)):=by
    intro y hy
    have hp:0<Real.sin y:=Real.sin_pos_of_pos_of_lt_pi (hd0.trans_le hy.1) (by linarith [hy.2])
    exact ((Real.continuousAt_log hp.ne').comp Real.continuous_sin.continuousAt).continuousWithinAt
  obtain ⟨Bs,hBs⟩:=isCompact_Icc.exists_bound_of_continuousOn hSin
  obtain ⟨C,hC,Haway⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hd0 hd0π
  let K:=max (max Kc Ka+max B 0) (C+max Bs 0)
  have hK:0≤K:=by dsimp[K];positivity
  refine ⟨K,hK,?_⟩
  intro S T hS hT hAl hAr p hp
  let c:=S.μ*p.1
  have hc0:0≤c:=mul_nonneg S.μ_pos.le hp.1.1
  have hc1:c≤S.μ*Real.pi:=mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le
  have hnear(north:Bool)(d:ℝ)(hd:0≤d)(hds:d≤d0)
      (hdp:p.2=(if north then d else Real.pi-d)):
      |regularLogV S p|≤max Kc Ka+max B 0:=by
    have dQ:d≤1/4:=hds.trans hd0q
    have hRatioBound:|Real.log (cornerPositiveSineRatio d)|≤max B 0:=by
      have H:=hB d ⟨hd,dQ⟩
      exact (by simpa only [Real.norm_eq_abs] using H : |Real.log (cornerPositiveSineRatio d)|≤B).trans
        (le_max_left _ _)
    have hprod(north right:Bool)(x:ℝ)
        (he:cornerPhysicalOrbit S right north (x,d)=p):
        cornerPhysicalVLog S right north (x,d)=regularLogV S p+Real.log (cornerPositiveSineRatio d):=by
      rw [cornerPhysicalVLog,he,Real.log_mul (cornerPositiveSineRatio_pos _).ne' (vProfile_pos S _).ne']
      unfold regularLogV
      ring
    have hprodA(x:ℝ)(he:axisPhysicalOrbit S north x (d,0)=p):
        axisPhysicalVLog S north x (d,0)=regularLogV S p+Real.log (cornerPositiveSineRatio d):=by
      rw [axisPhysicalVLog,he,Real.log_mul (cornerPositiveSineRatio_pos _).ne' (vProfile_pos S _).ne']
      unfold regularLogV
      ring
    have hsum:|regularLogV S p+Real.log (cornerPositiveSineRatio d)|≤max Kc Ka:=by
      by_cases hleft:c<4*m
      · let z:=microscopicEuclidean (c,d)
        have hz: z∈physicalDensityQuarterWindow (Rc/2):=by
          refine ⟨?_,hc0,hd⟩
          rw [mem_closedBall,dist_zero_right]
          have H:=microscopicEuclidean_norm_le (c,d)
          change ‖z‖≤|c|+|d| at H
          rw [abs_of_nonneg hc0,abs_of_nonneg hd] at H
          exact H.trans (by linarith)
        have H0:=HC S T hS hT hAl hAr false north z hz
        change |cornerPhysicalVLog S false north (c,d)|≤Kc at H0
        have e:cornerPhysicalOrbit S false north (c,d)=p:=by
          rw [cornerPhysicalOrbit_coords]
          apply Prod.ext
          · change c/S.μ=p.1
            dsimp[c];field_simp [S.μ_pos.ne']
          · exact hdp.symm
        rw [hprod north false c e] at H0
        exact H0.trans (le_max_left _ _)
      by_cases hright:S.μ*Real.pi-c<4*m
      · let x:=S.μ*Real.pi-c
        have hx:0≤x:=sub_nonneg.mpr hc1
        let z:=microscopicEuclidean (x,d)
        have hz:z∈physicalDensityQuarterWindow (Rc/2):=by
          refine ⟨?_,hx,hd⟩
          rw [mem_closedBall,dist_zero_right]
          have H:=microscopicEuclidean_norm_le (x,d)
          change ‖z‖≤|x|+|d| at H
          rw [abs_of_nonneg hx,abs_of_nonneg hd] at H
          exact H.trans (by dsimp[x] at *;linarith)
        have H0:=HC S T hS hT hAl hAr true north z hz
        change |cornerPhysicalVLog S true north (x,d)|≤Kc at H0
        have e:cornerPhysicalOrbit S true north (x,d)=p:=by
          rw [cornerPhysicalOrbit_coords]
          apply Prod.ext
          · change Real.pi-x/S.μ=p.1
            dsimp[x,c];field_simp [S.μ_pos.ne'];ring
          · exact hdp.symm
        rw [hprod north true x e] at H0
        exact H0.trans (le_max_left _ _)
      · let z:=microscopicEuclidean (d,0)
        have hzero:microscopicEuclidean (0,0)=0:=by ext j;fin_cases j <;> rfl
        have hz:z∈physicalDensityHalfWindow 0 (Ra/2):=by
          refine ⟨?_,hd⟩
          rw [hzero,mem_closedBall,dist_zero_right]
          have H:=microscopicEuclidean_norm_le (d,0)
          change ‖z‖≤|d|+|0| at H
          rw [abs_of_nonneg hd,abs_zero,add_zero] at H
          exact H.trans (by linarith)
        have H0:=HA S T hS hT hAl hAr north c (le_of_not_gt hleft) (by linarith [le_of_not_gt hright]) z hz
        change |axisPhysicalVLog S north c (d,0)|≤Ka at H0
        have e:axisPhysicalOrbit S north c (d,0)=p:=by
          rw [axisPhysicalOrbit_coords]
          apply Prod.ext
          · change (c+0)/S.μ=p.1
            rw [add_zero];dsimp[c];field_simp [S.μ_pos.ne']
          · exact hdp.symm
        rw [hprodA c e] at H0
        exact H0.trans (le_max_right _ _)
    calc
      |regularLogV S p|=|(regularLogV S p+Real.log (cornerPositiveSineRatio d))-
          Real.log (cornerPositiveSineRatio d)|:=by congr 1;ring
      _≤|regularLogV S p+Real.log (cornerPositiveSineRatio d)|+
          |Real.log (cornerPositiveSineRatio d)|:=by simpa only [sub_zero,zero_sub,abs_neg] using
            (abs_sub_le (regularLogV S p+Real.log (cornerPositiveSineRatio d)) 0
              (Real.log (cornerPositiveSineRatio d)))
      _≤_:=add_le_add hsum hRatioBound
  by_cases hn:p.2≤d0
  · exact (hnear true p.2 hp.2.1 hn (by rfl)).trans (le_max_left _ _)
  by_cases hs:Real.pi-p.2≤d0
  · exact (hnear false (Real.pi-p.2) (by linarith [hp.2.2]) hs (by simp)).trans (le_max_left _ _)
  have ha:p.2∈Icc d0 (Real.pi-d0):=⟨le_of_not_ge hn,by linarith [lt_of_not_ge hs]⟩
  obtain ⟨hlog,hvbound⟩:=Haway S T hS hT hAl hAr p ⟨hp.1,ha⟩
  have hss:0<Real.sin p.2:=Real.sin_pos_of_pos_of_lt_pi (hd0.trans_le ha.1) (by linarith [ha.2])
  have hv:0<S.V p:=mul_pos hss (vProfile_pos S p)
  have hlogU:Real.log (S.V p)≤C:=by linarith [Real.log_le_sub_one_of_pos hv]
  have hlogAbs:|Real.log (S.V p)|≤C:=abs_le.mpr ⟨hlog,hlogU⟩
  have hsinAbs:|Real.log (Real.sin p.2)|≤max Bs 0:=
    (by simpa only [Real.norm_eq_abs] using hBs p.2 ha : |Real.log (Real.sin p.2)|≤Bs).trans (le_max_left _ _)
  have E:Real.log (S.V p)=Real.log (Real.sin p.2)+regularLogV S p:=by
    change Real.log (Real.sin p.2*S.v₀ p)=_
    rw [Real.log_mul hss.ne' (vProfile_pos S p).ne']
    rfl
  have E':regularLogV S p=Real.log (S.V p)-Real.log (Real.sin p.2):=by linarith
  have Hsub:|Real.log (S.V p)-Real.log (Real.sin p.2)|≤
      |Real.log (S.V p)|+|Real.log (Real.sin p.2)|:=by
    simpa only [sub_zero,zero_sub,abs_neg] using
      abs_sub_le (Real.log (S.V p)) 0 (Real.log (Real.sin p.2))
  rw [E']
  exact (Hsub.trans (add_le_add hlogAbs hsinAbs)).trans (le_max_right _ _)


/-- The actual sine comparison, including both axial boundary values. -/
theorem fixedSpin_axial_radius_sine_compare {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃K≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc 0 Real.pi,
      Real.exp (-K)*Real.sin p.2≤S.V p∧S.V p≤Real.exp K*Real.sin p.2:=by
  obtain ⟨K,hK,H⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  refine ⟨K,hK,?_⟩
  intro S T hS hT hAl hAr p hp
  have H0:=abs_le.mp (H S T hS hT hAl hAr p hp)
  have H1:=Real.exp_le_exp.mpr H0.1
  have H2:=Real.exp_le_exp.mpr H0.2
  have E:Real.exp (regularLogV S p)=S.v₀ p:=Real.exp_log (vProfile_pos S p)
  rw [E] at H1 H2
  have hs:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  change _≤Real.sin p.2*S.v₀ p∧Real.sin p.2*S.v₀ p≤_
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left H1 hs
  · rw [mul_comm (Real.exp K)]
    exact mul_le_mul_of_nonneg_left H2 hs


/-- The actual squared axial radius comparison in the original cell. -/
theorem fixedSpin_axial_square_sine_compare {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃C>0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc 0 Real.pi,
      C⁻¹*(Real.sin p.2)^2≤(S.V p)^2∧(S.V p)^2≤C*(Real.sin p.2)^2:=by
  obtain ⟨K,hK,H⟩:=fixedSpin_axial_radius_sine_compare (A:=A) hΛ hJ hδ hδπ
  refine ⟨(Real.exp K)^2,by positivity,?_⟩
  intro S T hS hT hAl hAr p hp
  have hs:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  obtain ⟨hlo,hhi⟩:=H S T hS hT hAl hAr p hp
  have H0:=pow_le_pow_left₀ (mul_nonneg (Real.exp_nonneg _) hs) hlo 2
  have H1:=pow_le_pow_left₀ ((mul_nonneg (Real.exp_nonneg _) hs).trans hlo) hhi 2
  rw [mul_pow,Real.exp_neg,inv_pow] at H0
  rw [mul_pow] at H1
  exact ⟨H0,H1⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
