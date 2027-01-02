/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSignedSourceSup
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositivePotentialMean
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskVanishingGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! # Local positive-density bounds from ordinary moments

For the actual equation Δ u = −Q u with u positive and Q nonnegative,
fourth-power source integrability follows from eighth moments.
The existing signed disk sup and Poisson gradient estimates give
upper value and derivative bounds. The lower bound follows directly
from superharmonic averaging and Jensen applied to the logarithm;
it requires only an absolute logarithm moment, not a prior Harnack
conclusion.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem positive_density_jensen_lower {u : Plane→ℝ} {R M : ℝ}
    (hR:0<R)(_hM:0≤M)
    (hu:ContDiffOn ℝ ∞ u (ball 0 (4*R)))
    (hpos:∀z∈ball 0 (4*R),0<u z)
    (hneg:∀z∈ball 0 (4*R),Δ u z≤0)
    (hlog:(∫z in ball (0:Plane) R,|Real.log (u z)|)≤M)
    {x:Plane}(hx:x∈closedBall 0 (R/4)):
    Real.exp (-M/(Real.pi*(R/4)^2))≤u x:=by
  let r:=R/4
  let A:=ball x r
  let ν:Measure Plane:=volume.restrict A
  have hr:0<r:=by dsimp [r];positivity
  have hdist:dist x 0≤r:=mem_closedBall.mp hx
  have hsub:A⊆ball 0 R:=by
    intro y hy
    have h:=mem_ball.mp hy
    apply mem_ball.mpr
    linarith [dist_triangle y x 0,show r=R/4 from rfl]
  have hlarge:ball x (2*r)⊆ball 0 (4*R):=by
    intro y hy
    have h:=mem_ball.mp hy
    apply mem_ball.mpr
    linarith [dist_triangle y x 0,show r=R/4 from rfl]
  have hsub4:closedBall (0:Plane) R⊆ball 0 (4*R):=closedBall_subset_ball (by linarith)
  have hc:ContinuousOn u (closedBall (0:Plane) R):=hu.continuousOn.mono hsub4
  have hlogc:ContinuousOn (fun z=>Real.log (u z)) (closedBall (0:Plane) R):=
    hc.log (fun z hz=>(hpos z (hsub4 hz)).ne')
  have hli:IntegrableOn (fun z=>Real.log (u z)) (ball (0:Plane) R):=
    (hlogc.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hla:IntegrableOn (fun z=>|Real.log (u z)|) (ball (0:Plane) R):=hli.abs
  have hui:IntegrableOn u A:=
    (hc.integrableOn_compact (isCompact_closedBall 0 R)).mono_set (hsub.trans ball_subset_closedBall)
  have hliA:IntegrableOn (fun z=>Real.log (u z)) A:=hli.mono_set hsub
  have hlaA:IntegrableOn (fun z=>|Real.log (u z)|) A:=hla.mono_set hsub
  have heq:∀z∈A,Real.exp (Real.log (u z))=u z:=fun z hz=>
    Real.exp_log (hpos z ((ball_subset_ball (by linarith : R≤4*R)) (hsub hz)))
  have hei:IntegrableOn (fun z=>Real.exp (Real.log (u z))) A:=
    hui.congr_fun (fun z hz=>(heq z hz).symm) measurableSet_ball
  have hV:volume.real A=Real.pi*r^2:=plane_ball_real_volume x hr.le
  have hVp:0<volume.real A:=by rw [hV];positivity
  let _ : IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvol:ν.real univ=volume.real A:=by rw [show ν=volume.restrict A by rfl,measureReal_restrict_apply_univ]
  have hν:ν≠0:=by
    intro hh
    have h0:ν.real univ=0:=by simp [hh]
    linarith only [hvol,hVp,h0]
  let _ : NeZero ν:=⟨hν⟩
  have hJ:=convexOn_exp.map_average_le (μ:=ν) (f:=fun z=>Real.log (u z))
    Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _=>mem_univ _) hliA hei
  rw [average_eq,average_eq,smul_eq_mul,smul_eq_mul,hvol] at hJ
  change Real.exp ((volume.real A)⁻¹*∫z in A,Real.log (u z))≤
    (volume.real A)⁻¹*∫z in A,Real.exp (Real.log (u z)) at hJ
  rw [setIntegral_congr_fun measurableSet_ball heq] at hJ
  have hmass:(∫z in A,|Real.log (u z)|)≤M:=
    (setIntegral_mono_set hla (Eventually.of_forall fun _=>abs_nonneg _) hsub.eventuallySubset).trans hlog
  have habs:=abs_integral_le_integral_abs (f:=fun z=>Real.log (u z)) (μ:=ν)
  have hlower:-M≤∫z in A,Real.log (u z):=by
    change |∫z in A,Real.log (u z)|≤∫z in A,|Real.log (u z)| at habs
    exact (abs_le.mp (habs.trans hmass)).1
  have hmean:=superharmonic_disk_mean_le_center hr (show r<2*r by linarith)
    (hu.mono hlarge) (fun z hz=>hneg z ((ball_subset_ball (by linarith : r≤2*r)) hz |> hlarge))
  change (∫z in A,u z)≤surfaceMass/2*r^2*u x at hmean
  have hcoeff:surfaceMass/2*r^2=volume.real A:=by rw [surfaceMass_eq_two_pi,hV];ring
  rw [hcoeff] at hmean
  have htop:(volume.real A)⁻¹*(∫z in A,u z)≤u x:=by
    have H:=mul_le_mul_of_nonneg_left hmean (inv_nonneg.mpr hVp.le)
    simpa [←mul_assoc,inv_mul_cancel₀ hVp.ne'] using H
  calc
    Real.exp (-M/(Real.pi*(R/4)^2))=Real.exp ((volume.real A)⁻¹*(-M)):=by rw [hV];congr 1;unfold r;ring
    _≤_:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hVp.le))
    _≤_:=hJ
    _≤_:=htop

private theorem abs_pos_le_one_add_pow_eight {a:ℝ}(ha:0<a):|a|≤1+a^8:=by
  rw [abs_of_pos ha]
  by_cases h:a≤1
  · linarith [pow_nonneg ha.le 8]
  · have H:1≤a^7:=one_le_pow₀ (by linarith)
    have H':a≤a^8:=by
      calc
        a=a*1:=by ring
        _≤a*a^7:=mul_le_mul_of_nonneg_left H ha.le
        _=a^8:=by ring
    linarith

/-- Uniform positive lower, upper value and first derivative estimates
for the actual density equation, before any individual solution is
chosen. The only moments are the stated local ordinary integrals. -/
theorem positive_density_local_value_gradient_bounds {R M N:ℝ}
    (hR:0<R)(hM:0≤M)(hN:0≤N):
    ∃m>0,∃C≥0,∀u Q:Plane→ℝ,
      ContDiffOn ℝ ∞ u (ball 0 (4*R))→ContDiffOn ℝ ∞ Q (ball 0 (4*R))→
      (∀z∈ball 0 (4*R),0<u z∧0≤Q z∧Δ u z= -Q z*u z)→
      (∫z in ball (0:Plane) R,|Real.log (u z)|)≤M→
      (∫z in ball (0:Plane) R,u z^8)≤N→
      (∫z in ball (0:Plane) R,Q z^8)≤N→
      ∀z∈closedBall (0:Plane) (R/4),m≤u z∧u z≤C∧‖fderiv ℝ u z‖≤C:=by
  let r:=R/4
  let m:=Real.exp (-M/(Real.pi*r^2))
  let A:=ball (0:Plane) R
  let M0:=volume.real A+N
  obtain ⟨C0,hC0,H0⟩:=disk_signed_source_local_sup (R:=R/2) (p:=4) (M:=M0) (N:=N)
    (by positivity) (by norm_num) (by dsimp [M0];positivity) hN
  let C1:=2*((surfaceMass*C0/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*N^(1/4:ℝ))/(surfaceMass/2))
  refine ⟨m,Real.exp_pos _,max C0 C1,hC0.trans (le_max_left _ _),?_⟩
  intro u Q hu hQ hP hlog hu8 hQ8
  have hsub:closedBall (0:Plane) R⊆ball 0 (4*R):=closedBall_subset_ball (by linarith)
  have huc:ContinuousOn u (closedBall (0:Plane) R):=hu.continuousOn.mono hsub
  have hQc:ContinuousOn Q (closedBall (0:Plane) R):=hQ.continuousOn.mono hsub
  have hui:IntegrableOn (fun z=>|u z|) A:=
    (huc.abs.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hu8i:IntegrableOn (fun z=>u z^8) A:=
    ((huc.pow 8).integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hQ8i:IntegrableOn (fun z=>Q z^8) A:=
    ((hQc.pow 8).integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hconst:IntegrableOn (fun _:Plane=>(1:ℝ)) A:=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) R)).mono_set ball_subset_closedBall
  have huM:(∫z in A,|u z|)≤M0:=by
    refine (setIntegral_mono_on hui (hconst.add hu8i) measurableSet_ball (fun z hz=>?_)).trans ?_
    · exact abs_pos_le_one_add_pow_eight (hP z (hsub (ball_subset_closedBall hz))).1
    · change (∫z in A,1+u z^8)≤M0
      rw [integral_add hconst hu8i,integral_const,smul_eq_mul,mul_one]
      simpa [M0,measureReal_def] using add_le_add (le_refl (volume.real A)) hu8
  have hfeq:∀z∈A,|Δ u z|^(4:ℝ)=(Q z*u z)^4:=by
    intro z hz
    obtain ⟨hp0,hQ0,hEq⟩:=hP z (hsub (ball_subset_closedBall hz))
    rw [hEq,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg hQ0 hp0.le),
      show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  have hfi:IntegrableOn (fun z=>|Δ u z|^(4:ℝ)) A:=
    (((hQc.mul huc).pow 4).integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall |>.congr_fun
      (fun z hz=>(hfeq z hz).symm) measurableSet_ball
  have hfN:(∫z in A,|Δ u z|^(4:ℝ))≤N:=by
    have hsum:IntegrableOn (fun z=>(1/2:ℝ)*(u z^8+Q z^8)) A:=(hu8i.add hQ8i).const_mul _
    calc
      _≤∫z in A,(1/2:ℝ)*(u z^8+Q z^8):=by
        refine setIntegral_mono_on hfi hsum measurableSet_ball (fun z hz=>?_ )
        rw [hfeq z hz]
        nlinarith [sq_nonneg (u z^4-Q z^4)]
      _≤N:=by
        rw [integral_const_mul,integral_add hu8i hQ8i]
        linarith [hu8,hQ8]
  have huS:ContDiffOn ℝ ∞ u (ball 0 (3*(R/2))):=hu.mono (ball_subset_ball (by linarith))
  have E:2*(R/2)=R:=by ring
  have hCbound:∀z∈closedBall (0:Plane) (R/2),|u z|≤C0:=by
    apply H0 0 u huS
    · rw [E];exact hui
    · rw [E];exact huM
    · rw [E];exact hfi
    · rw [E];exact hfN
  intro x hx
  have hr:0<r:=by dsimp [r];positivity
  have hdist:dist x 0≤r:=mem_closedBall.mp hx
  have hbs:ball x r⊆A:=by
    intro y hy
    apply mem_ball.mpr
    linarith [mem_ball.mp hy,dist_triangle y x 0,show r=R/4 from rfl]
  have hbs2:ball x (2*r)⊆ball 0 (4*R):=by
    intro y hy
    apply mem_ball.mpr
    linarith [mem_ball.mp hy,dist_triangle y x 0,show r=R/4 from rfl]
  have hcsub:closedBall x r⊆closedBall (0:Plane) (R/2):=by
    intro y hy
    apply mem_closedBall.mpr
    linarith [mem_closedBall.mp hy,dist_triangle y x 0,show r=R/4 from rfl]
  have hF:diskFourthNorm (Δ u) x r≤N^(1/4:ℝ):=by
    unfold diskFourthNorm
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _))
      ((setIntegral_mono_set hfi (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _) hbs.eventuallySubset).trans hfN)
      (by norm_num)
  have hg:=signed_poisson_fderiv_bound hr (show r<2*r by linarith)
    (hu.mono hbs2) (fun y hy=>hCbound y (hcsub hy))
  have hgC:‖fderiv ℝ u x‖≤C1:=by
    refine hg.trans ?_
    unfold C1
    have hsm:=surfaceMass_pos
    gcongr
  have hp:∀z∈ball (0:Plane) (4*R),0<u z:=fun z hz=>(hP z hz).1
  have hn:∀z∈ball (0:Plane) (4*R),Δ u z≤0:=by
    intro z hz
    rw [(hP z hz).2.2]
    nlinarith [(hP z hz).1,(hP z hz).2.1,mul_nonneg (hP z hz).2.1 (hP z hz).1.le]
  have hl: m≤u x:=positive_density_jensen_lower hR hM hu hp hn hlog hx
  have huC:u x≤C0:=(le_abs_self _).trans (hCbound x (closedBall_subset_closedBall (by linarith) hx))
  exact ⟨hl,huC.trans (le_max_left _ _),hgC.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
