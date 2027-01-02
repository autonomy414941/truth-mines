/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayRegularTwistC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualInteriorAxialHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalFlatFInputs
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAwayPhysicalTwistC1Holder
import Mathlib.Tactic

/-! Discharge the away-axis H3 inputs from the actual cap-aware H2
estimates. The horizon chart is radial-normal first. On the ordinary
interior chart the actual H2 angular-normal first convention is
preserved using the literal permutation isometry. Different smooth
sine cutoffs agree with the physical logarithm on their common
admitted interval, and their derivatives agree also on its closed
smaller ball by continuity. All radii and constants precede fields. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped NNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem physicalAxialC1Data_shrink {q v:E₂→ℝ}{r s:ℝ}{K:ℝ≥0}
    (h:s≤r)(H:PhysicalAxialC1Data q v r K):PhysicalAxialC1Data q v s K:=by
  have hm:closedBall (0:E₂) s⊆closedBall 0 r:=closedBall_subset_closedBall h
  exact ⟨fun z hz=>H.q_pos z (hm hz),
    fun z hz=>H.v_value_gradient z (hm hz),H.v_derivative_holder.mono hm,
    fun z hz=>H.log_gradient z (hm hz),H.log_derivative_holder.mono hm,
    fun z hz=>H.ell_gradient z (hm hz),H.ell_derivative_holder.mono hm⟩

private theorem smooth_fderiv_eqOn_closedBall {f g:E₂→ℝ}{r:ℝ}
    (hr:0<r)(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)
    (h:EqOn f g (closedBall 0 r)):
    EqOn (fderiv ℝ f) (fderiv ℝ g) (closedBall 0 r):=by
  have H:EqOn (fderiv ℝ f) (fderiv ℝ g) (ball 0 r):=by
    intro z hz
    have e:f=ᶠ[𝓝 z]g:=by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact h (ball_subset_closedBall hy)
    exact e.fderiv_eq
  have E:=H.closure (hf.continuous_fderiv (by simp)) (hg.continuous_fderiv (by simp))
  rwa [closure_ball _ hr.ne'] at E

private theorem unitHorizonChart_eq (S:Space)(right:Bool)(d:ℝ):
    unitPhysicalChart S true false right false 0 d=horizonTranslatedOrbit S right d:=by
  funext x;rw [unitPhysicalChart_coords];rfl

private theorem horizonLog_cutoff_eqOn (S:Space)(right:Bool)(d:ℝ){r s:ℝ}
    (hr:0<r)(hs:0<s)(hsr:s≤r):
    EqOn (unitPhysicalAngularLog S true right 0 d s∘euclideanPlane)
      (horizonTranslatedVLog S right d r∘euclideanPlane) (closedBall 0 s):=by
  intro z hz
  have h:=coordinate_abs_le_radius hz 1
  simp only [unitPhysicalAngularLog,horizonTranslatedVLog,Function.comp_apply]
  rw [unitHorizonChart_eq]
  change Real.log (horizonPositiveSine d s (z 1)*_)=Real.log (horizonPositiveSine d r (z 1)*_)
  rw [horizonPositiveSine_eq hs h,horizonPositiveSine_eq hr (h.trans hsr)]

/-- Actual regular horizon data, with adjustable margin and the
same raw/regular twist and H2 axial fields. The chosen smooth H2
logarithm has radius r, whereas the common final estimates use
the strictly smaller s/32. -/
theorem fixedSpin_horizon_physical_twist_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤1∧∃s>0,s≤r/32∧
      ∃K C D:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
        S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀(right:Bool)(d:ℝ),4*margin≤d→d+4*margin≤Real.pi→
        let q:=horizonTranslatedDensity S right d∘euclideanPlane
        let v:=horizonTranslatedVLog S right d r∘euclideanPlane
        let Y:=T.Y∘horizonTranslatedOrbit S right d
        let F:=(nativeRegularFields S T).W∘horizonTranslatedOrbit S right d∘euclideanPlane
        PhysicalAxialC1Data q v (s/32) K∧
        AwayTwistC1Data (lift3 Y) (s/32) C∧
        AwayTwistC1Data (Y∘euclideanPlane) (s/32) C∧AwayTwistC1Data F (s/32) D:=by
  obtain ⟨margin,hm,hmc,r,hr,hrm,hr1,K,HA⟩:=
    fixedSpin_horizon_physical_axial_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  let δH:=min margin (Real.pi/8)
  have hδH:0<δH:=lt_min hm (by positivity)
  have hδHπ:δH<Real.pi/2:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let s:=min (r/64) (min (ε/4) (δH/4))
  have hs:0<s:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hsr:s≤r/64:=min_le_left _ _
  have hsε:s≤ε/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hsδ:s≤δH/4:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,HC⟩:=horizonPhysical_rawTwist_C1_of_log_gradient_bounds (J:=J) hs K.coe_nonneg
  obtain ⟨D,HD⟩:=awayPhysical_regularTwist_C1_of_raw (J:=J) hδH hδHπ
    (r:=s/32) (by positivity) (by linarith) C
  refine ⟨margin,hm,hmc,r,hr,hrm,hr1,s,hs,by linarith,K,C,D,?_⟩
  intro S T hS hT hAl hAr right d hd hd' q v Y F
  have ha:=HA S T hS hT hAl hAr right d hd hd'
  have hwidth:=Hε S hS ((T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT)
  have hsm:s<S.μ*Real.pi:=by linarith
  have h2s:2*s<d:=by linarith
  have h2s':d+2*s<Real.pi:=by linarith
  have h2r:2*r<d:=by linarith
  have h2r':d+2*r<Real.pi:=by linarith
  have hq:unitPhysicalQ S true false right false 0 d∘euclideanPlane=q:=by
    funext z
    exact unitPhysicalQ_horizon S right false 0 d (euclideanPlane z)
  have hV:=smooth_fderiv_eqOn_closedBall hs
    ((unitPhysicalAngularLog_smooth S true right 0 hs h2s h2s').comp euclideanPlane.contDiff)
    ((horizonTranslatedVLog_smooth S right hr h2r h2r').comp euclideanPlane.contDiff)
    (horizonLog_cutoff_eqOn S right d hr hs (by linarith))
  have hgrad:∀z∈closedBall (0:E₂) s,
      ‖fderiv ℝ (fun x=>Real.log (unitPhysicalQ S true false right false 0 d (euclideanPlane x))) z‖≤K∧
      ‖fderiv ℝ (unitPhysicalAngularLog S true right 0 d s∘euclideanPlane) z‖≤K:=by
    intro z hz
    have hz':z∈closedBall (0:E₂) (r/32):=closedBall_subset_closedBall (by linarith) hz
    change ‖fderiv ℝ (fun x=>Real.log ((unitPhysicalQ S true false right false 0 d∘euclideanPlane) x)) z‖≤K∧_
    rw [hq,hV hz]
    exact ⟨ha.log_gradient z hz',(ha.v_value_gradient z hz').2⟩
  obtain ⟨HY3,HY2⟩:=HC S T hT right d hsm h2s h2s' hgrad
  rw [unitHorizonChart_eq] at HY3 HY2
  have hdH:d∈Icc δH (Real.pi-δH):=by
    have h:=min_le_left margin (Real.pi/8)
    exact ⟨by linarith,by linarith⟩
  have HW:=HD S T hT true right 0 d hdH (by
    rw [unitHorizonChart_eq]
    exact HY2)
  rw [unitHorizonChart_eq] at HW
  exact ⟨physicalAxialC1Data_shrink (by linarith) ha,HY3,HY2,HW⟩

private theorem unitInteriorChart_swap (S:Space)(c:E₂):
    unitPhysicalChart S false false false false (c 1) (c 0)∘euclideanPlane=
      interiorAxialChart S c∘axisNormalSwapIso:=by
  funext z
  change unitPhysicalChart S false false false false (c 1) (c 0) (euclideanPlane z)=
    nativeOpenAxisNormalChart S true 0 (axisNormalSwapIso z+c)
  rw [unitPhysicalChart_coords,nativeOpenAxisNormalChart_coords]
  simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,PiLp.add_apply]
  change ((c 1+z 0)/S.μ,c 0+z 1)=(((axisNormalSwapIso z) 1+c 1)/S.μ,(axisNormalSwapIso z) 0+c 0)
  change ((c 1+z 0)/S.μ,c 0+z 1)=((z 0+c 1)/S.μ,z 1+c 0)
  rw [add_comm (c 1),add_comm (c 0)]

private theorem unitInteriorDensity_swap (S:Space)(c:E₂):
    unitPhysicalQ S false false false false (c 1) (c 0)∘euclideanPlane=
      interiorAxialDensity S c∘axisNormalSwapIso:=by
  funext z
  change S.U (unitPhysicalChart S false false false false (c 1) (c 0) (euclideanPlane z))*
    S.V (unitPhysicalChart S false false false false (c 1) (c 0) (euclideanPlane z))=
    S.U (interiorAxialChart S c (axisNormalSwapIso z))*S.V (interiorAxialChart S c (axisNormalSwapIso z))
  rw [show unitPhysicalChart S false false false false (c 1) (c 0) (euclideanPlane z)=
    interiorAxialChart S c (axisNormalSwapIso z) from congrFun (unitInteriorChart_swap S c) z]

private theorem interiorLog_cutoff_eqOn (S:Space)(c:E₂){r s:ℝ}
    (hr:0<r)(hs:0<s)(hsr:s≤r):
    EqOn (unitPhysicalAngularLog S false false (c 1) (c 0) s∘euclideanPlane)
      (interiorAxialVLog S c r∘axisNormalSwapIso) (closedBall 0 s):=by
  intro z hz
  have h:=coordinate_abs_le_radius hz 1
  simp only [unitPhysicalAngularLog,interiorAxialVLog,Function.comp_apply]
  have he:unitPhysicalChart S false false false false (c 1) (c 0) (euclideanPlane z)=
    interiorAxialChart S c (axisNormalSwapIso z):=congrFun (unitInteriorChart_swap S c) z
  rw [he]
  change Real.log (horizonPositiveSine (c 0) s (z 1)*_)=Real.log (horizonPositiveSine (c 0) r (z 1)*_)
  rw [horizonPositiveSine_eq hs h,horizonPositiveSine_eq hr (h.trans hsr)]

private theorem awayTwist_swap_data {u:E₂→ℝ}{r:ℝ}{C:ℝ≥0}(hu:ContDiff ℝ ∞ u)
    (H:AwayTwistC1Data u r C):AwayTwistC1Data (u∘axisNormalSwapIso) r C:=by
  have H0:=physicalC1_section axisNormalSwapIso.toLinearIsometry.toContinuousLinearMap
    axisNormalSwapIso.norm_map hu H.value_gradient H.derivative_holder
  exact ⟨H0.1,H0.2⟩

/-- Actual ordinary interior data in the original normal-first
H2 coordinates, not in the permuted chart used for the PDE. -/
theorem fixedSpin_interior_physical_twist_C1_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃r>0,r≤margin∧r≤δ/8∧r≤1∧∃s>0,s≤r/32∧
      ∃K C D:ℝ≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
        S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
        let Aorb:=interiorAxialChart S c
        PhysicalAxialC1Data (interiorAxialDensity S c) (interiorAxialVLog S c r) (s/32) K∧
        AwayTwistC1Data (T.Y∘Aorb) (s/32) C∧
        AwayTwistC1Data ((nativeRegularFields S T).W∘Aorb) (s/32) D:=by
  obtain ⟨margin,hm,hmc,r,hr,hrm,hrδ,hr1,K,HA⟩:=
    fixedSpin_interior_physical_axial_C1_with_margin_cap (A:=A) hΛ hJ hδ hδπ hcap
  let s:=r/64
  have hs:0<s:=by dsimp[s];positivity
  have hsr:s≤r/32:=by dsimp[s];linarith
  obtain ⟨C,HC⟩:=interiorPhysical_rawTwist_C1_of_log_gradient_bounds (J:=J) hs K.coe_nonneg
  obtain ⟨D,HD⟩:=awayPhysical_regularTwist_C1_of_raw (J:=J) hδ hδπ (r:=s/32)
    (by positivity) (by dsimp[s];linarith) C
  refine ⟨margin,hm,hmc,r,hr,hrm,hrδ,hr1,s,hs,hsr,K,C,D,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 Aorb
  have ha:=HA S T hS hT hAl hAr c hc hc1 hc2
  have h2s:2*s<c 0:=by dsimp[s];linarith [hc.1]
  have h2s':c 0+2*s<Real.pi:=by dsimp[s];linarith [hc.2]
  have h2r:2*r<c 0:=by linarith [hc.1]
  have h2r':c 0+2*r<Real.pi:=by linarith [hc.2]
  let q:=interiorAxialDensity S c
  let v:=interiorAxialVLog S c r
  have qs:ContDiff ℝ ∞ q:=(nativeOpenAxisNormalDensity_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have vs:=interiorAxialVLog_smooth S c hr h2r h2r'
  have hV:=smooth_fderiv_eqOn_closedBall hs
    ((unitPhysicalAngularLog_smooth S false false (c 1) hs h2s h2s').comp euclideanPlane.contDiff)
    (vs.comp axisNormalSwapIso.toLinearIsometry.contDiff)
    (interiorLog_cutoff_eqOn S c hr hs (by dsimp[s];linarith))
  have hgrad:∀z∈closedBall (0:E₂) s,
      ‖fderiv ℝ (fun x=>Real.log ((unitPhysicalQ S false false false false (c 1) (c 0)∘euclideanPlane) x)) z‖≤K∧
      ‖fderiv ℝ (unitPhysicalAngularLog S false false (c 1) (c 0) s∘euclideanPlane) z‖≤K:=by
    intro z hz
    have hz':axisNormalSwapIso z∈closedBall (0:E₂) (r/32):=
      closedBall_subset_closedBall hsr (axisNormalSwapIso_mem_closedBall hz)
    have hq:0<q (axisNormalSwapIso z):=ha.q_pos _ hz'
    rw [unitInteriorDensity_swap,hV hz]
    change ‖fderiv ℝ ((fun x=>Real.log (q x))∘axisNormalSwapIso) z‖≤K∧
      ‖fderiv ℝ (v∘axisNormalSwapIso) z‖≤K
    rw [axisNormalSwapIso_fderiv_norm (((qs.differentiable (by simp) _).hasFDerivAt.log hq.ne').differentiableAt),
      axisNormalSwapIso_fderiv_norm (vs.differentiable (by simp) _)]
    exact ⟨ha.log_gradient _ hz',(ha.v_value_gradient _ hz').2⟩
  obtain ⟨_,HY⟩:=HC S T hT (c 1) (c 0) (by dsimp[s];linarith) (by dsimp[s];linarith) h2s h2s' hgrad
  have HW:=HD S T hT false false (c 1) (c 0) hc HY
  rw [show T.Y∘unitPhysicalChart S false false false false (c 1) (c 0)∘euclideanPlane=
    (T.Y∘interiorAxialChart S c)∘axisNormalSwapIso by
      funext z
      exact congrArg T.Y (congrFun (unitInteriorChart_swap S c) z)] at HY
  rw [show (nativeRegularFields S T).W∘(unitPhysicalChart S false false false false (c 1) (c 0)∘euclideanPlane)=
    ((nativeRegularFields S T).W∘interiorAxialChart S c)∘axisNormalSwapIso by
      funext z
      exact congrArg (nativeRegularFields S T).W (congrFun (unitInteriorChart_swap S c) z)] at HW
  have hA:ContDiff ℝ ∞ (interiorAxialChart S c):=
    (nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
  have hU:ContDiff ℝ ∞ ((T.Y∘interiorAxialChart S c)∘axisNormalSwapIso):=
    (T.smooth.comp hA).comp axisNormalSwapIso.toLinearIsometry.contDiff
  have hF:ContDiff ℝ ∞ (((nativeRegularFields S T).W∘interiorAxialChart S c)∘axisNormalSwapIso):=
    ((nativeRegularFields S T).W_smooth.comp hA).comp axisNormalSwapIso.toLinearIsometry.contDiff
  have e {f:E₂→ℝ}:(f∘axisNormalSwapIso)∘axisNormalSwapIso=f:=by
    funext z;change f (axisNormalSwapIso (axisNormalSwapIso z))=f z
    congr 1;ext i;fin_cases i <;> rfl
  have H1:=awayTwist_swap_data hU HY
  have H2:=awayTwist_swap_data hF HW
  rw [e] at H1 H2
  exact ⟨physicalAxialC1Data_shrink (by linarith) ha,H1,H2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
