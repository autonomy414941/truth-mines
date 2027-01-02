/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalAxialC1Data
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularCoupledSourceAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorocycleMaximum
import all TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
import Mathlib.Tactic

/-! The nonsingular twist equation on positive angular charts (H and I
in the unit-window estimates). The true horizon lift, including its
radial axis, and the constant-coordinate interior lift both obey the
ordinary bounded drift estimate. The signed meridian is an exact
section. The lower-field gradient bounds are explicit inputs. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped ENNReal NNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

structure AwayTwistC1Data {n:ℕ}(u:Euclidean n→ℝ)(r:ℝ)(C:ℝ≥0):Prop where
  value_gradient:∀z∈closedBall 0 r,|u z|≤C∧‖fderiv ℝ u z‖≤C
  derivative_holder:HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall 0 r)

private theorem awayTwist_C1_of_drift {R M W:ℝ}(hR:0<R)(hM:0≤M)(hW:0≤W):
    ∃C:ℝ≥0,∀(q v Y:E₃→ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ Y→
      (∀z∈closedBall 0 R,|Y z|≤M)→
      (∀z∈ball 0 R,0<q z∧
        ‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤W∧‖fderiv ℝ v z‖≤W∧
        Δ Y z= -angularEuclideanDot q Y z/q z+4*angularEuclideanDot v Y z)→
      AwayTwistC1Data Y (R/32) C:=by
  obtain ⟨C,H⟩:=euclidean_linearDrift_C1_holder_bound (n:=3) (by norm_num)
    (p:=9/2) (q:=9/7) (by norm_num) (Real.holderConjugate_iff.mpr (by norm_num))
    hR hM (B:=5*W) (by positivity) (P:=0) le_rfl
  refine ⟨C,?_⟩
  intro q v Y hq hY hval hEq
  have he:∀z∈ball (0:E₃) R,|Δ Y z|≤5*W*‖fderiv ℝ Y z‖+|(0:ℝ)|:=by
    intro z hz
    obtain ⟨hp,hqD,hvD,hEqz⟩:=hEq z hz
    have hd:=angular_log_drift_abs_le hp Y
    rw [angularLogDrift_norm (hq.differentiable (by simp) z) hp] at hd
    rw [hEqz]
    calc
      _≤|angularEuclideanDot q Y z/q z|+4*|angularEuclideanDot v Y z|:=by
        simpa only [neg_div,abs_neg,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ))] using
          abs_add_le (-(angularEuclideanDot q Y z/q z)) (4*angularEuclideanDot v Y z)
      _≤W*‖fderiv ℝ Y z‖+4*(W*‖fderiv ℝ Y z‖):=
        add_le_add (hd.trans (mul_le_mul_of_nonneg_right hqD (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left ((angularEuclideanDot_abs_le v Y z).trans
            (mul_le_mul_of_nonneg_right hvD (norm_nonneg _))) (by norm_num))
      _=_:=by simp;ring
  have H0:=H 0 Y (fun _=>0) hY hval (by simp) (by simp) he
  have E:Real.toNNReal (1-(3:ℝ)/(9/2))=(1/3:ℝ≥0):=by
    apply NNReal.eq; norm_num
  exact ⟨H0.1,E▸H0.2⟩

private theorem lift3_log_fderiv_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (qe:∀x y,q (-x,y)=q (x,y))(z:E₃)(hpos:0<lift3 q z):
    ‖fderiv ℝ (fun x=>Real.log (lift3 q x)) z‖=
      ‖fderiv ℝ (fun x=>Real.log (q (euclideanPlane x))) (radialSignedFlatProjection 0 z)‖:=by
  let p:=radialSignedFlatProjection 0 z
  have hp:euclideanPlane p=radialPoint z:=by
    rw [show p=radialSignedFlatProjection 0 z from rfl,radialSignedFlatProjection3_eq,microscopicEuclidean_plane]
  have hq:0<q (euclideanPlane p):=by rw [hp];exact hpos
  change ‖fderiv ℝ (fun x=>Real.log (lift3 q x)) z‖=
    ‖fderiv ℝ (fun x=>Real.log ((q∘euclideanPlane) x)) p‖
  rw [((lift3_smooth qs qe).differentiable (by simp) z).hasFDerivAt.log hpos.ne' |>.fderiv,
    ((qs.comp euclideanPlane.contDiff).differentiable (by simp) p).hasFDerivAt.log hq.ne' |>.fderiv,
    norm_smul,norm_smul,lift3_fderiv_norm qs qe z]
  change |(q (radialPoint z))⁻¹| * _ = |(q (euclideanPlane p))⁻¹| * _
  rw [hp]

private theorem constantLift_deriv_le {f:E₂→ℝ}{z:E₃}
    (hf:DifferentiableAt ℝ f (radialProj z)):
    ‖fderiv ℝ (f∘radialProj) z‖≤‖fderiv ℝ f (radialProj z)‖:=by
  have H:‖radialProj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x=>by rw [one_mul];exact radialProj_norm_le x)
  rw [(hf.hasFDerivAt.comp z radialProj.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) H)

private theorem constantLift_angularDot {f g:E₂→ℝ}
    (hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(z:E₃):
    angularEuclideanDot (f∘radialProj) (g∘radialProj) z=angularEuclideanDot f g (radialProj z):=by
  unfold angularEuclideanDot
  rw [Fin.sum_univ_three,Fin.sum_univ_two,
    show (0:Fin 3)=(0:Fin 2).castSucc from rfl,show (1:Fin 3)=(1:Fin 2).castSucc from rfl,
    constantLift_partial hf 0,constantLift_partial hf 1,
    constantLift_partial hg 0,constantLift_partial hg 1,constantLift_last hf]
  simp

private theorem radialProjection_mem {R:ℝ}{z:E₃}(hz:z∈closedBall 0 R):
    radialSignedFlatProjection 0 z∈closedBall (0:E₂) R:=by
  simpa only [mem_closedBall,dist_zero_right,radialSignedFlatProjection3_norm] using hz

private theorem coordinate_abs_le_radius {R:ℝ}{z:E₂}(hz:z∈closedBall 0 R)(i:Fin 2):
    |z i|≤R:=(microscopic_coordinate_abs_le z i).trans
      (by simpa only [mem_closedBall,dist_zero_right] using hz)

private theorem horizon_twist_raw_chart (S:Space)(T:GlobalTwist S)(right:Bool)(d:ℝ):
    unitPhysicalAngularTwist S T true right 0 d 0 1=
      T.Y∘unitPhysicalChart S true false right false 0 d:=by
  funext x; simp [unitPhysicalAngularTwist]

private theorem interior_twist_raw_chart (S:Space)(T:GlobalTwist S)(c d:ℝ):
    unitPhysicalAngularTwist S T false false c d 0 1=
      T.Y∘unitPhysicalChart S false false false false c d:=by
  funext x; simp [unitPhysicalAngularTwist]

/-- Actual H chart: uniform first derivative estimates for raw twist
on the genuine radial lift and its entire signed physical meridian. -/
theorem horizonPhysical_rawTwist_C1_of_log_gradient_bounds {J R W:ℝ}
    (hR:0<R)(hW:0≤W):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),T.J=J→∀(right:Bool)(d:ℝ),
      R<S.μ*Real.pi→2*R<d→d+2*R<Real.pi→
      let q:=unitPhysicalQ S true false right false 0 d
      let v:=unitPhysicalAngularLog S true right 0 d R
      let Y:=T.Y∘unitPhysicalChart S true false right false 0 d
      (∀z∈closedBall (0:E₂) R,
        ‖fderiv ℝ (fun x=>Real.log (q (euclideanPlane x))) z‖≤W∧
        ‖fderiv ℝ (v∘euclideanPlane) z‖≤W)→
      AwayTwistC1Data (lift3 Y) (R/32) C∧
      AwayTwistC1Data (Y∘euclideanPlane) (R/32) C:=by
  obtain ⟨C,H⟩:=awayTwist_C1_of_drift hR (M:=4*|J|) (by positivity) hW
  refine ⟨C,?_⟩
  intro S T hJ right d hRm hd hd' q v Y hgrad
  have qs:=unitPhysicalQ_smooth S true false right false 0 d
  have qe(x y:ℝ):q (-x,y)=q (x,y):=by
    change unitPhysicalQ S true false right false 0 d (-x,y)=
      unitPhysicalQ S true false right false 0 d (x,y)
    rw [unitPhysicalQ_horizon,unitPhysicalQ_horizon]
    exact horizonDensityProfile_even S right x (d+y)
  have vs:=unitPhysicalAngularLog_smooth S true right 0 hR hd hd'
  have ve:=unitPhysicalAngularLog_even S right 0 d R
  have EY:unitPhysicalAngularTwist S T true right 0 d 0 1=Y:=horizon_twist_raw_chart S T right d
  have Ys:ContDiff ℝ ∞ Y:=EY ▸ unitPhysicalAngularTwist_smooth S T true right 0 d 0 1
  have Ye(x y:ℝ):Y (-x,y)=Y (x,y):=by
    rw [←EY];exact unitPhysicalAngularTwist_even S T right 0 d 0 1 x y
  have hgeo(z:E₃)(hz:z∈closedBall 0 R):
      (radialPoint z).1≤R∧(radialPoint z).2∈Icc (-R) R:=by
    have h:=radialProjection_mem hz
    have h0:=coordinate_abs_le_radius h 0
    have h1:=coordinate_abs_le_radius h 1
    rw [radialSignedFlatProjection3_eq] at h0 h1
    change |(radialPoint z).1|≤R at h0
    change |(radialPoint z).2|≤R at h1
    exact ⟨(le_abs_self _).trans h0,abs_le.mp h1⟩
  have hYval(z:E₃)(hz:z∈closedBall 0 R):|lift3 Y z|≤4*|J|:=by
    have hg:=hgeo z hz
    have hx:0≤(radialPoint z).1:=norm_nonneg _
    have hp:unitPhysicalChart S true false right false 0 d (radialPoint z)∈closedOrbitRect2:=by
      rw [unitPhysicalChart_coords]
      have H:0≤(radialPoint z).1/S.μ∧(radialPoint z).1/S.μ≤Real.pi:=
        ⟨div_nonneg hx S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by simpa only [mul_comm] using hg.1.trans hRm.le)⟩
      refine ⟨?_,?_⟩
      · cases right <;> simp <;> constructor <;> linarith [H.1,H.2]
      · change 0≤d+(radialPoint z).2 ∧ d+(radialPoint z).2≤Real.pi
        exact ⟨by linarith [hg.2.1],by linarith [hg.2.2]⟩
    change |T.Y (unitPhysicalChart S true false right false 0 d (radialPoint z))|≤_
    simpa only [hJ] using actualTwist_abs_bound S T hp
  have E(z:E₃)(hz:z∈ball 0 R):
      0<lift3 q z∧‖fderiv ℝ (fun x=>Real.log (lift3 q x)) z‖≤W∧
      ‖fderiv ℝ (lift3 v) z‖≤W∧
      Δ (lift3 Y) z= -angularEuclideanDot (lift3 q) (lift3 Y) z/lift3 q z+
        4*angularEuclideanDot (lift3 v) (lift3 Y) z:=by
    have hg:=hgeo z (ball_subset_closedBall hz)
    have H0:=unitPhysical_angular_system3 S T right (d:=d) (r:=R) (X:=R) 0
      (η:=1) hR hd hd' (by norm_num) hR hRm z hg.1 hg.2
    rw [EY] at H0
    have hq:=H0.1
    have gg:=hgrad _ (radialProjection_mem (ball_subset_closedBall hz))
    refine ⟨hq,?_,?_,H0.2.2.1⟩
    · rw [lift3_log_fderiv_norm qs qe z hq];exact gg.1
    · rw [lift3_fderiv_norm vs ve z];exact gg.2
  have HC:=H (lift3 q) (lift3 v) (lift3 Y) (lift3_smooth qs qe)
    (lift3_smooth Ys Ye) hYval E
  have hS:=physicalC1_section staticRegularSection3 staticRegularSection3_norm
    (lift3_smooth Ys Ye) HC.value_gradient HC.derivative_holder
  have hEq:lift3 Y∘staticRegularSection3=Y∘euclideanPlane:=by
    funext z
    change Y (radialPoint (staticRegularSection3 z))=Y (z 0,z 1)
    rw [staticRegularSection3_radialPoint]
    by_cases h:0≤z 0
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),Ye]
  rw [hEq] at hS
  exact ⟨HC,⟨hS.1,hS.2⟩⟩

/-- Actual I chart. The constant coordinate adds no derivative or
Laplacian term; the signed planar section is the original raw twist. -/
theorem interiorPhysical_rawTwist_C1_of_log_gradient_bounds {J R W:ℝ}
    (hR:0<R)(hW:0≤W):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S),T.J=J→∀c d:ℝ,
      R≤c→c+R≤S.μ*Real.pi→2*R<d→d+2*R<Real.pi→
      let q:=unitPhysicalQ S false false false false c d∘euclideanPlane
      let v:=unitPhysicalAngularLog S false false c d R∘euclideanPlane
      let Y:=T.Y∘unitPhysicalChart S false false false false c d∘euclideanPlane
      (∀z∈closedBall (0:E₂) R,
        ‖fderiv ℝ (fun x=>Real.log (q x)) z‖≤W∧‖fderiv ℝ v z‖≤W)→
      AwayTwistC1Data (Y∘radialProj) (R/32) C∧AwayTwistC1Data Y (R/32) C:=by
  obtain ⟨C,H⟩:=awayTwist_C1_of_drift hR (M:=4*|J|) (by positivity) hW
  refine ⟨C,?_⟩
  intro S T hJ c d hc hc' hd hd' q v Y hgrad
  have qs:ContDiff ℝ ∞ q:=(unitPhysicalQ_smooth S false false false false c d).comp euclideanPlane.contDiff
  have vs:ContDiff ℝ ∞ v:=(unitPhysicalAngularLog_smooth S false false c hR hd hd').comp euclideanPlane.contDiff
  have EY:unitPhysicalAngularTwist S T false false c d 0 1∘euclideanPlane=Y:=by
    rw [interior_twist_raw_chart];rfl
  have Ys:ContDiff ℝ ∞ Y:=EY ▸ (unitPhysicalAngularTwist_smooth S T false false c d 0 1).comp euclideanPlane.contDiff
  have hproj(z:E₃)(hz:z∈closedBall 0 R):radialProj z∈closedBall (0:E₂) R:=by
    rw [mem_closedBall,dist_zero_right]
    exact (radialProj_norm_le z).trans (by simpa only [mem_closedBall,dist_zero_right] using hz)
  have hgeom(z:E₂)(hz:z∈closedBall 0 R):
      unitPhysicalChart S false false false false c d (euclideanPlane z)∈closedOrbitRect2:=by
    have h0:=abs_le.mp (coordinate_abs_le_radius hz 0)
    have h1:=abs_le.mp (coordinate_abs_le_radius hz 1)
    rw [unitPhysicalChart_coords];change ( (c+z 0)/S.μ,d+z 1)∈closedOrbitRect2
    refine ⟨⟨div_nonneg (by linarith [h0.1]) S.μ_pos.le,
      (div_le_iff₀ S.μ_pos).2 (by linarith [h0.2])⟩,⟨by linarith [h1.1],by linarith [h1.2]⟩⟩
  have hYval(z:E₃)(hz:z∈closedBall 0 R):|(Y∘radialProj) z|≤4*|J|:=by
    simpa only [Y,Function.comp_apply,hJ] using actualTwist_abs_bound S T (hgeom _ (hproj z hz))
  have E(z:E₃)(hz:z∈ball 0 R):
      0<(q∘radialProj) z∧‖fderiv ℝ (fun x=>Real.log ((q∘radialProj) x)) z‖≤W∧
      ‖fderiv ℝ (v∘radialProj) z‖≤W∧
      Δ (Y∘radialProj) z= -angularEuclideanDot (q∘radialProj) (Y∘radialProj) z/(q∘radialProj) z+
        4*angularEuclideanDot (v∘radialProj) (Y∘radialProj) z:=by
    let p:=radialProj z
    have hp:p∈ball (0:E₂) R:=mem_ball_zero_iff.mpr
      ((radialProj_norm_le z).trans_lt (mem_ball_zero_iff.mp hz))
    have h0:|p 0|<R:=(microscopic_coordinate_abs_le p 0).trans_lt (mem_ball_zero_iff.mp hp)
    have h1:|p 1|<R:=(microscopic_coordinate_abs_le p 1).trans_lt (mem_ball_zero_iff.mp hp)
    have hDom:unitPhysicalChart S false false false false c d (euclideanPlane p)∈Exterior:=by
      rw [unitPhysicalChart_coords];change ((c+p 0)/S.μ,d+p 1)∈Exterior
      exact ⟨⟨div_pos (by linarith [(abs_lt.mp h0).1]) S.μ_pos,
        (div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_lt.mp h0).2])⟩,
        ⟨by linarith [(abs_lt.mp h1).1],by linarith [(abs_lt.mp h1).2]⟩⟩
    have H0:=unitPhysical_angular_system2 S T c (d:=d) (r:=R) 0
      (η:=1) hR hd hd' (by norm_num) (z:=p) hDom h1
    dsimp only at H0
    rw [EY] at H0
    have hq:0<q p:=H0.1
    have hg:=hgrad p (ball_subset_closedBall hp)
    refine ⟨hq,?_,?_,?_⟩
    · change ‖fderiv ℝ ((fun x=>Real.log (q x))∘radialProj) z‖≤W
      exact (constantLift_deriv_le (((qs.differentiable (by simp) p).hasFDerivAt.log hq.ne').differentiableAt)).trans hg.1
    · exact (constantLift_deriv_le (vs.differentiable (by simp) p)).trans hg.2
    · rw [constantLift_laplacian Ys,constantLift_angularDot qs Ys,constantLift_angularDot vs Ys]
      exact H0.2.2.1
  have HC:=H (q∘radialProj) (v∘radialProj) (Y∘radialProj)
    (qs.comp radialProj.contDiff) (Ys.comp radialProj.contDiff) hYval E
  have HS:=physicalC1_section planarDensitySection3 planarDensitySection3_norm
    (Ys.comp radialProj.contDiff) HC.value_gradient HC.derivative_holder
  have HE:(Y∘radialProj)∘planarDensitySection3=Y:=by
    funext z;change Y (radialProj (planarDensitySection3 z))=Y z
    rw [planarDensitySection3_projection]
  rw [HE] at HS
  exact ⟨HC,⟨HS.1,HS.2⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
