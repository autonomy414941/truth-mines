/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAnnularSourceEstimate
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalFlatFInputs
import Mathlib.Tactic

/-! The physical meridian center lies on the actual linear
isometric section of the normal-first Euclidean three-lift.
In the large signed-coordinate sector its entire smaller lifted
ball projects into the original positive quarter window. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def cornerAnnularInverse (B:ℝ)(Vp h:E₂→ℝ)(z:E₂):ℝ≥0∞:=
  flatNewtonInverseConvolution ‖z‖ ((ball z (‖z‖/4)).indicator
    (fun w=>Vp w+B+B*h w/‖w‖)) z

theorem radialSigned_section_projection {z:E₂}(hz:0≤z 0):
    radialSignedFlatProjection 0 (staticRegularSection3 z)=z:=by
  rw [radialSignedFlatProjection3_eq,staticRegularSection3_radialPoint,abs_of_nonneg hz]
  ext i;fin_cases i <;> rfl

theorem radialSigned_projection_plane (z:E₃):
    euclideanPlane (radialSignedFlatProjection 0 z)=radialPoint z:=by
  rw [radialSignedFlatProjection3_eq,microscopicEuclidean_plane]

theorem cornerAnnular_section_geometry {R:ℝ}(_hR:0<R){z:E₂}
    (hz:z∈physicalDensityQuarterWindow (R/2))(hlarge:z 0≤z 1)(hr:0<‖z‖):
    ∀x∈ball (staticRegularSection3 z) (‖z‖/4),
      radialSignedFlatProjection 0 x∈physicalDensityQuarterWindow R∧
      ‖z‖/4≤x 2∧0<‖radialSignedFlatProjection 0 x‖∧‖radialSignedFlatProjection 0 x‖≤5*‖z‖/4:=by
  let P:=radialSignedFlatProjection 0
  let c:=staticRegularSection3 z
  intro x hx
  have hPc:P c=z:=radialSigned_section_projection hz.2.1
  have hPball:P x∈ball z (‖z‖/4):=by
    have hd:dist (P x) (P c)<‖z‖/4:=
      (radialSignedFlatProjection_dist_le 0 x c).trans_lt (mem_ball.mp hx)
    exact mem_ball.mpr (by rwa [hPc] at hd)
  have h0(i:Fin 2):0≤z i:=by fin_cases i;exact hz.2.1;exact hz.2.2
  have hlarge'(i:Fin 2):z i≤z 1:=by fin_cases i;exact hlarge;exact le_rfl
  have H:=annular_sector_coordinate_bound h0 1 hlarge' hr (P x) hPball
  have hNorm:‖P x‖≤5*‖z‖/4:=by
    have Hd:‖P x-z‖<‖z‖/4:=by simpa only [dist_eq_norm] using mem_ball.mp hPball
    have E:‖P x‖≤‖P x-z‖+‖z‖:=by
      simpa only [sub_add_cancel] using norm_add_le (P x-z) z
    linarith
  have hrR:‖z‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hP1:(P x) 1=x 2:=by
    change (radialSignedFlatProjection 0 x) 1=x 2
    rw [radialSignedFlatProjection3_eq];rfl
  refine ⟨⟨?_,radialSignedFlatProjection3_nonneg x,?_⟩,?_,by linarith [H.2],hNorm⟩
  · rw [mem_closedBall,dist_zero_right];linarith
  · rw [hP1];linarith [H.1]
  · rw [←hP1];exact H.1

private theorem meridian_section_fderiv_le {f:OrbitPlane→ℝ}
    (he:∀x y,f (-x,y)=f (x,y)){z:E₂}
    (hf:DifferentiableAt ℝ (lift3 f) (staticRegularSection3 z)):
    ‖fderiv ℝ (f∘euclideanPlane) z‖≤‖fderiv ℝ (lift3 f) (staticRegularSection3 z)‖:=by
  have hS:‖staticRegularSection3‖≤1:=ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    (fun x=>by rw [staticRegularSection3_norm,one_mul])
  have E:f∘euclideanPlane=(lift3 f)∘staticRegularSection3:=by
    funext x
    change f (euclideanPlane x)=f (radialPoint (staticRegularSection3 x))
    rw [staticRegularSection3_radialPoint,euclideanPlane_apply]
    by_cases hx:0≤x 0
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx),he]
  rw [E,(hf.hasFDerivAt.comp z staticRegularSection3.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hS (norm_nonneg _))

/-- Uniform actual gradient majorant at the meridian point of
either large-coordinate annular sector. The PDE and source identities
on the real projected quarter are explicit. -/
theorem corner_annular_meridian_pointwise_bound {R M N Tcap O:ℝ}
    (hR:0<R)(hRcap:R≤1)(hM:0≤M)(hN:0≤N)(hTcap:0≤Tcap)(hO:0≤O):
    let B:=max (2*Tcap) 5
    ∃L≥0,∃b≥0,∀(q0 f0:OrbitPlane→ℝ)(Q T:Euclidean 3→ℝ)(Vp h:E₂→ℝ)(sgn:ℝ),
      let P:=radialSignedFlatProjection 0
      let q:=lift3 q0
      let f:=lift3 f0
      let qflat:=q0∘euclideanPlane
      let fflat:=f0∘euclideanPlane
      |sgn|≤1→ContDiff ℝ ∞ q0→(∀x y,q0 (-x,y)=q0 (x,y))→(∀x y,f0 (-x,y)=f0 (x,y))→
      ContDiff ℝ ∞ Q→ContDiff ℝ ∞ T→
      CornerFlatFSourceBounds h Vp N M→
      (∀z∈physicalDensityQuarterWindow R,0<qflat z ∧
        ‖fderiv ℝ (fun w=>Real.log (qflat w)) z‖≤h z)→
      HolderOnWith O.toNNReal (3/5:ℝ≥0) fflat (closedBall 0 R)→
      (∀x:Euclidean 3,P x∈physicalDensityQuarterWindow R→
        0≤Q x∧Q x≤Vp (P x)∧|T x|≤Tcap)→
      ∀z∈physicalDensityQuarterWindow (R/2),z 0≤z 1→0<‖z‖→
        let c:=staticRegularSection3 z
        ContDiffOn ℝ ∞ f (ball c (‖z‖/4))→
        (∀x∈ball c (‖z‖/4),Δ f x=cornerSectorEquationRHS sgn q f Q T x)→
        cornerAnnularInverse B Vp h z≠⊤ ∧
          ‖fderiv ℝ fflat z‖≤L*‖z‖^(-(2/5):ℝ)+b*(cornerAnnularInverse B Vp h z).toReal:=by
  let B:=max (2*Tcap) 5
  obtain ⟨L,hL,b,hb,H⟩:=radialSigned_annular_gradient_of_sector_equation hM hN hTcap hO
  refine ⟨L,hL,b,hb,?_⟩
  intro q0 f0 Q T Vp h sgn P q f qflat fflat hsgn qs qe fe Qs Ts source hqd hHold hQT z hz hlarge hr c fs hEq
  have hPc:P c=z:=radialSigned_section_projection hz.2.1
  have hrR:‖z‖≤R/2:=by simpa only [mem_closedBall,dist_zero_right] using hz.1
  have hr1:‖P c‖≤1:=by rw [hPc];linarith
  have hrad:0<‖P c‖:=hPc.symm ▸ hr
  obtain ⟨Bh,hBh,HBh⟩:=source.drift_bounded
  obtain ⟨BV,hBV,HBV⟩:=source.potential_bounded
  have hBd:∃A≥0,∀y∈ball (P c) (‖P c‖/4),Vp y≤A∧h y≤A:=
    ⟨max Bh BV,hBh.trans (le_max_left _ _),fun y _=>⟨(HBV y).trans (le_max_right _ _),(HBh y).trans (le_max_left _ _)⟩⟩
  have hGeom(x:Euclidean 3)(hx:x∈ball c (‖z‖/4)):
      P x∈physicalDensityQuarterWindow R∧‖z‖/4≤x 2∧0<‖P x‖∧‖P x‖≤5*‖z‖/4:=
    cornerAnnular_section_geometry hR hz hlarge hr x hx
  have hqs:ContDiff ℝ ∞ q:=lift3_smooth qs qe
  have hqfs:ContDiff ℝ ∞ qflat:=qs.comp euclideanPlane.contDiff
  have hqL(x:Euclidean 3):q x=qflat (P x):=by
    change q0 (radialPoint x)=q0 (euclideanPlane (P x))
    rw [radialSigned_projection_plane]
  have hfL(x:Euclidean 3):f x=fflat (P x):=by
    change f0 (radialPoint x)=f0 (euclideanPlane (P x))
    rw [radialSigned_projection_plane]
  have hdata(x:Euclidean 3)(hx:x∈ball c (‖z‖/4)):
      0<q x∧‖z‖/4≤x 2∧0<‖P x‖∧‖P x‖≤5*‖z‖/4∧
        0≤Q x∧Q x≤Vp (P x)∧|T x|≤Tcap∧‖fderiv ℝ q x‖/q x≤h (P x):=by
    obtain ⟨hp,hx2,hpn,hpmax⟩:=hGeom x hx
    obtain ⟨hqp,hgrad⟩:=hqd (P x) hp
    obtain ⟨hQ0,hQ,hT⟩:=hQT x hp
    refine ⟨by rwa [hqL],hx2,hpn,hpmax,hQ0,hQ,hT,?_⟩
    rw [hqL,lift3_fderiv_norm qs qe]
    rw [euclidean_logGradient_norm hqfs _ hqp] at hgrad
    exact hgrad
  have hosc(x:Euclidean 3)(hx:x∈ball c (‖z‖/4))(y:Euclidean 3)(hy:y∈ball c (‖z‖/4)):
      |f x-f y|≤O*‖z‖^(3/5:ℝ):=by
    have Hx:dist x c<‖z‖/4:=mem_ball.mp hx
    have Hy:dist c y<‖z‖/4:=by rw [dist_comm];exact mem_ball.mp hy
    have hdist:dist (P x) (P y)≤‖z‖:=
      (radialSignedFlatProjection_dist_le 0 x y).trans
        ((dist_triangle x c y).trans (by linarith))
    have K:=hHold.dist_le (hGeom x hx).1.1 (hGeom y hy).1.1
    have hα:((3/5:ℝ≥0):ℝ)=3/5:=by norm_num
    rw [Real.dist_eq,Real.coe_toNNReal O hO,hα] at K
    rw [hfL,hfL]
    exact K.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist (by norm_num)) hO)
  have hPc':radialSignedFlatProjection 0 c=z:=hPc
  have H0:=H c hrad hr1 Vp h source.potential_measurable source.drift_measurable
    source.potential_nonneg source.drift_nonneg hBd source.potential_moment source.drift_moment
    q f Q T sgn hsgn hqs (by rwa [hPc']) Qs Ts (by rwa [hPc']) (by rwa [hPc']) (by rwa [hPc'])
  change cornerAnnularInverse B Vp h z≠⊤∧_
  change (flatNewtonInverseConvolution ‖P c‖
    ((ball (P c) (‖P c‖/4)).indicator (fun w=>Vp w+B+B*h w/‖w‖)) (P c))≠⊤∧_ at H0
  rw [hPc,hPc'] at H0
  have hc:c∈ball c (‖z‖/4):=mem_ball_self (by positivity)
  have hDf:DifferentiableAt ℝ f c:=(fs.contDiffAt (isOpen_ball.mem_nhds hc)).differentiableAt (by simp)
  exact ⟨H0.1,(meridian_section_fderiv_le fe hDf).trans H0.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
