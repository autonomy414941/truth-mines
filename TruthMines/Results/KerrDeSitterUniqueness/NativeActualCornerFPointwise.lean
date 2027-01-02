/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMeridianAnnularPointwise
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualCornerAxialValueBound
import all TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Tactic

/-! Actual corner F pointwise estimates in both genuine
meridian sectors. The normal-first order for the complementary
lapse is the true coordinate interchange, not a second choice of
density. The common zero-extended flat source and both local
inverse convolutions are preserved for ordinary planar L4. -/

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
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem fixedSpin_corner_physical_F_pointwise {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1/8∧∃NH≥0,∃NQ≥0,∃B≥0,∃L≥0,∃b≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        ∀right north:Bool,
        let q:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
        let v:=fun z:E₂=>cornerPhysicalVLog S right north (z 0,z 1)
        let ell:=fun z=>Real.log (q z)-v z
        let H:=cornerFlatFDrift S right north R
        let Q:=cornerFlatFPotential S right north R
        CornerFlatFSourceBounds H Q NH NQ∧
        CornerFlatFSourceBounds (H∘axisNormalSwapIso) (Q∘axisNormalSwapIso) NH NQ∧
        (∀z∈physicalDensityQuarterWindow R,0<q z∧‖fderiv ℝ (fun y=>Real.log (q y)) z‖=H z)∧
        ∀z∈physicalDensityQuarterWindow (R/2),z 0≤z 1→0<‖z‖→
          let I:=cornerAnnularInverse B Q H z
          let I':=cornerAnnularInverse B (Q∘axisNormalSwapIso) (H∘axisNormalSwapIso) z
          I≠⊤∧‖fderiv ℝ v z‖≤L*‖z‖^(-(2/5):ℝ)+b*I.toReal∧
          I'≠⊤∧‖fderiv ℝ (ell∘axisNormalSwapIso) z‖≤L*‖z‖^(-(2/5):ℝ)+b*I'.toReal:=by
  obtain ⟨R,hR,hR8,NH,hNH,NQ,hNQ,HQ,HV,HD⟩:=fixedSpin_corner_physical_flat_F_inputs (A:=A) hΛ hJ hδ hδπ
  obtain ⟨Tcap,hTcap,HT⟩:=fixedSpin_actual_twist_cap (A:=A) hΛ hJ hδ hδπ
  let O:ℝ:=(HQ+HV:ℝ≥0)
  let B:=max (2*Tcap) 5
  have hB:0≤B:=(by norm_num : (0:ℝ)≤5).trans (le_max_right _ _)
  have hO:0≤O:=NNReal.coe_nonneg _
  obtain ⟨L,hL,b,hb,H⟩:=corner_annular_meridian_pointwise_bound hR
    (hR8.trans (by norm_num)) hNQ hNH hTcap hO
  refine ⟨R,hR,hR8,NH,hNH,NQ,hNQ,B,hB,L,hL,b,hb,?_⟩
  intro S T hS hT hAl hAr right north q v ell h Vp
  obtain ⟨h4R,hq0,hqR,hlog,hv,hell,hsource,hsourceS⟩:=HD S T hS hT hAl hAr right north
  let q0:=cornerPhysicalDensityProfile S right north
  let v0:=cornerPhysicalVLog S right north
  let Q0:=cornerPhysicalDensityPotential S right north
  let A0:=cornerPhysicalOrbit S right north
  let P:=radialSignedFlatProjection 0
  let qL:=lift3 q0
  let vL:=lift3 v0
  let QL:=lift3 Q0
  let TL:=lift3 (twistEnergy S T∘A0)
  let qS:=fun p:OrbitPlane=>q0 (p.2,p.1)
  let vS:=fun p:OrbitPlane=>v0 (p.2,p.1)
  let ellS:=fun p=>Real.log (qS p)-vS p
  let qSL:=lift3 qS
  let ellSL:=lift3 ellS
  let QSL:=lift3 (fun p=>Q0 (p.2,p.1))
  let TSL:=lift3 (fun p=>twistEnergy S T (A0 (p.2,p.1)))
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have Qs:=cornerPhysicalDensityPotential_smooth S right north
  have Qe:=cornerPhysicalDensityPotential_even S right north
  have hqd(z:E₂)(hz:z∈physicalDensityQuarterWindow R):
      0<q z∧‖fderiv ℝ (fun w=>Real.log (q w)) z‖=h z:=
    ⟨(hqR z hz).1,(cornerFlatFDrift_eq S right north hz).symm⟩
  have hclosed(y:E₂)(hy:y∈physicalDensityQuarterWindow R):A0 (euclideanPlane y)∈closedOrbitRect2:=by
    have hn:‖y‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hy.1
    have hy0:y 0≤R:=(le_abs_self _).trans ((microscopic_coordinate_abs_le y 0).trans hn)
    have hy1:y 1≤R:=(le_abs_self _).trans ((microscopic_coordinate_abs_le y 1).trans hn)
    rw [euclideanPlane_apply]
    apply relativeAxisCollar_closed north (δ:=1/4) (by norm_num) (by linarith [Real.pi_gt_three])
    exact cornerPhysicalOrbit_mem_collar S right north (by norm_num) (by linarith [Real.pi_gt_three])
      hy.2.1 (by linarith) hy.2.2 (by linarith)
  have hQT(x:E₃)(hx:P x∈physicalDensityQuarterWindow R):
      0≤QL x∧QL x≤Vp (P x)∧|TL x|≤Tcap:=by
    have E:QL x=Vp (P x):=by
      change Q0 (radialPoint x)=_
      rw [←radialSigned_projection_plane x,euclideanPlane_apply]
      change Q0 ((P x) 0,(P x) 1)=cornerFlatFPotential S right north R (P x)
      rw [cornerFlatFPotential_eq S right north hx]
      rfl
    refine ⟨E.symm ▸ hsource.potential_nonneg _,E.le,?_⟩
    change |twistEnergy S T (A0 (radialPoint x))|≤_
    rw [←radialSigned_projection_plane x,abs_of_nonneg (by unfold twistEnergy conformalDot;simp only [←sq];positivity)]
    exact HT S T hS hT hAl hAr _ (hclosed _ hx)
  have hQT'(x:E₃)(hx:P x∈physicalDensityQuarterWindow R):
      0≤QSL x∧QSL x≤(Vp∘axisNormalSwapIso) (P x)∧|TSL x|≤Tcap:=by
    let y:=axisNormalSwapIso (P x)
    have hy:y∈physicalDensityQuarterWindow R:=axisNormalSwapIso_mem_quarter hx
    have hp:euclideanPlane y=((radialPoint x).2,(radialPoint x).1):=by
      rw [←radialSigned_projection_plane x,euclideanPlane_apply,euclideanPlane_apply]
      rfl
    have E:QSL x=Vp y:=by
      change Q0 ((radialPoint x).2,(radialPoint x).1)=_
      rw [←hp,euclideanPlane_apply]
      change Q0 (y 0,y 1)=cornerFlatFPotential S right north R y
      rw [cornerFlatFPotential_eq S right north hy]
      rfl
    refine ⟨E.symm ▸ hsource.potential_nonneg _,E.le,?_⟩
    change |twistEnergy S T (A0 ((radialPoint x).2,(radialPoint x).1))|≤_
    rw [←hp,abs_of_nonneg (by unfold twistEnergy conformalDot;simp only [←sq];positivity)]
    exact HT S T hS hT hAl hAr _ (hclosed _ hy)
  have hdSL(z:E₂)(hz:z∈physicalDensityQuarterWindow R):
      0<(qS∘euclideanPlane) z∧‖fderiv ℝ (fun w=>Real.log ((qS∘euclideanPlane) w)) z‖≤(h∘axisNormalSwapIso) z:=by
    have hpos:0<q (axisNormalSwapIso z):=(hqR _ (axisNormalSwapIso_mem_quarter hz)).1
    refine ⟨hpos,?_⟩
    exact (cornerFlatFDrift_swap_eq S right north hz hpos).ge
  have hvO:HolderOnWith O.toNNReal (3/5:ℝ≥0) (v0∘euclideanPlane) (closedBall 0 R):=by
    have hc:HV≤O.toNNReal:=by dsimp[O];simp
    intro x hx y hy
    exact (hv x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) zero_le)
  have heO:HolderOnWith O.toNNReal (3/5:ℝ≥0) (ellS∘euclideanPlane) (closedBall 0 R):=by
    intro x hx y hy
    have K:=hell (axisNormalSwapIso x) (axisNormalSwapIso_mem_closedBall hx)
      (axisNormalSwapIso y) (axisNormalSwapIso_mem_closedBall hy)
    rw [axisNormalSwapIso.edist_map] at K
    change edist (ell (axisNormalSwapIso x)) (ell (axisNormalSwapIso y))≤_
    simpa [O] using K
  have HV0:=H q0 v0 QL TL Vp h (-1) (by norm_num) qs qe.1 ve.1
    (lift3_smooth Qs Qe.1) (cornerPhysicalTwistEnergy_lift3_smooth S T right north)
    hsource (fun z hz=>⟨(hqd z hz).1,(hqd z hz).2.le⟩) hvO hQT
  have HS0:=H qS ellS QSL TSL (Vp∘axisNormalSwapIso) (h∘axisNormalSwapIso) 1 (by norm_num)
    (qs.comp (contDiff_snd.prodMk contDiff_fst)) (fun x y=>qe.2 y x)
    (fun x y=>by dsimp[ellS,qS,vS,q0,v0];rw [qe.2,ve.2])
    (lift3_smooth (Qs.comp (contDiff_snd.prodMk contDiff_fst)) (fun x y=>Qe.2 y x))
    (cornerPhysicalTwistEnergy_swap_lift3_smooth S T right north)
    hsourceS hdSL heO hQT'
  refine ⟨hsource,hsourceS,hqd,?_⟩
  intro z hz hlarge hr
  let c:=staticRegularSection3 z
  have hGeom(x:E₃)(hx:x∈ball c (‖z‖/4)):
      P x∈physicalDensityQuarterWindow R∧‖z‖/4≤x 2∧0<‖P x‖∧‖P x‖≤5*‖z‖/4:=
    cornerAnnular_section_geometry hR hz hlarge hr x hx
  have hCoord(x:E₃)(hx:x∈ball c (‖z‖/4)):
      ‖radialProj x‖≤R∧0<x 2∧x 2≤R:=by
    obtain ⟨hp,hx2,hpn,hpmax⟩:=hGeom x hx
    have hn:‖P x‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hp.1
    have h0:(P x) 0=‖radialProj x‖:=congrArg Prod.fst (radialSigned_projection_plane x)
    have h1:(P x) 1=x 2:=congrArg Prod.snd (radialSigned_projection_plane x)
    have H0:(P x) 0≤R:=(le_abs_self _).trans ((microscopic_coordinate_abs_le _ 0).trans hn)
    have H1:(P x) 1≤R:=(le_abs_self _).trans ((microscopic_coordinate_abs_le _ 1).trans hn)
    rw [h0] at H0
    rw [h1] at H1
    exact ⟨H0,(by positivity : 0<‖z‖/4).trans_le hx2,H1⟩
  have DV:ball c (‖z‖/4)⊆cornerSectorDomain (S.μ*Real.pi) (1/4):=by
    intro x hx
    obtain ⟨h0,h1,h2⟩:=hCoord x hx
    exact ⟨by linarith,h1,by linarith⟩
  have DS:ball c (‖z‖/4)⊆cornerSectorDomain (1/4) (S.μ*Real.pi):=by
    intro x hx
    obtain ⟨h0,h1,h2⟩:=hCoord x hx
    exact ⟨by linarith,h1,by linarith⟩
  have V:=HV0 z hz hlarge hr (lift3_smooth vs ve.1).contDiffOn
    (fun x hx=>(cornerPhysical_axialSector_equation S T right north x (DV hx)).2)
  have S0:=cornerPhysical_lapseSector_equation S T right north
  have E:=HS0 z hz hlarge hr (S0.1.mono DS) (fun x hx=>(S0.2 x (DS hx)).2)
  exact ⟨V.1,V.2,E.1,E.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
