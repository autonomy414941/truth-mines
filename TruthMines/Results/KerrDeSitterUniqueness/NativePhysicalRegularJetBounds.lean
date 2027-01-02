/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualAwayWindowAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowJetBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowAffineJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalWindowFiniteCover
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularTwistHolderConversion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowProfileReconstruction
import Mathlib.Tactic

/-! Uniform actual physical jets of the axial radius profile, conformal
factor, and regular twist on the full closed orbit rectangle. The
positive radii and angular/longitudinal margins are chosen in the
actual finite-cover order, after each required finite-order gain.
No upper bound for the modulus is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem fixedSpin_physical_regular_all_jets {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(m:ℕ):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p∈closedOrbitRect2,∀k≤m,
      let x:=microscopicEuclidean (S.μ*p.1,p.2)
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S S.a) x‖≤C∧
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S (nativeRegularFields S T).W) x‖≤C∧
      ‖iteratedFDeriv ℝ k (physicalTargetScalar S S.v₀) x‖≤C:=by
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  let μmin:=ε/Real.pi
  have hμmin:0<μmin:=div_pos hε Real.pi_pos
  have hα:(1/3:ℝ≥0)≤1:=by rw [←NNReal.coe_le_coe];norm_num
  have hm:0<m+1:=by omega
  obtain ⟨Rc,hRc,hRc1,Nc,hNc,Hc⟩:=fixedSpin_corner_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ m
  let rc:=min Rc (μmin/8)
  have hrc:0<rc:=lt_min hRc (by positivity)
  have hrcR:rc≤Rc:=min_le_left _ _
  have hrcμ:rc≤μmin/8:=min_le_right _ _
  have hrc1:rc≤1/16:=hrcR.trans hRc1
  obtain ⟨Dc,hDc,Wc⟩:=nearPhysical_regularTwist_Holder_of_fourth (m:=m+1) (J:=J) hα hrc
    (by linarith only [hrc1]) hNc
  obtain ⟨Ec,hEc,Vc⟩:=cornerPhysicalWindow_profile_reconstruction_uniform (m:=m+1)
    (μmin:=μmin) (N:=Nc) (hm:=hm) (hα:=hα) (hμmin:=hμmin) (hN:=hNc)
  obtain ⟨ma,hma,hmacap,ra,hra,hram,hra1,Na,hNa,Ha⟩:=
    fixedSpin_axis_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ (by positivity:0<rc/32) m
  obtain ⟨Da,hDa,Wa⟩:=nearPhysical_regularTwist_Holder_of_fourth (m:=m+1) (J:=J) hα hra
    (by linarith only [hra1]) hNa
  obtain ⟨Ea,hEa,Va⟩:=axisPhysicalWindow_profile_reconstruction_uniform (m:=m+1)
    (N:=Na) (hm:=hm) (hα:=hα) (hN:=hNa)
  obtain ⟨mh,hmh,hmhcap,r0,hr0,hr0m,Rh,hRh,hRhm,hRh1,hRhr,Nh,hNh,Hh⟩:=
    fixedSpin_horizon_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ (by positivity:0<rc/32) m
  let rh:=min Rh (μmin/8)
  have hrh:0<rh:=lt_min hRh (by positivity)
  have hrhR:rh≤Rh:=min_le_left _ _
  have hrhμ:rh≤μmin/8:=min_le_right _ _
  have hrhm:rh≤mh/2:=hrhR.trans hRhm
  have hrh1:rh≤1/16:=hrhR.trans hRh1
  have hmhπ:mh<Real.pi/2:=by linarith only [hmhcap,hrc1,Real.pi_gt_three]
  obtain ⟨Dh,hDh,Wh⟩:=awayPhysical_regularTwist_Holder_of_raw (m:=m+1) (J:=J)
    hα hmh hmhπ hrh hrhm hNh
  obtain ⟨Eh,hEh,Vh⟩:=horizonPhysicalWindow_profile_reconstruction_uniform (m:=m+1)
    (μmin:=μmin) (δ:=mh) (N:=Nh) (hm:=hm) (hα:=hα) (hμmin:=hμmin) (hδ:=hmh) (hN:=hNh)
  let δi:=physicalWindowInteriorAngularMargin rc ra
  obtain ⟨hδi,_,_,_,hδiπ⟩:=physicalWindowInteriorAngularMargin_bounds hrc hra
  obtain ⟨mi,hmi,hmicap,ri0,hri0,hri0m,hri0δ,ri,hri,hrim,hriδ,hri1,hrir,K,hK,Ni,hNi,Hi⟩:=
    fixedSpin_interior_physical_H_all_orders (A:=A) hΛ hJ hδi hδiπ
      (by positivity:0<min rh rc/32) m
  obtain ⟨Di,hDi,Wi⟩:=awayPhysical_regularTwist_Holder_of_raw (m:=m+1) (J:=J)
    hα hδi hδiπ hri (by linarith only [hriδ,hδi]) hNi
  obtain ⟨Ei,hEi,Vi⟩:=interiorPhysicalWindow_profile_reconstruction_uniform (m:=m+1)
    (δ:=δi) (N:=Ni) (hm:=hm) (hα:=hα) (hδ:=hδi) (hN:=hNi)
  let C:=Nc+Dc+Ec+Na+Da+Ea+Nh+Dh+Eh+Ni+Di+Ei
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro S T hS hT hAl hAr p hp k hk
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hμ:μmin≤S.μ:=(div_le_iff₀ Real.pi_pos).2 (Hε S hS hspin)
  have hk':k≤m+1:=hk.trans (Nat.le_succ _)
  have Hcover:=nativePhysicalWindow_finite_cover S hrc hra hrh hri hma hmh hmi
      (by linarith only [hmacap]) (by linarith only [hmhcap]) hmicap hp
  rcases Hcover with ⟨right,north,x,hx,_,_,hAx⟩|⟨north,c,x,hc,hc',hx,_,_,hAx⟩|
    ⟨right,d,x,hd,hd',hx,_,_,hAx⟩|⟨c,x,hc,hc1,hc1',hx,_,hAx⟩
  · let H:=(Hc S T hS hT hAl hAr right north).2.mono hrcR le_rfl
    have HW:=(Wc S T hT).1 right north H.twist_rep
    obtain ⟨HV,_⟩:=Vc S right north rc hrc (by linarith only [hrc1]) hμ hrcμ H.density_rep H.axial_rep
    have hx':x∈ball 0 rc:=closedBall_subset_ball (by linarith only [hrc]) hx
    have hj (f:OrbitPlane→ℝ) {B:ℝ}(hB:0≤B)
        (HF:LocalWindowHolderRep (m+1) (1/3) (f∘cornerPhysicalOrbit S right north∘euclideanPlane) rc B):
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖≤B:=by
      rw [←cornerWindow_affine_at_chart S right north hAx,←cornerWindow_affine_jet_norm S right north f k x]
      exact HF.jet_bound hB hk' hx'
    exact ⟨(hj S.a hNc H.sigma_rep).trans (by dsimp[C];linarith),
      (hj (nativeRegularFields S T).W hDc HW).trans (by dsimp[C];linarith),
      (hj S.v₀ hEc HV).trans (by dsimp[C];linarith)⟩
  · have H:=Ha S T hS hT hAl hAr north c hc hc'
    have HW:=(Wa S T hT).2 north c H.twist_rep
    obtain ⟨HV,_⟩:=Va S north c ra hra (by linarith only [hra1])
      (by linarith only [hram,hma,hc]) (by linarith only [hram,hma,hc']) H.density_rep H.axial_rep
    have hx':x∈ball 0 ra:=closedBall_subset_ball (by linarith only [hra]) hx
    have hj (f:OrbitPlane→ℝ) {B:ℝ}(hB:0≤B)
        (HF:LocalWindowHolderRep (m+1) (1/3) (f∘axisPhysicalOrbit S north c∘euclideanPlane) ra B):
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖≤B:=by
      rw [←axisWindow_affine_at_chart S north c hAx,←axisWindow_affine_jet_norm S north c f k x]
      exact HF.jet_bound hB hk' hx'
    exact ⟨(hj S.a hNa H.sigma_rep).trans (by dsimp[C];linarith),
      (hj (nativeRegularFields S T).W hDa HW).trans (by dsimp[C];linarith),
      (hj S.v₀ hEa HV).trans (by dsimp[C];linarith)⟩
  · let H:=(Hh S T hS hT hAl hAr right d hd hd').2.mono hrhR le_rfl
    have hdI:d∈Icc mh (Real.pi-mh):=⟨by linarith only [hmh,hd],by linarith only [hmh,hd']⟩
    have HW:=Wh S T hT (horizonTranslatedOrbit S right d∘euclideanPlane) 1 d hdI
      (fun z _=>by rfl) H.twist_rep
    obtain ⟨HV,_⟩:=Vh S right d rh r0 hrh (by linarith only [hrh1])
      (by linarith only [hrhR,hRhr]) hrhm hdI.1 hdI.2 hμ hrhμ H.density_rep H.axial_rep
    have hx':x∈ball 0 rh:=closedBall_subset_ball (by linarith only [hrh]) hx
    have hj (f:OrbitPlane→ℝ) {B:ℝ}(hB:0≤B)
        (HF:LocalWindowHolderRep (m+1) (1/3) (f∘horizonTranslatedOrbit S right d∘euclideanPlane) rh B):
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖≤B:=by
      rw [←horizonWindow_affine_at_chart S right d hAx,←horizonWindow_affine_jet_norm S right d f k x]
      exact HF.jet_bound hB hk' hx'
    exact ⟨(hj S.a hNh H.sigma_rep).trans (by dsimp[C];linarith),
      (hj (nativeRegularFields S T).W hDh HW).trans (by dsimp[C];linarith),
      (hj S.v₀ hEh HV).trans (by dsimp[C];linarith)⟩
  · have H:=Hi S T hS hT hAl hAr c hc hc1 hc1'
    have HW:=Wi S T hT (interiorAxialChart S c) 0 (c 0) hc (fun z _=>by
      rw [interiorAxialChart,nativeOpenAxisNormalChart_coords]
      simp [add_comm]) H.twist_rep
    obtain ⟨HV,_⟩:=Vi S c ri ri0 hri (by linarith only [hri1]) hrir.le
      (by linarith only [hriδ,hδi]) hc.1 hc.2
      (by linarith only [hrim,hmi,hc1]) (by linarith only [hrim,hmi,hc1']) H.density_rep H.axial_rep
    have hx':x∈ball 0 ri:=closedBall_subset_ball (by linarith only [hri]) hx
    have hj (f:OrbitPlane→ℝ) {B:ℝ}(hB:0≤B)
        (HF:LocalWindowHolderRep (m+1) (1/3) (f∘interiorAxialChart S c) ri B):
        ‖iteratedFDeriv ℝ k (physicalTargetScalar S f) (microscopicEuclidean (S.μ*p.1,p.2))‖≤B:=by
      rw [←interiorWindow_affine_at_chart S c hAx,←interiorWindow_affine_jet_norm S c f k x]
      exact HF.jet_bound hB hk' hx'
    exact ⟨(hj S.a hNi H.sigma_rep).trans (by dsimp[C];linarith),
      (hj (nativeRegularFields S T).W hDi HW).trans (by dsimp[C];linarith),
      (hj S.v₀ hEi HV).trans (by dsimp[C];linarith)⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
