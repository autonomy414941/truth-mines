/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalJetMeanZeroBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalRegularJetBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualWindowLogU0Reconstruction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowHolderAlgebra
import Mathlib.Tactic

/-! Genuine physical logarithmic jets, conditional on an explicit
upper modulus. Positive-order lapse jets use the logarithm normalized
at the very same chart origin; the time gauge therefore disappears
before derivative transport. -/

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
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.TimeScale
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem localWindow_add {m:ℕ}{α:ℝ≥0}{u v:E₂→ℝ}{r N M:ℝ}
    (hu:LocalWindowHolderRep m α u r N)(hv:LocalWindowHolderRep m α v r M):
    LocalWindowHolderRep m α (fun x=>u x+v x) r (N+M):=by
  obtain ⟨U,hU,hUn⟩:=hu
  obtain ⟨V,hV,hVn⟩:=hv
  refine ⟨U+V,?_,(norm_add_le _ _).trans (add_le_add hUn hVn)⟩
  intro x hx
  rw [BoundedHolder.add_apply,hU hx,hV hx]

private theorem local_logRho_positive_jet (S:Space){A:E₂→OrbitPlane}
    (As:ContDiff ℝ ∞ A){m:ℕ}{α:ℝ≥0}{r N M:ℝ}(hN:0≤N)(hM:0≤M)
    (hu:LocalWindowHolderRep m α (fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))) r N)
    (hv:LocalWindowHolderRep m α (regularLogV S∘A) r M)
    {k:ℕ}(hk:0<k)(hkm:k≤m){z:E₂}(hz:z∈ball 0 r):
    ‖iteratedFDeriv ℝ k (regularRhoLog S∘A) z‖≤N+M:=by
  let u:=fun x=>Real.log (S.u₀ (A x)/S.u₀ (A 0))
  let v:=regularLogV S∘A
  have us:ContDiff ℝ ∞ u:=((S.u₀_smooth.comp As).div_const _).log
    (fun x=>div_ne_zero (uProfile_pos S (A x)).ne' (uProfile_pos S (A 0)).ne')
  have vs:ContDiff ℝ ∞ v:=(regularLogV_smooth S).comp As
  have E:regularRhoLog S∘A=(fun x=>u x+v x+Real.log (S.u₀ (A 0))) :=by
    funext x
    change Real.log (S.u₀ (A x))+Real.log (S.v₀ (A x))=
      Real.log (S.u₀ (A x)/S.u₀ (A 0))+Real.log (S.v₀ (A x))+Real.log (S.u₀ (A 0))
    rw [Real.log_div (uProfile_pos S (A x)).ne' (uProfile_pos S (A 0)).ne']
    ring
  rw [E,positive_iteratedFDeriv_add_const (us.add vs) _ hk]
  exact (localWindow_add hu hv).jet_bound (add_nonneg hN hM) hkm hz

private theorem fixedSpin_v0_global_range {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃B≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀p:OrbitPlane,
      S.v₀ p∈Icc (Real.exp (-B)) (Real.exp B):=by
  obtain ⟨B,hB,H⟩:=fixedSpin_regularLogV_uniform_bound (A:=A) hΛ hJ hδ hδπ
  refine ⟨B,hB,?_⟩
  intro S T hS hT hAl hAr p
  have h:=reflected_jet_bound_of_principal (regularLogV_reflected S) 0
    (C:=B) (fun q hq=>by rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs];exact H S T hS hT hAl hAr q hq) p
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  obtain ⟨hl,hu⟩:=abs_le.mp h
  exact ⟨by rw [←Real.exp_log (vProfile_pos S p)];exact Real.exp_le_exp.mpr hl,
    by rw [←Real.exp_log (vProfile_pos S p)];exact Real.exp_le_exp.mpr hu⟩

theorem fixedSpin_physical_log_jets_of_modulus_cap {Λ J A δ μmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hμmax:0<μmax)(m:ℕ):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→S.μ≤μmax→∀p∈closedOrbitRect2,
      let x:=microscopicEuclidean (S.μ*p.1,p.2)
      (∀k≤m,‖iteratedFDeriv ℝ k (physicalTargetScalar S (regularLogV S)) x‖≤C)∧
      (∀k,0<k→k≤m→‖iteratedFDeriv ℝ k (physicalTargetScalar S (regularRhoLog S)) x‖≤C):=by
  obtain ⟨ε,hε,Hε⟩:=fixedSpin_modulus_floor hΛ hJ
  let μmin:=ε/Real.pi
  have hμmin:0<μmin:=div_pos hε Real.pi_pos
  obtain ⟨B,hB,HB⟩:=fixedSpin_v0_global_range (A:=A) hΛ hJ hδ hδπ
  have hα:(1/3:ℝ≥0)≤1:=by rw [←NNReal.coe_le_coe];norm_num
  have hm:0<m+1:=by omega
  let Kc:=euclideanNewtonHarnackConstant 4
  let Ka:=euclideanNewtonHarnackConstant 2
  have hKc:0<Kc:=euclideanNewtonHarnackConstant_pos 4
  have hKa:0<Ka:=euclideanNewtonHarnackConstant_pos 2
  obtain ⟨Rc,hRc,hRc1,Nc,hNc,Hc⟩:=fixedSpin_corner_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ m
  let rc:=min Rc (μmin/8)
  have hrc:0<rc:=lt_min hRc (by positivity)
  have hrcR:rc≤Rc:=min_le_left _ _
  have hrcμ:rc≤μmin/8:=min_le_right _ _
  have hrc1:rc≤1/16:=hrcR.trans hRc1
  obtain ⟨Ec,hEc,Vc⟩:=cornerPhysicalWindow_profile_reconstruction_uniform (N:=Nc) (μmin:=μmin) hm hα hNc hμmin
  obtain ⟨Lc,hLc,LVc⟩:=exists_localWindowHolderRep_log_uniform (b:=Real.exp B) hm hα
    (Real.exp_pos (-B)) hEc
  obtain ⟨Uc,hUc,LUc⟩:=cornerPhysicalWindow_logU0Ratio_uniform (a:=Kc⁻¹) (N:=Nc) (μmin:=μmin)
    hm hα hNc (inv_pos.mpr hKc) hμmin
  obtain ⟨ma,hma,hmacap,ra,hra,hram,hra1,Na,hNa,Ha⟩:=
    fixedSpin_axis_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ (by positivity:0<rc/32) m
  obtain ⟨Ea,hEa,Va⟩:=axisPhysicalWindow_profile_reconstruction_uniform hm hα hNa
  obtain ⟨La,hLa,LVa⟩:=exists_localWindowHolderRep_log_uniform (b:=Real.exp B) hm hα
    (Real.exp_pos (-B)) hEa
  obtain ⟨Ua,hUa,LUa⟩:=axisPhysicalWindow_logU0Ratio_uniform (a:=Ka⁻¹) (η:=ma) (μmin:=μmin) (μmax:=μmax)
    hm hα hNa (inv_pos.mpr hKa) hma hμmin hμmax
  obtain ⟨mh,hmh,hmhcap,r0,hr0,hr0m,Rh,hRh,hRhm,hRh1,hRhr,Nh,hNh,Hh⟩:=
    fixedSpin_horizon_physical_H_all_orders (A:=A) hΛ hJ hδ hδπ (by positivity:0<rc/32) m
  let rh:=min Rh (μmin/8)
  have hrh:0<rh:=lt_min hRh (by positivity)
  have hrhR:rh≤Rh:=min_le_left _ _
  have hrhμ:rh≤μmin/8:=min_le_right _ _
  have hrhm:rh≤mh/2:=hrhR.trans hRhm
  have hrh1:rh≤1/16:=hrhR.trans hRh1
  obtain ⟨Eh,hEh,Vh⟩:=horizonPhysicalWindow_profile_reconstruction_uniform (μmin:=μmin) (δ:=mh)
    hm hα hNh hμmin hmh
  obtain ⟨Lh,hLh,LVh⟩:=exists_localWindowHolderRep_log_uniform (b:=Real.exp B) hm hα
    (Real.exp_pos (-B)) hEh
  obtain ⟨Uh,hUh,LUh⟩:=horizonPhysicalWindow_logU0Ratio_uniform (a:=Ka⁻¹) (μmin:=μmin) (δ:=mh)
    hm hα hNh (inv_pos.mpr hKa) hμmin hmh
  let δi:=physicalWindowInteriorAngularMargin rc ra
  obtain ⟨hδi,_,_,_,hδiπ⟩:=physicalWindowInteriorAngularMargin_bounds hrc hra
  obtain ⟨mi,hmi,hmicap,ri0,hri0,hri0m,hri0δ,ri,hri,hrim,hriδ,hri1,hrir,K,hK,Ni,hNi,Hi⟩:=
    fixedSpin_interior_physical_H_all_orders (A:=A) hΛ hJ hδi hδiπ
      (by positivity:0<min rh rc/32) m
  obtain ⟨Ei,hEi,Vi⟩:=interiorPhysicalWindow_profile_reconstruction_uniform (δ:=δi) hm hα hNi hδi
  obtain ⟨Li,hLi,LVi⟩:=exists_localWindowHolderRep_log_uniform (b:=Real.exp B) hm hα
    (Real.exp_pos (-B)) hEi
  obtain ⟨Ui,hUi,LUi⟩:=interiorPhysicalWindow_logU0Ratio_uniform (a:=K⁻¹) (η:=mi) (μmin:=μmin) (μmax:=μmax)
    (δ:=δi) hm hα hNi (inv_pos.mpr (by linarith only [hK])) hmi hμmin hμmax hδi
  let C:=Lc+Uc+La+Ua+Lh+Uh+Li+Ui
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro S T hS hT hAl hAr hμM p hp
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hμ:μmin≤S.μ:=(div_le_iff₀ Real.pi_pos).2 (Hε S hS hspin)
  have HVrange:=HB S T hS hT hAl hAr
  have Hcover:=nativePhysicalWindow_finite_cover S hrc hra hrh hri hma hmh hmi
    (by linarith only [hmacap]) (by linarith only [hmhcap]) hmicap hp
  rcases Hcover with ⟨right,north,x,hx,_,_,hAx⟩|⟨north,c,x,hc,hc',hx,_,_,hAx⟩|
    ⟨right,d,x,hd,hd',hx,_,_,hAx⟩|⟨c,x,hc,hc1,hc1',hx,_,hAx⟩
  · let Ac:=cornerPhysicalOrbit S right north∘euclideanPlane
    let H:=(Hc S T hS hT hAl hAr right north).2.mono hrcR le_rfl
    obtain ⟨HV,_⟩:=Vc S right north rc hrc (by linarith only [hrc1]) hμ hrcμ H.density_rep H.axial_rep
    have V:LocalWindowHolderRep (m+1) (1/3) (regularLogV S∘Ac) rc Lc:=
      LVc _ rc HV (fun z _=>HVrange (Ac z))
    have U:=LUc S right north rc hrc (by linarith only [hrc1]) hμ hrcμ H.density_rep H.axial_rep
      (fun z hz=>(H.density_range z hz).1)
    have hx':x∈ball 0 rc:=closedBall_subset_ball (by linarith only [hrc]) hx
    constructor
    · intro k hk
      rw [←cornerWindow_affine_at_chart S right north hAx,←cornerWindow_affine_jet_norm S right north _ k x]
      exact (V.jet_bound hLc (hk.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
    · intro k hk hkm
      rw [←cornerWindow_affine_at_chart S right north hAx,←cornerWindow_affine_jet_norm S right north _ k x]
      exact (local_logRho_positive_jet S ((cornerPhysicalOrbit_smooth S right north).comp euclideanPlane.contDiff)
        hUc hLc U V hk (hkm.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
  · let Ac:=axisPhysicalOrbit S north c∘euclideanPlane
    have H:=Ha S T hS hT hAl hAr north c hc hc'
    obtain ⟨HV,_⟩:=Va S north c ra hra (by linarith only [hra1])
      (by linarith only [hram,hma,hc]) (by linarith only [hram,hma,hc']) H.density_rep H.axial_rep
    have V:LocalWindowHolderRep (m+1) (1/3) (regularLogV S∘Ac) ra La:=
      LVa _ ra HV (fun z _=>HVrange (Ac z))
    have U:=LUa S north c ra hra (by linarith only [hra1]) hram hμ hμM
      (by linarith only [hma,hc]) (by linarith only [hma,hc']) H.density_rep H.axial_rep
      (fun z hz=>(H.density_range z hz).1)
    have hx':x∈ball 0 ra:=closedBall_subset_ball (by linarith only [hra]) hx
    constructor
    · intro k hk
      rw [←axisWindow_affine_at_chart S north c hAx,←axisWindow_affine_jet_norm S north c _ k x]
      exact (V.jet_bound hLa (hk.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
    · intro k hk hkm
      rw [←axisWindow_affine_at_chart S north c hAx,←axisWindow_affine_jet_norm S north c _ k x]
      exact (local_logRho_positive_jet S ((axisPhysicalOrbit_smooth S north c).comp euclideanPlane.contDiff)
        hUa hLa U V hk (hkm.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
  · let Ac:=horizonTranslatedOrbit S right d∘euclideanPlane
    let H:=(Hh S T hS hT hAl hAr right d hd hd').2.mono hrhR le_rfl
    have hdI:d∈Icc mh (Real.pi-mh):=⟨by linarith only [hmh,hd],by linarith only [hmh,hd']⟩
    obtain ⟨HV,_⟩:=Vh S right d rh r0 hrh (by linarith only [hrh1])
      (by linarith only [hrhR,hRhr]) hrhm hdI.1 hdI.2 hμ hrhμ H.density_rep H.axial_rep
    have V:LocalWindowHolderRep (m+1) (1/3) (regularLogV S∘Ac) rh Lh:=
      LVh _ rh HV (fun z _=>HVrange (Ac z))
    have U:=LUh S right d rh r0 hrh (by linarith only [hrh1])
      (by linarith only [hrhR,hRhr]) hrhm hdI.1 hdI.2 hμ hrhμ H.density_rep H.axial_rep
      (fun z hz=>(H.density_range z hz).1)
    have hx':x∈ball 0 rh:=closedBall_subset_ball (by linarith only [hrh]) hx
    constructor
    · intro k hk
      rw [←horizonWindow_affine_at_chart S right d hAx,←horizonWindow_affine_jet_norm S right d _ k x]
      exact (V.jet_bound hLh (hk.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
    · intro k hk hkm
      rw [←horizonWindow_affine_at_chart S right d hAx,←horizonWindow_affine_jet_norm S right d _ k x]
      exact (local_logRho_positive_jet S ((horizonTranslatedOrbit_smooth S right d).comp euclideanPlane.contDiff)
        hUh hLh U V hk (hkm.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
  · let Ac:=interiorAxialChart S c
    have H:=Hi S T hS hT hAl hAr c hc hc1 hc1'
    obtain ⟨HV,_⟩:=Vi S c ri ri0 hri (by linarith only [hri1]) hrir.le
      (by linarith only [hriδ,hδi]) hc.1 hc.2
      (by linarith only [hrim,hmi,hc1]) (by linarith only [hrim,hmi,hc1']) H.density_rep H.axial_rep
    have V:LocalWindowHolderRep (m+1) (1/3) (regularLogV S∘Ac) ri Li:=
      LVi _ ri HV (fun z _=>HVrange (Ac z))
    have U:=LUi S c ri ri0 hri (by linarith only [hri1]) hrim hrir.le
      (by linarith only [hriδ,hδi]) hc.1 hc.2 hμ hμM
      (by linarith only [hmi,hc1]) (by linarith only [hmi,hc1']) H.density_rep H.axial_rep
      (fun z hz=>(H.density_range z hz).1)
    have As:ContDiff ℝ ∞ Ac:=(nativeOpenAxisNormalChart_smooth S true 0).comp (contDiff_id.add contDiff_const)
    have hx':x∈ball 0 ri:=closedBall_subset_ball (by linarith only [hri]) hx
    constructor
    · intro k hk
      rw [←interiorWindow_affine_at_chart S c hAx,←interiorWindow_affine_jet_norm S c _ k x]
      exact (V.jet_bound hLi (hk.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)
    · intro k hk hkm
      rw [←interiorWindow_affine_at_chart S c hAx,←interiorWindow_affine_jet_norm S c _ k x]
      exact (local_logRho_positive_jet S As hUi hLi U V hk (hkm.trans (Nat.le_succ _)) hx').trans (by dsimp[C];linarith)

/-- Actual order-six norm ceiling under the explicit prospective
upper modulus; this is exactly the remaining analytic norm input to
the fixed-spin chart compactness theorem. -/
theorem fixedSpin_meanZeroHolderSix_bound_of_modulus_cap {Λ J A δ μmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hμmax:0<μmax):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→S.μ≤μmax→
      ‖meanZeroHolderSix S T‖≤C:=by
  obtain ⟨B,hB,HB⟩:=fixedSpin_physical_regular_all_jets (A:=A) hΛ hJ hδ hδπ 7
  obtain ⟨D,hD,HD⟩:=fixedSpin_physical_log_jets_of_modulus_cap (A:=A) hΛ hJ hδ hδπ hμmax 7
  let M:=max B D
  refine ⟨2*((1+Real.pi)*M*(μmax+1)^7),by dsimp[M];positivity,?_⟩
  intro S T hS hT hAl hAr hμ
  apply meanZeroHolderSix_bound_of_physical_jets S T (hM:=hB.trans (le_max_left _ _)) hμ
  · intro p hp k hk hk7
    exact ((HD S T hS hT hAl hAr hμ p hp).2 k hk hk7).trans (le_max_right _ _)
  · intro p hp k hk
    exact ((HD S T hS hT hAl hAr hμ p hp).1 k hk).trans (le_max_right _ _)
  · intro p hp k hk
    exact ((HB S T hS hT hAl hAr p hp k hk).1).trans (le_max_left _ _)
  · intro p hp k hk
    exact ((HB S T hS hT hAl hAr p hp k hk).2.1).trans (le_max_left _ _)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
