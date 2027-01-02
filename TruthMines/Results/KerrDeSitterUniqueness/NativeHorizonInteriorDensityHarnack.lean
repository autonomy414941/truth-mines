/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityHarnackWindow
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalUnitWindowPotential
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonDensityHarnack
import Mathlib.Tactic

/-! # Noncircular physical horizon and interior Harnack

The horizon potential is truncated on the actual inward pullback of
a principal clipped unit window. The interior uses the existing
away-axis conformal-factor bound and genuine planar Harnack formula.
All domain margins are explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem horizon_flat_potential_physical_eq (S:Space)(right:Bool)(z:E₂):
    nativeOpenHorizonFlatPotential S right z=
      physicalUnitPotential S (horizonAffine (if right then S.μ*Real.pi else 0) 0 right z):=by
  have H:=horizonAffine_coords (if right then S.μ*Real.pi else 0) 0 right z
  have E:horizonOrbit S right (euclideanPlane z)=
      physicalTargetPoint S (horizonAffine (if right then S.μ*Real.pi else 0) 0 right z):=by
    apply Prod.ext
    · change (if right then Real.pi-z 0/S.μ else z 0/S.μ)=
        (horizonAffine (if right then S.μ*Real.pi else 0) 0 right z) 0/S.μ
      rw [H.1]
      cases right
      · simp
      · simp
        field_simp [S.μ_pos.ne']
        ring
    · change z 1=(horizonAffine (if right then S.μ*Real.pi else 0) 0 right z) 1
      rw [H.2,zero_add]
  unfold nativeOpenHorizonFlatPotential horizonDensityPotential physicalUnitPotential
  rw [E]

theorem fixedSpin_horizon_physical_density_harnack_with_radius_cap {Λ J A Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (right:Bool)(c:ℝ),4*R≤c→c+4*R≤Real.pi→
      let z0:=nativeOpenHorizonCenter4 c
      ball z0 (4*R)⊆horizonDensityDomain4 S ∧
      ∃V:Euclidean 2→ℝ,Measurable V∧(∀x,0≤V x)∧
        flatPotentialMomentThreeHalves V≤ENNReal.ofReal N∧
        EqOn (V∘radialSignedFlatProjection 1) (horizonDensityPotential4 S right)
          (ball z0 (4*R)) ∧
        ∀z∈closedBall z0 R,
          horizonDensityLift4 S right z0/euclideanNewtonHarnackConstant 2≤
            horizonDensityLift4 S right z∧
          horizonDensityLift4 S right z≤euclideanNewtonHarnackConstant 2*
            horizonDensityLift4 S right z0:=by
  obtain ⟨N,hN,Hmom⟩:=fixedSpin_physical_full_unit_potential_moment (A:=A) hΛ hJ
  obtain ⟨ε,hε,Hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨K,hK,HK⟩:=radialSignedFlatProjection_kernel_bounds 1
  obtain ⟨Rsmall,hRsmall,Hsmall⟩:=flatLift_newton_smallness (p:=2) (by norm_num)
    hK.le hN (radialSignedFlatProjection_measurable 1) HK
  let R:=min Rcap (min Rsmall (min (1/8) (ε/8)))
  have hR:0<R:=by dsimp[R];positivity
  have hRs:R≤Rsmall:=(min_le_right _ _).trans (min_le_left _ _)
  have hR1:4*R<1:=by
    have H:R≤1/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hRε:4*R<ε:=by
    have H:R≤ε/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨R,hR,min_le_left _ _,N,hN,?_⟩
  intro S T hS hT hAl hAr right c hc hc' z0
  have hspin:actualSpin S=J:=(T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).trans hT
  have hL:ε≤S.μ*Real.pi:=Hfloor S hS hspin
  let L:=S.μ*Real.pi
  let a:=if right then L else 0
  let x0:=if right then L-1 else 0
  let W:=physicalFullUnitWindow S x0
  let e:=horizonAffineEquiv a 0 right
  let P:=e ⁻¹' W
  let Q:=physicalUnitPotential S
  let V:=P.indicator (Q∘e)
  have hQ0:∀x,0≤Q x:=fun x=>by unfold Q physicalUnitPotential;have h:=S.Λ_pos;positivity
  have hQm:Measurable Q:=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous)))).measurable
  have hWm:MeasurableSet W:=(cornerPackedRect_compact _ _ _ _).measurableSet
  have hPm:MeasurableSet P:=e.measurable hWm
  have hVm:Measurable V:=(hQm.comp e.measurable).indicator hPm
  have hV0(x:E₂):0≤V x:=by unfold V;by_cases hx:x∈P <;> simp [hx,hQ0]
  have H:=Hmom S T hS hT hAl hAr x0
  have E:(fun x=>|physicalUnitPotential S x|^(3/2:ℝ))=fun x=>Q x^(3/2:ℝ):=by
    funext x;rw [abs_of_nonneg (hQ0 x)]
  have hI:IntegrableOn (fun x=>Q x^(3/2:ℝ)) W:=E ▸ H.1
  have hInt:(∫ x in W,Q x^(3/2:ℝ))≤N:=E ▸ H.2.1
  have hmp:MeasurePreserving e volume volume:=horizonAffine_preserving a 0 right
  have hIp:IntegrableOn (fun z=>(Q∘e) z^(3/2:ℝ)) P:=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hI
  have hVmo:flatPotentialMomentThreeHalves V≤ENNReal.ofReal N:=by
    rw [show V=P.indicator (Q∘e) from rfl,
      flatPotentialMomentThreeHalves_indicator (Q:=Q∘e) hPm (fun x=>hQ0 (e x)) hIp]
    apply ENNReal.ofReal_le_ofReal
    change (∫ z in e ⁻¹' W,(fun w=>Q w^(3/2:ℝ)) (e z))≤N
    rw [←e.measurableEmbedding.setIntegral_map (fun w=>Q w^(3/2:ℝ)) W,hmp.map_eq]
    exact hInt
  have hcoords(z:E₄):(radialSignedFlatProjection 1 z) 0=‖radialProj4 z‖∧
      (radialSignedFlatProjection 1 z) 1=z 3:=by
    rw [radialSignedFlatProjection4_eq]
    exact ⟨rfl,rfl⟩
  have hsub:ball z0 (4*R)⊆horizonDensityDomain4 S:=by
    intro z hz
    have Hd:=nativeOpenHorizonCenter4_norms c z
    have hrho:‖radialProj4 z‖<4*R:=Hd.1.trans_lt (mem_ball.mp hz)
    have hy:=abs_lt.mp (Hd.2.trans_lt (mem_ball.mp hz))
    change ‖radialProj4 z‖<S.μ*Real.pi∧z 3∈Ioo (0:ℝ) Real.pi
    exact ⟨hrho.trans (hRε.trans_le hL),by constructor <;> linarith⟩
  have heq:EqOn (V∘radialSignedFlatProjection 1) (horizonDensityPotential4 S right)
      (ball z0 (4*R)):=by
    intro z hz
    let w:=radialSignedFlatProjection 1 z
    have Hd:=nativeOpenHorizonCenter4_norms c z
    have hrho:‖radialProj4 z‖<4*R:=Hd.1.trans_lt (mem_ball.mp hz)
    have hzr:‖radialProj4 z‖<L:=hrho.trans (hRε.trans_le hL)
    have hy:=abs_lt.mp (Hd.2.trans_lt (mem_ball.mp hz))
    have hwP:w∈P:=by
      change horizonAffine a 0 right w∈W
      change (horizonAffine a 0 right w) 0∈Icc (max x0 0) (min (x0+1) L)∧
        (horizonAffine a 0 right w) 1∈Icc 0 Real.pi
      rw [(horizonAffine_coords a 0 right w).1,(horizonAffine_coords a 0 right w).2]
      change a+(if right then -w 0 else w 0)∈Icc (max x0 0) (min (x0+1) L)∧
        0+w 1∈Icc 0 Real.pi
      rw [show w 0=‖radialProj4 z‖ from (hcoords z).1,show w 1=z 3 from (hcoords z).2]
      refine ⟨?_,by constructor <;> linarith⟩
      cases right
      · change 0+‖radialProj4 z‖∈Icc (max 0 0) (min (0+1) L)
        refine ⟨max_le (by linarith [norm_nonneg (radialProj4 z)]) (by linarith [norm_nonneg (radialProj4 z)]),le_min (by linarith) (by linarith)⟩
      · dsimp [a,x0]
        refine ⟨max_le (by linarith) (by linarith),le_min (by linarith [norm_nonneg (radialProj4 z)]) (by linarith [norm_nonneg (radialProj4 z)])⟩
    change V w=_
    rw [show V w=Q (e w) from indicator_of_mem hwP _]
    change physicalUnitPotential S (horizonAffine a 0 right w)=_
    rw [←horizon_flat_potential_physical_eq S right w]
    change horizonDensityPotential S right (euclideanPlane w)=horizonDensityPotential S right (radialPoint4 z)
    rw [show w=microscopicEuclidean (radialPoint4 z) from radialSignedFlatProjection4_eq z,
      microscopicEuclidean_plane]
  refine ⟨hsub,V,hVm,hV0,hVmo,heq,?_⟩
  exact positive_euclidean_newton_harnack (p:=2) (by norm_num) hR z0
    (horizonDensityLift4 S right) (V∘radialSignedFlatProjection 1)
    (horizonDensityLift4_smooth S right).contDiffOn
    (fun z hz=>⟨horizonDensityLift4_pos S right (hsub hz),hV0 _,
      by rw [heq hz];simpa only [neg_mul] using horizonDensityLift4_equation S T right (hsub hz)⟩)
    (fun z _ s hs hsR=>Hsmall V hVm hV0 hVmo z s hs (hsR.trans hRs))

theorem fixedSpin_horizon_physical_density_harnack {Λ J A:ℝ}
    (hΛ:0<Λ)(hJ:J≠0):
    ∃R>0,∃N≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (right:Bool)(c:ℝ),4*R≤c→c+4*R≤Real.pi→
      let z0:=nativeOpenHorizonCenter4 c
      ball z0 (4*R)⊆horizonDensityDomain4 S ∧
      ∃V:Euclidean 2→ℝ,Measurable V∧(∀x,0≤V x)∧
        flatPotentialMomentThreeHalves V≤ENNReal.ofReal N∧
        EqOn (V∘radialSignedFlatProjection 1) (horizonDensityPotential4 S right)
          (ball z0 (4*R)) ∧
        ∀z∈closedBall z0 R,
          horizonDensityLift4 S right z0/euclideanNewtonHarnackConstant 2≤
            horizonDensityLift4 S right z∧
          horizonDensityLift4 S right z≤euclideanNewtonHarnackConstant 2*
            horizonDensityLift4 S right z0:=by
  obtain ⟨R,hR,_,N,hN,H⟩:=fixedSpin_horizon_physical_density_harnack_with_radius_cap
    (A:=A) (Rcap:=1) hΛ hJ (by norm_num)
  exact ⟨R,hR,N,hN,H⟩


/-- Interior chart with the true signed physical normal-first
coordinates, which are an isometric permutation of the physical plane.
The original scalar density is not replaced by a divided boundary field. -/
theorem fixedSpin_interior_physical_density_harnack_with_radius_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧∃K≥1,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*R≤c 1→c 1+2*R≤S.μ*Real.pi→
      let u:=nativeOpenAxisNormalDensity S true 0
      ∀z∈closedBall c R,u c/K≤u z∧u z≤K*u c:=by
  obtain ⟨M,hM,HM⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ
    (δ:=δ/2) (by positivity) (by linarith)
  let R:=min Rcap (δ/4)
  have hRδ:R≤δ/4:=min_le_right _ _
  have hR:0<R:=by dsimp[R];positivity
  let N:=2*Λ*Real.exp (2*M)
  have hN:0≤N:=by dsimp[N];positivity
  obtain ⟨K,hK,HK⟩:=positive_potential_harnack_gradient hR hN
  refine ⟨R,hR,min_le_left _ _,K,hK,?_⟩
  intro S T hS hT hAl hAr c hc hc1 hc2 u
  let V:=nativeOpenAxisNormalPotential S true 0
  have H:=HK c u V (nativeOpenAxisNormalDensity_smooth S true 0).contDiffOn
    (nativeOpenAxisNormalPotential_smooth S true 0).contDiffOn
  have HP(x:E₂)(hx:x∈ball c (2*R)):0<u x∧0≤V x∧V x≤N∧Δ u x=-(V x*u x):=by
    have hx0:|x 0-c 0|<2*R:=by
      have H:|x 0-c 0|≤‖x-c‖:=by simpa only [PiLp.sub_apply] using microscopic_coordinate_abs_le (x-c) 0
      exact H.trans_lt (by simpa only [dist_eq_norm] using mem_ball.mp hx)
    have hx1:|x 1-c 1|<2*R:=by
      have H:|x 1-c 1|≤‖x-c‖:=by simpa only [PiLp.sub_apply] using microscopic_coordinate_abs_le (x-c) 1
      exact H.trans_lt (by simpa only [dist_eq_norm] using mem_ball.mp hx)
    have hp0:x 0∈Icc (δ/2) (Real.pi-δ/2):=by
      obtain ⟨l,h⟩:=abs_lt.mp hx0
      constructor <;> linarith [hc.1,hc.2,hRδ]
    have hp1:0<x 1∧x 1<S.μ*Real.pi:=by
      obtain ⟨l,h⟩:=abs_lt.mp hx1
      exact ⟨by linarith,by linarith⟩
    have hChart:nativeOpenAxisNormalChart S true 0 x=(x 1/S.μ,x 0):=by
      rw [nativeOpenAxisNormalChart_coords];simp
    have hExt:nativeOpenAxisNormalChart S true 0 x∈Exterior:=by
      rw [hChart]
      refine ⟨⟨div_pos hp1.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hp1.2)⟩,?_⟩
      constructor <;> linarith [hp0.1,hp0.2]
    have Hσ:=HM S T hS hT hAl hAr (nativeOpenAxisNormalChart S true 0 x)
      ⟨⟨hExt.1.1.le,hExt.1.2.le⟩,by rw [hChart];exact hp0⟩
    have hU:0<u x:=by
      unfold u nativeOpenAxisNormalDensity
      exact mul_pos (U_pos S hExt) (V_pos S hExt)
    have hV:0≤V x:=by unfold V nativeOpenAxisNormalPotential;have h:=S.Λ_pos;positivity
    have hVN:V x≤N:=by
      unfold V nativeOpenAxisNormalPotential N
      rw [hS]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(le_abs_self _).trans Hσ])) (by positivity)
    exact ⟨hU,hV,hVN,by simpa [u,V] using nativeOpenAxisNormalDensity_equation S T true 0 x⟩
  intro z hz
  exact ⟨(H HP z hz).1,(H HP z hz).2.1⟩

theorem fixedSpin_interior_physical_density_harnack {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,∃K≥1,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*R≤c 1→c 1+2*R≤S.μ*Real.pi→
      let u:=nativeOpenAxisNormalDensity S true 0
      ∀z∈closedBall c R,u c/K≤u z∧u z≤K*u c:=by
  obtain ⟨R,hR,_,K,hK,H⟩:=fixedSpin_interior_physical_density_harnack_with_radius_cap
    (A:=A) (Rcap:=1) hΛ hJ hδ hδπ (by norm_num)
  exact ⟨R,hR,K,hK,H⟩


end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
