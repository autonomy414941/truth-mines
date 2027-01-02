/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualDensityC1OfSigmaCap
import all TruthMines.Results.KerrDeSitterUniqueness.NativeActualDensityC1OfSigmaCap
public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
import all TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
import all TruthMines.Results.KerrDeSitterUniqueness.NativePlanarProductWeakPoisson
import Mathlib.Tactic

/-! # Actual interior normalized density via the constant-coordinate lift

The ordinary planar physical density is lifted into three-dimensional
Euclidean space by ignoring one coordinate. Its actual Laplacian,
Harnack interval, and bounded potential agree on the real admitted
ball. The signed planar field is then the exact linear isometric
section of the normalized lift. The conformal cap is still a premise.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ENNReal NNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual previously used 2+1 section, now exposed for the
pointwise bounded-source density argument. -/
def planarDensitySection3:E₂→L[ℝ]E₃:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1,0]
    map_add':=by intro x y;ext i;fin_cases i <;> simp
    map_smul':=by intro r x;ext i;fin_cases i <;> simp}:E₂→ₗ[ℝ]E₃).toContinuousLinearMap

private theorem planarDensitySection3_eq_incl:planarDensitySection3=planarIncl:=by
  ext x i
  fin_cases i <;> rfl

theorem planarDensitySection3_norm (x:E₂):‖planarDensitySection3 x‖=‖x‖:=by
  rw [planarDensitySection3_eq_incl,incl_norm]

theorem planarDensitySection3_opNorm:‖planarDensitySection3‖≤1:=by
  rw [planarDensitySection3_eq_incl];exact incl_opNorm

theorem planarDensitySection3_projection (x:E₂):radialProj (planarDensitySection3 x)=x:=by
  rw [planarDensitySection3_eq_incl]
  exact congrArg Prod.fst (split_join (x,0))

theorem planarDensity_proj_closedBall {c:E₂}{r:ℝ} {z:E₃}
    (hz:z∈closedBall (planarDensitySection3 c) r):radialProj z∈closedBall c r:=by
  rw [mem_closedBall,dist_eq_norm,←planarDensitySection3_projection c,←map_sub]
  exact (radialProj_norm_le _).trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)

theorem planarDensity_proj_ball {c:E₂}{r:ℝ} {z:E₃}
    (hz:z∈ball (planarDensitySection3 c) r):radialProj z∈ball c r:=by
  rw [mem_ball,dist_eq_norm,←planarDensitySection3_projection c,←map_sub]
  exact (radialProj_norm_le _).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)

/-- The original Harnack longitudinal margins are retained even
when the evaluation ball is reduced. The dimension-three lift
uses p=96 and gives the common exponent 15/16, also for the exact
planar section. -/
theorem fixedSpin_interior_physical_density_C1_of_sigma_cap_p96_with_margin_cap {Λ J A δ M Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin∧R≤δ/2∧R≤1∧∃K≥1,∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let q:=nativeOpenAxisNormalDensity S true 0
      let q3:=q∘radialProj
      let c3:=planarDensitySection3 c
      (∀z∈closedBall c R,nativeOpenAxisNormalChart S true 0 z∈Exterior)∧
      0<q c∧0<q3 c3∧
      NormalizedDensityC1DataAt (densityNormalizedAt q3 c3) c3 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c) c (R/32) K C L (15/16):=by
  obtain ⟨R0,hR0,hR0cap,K,hK,H⟩:=fixedSpin_interior_physical_density_harnack_with_radius_cap (A:=A) hΛ hJ hδ hδπ hcap
  let R:=min R0 (min (δ/2) 1)
  have hR:0<R:=by dsimp[R];positivity
  have hRR:R≤R0:=min_le_left _ _
  have hRδ:R≤δ/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hR1:R≤1:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,L,HC⟩:=normalizedDensity_C1_of_bounded_potential_at (n:=3) (by norm_num)
    (p:=96) (p':=96/95) (by norm_num) (Real.holderConjugate_iff.mpr (by norm_num))
    (α:=15/16) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num)
    hR hR1 hK (U:=2*Λ*Real.exp (2*M)) (by positivity)
  refine ⟨R0,hR0,hR0cap,R,hR,hRR,hRδ,hR1,K,hK,C,L,?_⟩
  intro S T hS hT hAl hAr hσ c hc hc1 hc2 q q3 c3
  let Q:=nativeOpenAxisNormalPotential S true 0
  let Q3:=Q∘radialProj
  have hDom:∀z∈closedBall c R,nativeOpenAxisNormalChart S true 0 z∈Exterior:=by
    intro z hz
    have hz0:|z 0-c 0|≤R:=by
      have HH:=microscopic_coordinate_abs_le (z-c) 0
      exact (by simpa only [PiLp.sub_apply] using HH : |z 0-c 0|≤‖z-c‖).trans
        (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    have hz1:|z 1-c 1|≤R:=by
      have HH:=microscopic_coordinate_abs_le (z-c) 1
      exact (by simpa only [PiLp.sub_apply] using HH : |z 1-c 1|≤‖z-c‖).trans
        (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    rw [nativeOpenAxisNormalChart_coords]
    simp only [zero_add,ite_true]
    refine ⟨⟨div_pos (by linarith [(abs_le.mp hz1).1]) S.μ_pos,
      (div_lt_iff₀ S.μ_pos).2 (by linarith [(abs_le.mp hz1).2])⟩,?_⟩
    exact ⟨by linarith [(abs_le.mp hz0).1,hc.1],by linarith [(abs_le.mp hz0).2,hc.2]⟩
  have hqc:0<q c:=by
    have hp:=hDom c (mem_closedBall_self hR.le)
    exact mul_pos (U_pos S hp) (V_pos S hp)
  have E:q3∘planarDensitySection3=q:=by
    funext z
    change q (radialProj (planarDensitySection3 z))=_
    rw [planarDensitySection3_projection]
  have hc3:q3 c3=q c:=congrFun E c
  have hqc3:0<q3 c3:=hc3.symm ▸ hqc
  have hs:ContDiff ℝ ∞ q3:=(nativeOpenAxisNormalDensity_smooth S true 0).comp radialProj.contDiff
  have hQs:ContDiff ℝ ∞ Q3:=(nativeOpenAxisNormalPotential_smooth S true 0).comp radialProj.contDiff
  have hcmp:∀z∈closedBall c3 R,q3 c3/K≤q3 z∧q3 z≤K*q3 c3:=by
    intro z hz
    have H0:=H S T hS hT hAl hAr c hc hc1 hc2
      (radialProj z) (closedBall_subset_closedBall hRR (planarDensity_proj_closedBall hz))
    rw [hc3]
    exact H0
  have hforce:∀z∈ball c3 R,0≤Q3 z∧Q3 z≤2*Λ*Real.exp (2*M)∧Δ q3 z= -Q3 z*q3 z:=by
    intro z hz
    have hp:=hDom (radialProj z) (ball_subset_closedBall (planarDensity_proj_ball hz))
    have hQ:=exponential_physical_cap S hΛ hS hσ
      (show nativeOpenAxisNormalChart S true 0 (radialProj z)∈closedOrbitRect2 from
        ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)
    refine ⟨hQ.1,hQ.2,?_⟩
    change Δ (q∘radialProj) z=_
    rw [constantLift_laplacian (nativeOpenAxisNormalDensity_smooth S true 0)]
    change Δ q (radialProj z)=_
    rw [nativeOpenAxisNormalDensity_equation S T true 0]
    simp [q3,Q3,Q,q]
  have HCq:=HC c3 q3 Q3 hs hQs hqc3 hcmp hforce
  have hu:ContDiff ℝ ∞ (densityNormalizedAt q3 c3):=hs.div_const _
  have HF:=NormalizedDensityC1DataAt.comp_section planarDensitySection3 planarDensitySection3_opNorm
    planarDensitySection3_norm (u:=densityNormalizedAt q3 c3) (c:=c) (r:=R/32) (C:=C) (L:=L) (α:=15/16)
    (by linarith : 0<K) hu HCq
  have Eq:densityNormalizedAt q3 c3∘planarDensitySection3=densityNormalizedAt q c:=by
    funext z
    change q3 (planarDensitySection3 z)/q3 c3=q z/q c
    rw [show q3 (planarDensitySection3 z)=q z from congrFun E z,hc3]
  rw [Eq] at HF
  exact ⟨hDom,hqc,hqc3,HCq,HF⟩

theorem fixedSpin_interior_physical_density_C1_of_sigma_cap_p96 {Λ J A δ M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃R>0,R≤margin∧R≤δ/2∧R≤1∧∃K≥1,∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let q:=nativeOpenAxisNormalDensity S true 0
      let q3:=q∘radialProj
      let c3:=planarDensitySection3 c
      (∀z∈closedBall c R,nativeOpenAxisNormalChart S true 0 z∈Exterior)∧
      0<q c∧0<q3 c3∧
      NormalizedDensityC1DataAt (densityNormalizedAt q3 c3) c3 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c) c (R/32) K C L (15/16):=by
  obtain ⟨margin,hm,_,R,hR,hRm,hRδ,hR1,K,hK,C,L,H⟩:=
    fixedSpin_interior_physical_density_C1_of_sigma_cap_p96_with_margin_cap (A:=A) (M:=M)
      (Rcap:=1) hΛ hJ hδ hδπ (by norm_num)
  exact ⟨margin,hm,R,hR,hRm,hRδ,hR1,K,hK,C,L,H⟩


end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
