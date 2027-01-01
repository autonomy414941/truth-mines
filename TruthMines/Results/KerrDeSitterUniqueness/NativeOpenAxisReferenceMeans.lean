/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import Mathlib.Tactic

/-! # Matching the actual ordinary-axis reference means

The compact reference disk lies strictly in the positive half of
the signed ordinary-axis chart, away from both horizons and both
axes. The previously established fixed-spin conformal and axial
bounds control the differences to the true logarithmic density
mean there. The density mean itself is not bounded or rescaled.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeOpenAxisReferenceDisk (r0:ℝ):Set E₂:=
  closedBall (microscopicEuclidean (0,(r0/128)/2)) ((r0/128)/8)

private theorem nativeOpenAxis_referenceDisk_geometry (S:Space)(north:Bool)
    {r0 δ c:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hc:c∈Icc (r0/4) (S.μ*Real.pi-r0/4)) {z:E₂}
    (hz:z∈nativeOpenAxisReferenceDisk r0):
    let R:=r0/128
    z∈ball (0:E₂) R∧
    z∈nativeOpenAxisChartDomain S c Real.pi∧
    nativeOpenAxisChart S north c z∈Exterior∧
    nativeOpenAxisChart S north c z∈Icc 0 Real.pi×ˢIcc (R/4) (Real.pi-R/4)∧
    nativeOpenAxisChart S north c z∈relativeAxisCollar north δ:=by
  let R:=r0/128
  let v:=microscopicEuclidean (0,R/2)
  have hR:0<R:=by dsimp [R]; positivity
  have hv:‖v‖=R/2:=by
    rw [PiLp.norm_eq_of_L2]
    simp [v,microscopicEuclidean,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs,
      abs_of_pos (show 0<R/2 by positivity)]
  have hd:‖z-v‖≤R/8:=by
    simpa only [mem_closedBall,dist_eq_norm] using (show z∈closedBall v (R/8) from hz)
  have hx:|z 0|≤R/8:=by
    have H:|z 0|≤‖z-v‖:=by
      simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (0:Fin 2)
    exact H.trans hd
  have hy:|z 1-R/2|≤R/8:=by
    have H:|z 1-R/2|≤‖z-v‖:=by
      simpa [v,microscopicEuclidean,PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z-v) (1:Fin 2)
    exact H.trans hd
  have hY: R/4≤z 1 ∧ z 1≤5*R/8:=by
    have H:=abs_le.mp hy
    constructor <;> linarith
  have hy0:0<z 1:=by linarith
  have hyπ:z 1<Real.pi:=by dsimp [R] at hY; linarith [hY.2,hry,Real.pi_pos]
  have hyδ:z 1≤δ:=by dsimp [R] at hY; linarith [hY.2,hrδ]
  have hyaway:z 1≤Real.pi-R/4:=by dsimp [R] at hY ⊢; linarith [hY.2,hry,Real.pi_pos]
  have hX:0<c+z 0∧c+z 0<S.μ*Real.pi:=by
    have H:=abs_le.mp hx
    dsimp [R] at H
    constructor <;> linarith [hc.1,hc.2,H.1,H.2]
  have hball:z∈ball (0:E₂) R:=by
    rw [mem_ball,dist_zero_right,show z=(z-v)+v by abel]
    exact (norm_add_le _ _).trans_lt (by rw [hv]; linarith)
  have hDom:z∈nativeOpenAxisChartDomain S c Real.pi:=⟨hX.1,hX.2,by rw [abs_of_pos hy0]; exact hyπ⟩
  have hxChart:(c+z 0)/S.μ∈Ioo (0:ℝ) Real.pi:=
    ⟨div_pos hX.1 S.μ_pos,(div_lt_iff₀ S.μ_pos).mpr (by linarith [hX.2])⟩
  refine ⟨hball,hDom,?_,?_,?_⟩
  · rw [nativeOpenAxisChart_coords]
    refine ⟨hxChart,?_⟩
    cases north <;> simp <;> constructor <;> linarith
  · rw [nativeOpenAxisChart_coords]
    refine ⟨Ioo_subset_Icc_self hxChart,?_⟩
    dsimp [R] at hY hyaway
    cases north <;> simp <;> constructor <;> linarith [hY.1,hyaway]
  · rw [nativeOpenAxisChart_coords]
    refine ⟨Ioo_subset_Icc_self hxChart,?_⟩
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;>
      constructor <;> linarith

private theorem reference_mean_abs_bound {D:Set E₂} {u:E₂→ℝ}{C:ℝ}
    (hD:MeasurableSet D)(hvol:0<(volume:Measure E₂).real D)
    (hvoltop:volume D≠⊤)(hu:IntegrableOn u D)
    (hC:∀z∈D,|u z|≤C):
    |(∫ z in D,u z)/(volume:Measure E₂).real D|≤C:=by
  rw [abs_div,abs_of_pos hvol]
  apply (div_le_iff₀ hvol).mpr
  calc
    _≤∫z in D,|u z|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=(volume:Measure E₂).restrict D) u
    _≤∫_z in D,C:=setIntegral_mono_on hu.abs (integrableOn_const hvoltop) hD hC
    _=C*(volume:Measure E₂).real D:=by simp [mul_comm]

/-- The true ordinary-axis reference means are anchored by the
fixed-spin conformal and axial bounds. There is no assumption on
the magnitude of the logarithmic density mean, and no conformal
or orbit rescaling is performed. -/
theorem nativeOpenAxis_reference_mean_matching {Λ J A r0 δ B:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (_hδ:0<δ)(_hδπ:δ<Real.pi)(_hB:0≤B):
    ∃C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → (r0≤S.μ*Real.pi/2) →
      ∀north c,c∈Icc (r0/4) (S.μ*Real.pi-r0/4)→
      (∀z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B)→
      let D:=nativeOpenAxisReferenceDisk r0
      let W:=nativeOpenAxisReflectedW S T north c B
      let σ:=nativeOpenAxisReflectedSigma S north c
      let a:=nativeAxisLogLapse S∘nativeOpenAxisChart S north c
      let p:=(fun z=>Real.log (S.V z))∘nativeOpenAxisChart S north c
      let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
      let mean:=fun u:E₂→ℝ=>(∫z in D,u z)/(volume:Measure E₂).real D
      let m:=mean f
      0<(volume:Measure E₂).real D∧
      IntegrableOn W D∧IntegrableOn a D∧IntegrableOn p D∧IntegrableOn σ D∧IntegrableOn f D∧
      (∀z∈D,|W z-f z|≤C∧|a z-f z|≤C)∧
      |mean W-m|≤C∧|mean a-m|≤C∧|mean σ|≤C∧|mean p|≤C:=by
  let R:=r0/128
  let ε:=R/4
  have hR:0<R:=by dsimp [R]; positivity
  have hε:0<ε:=by dsimp [ε]; positivity
  have hεπ:ε<Real.pi/2:=by dsimp [ε,R]; linarith [hry,Real.pi_pos]
  obtain ⟨Cσ,hCσ,Hσ⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hε hεπ
  obtain ⟨Cp,hCp,Hp⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hε hεπ
  let Cb:=(1+axisSquareEta B)*B^2
  have hη:0<axisSquareEta B:=axisSquareEta_pos B
  have hCb:0≤Cb:=by dsimp [Cb]; positivity
  let C:=Cσ+Cp+Cb
  have hC:0≤C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S T hS hT hL hRight _hrx north c hc hb
  let D:=nativeOpenAxisReferenceDisk r0
  let chart:=nativeOpenAxisChart S north c
  let W:=nativeOpenAxisReflectedW S T north c B
  let σ:=nativeOpenAxisReflectedSigma S north c
  let a:=nativeAxisLogLapse S∘chart
  let p:=(fun z=>Real.log (S.V z))∘chart
  let f:=(fun z=>Real.log (S.U z*S.V z))∘chart
  let b:=nativeAxisNormalizedTwist S T north∘chart
  let m:=fun u:E₂→ℝ=>(∫z in D,u z)/(volume:Measure E₂).real D
  have hgeom(z:E₂)(hz:z∈D):=nativeOpenAxis_referenceDisk_geometry S north hr hry hrδ hc hz
  have hD:IsCompact D:=isCompact_closedBall _ _
  have hDm:MeasurableSet D:=hD.measurableSet
  have hvol:0<(volume:Measure E₂).real D:=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ (show 0<R/8 by positivity)).ne' measure_closedBall_lt_top.ne
  have hvoltop:volume D≠⊤:=measure_closedBall_lt_top.ne
  have hchart:ContDiff ℝ ∞ chart:=nativeOpenAxisChart_smooth S north c
  have hWc:ContinuousOn W D:=fun z hz=>
    (nativeOpenAxisReflectedW_smoothAt S T north c B (hgeom z hz).2.1).continuousAt.continuousWithinAt
  have hσc:ContinuousOn σ D:=(nativeOpenAxisReflectedSigma_smooth S north c).continuous.continuousOn
  have hac:ContinuousOn a D:=by
    intro z hz
    have hu:=U_pos S (hgeom z hz).2.2.1
    exact (((U_smooth S).contDiffAt.log hu.ne').comp z hchart.contDiffAt).continuousAt.continuousWithinAt
  have hpc:ContinuousOn p D:=by
    intro z hz
    have hv:=V_pos S (hgeom z hz).2.2.1
    exact (((V_smooth S).contDiffAt.log hv.ne').comp z hchart.contDiffAt).continuousAt.continuousWithinAt
  have hfc:ContinuousOn f D:=by
    intro z hz
    have hu:=U_pos S (hgeom z hz).2.2.1
    have hv:=V_pos S (hgeom z hz).2.2.1
    exact (((((U_smooth S).mul (V_smooth S)).contDiffAt).log (mul_ne_zero hu.ne' hv.ne')).comp z
      hchart.contDiffAt).continuousAt.continuousWithinAt
  have hWi:IntegrableOn W D:=hWc.integrableOn_compact hD
  have hσi:IntegrableOn σ D:=hσc.integrableOn_compact hD
  have hai:IntegrableOn a D:=hac.integrableOn_compact hD
  have hpi:IntegrableOn p D:=hpc.integrableOn_compact hD
  have hfi:IntegrableOn f D:=hfc.integrableOn_compact hD
  have hσ(z:E₂)(hz:z∈D):|σ z|≤Cσ:=
    Hσ S T hS hT hL hRight (chart z) (hgeom z hz).2.2.2.1
  have hp(z:E₂)(hz:z∈D):|p z|≤Cp:=by
    have hv:=V_pos S (hgeom z hz).2.2.1
    obtain ⟨hlo,hup⟩:=Hp S T hS hT hL hRight (chart z) (hgeom z hz).2.2.2.1
    exact abs_le.mpr ⟨hlo,by
      change Real.log (S.V (chart z))≤Cp
      linarith [Real.log_le_sub_one_of_pos hv]⟩
  have hfp(z:E₂)(hz:z∈D):f z=a z+p z:=by
    have hu:=U_pos S (hgeom z hz).2.2.1
    have hv:=V_pos S (hgeom z hz).2.2.1
    change Real.log (S.U (chart z)*S.V (chart z))=
      Real.log (S.U (chart z))+Real.log (S.V (chart z))
    exact Real.log_mul hu.ne' hv.ne'
  let F:=fun z=>Real.log (1+(b z)^2)+axisSquareEta B*(b z)^2
  have hF(z:E₂)(hz:z∈D):0≤F z∧F z≤Cb:=by
    have hbb:|b z|≤B:=hb (chart z) (hgeom z hz).2.2.2.2
    have hb2:b z^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbb 2
    have H:Real.log (1+b z^2)≤b z^2:=by
      linarith [Real.log_le_sub_one_of_pos (show 0<1+b z^2 by positivity)]
    have H0:0≤Real.log (1+b z^2):=Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
    dsimp [F,Cb]
    constructor
    · positivity
    · nlinarith only [H,hb2,mul_le_mul_of_nonneg_left hb2 hη.le]
  have hWdiff(z:E₂)(hz:z∈D):|W z-f z|≤C:=by
    have H:W z-f z=σ z-p z-F z:=by
      rw [hfp z hz]
      dsimp [W,nativeOpenAxisReflectedW,nativeAxisSquarePotential,nativeAxisBasePotential,σ,
        nativeOpenAxisReflectedSigma,a,p,F,b,chart]
      ring
    rw [H]
    have L:=abs_le.mp (hσ z hz)
    have P:=abs_le.mp (hp z hz)
    have X:=hF z hz
    apply abs_le.mpr
    dsimp [C]
    constructor <;> linarith only [L.1,L.2,P.1,P.2,X.1,X.2,hCb]
  have hadiff(z:E₂)(hz:z∈D):|a z-f z|≤C:=by
    rw [hfp z hz,show a z-(a z+p z)=-p z by ring,abs_neg]
    exact (hp z hz).trans (by dsimp [C]; linarith)
  have hσB(z:E₂)(hz:z∈D):|σ z|≤C:=(hσ z hz).trans (by dsimp [C]; linarith)
  have hpB(z:E₂)(hz:z∈D):|p z|≤C:=(hp z hz).trans (by dsimp [C]; linarith)
  have hMeanDiff (v:E₂→ℝ)(hv:IntegrableOn v D)(H:∀z∈D,|v z-f z|≤C):
      |m v-m f|≤C:=by
    dsimp [m]
    rw [←sub_div,←integral_sub hv hfi]
    exact reference_mean_abs_bound hDm hvol hvoltop (hv.sub hfi) H
  exact ⟨hvol,hWi,hai,hpi,hσi,hfi,fun z hz=>⟨hWdiff z hz,hadiff z hz⟩,
    hMeanDiff W hWi hWdiff,hMeanDiff a hai hadiff,
    reference_mean_abs_bound hDm hvol hvoltop hσi hσB,
    reference_mean_abs_bound hDm hvol hvoltop hpi hpB⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
