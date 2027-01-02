/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisHalfPlaneSystem
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicStripEquations
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonRadialProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneWeightedSourceSup
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # The actual signed physical axis equation Eq-S

The existing reflected q equation holds on the whole longitudinal
band. Removing the literal logarithm of the positive inward
coordinate yields the regular axial logarithm, the strut-free
diameter value, and the exact singular-source cancellation
equation in both ordinary and horizon-corner axis charts.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The paper's regular v=log(V/Y) in the actual inward physical
axis chart, with its genuine signed continuation at Y=0. -/
def nativeUnitWindowAxialLog (S:Space)(north:Bool)(c:ℝ)(z:E₂):ℝ :=
  regularLogV S (nativeOpenAxisChart S north c z)+Real.log (sineRatio (z 1))

def nativeUnitWindowSigmaSum (S:Space)(north:Bool)(c:ℝ)(z:E₂):ℝ :=
  nativeOpenAxisReflectedSigma S north c z+nativeUnitWindowAxialLog S north c z

def nativeUnitWindowTwistEnergy (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(z:E₂):ℝ :=
  twistEnergy S T (nativeOpenAxisChart S north c z)

def nativeUnitWindowPotential (S:Space)(north:Bool)(c:ℝ)(z:E₂):ℝ :=
  2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)

def nativeUnitWindowAxisBand:Set E₂:={z : E₂ | |z 1|<Real.pi}

theorem nativeUnitWindowAxisBand_open:IsOpen nativeUnitWindowAxisBand:=
  isOpen_lt ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.abs) continuous_const

private theorem signedSineRatio_pos {y:ℝ}(hy:|y|<Real.pi):0<sineRatio y:=by
  by_cases h:0≤y
  · exact sineRatio_pos ⟨h,by simpa [abs_of_nonneg h] using hy⟩
  · rw [←sineRatio_even]
    exact sineRatio_pos ⟨by linarith,by simpa [abs_of_neg (lt_of_not_ge h)] using hy⟩

theorem nativeUnitWindowAxialLog_smoothOn (S:Space)(north:Bool)(c:ℝ):
    ContDiffOn ℝ ∞ (nativeUnitWindowAxialLog S north c) nativeUnitWindowAxisBand:=by
  have h₁:ContDiff ℝ ∞ (regularLogV S∘nativeOpenAxisChart S north c):=
    (regularLogV_smooth S).comp (nativeOpenAxisChart_smooth S north c)
  have h₂:ContDiff ℝ ∞ (fun z:E₂=>sineRatio (z 1)):=
    sineRatio_smooth.comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  exact h₁.contDiffOn.add (h₂.contDiffOn.log (fun z hz=>(signedSineRatio_pos hz).ne'))

theorem nativeUnitWindowSigmaSum_smoothOn (S:Space)(north:Bool)(c:ℝ):
    ContDiffOn ℝ ∞ (nativeUnitWindowSigmaSum S north c) nativeUnitWindowAxisBand:=
  (nativeOpenAxisReflectedSigma_smooth S north c).contDiffOn.add (nativeUnitWindowAxialLog_smoothOn S north c)

theorem nativeUnitWindowTwistEnergy_smooth (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (nativeUnitWindowTwistEnergy S T north c):=by
  unfold nativeUnitWindowTwistEnergy
  simp_rw [compactness_twist_energy]
  exact (((compactnessTwistX_smooth S T).pow 2).add ((compactnessTwistY_smooth S T).pow 2)).comp
    (nativeOpenAxisChart_smooth S north c)

theorem nativeUnitWindowTwistEnergy_nonneg (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)(z:E₂):
    0≤nativeUnitWindowTwistEnergy S T north c z:=by
  unfold nativeUnitWindowTwistEnergy
  rw [compactness_twist_energy]
  positivity

theorem nativeUnitWindowPotential_smooth (S:Space)(north:Bool)(c:ℝ):
    ContDiff ℝ ∞ (nativeUnitWindowPotential S north c):=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (nativeOpenAxisReflectedSigma_smooth S north c)))

theorem nativeUnitWindowPotential_pos (S:Space)(north:Bool)(c:ℝ)(z:E₂):
    0<nativeUnitWindowPotential S north c z:=by
  unfold nativeUnitWindowPotential
  have h:=S.Λ_pos
  positivity

theorem nativeUnitWindowAxialLog_even (S:Space)(north:Bool)(c:ℝ):
    nativeUnitWindowAxialLog S north c∘polarAffine 0 0 true=nativeUnitWindowAxialLog S north c:=by
  funext z
  have H:=congrFun (axis_native_even S north c (regularLogV S)
    (fun x y=>(regularLogV_reflected S x y).2.2)) z
  change regularLogV S (nativeOpenAxisChart S north c (polarAffine 0 0 true z))=
      regularLogV S (nativeOpenAxisChart S north c z) at H
  simp only [Function.comp_apply,nativeUnitWindowAxialLog,H]
  have h:polarAffine 0 0 true z 1= -z 1:=by simpa using (polarAffine_coords 0 0 true z).2
  rw [h,sineRatio_even]

/-- Both actual longitudinal horizon reflections preserve the
regular axial and conformal profiles. No restriction on the
central longitudinal coordinate is needed. -/
theorem nativeUnitWindow_axis_horizontal_reflect (S:Space)(north right:Bool)(c s y:ℝ):
    let s':=(if right then 2*S.μ*Real.pi else 0)-2*c-s
    nativeUnitWindowAxialLog S north c (microscopicEuclidean (s',y))=
      nativeUnitWindowAxialLog S north c (microscopicEuclidean (s,y)) ∧
    nativeOpenAxisReflectedSigma S north c (microscopicEuclidean (s',y))=
      nativeOpenAxisReflectedSigma S north c (microscopicEuclidean (s,y)):=by
  intro s'
  have E:(c+s')/S.μ=if right then 2*Real.pi-(c+s)/S.μ else -(c+s)/S.μ:=by
    cases right <;> simp [s'] <;> field_simp [S.μ_pos.ne'] <;> ring
  simp only [nativeUnitWindowAxialLog,nativeOpenAxisReflectedSigma,Function.comp_apply,nativeOpenAxisChart_coords]
  change regularLogV S ((c+s')/S.μ,if north then y else Real.pi-y)+Real.log (sineRatio y)=
    regularLogV S ((c+s)/S.μ,if north then y else Real.pi-y)+Real.log (sineRatio y) ∧
    S.a ((c+s')/S.μ,if north then y else Real.pi-y)=S.a ((c+s)/S.μ,if north then y else Real.pi-y)
  rw [E]
  cases right
  · simp only [Bool.false_eq_true,ite_false,neg_div]
    rw [(regularLogV_reflected S _ _).1,(S.a_reflected _ _).1]
    exact ⟨rfl,rfl⟩
  · simp only [ite_true]
    rw [(regularLogV_reflected S _ _).2.1,(S.a_reflected _ _).2.1]
    exact ⟨rfl,rfl⟩

/-- Strut-free trace on the whole reflected axis, including the
corners. The equality is literal for the original sigma. -/
theorem nativeUnitWindow_axis_trace (S:Space)(north:Bool)(c t:ℝ):
    nativeUnitWindowSigmaSum S north c (microscopicEuclidean (t,0))=
      2*nativeUnitWindowAxialLog S north c (microscopicEuclidean (t,0)):=by
  let y:ℝ:=if north then 0 else Real.pi
  let f:ℝ→ℝ:=fun x=>regularLogV S (x,y)-S.a (x,y)
  have e1(x:ℝ):f (-x)=f x:=by unfold f;rw [(regularLogV_reflected S x y).1,(S.a_reflected x y).1]
  have e2(x:ℝ):f (2*Real.pi-x)=f x:=by unfold f;rw [(regularLogV_reflected S x y).2.1,(S.a_reflected x y).2.1]
  obtain ⟨x,hx,hfold⟩:=reflected_fold e1 e2 ((c+t)/S.μ)
  have H:f x=0:=by
    obtain ⟨hn,hs⟩:=compactness_axis_values S hx
    cases north <;> simp [f,y,hn,hs]
  have J:f ((c+t)/S.μ)=0:=hfold.symm.trans H
  change regularLogV S ((c+t)/S.μ,y)-S.a ((c+t)/S.μ,y)=0 at J
  unfold nativeUnitWindowSigmaSum nativeUnitWindowAxialLog nativeOpenAxisReflectedSigma
  rw [Function.comp_apply,nativeOpenAxisChart_coords]
  simp only [show microscopicEuclidean (t,0) 0=t from rfl,show microscopicEuclidean (t,0) 1=0 from rfl,sub_zero]
  change S.a ((c+t)/S.μ,y)+
    (regularLogV S ((c+t)/S.μ,y)+Real.log (sineRatio 0))=
    2*(regularLogV S ((c+t)/S.μ,y)+Real.log (sineRatio 0))
  rw [sineRatio_zero,Real.log_one]
  linarith

private theorem nativeUnitWindow_p_eq (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {z:E₂}(hz:0<z 1)(hzπ:z 1<Real.pi):
    (actualTargetBackground S T).p (nativeOpenAxisChart S north c z)=
      Real.log (z 1)+nativeUnitWindowAxialLog S north c z:=by
  let x:=nativeOpenAxisChart S north c z
  have hyd:x.2=if north then z 1 else Real.pi-z 1:=by dsimp only [x];rw [nativeOpenAxisChart_coords]
  have hs:Real.sin x.2=Real.sin (z 1):=by rw [hyd];cases north <;> simp [Real.sin_pi_sub]
  have hR:0<sineRatio (z 1):=sineRatio_pos ⟨hz.le,hzπ⟩
  have hv:0<S.v₀ x:=vProfile_pos S x
  change Real.log ((nativeRegularFields S T).axial x)=_
  rw [nativeRegularFields_axial]
  change Real.log (Real.sin x.2*S.v₀ x)=_
  rw [hs,sineRatio_factor,Real.log_mul (mul_ne_zero hz.ne' hR.ne') hv.ne',Real.log_mul hz.ne' hR.ne']
  unfold nativeUnitWindowAxialLog regularLogV
  change _=Real.log (z 1)+(Real.log (S.v₀ x)+Real.log (sineRatio (z 1)))
  ring

private theorem normalLog_partial {z:E₂}(hz:0<z 1)(i:Fin 2):
    partialDeriv i (fun w:E₂=>Real.log (w 1)) z=
      if i=1 then (z 1)⁻¹ else 0:=by
  rw [target_partial_log (target_coord_diff 1 z) hz.ne',partialDeriv_coord]
  by_cases h:i=1 <;> simp [h,one_div]

private theorem normalLog_smoothAt {z:E₂}(hz:0<z 1):
    ContDiffAt ℝ ∞ (fun w:E₂=>Real.log (w 1)) z:=
  (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.contDiffAt.log hz.ne'

private theorem normalLog_laplacian {z:E₂}(hz:0<z 1):
    Δ (fun w:E₂=>Real.log (w 1)) z=-(z 1)⁻¹^2:=by
  rw [euclidean_laplacian_eq_partial_sum (normalLog_smoothAt hz),Fin.sum_univ_two]
  have O:IsOpen {w:E₂|0<w 1}:=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous
  have E0:partialDeriv 0 (fun w:E₂=>Real.log (w 1))=ᶠ[𝓝 z]fun _=>0:=by
    filter_upwards [O.mem_nhds hz] with w hw
    rw [normalLog_partial hw]
    simp
  have E1:partialDeriv 1 (fun w:E₂=>Real.log (w 1))=ᶠ[𝓝 z]fun w=>(w 1)⁻¹:=by
    filter_upwards [O.mem_nhds hz] with w hw
    rw [normalLog_partial hw]
    simp
  have H0:partialDeriv 0 (partialDeriv 0 (fun w:E₂=>Real.log (w 1))) z=0:=by
    change fderiv ℝ (partialDeriv 0 (fun w:E₂=>Real.log (w 1))) z (stdBasis 0)=0
    rw [E0.fderiv_eq]
    simp
  have H1:partialDeriv 1 (partialDeriv 1 (fun w:E₂=>Real.log (w 1))) z=
      partialDeriv 1 (fun w:E₂=>(w 1)⁻¹) z:=by
    change fderiv ℝ (partialDeriv 1 (fun w:E₂=>Real.log (w 1))) z (stdBasis 1)=
      fderiv ℝ (fun w:E₂=>(w 1)⁻¹) z (stdBasis 1)
    rw [E1.fderiv_eq]
  rw [H0,H1,target_partial_inv (target_coord_diff 1 z) hz.ne',partialDeriv_coord]
  simp

private theorem targetTwist_eq_band (S:Space)(T:GlobalTwist S){x:OrbitPlane}
    (hx:x∈microscopicPolarBand):
    (∑ i:Fin 2,(targetB S.μ (actualTargetBackground S T) i x)^2)=twistEnergy S T x:=by
  let A:=actualTargetBackground S T
  have hv:0<S.V x:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (vProfile_pos S x)
  have hp:A.p x=Real.log (S.V x):=by
    change Real.log ((nativeRegularFields S T).axial x)=_
    rw [nativeRegularFields_axial]
  rw [Fin.sum_univ_two]
  unfold targetB twistEnergy conformalDot
  change (d S.μ 0 A.Y x/(2*Real.exp (2*A.p x)))^2+
    (d S.μ 1 A.Y x/(2*Real.exp (2*A.p x)))^2=_
  rw [d0,d1,hp]
  have H:Real.exp (2*Real.log (S.V x))=S.V x^2:=by
    rw [show 2*Real.log (S.V x)=Real.log (S.V x)+Real.log (S.V x) by ring,
      Real.exp_add,Real.exp_log hv,pow_two]
  rw [H]
  change (S.μ⁻¹*orbD 0 T.Y x/(2*S.V x^2))^2+(orbD 1 T.Y x/(2*S.V x^2))^2=_
  simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
  field_simp [hv.ne']
  ring

/-- Literal Eq-S on the whole reflected longitudinal band and both
inward polar charts, with the exact inverse-height source. In
particular neither horizon is omitted or replaced by a proxy. -/
theorem nativeUnitWindow_sigmaSum_equation (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ)
    {z:E₂}(hz:0<z 1)(hzπ:z 1<Real.pi):
    Δ (nativeUnitWindowSigmaSum S north c) z=
      (-2*partialDeriv 1 (nativeUnitWindowAxialLog S north c) z)/(z 1)-
      gradSq (nativeUnitWindowAxialLog S north c) z-
      nativeUnitWindowTwistEnergy S T north c z-
      nativeUnitWindowPotential S north c z/2:=by
  let chart:=nativeOpenAxisChart S north c
  let x:=chart z
  let A:=actualTargetBackground S T
  let p:=A.p∘chart
  let q:=A.q∘chart
  let v:=nativeUnitWindowAxialLog S north c
  let w:=nativeUnitWindowSigmaSum S north c
  have hband:x∈microscopicPolarBand:=by
    unfold x chart microscopicPolarBand
    rw [nativeOpenAxisChart_coords]
    change (if north then z 1 else Real.pi-z 1)∈Ioo (0:ℝ) Real.pi
    cases north
    · exact ⟨by simp;linarith,by simp;linarith⟩
    · exact ⟨hz,hzπ⟩
  have hcs:ContDiffAt ℝ ∞ chart z:=(nativeOpenAxisChart_smooth S north c).contDiffAt
  have hps:ContDiffAt ℝ ∞ A.p x:=(microscopic_target_p_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hband)
  have hqs:ContDiffAt ℝ ∞ A.q x:=(microscopic_target_q_smooth S T).contDiffAt (microscopicPolarBand_open.mem_nhds hband)
  have hzband:z∈nativeUnitWindowAxisBand:=by change |z 1|<Real.pi;rw [abs_of_pos hz];exact hzπ
  have hvs:ContDiffAt ℝ ∞ v z:=(nativeUnitWindowAxialLog_smoothOn S north c).contDiffAt
    (nativeUnitWindowAxisBand_open.mem_nhds hzband)
  have hws:ContDiffAt ℝ ∞ w z:=(nativeUnitWindowSigmaSum_smoothOn S north c).contDiffAt
    (nativeUnitWindowAxisBand_open.mem_nhds hzband)
  have hpEq:p=ᶠ[𝓝 z]fun y=>Real.log (y 1)+v y:=by
    have O:IsOpen {y:E₂|y 1∈Ioo (0:ℝ) Real.pi}:=isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)
    filter_upwards [O.mem_nhds (show z 1∈Ioo (0:ℝ) Real.pi from ⟨hz,hzπ⟩)] with y hy
    exact nativeUnitWindow_p_eq S T north c hy.1 hy.2
  have hqEq:q=ᶠ[𝓝 z]fun y=>Real.log (y 1)+w y:=by
    filter_upwards [hpEq] with y hy
    change p y+nativeOpenAxisReflectedSigma S north c y=_
    unfold w nativeUnitWindowSigmaSum
    rw [hy]
    change _=Real.log (y 1)+(nativeOpenAxisReflectedSigma S north c y+v y)
    ring
  have hD(i:Fin 2):partialDeriv i p z=
      partialDeriv i v z+(if i=1 then (z 1)⁻¹ else 0):=by
    have E:partialDeriv i p z=partialDeriv i (fun y=>Real.log (y 1)+v y) z:=by
      unfold partialDeriv;rw [hpEq.fderiv_eq]
    rw [E,partialDeriv_add ((normalLog_smoothAt hz).differentiableAt (by simp)) (hvs.differentiableAt (by simp)),
      normalLog_partial hz];ring
  have hGrad:targetGradientDot S.μ A.p A.p x=gradSq p z:=by
    rw [←nativeOpenAxisChart_physicalGradientDot S north c (hps.differentiableAt (by simp)) (hps.differentiableAt (by simp))]
    unfold gradSq physicalGradientDot
    simp [p,chart,pow_two]
  have hL:Δ q z=laplacian S.μ A.q x:=nativeOpenAxisChart_laplacian S north c hqs
  have hEq:=microscopic_reflected_q_equation S T hband
  change laplacian S.μ A.q x= _ at hEq
  rw [←hL,hGrad,targetTwist_eq_band S T hband,actualTargetPotential_eq S T x] at hEq
  rw [(InnerProductSpace.laplacian_congr_nhds hqEq).eq_of_nhds] at hEq
  have hlog:=normalLog_smoothAt hz
  have hLadd:Δ (fun y=>Real.log (y 1)+w y) z=
      Δ (fun y:E₂=>Real.log (y 1)) z+Δ w z:=by
    change Δ ((fun y:E₂=>Real.log (y 1))+w) z=_
    rw [(hlog.of_le (by simp)).laplacian_add (hws.of_le (by simp))]
  rw [hLadd,normalLog_laplacian hz] at hEq
  unfold gradSq at hEq ⊢
  simp only [Fin.sum_univ_two] at hEq ⊢
  rw [hD 0,hD 1] at hEq
  simp only [show (0:Fin 2)≠1 by decide,ite_false,ite_true,add_zero] at hEq
  change Δ w z=_
  change -((z 1)⁻¹)^2+Δ w z=
    -((partialDeriv 0 v z)^2+(partialDeriv 1 v z+(z 1)⁻¹)^2)-
      nativeUnitWindowTwistEnergy S T north c z-S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z) at hEq
  change Δ w z=(-2*partialDeriv 1 v z)/(z 1)-
    ((partialDeriv 0 v z)^2+(partialDeriv 1 v z)^2)-
    nativeUnitWindowTwistEnergy S T north c z-nativeUnitWindowPotential S north c z/2
  unfold nativeUnitWindowPotential
  linear_combination (norm:=(simp only [div_eq_mul_inv];ring)) hEq

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
