/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCurrentGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfFlux
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
import Mathlib.Tactic

/-! # Matched current norm and inward half-disk coordinates

The pointwise bound uses the actual unweighted gradient and twist energy.
A translated, signed angular coordinate has inward normal index one,
so the boundary law is in the same coordinates as the half-disk
divergence theorem.  No annular mass estimate is assumed established.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem currentNorm_scale (c:ℝ)(F:Fin 2→OrbitPlane→ℝ)(z:OrbitPlane):
    currentNorm (fun i w=>c*F i w) z=|c| * currentNorm F z:=by
  rw [currentNorm_eq,currentNorm_eq]
  simp only [Fin.sum_univ_two]
  rw [show (c*F 0 z)^2+(c*F 1 z)^2=c^2*((F 0 z)^2+(F 1 z)^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

private theorem logCornerPull_gradient_norm (μ:ℝ){r0:ℝ}(hr:0<r0)(left north:Bool)
    {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (logCornerMap μ left north r0 z)):
    currentNorm (fun i=>orbD i (f∘logCornerMap μ left north r0)) z=
      logCornerRadius r0 z*currentNorm (fun i=>d μ i f) (logCornerMap μ left north r0 z):=by
  rw [←logCornerCurrentPull_norm μ hr left north (fun i=>d μ i f) z]
  obtain ⟨h0,h1⟩:=logCornerPull_gradient μ r0 left north hf
  rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,h0,h1,
    congrFun (logCornerCurrentPull_zero μ r0 left north _) z,
    congrFun (logCornerCurrentPull_one μ r0 left north _) z]
  congr 1
  ring

private theorem orbD_sub_const_local {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(c:ℝ)(i:Fin 2):
    orbD i (fun w=>f w-c) z=orbD i f z:=by
  unfold orbD
  rw [hf.hasFDerivAt.sub_const c |>.fderiv]

/-- Pointwise norm of the literally matched physical current.  The
density and the gradient in the bound are in the same normalization. -/
theorem logCornerMatchedCurrent_norm_le (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr:0<r0)(m:ℝ){z:OrbitPlane}
    (hz:logCornerMap S.μ left north r0 z∈Exterior){B:ℝ}
    (hb:|logCornerB S T left north r0 z|≤B):
    let R:=logCornerMatchedR S T left north r0 m
    let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
    currentNorm (logCornerMatchedCurrent S T left north upper r0 m) z≤
      currentNorm (fun i=>orbD i R) z+
        2*R z*(currentNorm (fun i=>orbD i f) z+B*Real.sqrt (logCornerTwistSource S T left north r0 z)):=by
  let p:=logCornerMap S.μ left north r0 z
  let R:=logCornerMatchedR S T left north r0 m
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let g:OrbitPlane→ℝ:=if upper then (fun w=>Real.log (S.V w)) else (fun w=>Real.log (S.U w))
  let c:=logCornerCurrentScale S left m
  let r:=logCornerRadius r0 z
  have hc:0<c:=logCornerCurrentScale_pos S left m
  have hr':0<r:=logCornerRadius_pos hr z
  have hgs:DifferentiableAt ℝ g p:=by
    cases upper
    · exact ((U_smooth S).contDiffAt.log (U_pos S hz).ne').differentiableAt (by simp)
    · exact ((V_smooth S).contDiffAt.log (V_pos S hz).ne').differentiableAt (by simp)
  have hgs':DifferentiableAt ℝ (g∘logCornerMap S.μ left north r0) z:=
    hgs.comp z ((logCornerMap_smooth S.μ left north r0).differentiable (by simp) z)
  have hgd:∀i,orbD i f z=orbD i (g∘logCornerMap S.μ left north r0) z:=by
    intro i
    cases upper
    · have H:f=fun w=>(g∘logCornerMap S.μ left north r0) w-(Real.log (logCornerKappa S left)+m/2):=by
        funext q
        change logCornerMatchedA S left north r0 m q=_
        unfold logCornerMatchedA logCornerA nativeAxisLogLapse g
        simp only [Bool.false_eq_true,ite_false,Function.comp_apply]
        ring
      rw [H,orbD_sub_const_local hgs']
    · have H:f=fun w=>(g∘logCornerMap S.μ left north r0) w-m/2:=by
        funext q
        change logCornerMatchedP S T left north r0 m q=_
        unfold logCornerMatchedP logCornerP g
        rw [actual_p_eq S T]
        rfl
      rw [H,orbD_sub_const_local hgs']
  have hg:currentNorm (fun i=>orbD i f) z=r*currentNorm (fun i=>d S.μ i g) p:=by
    calc
      _=currentNorm (fun i=>orbD i (g∘logCornerMap S.μ left north r0)) z:=by
        rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,hgd 0,hgd 1]
      _=_:=logCornerPull_gradient_norm S.μ hr left north hgs
  have hR: R z=c*nativeCurrentDensity S p:=congrFun (logCornerMatchedR_eq_currentScale S T left north r0 m) z
  have hd:currentNorm (fun i=>orbD i R) z=c*(r*currentNorm (fun i=>d S.μ i (nativeCurrentDensity S)) p):=by
    have hf':DifferentiableAt ℝ (nativeCurrentDensity S∘logCornerMap S.μ left north r0) z:=
      ((nativeCurrentDensity_smooth S).comp (logCornerMap_smooth S.μ left north r0)).differentiable (by simp) z
    have hD(i:Fin 2):orbD i R z=c*orbD i (nativeCurrentDensity S∘logCornerMap S.μ left north r0) z:=by
      unfold R
      rw [logCornerMatchedR_eq_currentScale]
      exact orbD_scale_local i c hf'
    calc
      _=currentNorm (fun i w=>c*orbD i (nativeCurrentDensity S∘logCornerMap S.μ left north r0) w) z:=by
        rw [currentNorm_eq,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two,hD 0,hD 1]
      _=_:=by
        rw [currentNorm_scale,abs_of_pos hc,
          logCornerPull_gradient_norm S.μ hr left north ((nativeCurrentDensity_smooth S).differentiable (by simp) p)]
  have ht:Real.sqrt (logCornerTwistSource S T left north r0 z)=
      r*Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) p):=by
    unfold logCornerTwistSource
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr'.le]
  have hnative:currentNorm (nativeEdgeConserved S T north upper) p≤
      currentNorm (fun i=>d S.μ i (nativeCurrentDensity S)) p+
        2*nativeCurrentDensity S p*(currentNorm (fun i=>d S.μ i g) p+
          B*Real.sqrt (targetTwistEnergy S.μ (actualTargetBackground S T) p)):=by
    cases upper
    · exact nativeAxisConserved_norm_le S T north hz hb
    · exact nativeHorizonConserved_norm_le S T north hz hb
  change currentNorm (logCornerMatchedCurrent S T left north upper r0 m) z≤currentNorm (fun i=>orbD i R) z+2*R z*(currentNorm (fun i=>orbD i f) z+B*Real.sqrt (logCornerTwistSource S T left north r0 z))
  rw [show logCornerMatchedCurrent S T left north upper r0 m=
      fun i w=>c*logCornerCurrentPull S.μ r0 left north (nativeEdgeConserved S T north upper) i w from rfl,
    currentNorm_scale,abs_of_pos hc,logCornerCurrentPull_norm S.μ hr left north]
  rw [hd,hR,hg,ht]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnative hr'.le) hc.le).trans_eq (by ring)

/-- The actual inward half-disk chart, with translated cylinder time. -/
def logCornerCurrentChart (upper:Bool)(t:ℝ)(z:E₂):OrbitPlane :=
  (t+z 0,cornerNormalOffset upper+cornerNormalSign upper*z 1)

theorem logCornerCurrentChart_eq (upper:Bool)(t:ℝ)(z:E₂):
    logCornerCurrentChart upper t z=cornerShiftEquiv t (cornerBandCylinderEquiv upper z):=by
  rw [cornerShiftEquiv_apply,(cornerBandCylinderEquiv_coords upper z).1,
    (cornerBandCylinderEquiv_coords upper z).2]
  rfl

private def logCornerCurrentChartLinear (upper:Bool):E₂→L[ℝ]OrbitPlane:=
  (EuclideanSpace.proj (0:Fin 2)).prod (cornerNormalSign upper • EuclideanSpace.proj (1:Fin 2))

private theorem logCornerCurrentChart_hasFDerivAt (upper:Bool)(t:ℝ)(z:E₂):
    HasFDerivAt (logCornerCurrentChart upper t) (logCornerCurrentChartLinear upper) z:=by
  change HasFDerivAt (fun w=>(t,cornerNormalOffset upper)+logCornerCurrentChartLinear upper w)
    (logCornerCurrentChartLinear upper) z
  have H:=(hasFDerivAt_const (t,cornerNormalOffset upper) z).add
    (logCornerCurrentChartLinear upper).hasFDerivAt
  convert H using 1
  rw [zero_add]

theorem logCornerCurrentChart_smooth (upper:Bool)(t:ℝ):ContDiff ℝ ∞ (logCornerCurrentChart upper t):=by
  change ContDiff ℝ ∞ (fun w=>(t,cornerNormalOffset upper)+logCornerCurrentChartLinear upper w)
  exact contDiff_const.add (logCornerCurrentChartLinear upper).contDiff

private theorem logCornerCurrentChart_partial (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (logCornerCurrentChart upper t z))(i:Fin 2):
    partialDeriv i (f∘logCornerCurrentChart upper t) z=
      (if i=0 then 1 else cornerNormalSign upper)*orbD i f (logCornerCurrentChart upper t z):=by
  unfold partialDeriv orbD
  rw [(hf.hasFDerivAt.comp z (logCornerCurrentChart_hasFDerivAt upper t z)).fderiv,
    ContinuousLinearMap.comp_apply]
  have H:logCornerCurrentChartLinear upper (stdBasis i)=
      (if i=0 then 1 else cornerNormalSign upper)•planarBasis i:=by
    fin_cases i <;> ext <;> simp [logCornerCurrentChartLinear,stdBasis,planarBasis]
  rw [H,map_smul,smul_eq_mul]

def logCornerHalfDiskCurrent (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ)(z:E₂):E₂:=
  let K:=logCornerMatchedCurrent S T left north upper r0 m
  let p:=logCornerCurrentChart upper t z
  microscopicEuclidean (K 0 p,cornerNormalSign upper*K 1 p)

theorem logCornerHalfDiskCurrent_components (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ)(z:E₂):
    let K:=logCornerMatchedCurrent S T left north upper r0 m
    let p:=logCornerCurrentChart upper t z
    logCornerHalfDiskCurrent S T left north upper r0 m t z 0=K 0 p ∧
      logCornerHalfDiskCurrent S T left north upper r0 m t z 1=cornerNormalSign upper*K 1 p:=by
  simp [logCornerHalfDiskCurrent,microscopicEuclidean]

private theorem halfDiskCurrent_smoothAt_of (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ){z:E₂}
    (h:∀i,ContDiffAt ℝ ∞ (logCornerMatchedCurrent S T left north upper r0 m i)
      (logCornerCurrentChart upper t z)):
    ContDiffAt ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) z:=by
  have hf:ContDiffAt ℝ ∞ (logCornerCurrentChart upper t) z:=
    (logCornerCurrentChart_smooth upper t).contDiffAt
  unfold logCornerHalfDiskCurrent
  exact microscopicEuclidean_smooth.contDiffAt.comp z
    (((h 0).comp z hf).prodMk (contDiffAt_const.mul ((h 1).comp z hf)))

theorem logCornerHalfDiskCurrent_smoothAt (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ){z:E₂}
    (hz:logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)∈Exterior):
    ContDiffAt ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) z:=
  halfDiskCurrent_smoothAt_of S T left north upper r0 m t
    (logCornerMatchedCurrent_smoothAt S T left north upper r0 m hz)

/-- Smoothness on the actual regular reflected domain, independently
of whether a point is on the positive half of the disk. -/
theorem logCornerHalfDiskCurrent_smoothAt_regular (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 m t:ℝ){z:E₂}
    (hV:S.v₀ (logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z))≠0)
    (hden:1+relativeAxisSign north*Real.cos
      (logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)).2≠0)
    (hlog:(if upper then S.V (logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z))
      else S.U (logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)))≠0):
    ContDiffAt ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) z:=by
  apply halfDiskCurrent_smoothAt_of S T left north upper r0 m t
  intro i
  exact contDiffAt_const.mul (logCornerCurrentPull_smoothAt S.μ r0 left north
    (nativeEdgeConserved_smoothAt_regular S T north upper hV hden hlog) i)

/-- The signed angular chart preserves the current's Euclidean norm. -/
theorem logCornerHalfDiskCurrent_norm (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ)(z:E₂):
    ‖logCornerHalfDiskCurrent S T left north upper r0 m t z‖=
      currentNorm (logCornerMatchedCurrent S T left north upper r0 m)
        (logCornerCurrentChart upper t z):=by
  rw [PiLp.norm_eq_of_L2,currentNorm_eq,Fin.sum_univ_two,Fin.sum_univ_two]
  obtain ⟨h0,h1⟩:=logCornerHalfDiskCurrent_components S T left north upper r0 m t z
  rw [h0,h1]
  simp only [Real.norm_eq_abs,sq_abs]
  cases upper <;> simp [cornerNormalSign]

/-- Direct norm bound for use with the genuine annular half-disk flux
theorem. Every field on the right is from the same matched chart. -/
theorem logCornerHalfDiskCurrent_norm_le (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr:0<r0)(m t:ℝ){z:E₂}
    (hz:logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)∈Exterior)
    {B:ℝ}(hb:|logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤B):
    let p:=logCornerCurrentChart upper t z
    let R:=logCornerMatchedR S T left north r0 m
    let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
    ‖logCornerHalfDiskCurrent S T left north upper r0 m t z‖≤
      currentNorm (fun i=>orbD i R) p+
        2*R p*(currentNorm (fun i=>orbD i f) p+B*Real.sqrt (logCornerTwistSource S T left north r0 p)):=by
  rw [logCornerHalfDiskCurrent_norm]
  exact logCornerMatchedCurrent_norm_le S T left north upper hr m hz hb

/-- In inward coordinates the Euclidean divergence is still exactly zero. -/
theorem logCornerHalfDiskCurrent_divergence (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 m t:ℝ){z:E₂}
    (hz:logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)∈Exterior):
    TruthMines.Core.Topology.BrouwerDegree.divergence
      (logCornerHalfDiskCurrent S T left north upper r0 m t) z=0:=by
  let K:=logCornerMatchedCurrent S T left north upper r0 m
  let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
  let p:=logCornerCurrentChart upper t
  have hK(i:Fin 2):ContDiffAt ℝ ∞ (K i) (p z):=
    logCornerMatchedCurrent_smoothAt S T left north upper r0 m hz i
  have hG:=logCornerHalfDiskCurrent_smoothAt S T left north upper r0 m t hz
  have E0:(fun w=>G w 0)=K 0∘p:=funext fun w=>(logCornerHalfDiskCurrent_components S T left north upper r0 m t w).1
  have E1:(fun w=>G w 1)=((fun q=>cornerNormalSign upper*K 1 q)∘p):=
    funext fun w=>(logCornerHalfDiskCurrent_components S T left north upper r0 m t w).2
  change TruthMines.Core.Topology.BrouwerDegree.divergence G z=0
  rw [TruthMines.Core.Topology.BrouwerDegree.divergence_eq_sum_fderiv_coord (hG.differentiableAt (by simp)),
    Fin.sum_univ_two,E0,E1]
  change partialDeriv 0 (K 0∘logCornerCurrentChart upper t) z+
    partialDeriv 1 ((fun q=>cornerNormalSign upper*K 1 q)∘logCornerCurrentChart upper t) z=0
  rw [logCornerCurrentChart_partial upper t ((hK 0).differentiableAt (by simp)),
    logCornerCurrentChart_partial upper t ((contDiffAt_const.mul (hK 1)).differentiableAt (by simp)),
    orbD_scale_local 1 _ ((hK 1).differentiableAt (by simp))]
  have H:=logCornerMatchedCurrent_divergence S T left north upper r0 m hz
  unfold divergence at H
  simp only [Fin.sum_univ_two,d0,d1,inv_one,one_mul] at H
  change orbD 0 (K 0) (p z)+orbD 1 (K 1) (p z)=0 at H
  cases upper <;> simp [cornerNormalSign] <;> linarith

/-- On the literal diameter the inward component is the actual positive
normal derivative of the matched density. -/
theorem logCornerHalfDiskCurrent_edge (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(m t x:ℝ)(ht:0≤t+x):
    let z:=microscopicEuclidean (x,0)
    let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
    let R:=logCornerMatchedR S T left north r0 m∘logCornerCurrentChart upper t
    ContDiffAt ℝ ∞ G z ∧ G z 1=partialDeriv 1 R z ∧ 0<G z 1:=by
  let z:=microscopicEuclidean (x,0)
  let G:=logCornerHalfDiskCurrent S T left north upper r0 m t
  let K:=logCornerMatchedCurrent S T left north upper r0 m
  let R:=logCornerMatchedR S T left north r0 m
  let p:=logCornerCurrentChart upper t
  have he:p z=(t+x,cornerNormalOffset upper):=by simp [p,z,logCornerCurrentChart,microscopicEuclidean]
  have H(i:Fin 2):ContDiffAt ℝ ∞ (K i) (p z)∧K i (p z)=orbD i R (p z):=by
    rw [he]
    exact logCornerMatchedCurrent_edge S T left north upper hr hrx hry m ht i
  have hG:ContDiffAt ℝ ∞ G z:=halfDiskCurrent_smoothAt_of S T left north upper r0 m t (fun i=>(H i).1)
  have h1:G z 1=cornerNormalSign upper*K 1 (p z):=(logCornerHalfDiskCurrent_components S T left north upper r0 m t z).2
  refine ⟨hG,?_,?_⟩
  · rw [h1,(H 1).2,logCornerCurrentChart_partial upper t
      ((logCornerMatchedR_smooth S T left north r0 m).differentiable (by simp) (p z))]
    change cornerNormalSign upper*orbD 1 R (p z)=(if (1:Fin 2)=0 then 1 else cornerNormalSign upper)*orbD 1 R (p z)
    simp
  · rw [h1,(H 1).2,he]
    have E:R=fun w=>(Real.exp m)⁻¹*logCornerR S T left north r0 w:=by
      funext w
      unfold R logCornerMatchedR
      ring
    rw [E,orbD_scale_local 1 _ ((logCornerR_smooth S T left north r0).differentiable (by simp) _)]
    have hc:0<(Real.exp m)⁻¹:=inv_pos.mpr (Real.exp_pos _)
    cases upper
    · simp only [cornerNormalSign,cornerNormalOffset,Bool.false_eq_true,ite_false,one_mul]
      exact mul_pos hc (logCorner_axis_trace S T left north hr hrx 0 ht).2.2.1
    · simp only [cornerNormalSign,cornerNormalOffset,ite_true]
      have hn:orbD 1 (logCornerR S T left north r0) (t+x,Real.pi/2)<0:=
        (logCorner_horizon_trace S T left north hr hry ht).2.2.1
      nlinarith [mul_neg_of_pos_of_neg hc hn]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
