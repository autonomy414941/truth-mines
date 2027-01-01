/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import all TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedPotentialDefect
import Mathlib.Tactic

/-! # Comparison of the actual overlap energies

On the open portion of a corner cylinder the two square densities
control one another modulo the gradient of the actual logarithmic
density. This uses a+p=log R, the native relative twist derivative,
and the previously verified coercive square completion. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Transport the actual a+p identity at the derivative level. -/
theorem logCorner_logDensity_gradient_sq (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}{z:OrbitPlane}(hz:logCornerMap S.μ left north r0 z∈Exterior):
    let m:=logCornerMap S.μ left north r0
    let A:=actualTargetBackground S T
    let f:=fun p=>Real.log (logCornerR S T left north r0 p)
    conformalDot 1 f f z=(logCornerRadius r0 z)^2*
      ∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) (m z)+d S.μ i A.p (m z))^2:=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let g:=fun p=>nativeAxisLogLapse S p+A.p p
  let κ:=logCornerKappa S left
  have ha:DifferentiableAt ℝ (nativeAxisLogLapse S) (m z):=
    ((U_smooth S).contDiffAt.log (U_pos S hz).ne').differentiableAt (by simp)
  have hp:DifferentiableAt ℝ A.p (m z):=
    ((nativeRegularFields S T).logAxial_smoothOn.contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)).differentiableAt (by simp)
  have hg:DifferentiableAt ℝ g (m z):=ha.add hp
  have hgm:DifferentiableAt ℝ (g∘m) z:=hg.comp z ((logCornerMap_smooth _ _ _ _).differentiable (by simp) z)
  have he:f=ᶠ[𝓝 z] fun p=>(g∘m) p-Real.log κ:=by
    filter_upwards [(logCornerMap_smooth S.μ left north r0).continuous.continuousAt.tendsto.eventually
      ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)] with p h
    change Real.log (logCornerR S T left north r0 p)=_
    rw [logCorner_density_log_eq S T left north r0 h]
    unfold logCornerA logCornerP g
    change nativeAxisLogLapse S (m p)-Real.log κ+A.p (m p)=
      nativeAxisLogLapse S (m p)+A.p (m p)-Real.log κ
    ring
  have hD:conformalDot 1 f f z=conformalDot 1 (fun p=>(g∘m) p-Real.log κ)
      (fun p=>(g∘m) p-Real.log κ) z:=by
    rw [dot_eq_dsum,dot_eq_dsum]
    simp_rw [d_local_eq 1 _ he]
  change conformalDot 1 f f z=(logCornerRadius r0 z)^2*
    ∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) (m z)+d S.μ i A.p (m z))^2
  rw [hD,conformalDot_sub_const 1 _ hgm,logCornerPull_dot _ _ _ _ hg hg]
  rw [targetGradientDot_conformal,dot_eq_dsum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [d_sumTwo S.μ i ha hp]
  ring

private theorem corner_square_add_bound (x y:ℝ):(x-y)^2≤2*x^2+2*y^2:=by
  nlinarith [sq_nonneg (x+y)]

private theorem corner_twist_square_bound (B b p Z:ℝ)(hb:|b|≤B):
    (2*Z-2*b*p)^2≤8*Z^2+8*B^2*p^2:=by
  have hbb:b^2≤B^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have h:=mul_le_mul_of_nonneg_right hbb (sq_nonneg p)
  nlinarith only [corner_square_add_bound (2*Z) (2*b*p),h]

/-- Pointwise overlap comparison in the true cylinder, with all
coefficients and the actual |b| bound kept explicit. -/
theorem logCorner_overlap_densities_compare (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 B:ℝ}(hr:0<r0)(hB:0≤B){z:OrbitPlane}
    (hz:logCornerMap S.μ left north r0 z∈Exterior)
    (hb:|logCornerB S T left north r0 z|≤B):
    let H:= -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
    let G:= -conformalLaplacian 1 (logCornerw S T left north r0) z
    let f:=fun p=>Real.log (logCornerR S T left north r0 p)
    let D:=conformalDot 1 f f z
    H≤40*(11+8*B^2)*(G+D) ∧
      G≤(20/axisSquareEta B+2)*(H+D):=by
  let p:=logCornerMap S.μ left north r0 z
  let A:=actualTargetBackground S T
  let b:=logCornerB S T left north r0 z
  let r2:ℝ:=(logCornerRadius r0 z)^2
  let aD:Fin 2→ℝ:=fun i=>d S.μ i (nativeAxisLogLapse S) p
  let pD:Fin 2→ℝ:=fun i=>d S.μ i A.p p
  let Z:Fin 2→ℝ:=fun i=>targetB S.μ A i p
  let bD:Fin 2→ℝ:=fun i=>d S.μ i (nativeAxisNormalizedTwist S T north) p
  let Q:ℝ:=targetPotential A p
  let AA:ℝ:=∑i,aD i^2
  let PP:ℝ:=∑i,pD i^2
  let TT:ℝ:=∑i,Z i^2
  let BB:ℝ:=∑i,bD i^2
  let DD:ℝ:=∑i,(aD i+pD i)^2
  let E:=r2*(2*Q+AA+TT+BB)
  let H:= -conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
  let G:= -conformalLaplacian 1 (logCornerw S T left north r0) z
  let D:=conformalDot 1 (fun w=>Real.log (logCornerR S T left north r0 w))
    (fun w=>Real.log (logCornerR S T left north r0 w)) z
  let η:=axisSquareEta B
  let K:=11+8*B^2
  have hQ:0≤Q:=mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hAA:0≤AA:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hPP:0≤PP:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hTT:0≤TT:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hBB:0≤BB:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hDD:0≤DD:=Finset.sum_nonneg fun i _=>sq_nonneg _
  have hr2:0≤r2:=sq_nonneg _
  have hη:0<η:=axisSquareEta_pos B
  have hAcomp:AA≤2*DD+2*PP:=by
    calc AA ≤ ∑i:Fin 2,(2*(aD i+pD i)^2+2*pD i^2):=by
          apply Finset.sum_le_sum
          intro i _
          nlinarith [corner_square_add_bound (aD i+pD i) (pD i)]
      _ = _ := by unfold DD PP; rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  have hPcomp:PP≤2*DD+2*AA:=by
    calc PP ≤ ∑i:Fin 2,(2*(aD i+pD i)^2+2*aD i^2):=by
          apply Finset.sum_le_sum
          intro i _
          nlinarith [corner_square_add_bound (aD i+pD i) (aD i)]
      _ = _ := by unfold DD AA; rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  have hBcomp:BB≤8*TT+8*B^2*PP:=by
    calc BB ≤ ∑i:Fin 2,(8*Z i^2+8*B^2*pD i^2):=by
          apply Finset.sum_le_sum
          intro i _
          have hbi:bD i=2*Z i-2*b*pD i:=nativeAxisNormalizedTwist_gradient S T north hz i
          rw [hbi]
          exact corner_twist_square_bound B b (pD i) (Z i) hb
      _ = _ := by unfold TT PP; rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  have hG:G=r2*(Q+PP+TT):=logCorner_horizonPotential_equation S T left north r0 hr hz
  have hD:D=r2*DD:=logCorner_logDensity_gradient_sq S T left north hz
  have hCo:η/10*E≤H∧H≤40*E:=logCorner_coercivity S T left north r0 hB hr hz hb
  have hE:0≤E:=mul_nonneg hr2 (by positivity)
  have hH:0≤H:=(mul_nonneg (div_nonneg hη.le (by norm_num)) hE).trans hCo.1
  have hDpos:0≤D:=by rw [hD]; positivity
  have hK:0≤K:=by dsimp [K];positivity
  have hEH:2*Q+AA+TT+BB≤K*(Q+PP+TT+DD):=by
    dsimp only [K]
    nlinarith only [hAcomp,hBcomp,hQ,hPP,hTT,hDD,
      mul_nonneg (sq_nonneg B) hQ,mul_nonneg (sq_nonneg B) hTT,
      mul_nonneg (sq_nonneg B) hDD]
  have hGE:Q+PP+TT≤2*(2*Q+AA+TT+BB)+2*DD:=by
    nlinarith only [hQ,hPcomp,hBB,hTT]
  have hEbound:E≤10/η*H:=by
    calc E=(10/η)*(η/10*E):=by field_simp [hη.ne']
         _≤_:=mul_le_mul_of_nonneg_left hCo.1 (div_nonneg (by norm_num) hη.le)
  constructor
  · change H≤40*K*(G+D)
    calc H≤40*E:=hCo.2
         _≤40*(r2*(K*(Q+PP+TT+DD))):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hEH hr2) (by norm_num)
         _=_:=by rw [hG,hD];ring
  · change G≤(20/η+2)*(H+D)
    calc G=r2*(Q+PP+TT):=hG
         _≤r2*(2*(2*Q+AA+TT+BB)+2*DD):=mul_le_mul_of_nonneg_left hGE hr2
         _=2*E+2*D:=by rw [hD]; dsimp [E]; ring
         _≤2*(10/η*H)+2*D:=add_le_add (mul_le_mul_of_nonneg_left hEbound (by norm_num : 0≤(2:ℝ))) le_rfl
         _≤_:=by
           have H1:0≤(20/η)*D:=mul_nonneg (div_nonneg (by norm_num) hη.le) hDpos
           have H2:0≤2*H:=by positivity
           calc 2*(10/η*H)+2*D ≤ (2*(10/η*H)+2*D)+(20/η*D+2*H):=
                  le_add_of_nonneg_right (add_nonneg H1 H2)
                _ = _:=by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
