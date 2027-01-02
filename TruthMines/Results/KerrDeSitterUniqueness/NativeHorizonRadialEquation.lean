/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonRadialProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.RouthianTargetEquations
import Mathlib.Tactic

/-! # Native scalar divergence in physical normal coordinates

Both horizons have the exact cylindrical equation with weight r a.
The normalized radial flux uses the smooth even signed quotient of
the normal twist derivative. Dividing the physical equation by r
away from the axis produces the exact three-dimensional radial
divergence, before taking the continuous limit at the axis.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def orbitNormalScale (S:Space)(right:Bool):ℝ:=if right then -S.μ⁻¹ else S.μ⁻¹

theorem orbitNormalScale_sq (S:Space)(right:Bool):(orbitNormalScale S right)^2=S.μ⁻¹^2:=by
  cases right <;> simp [orbitNormalScale]

theorem horizonOrbit_hasFDerivAt (S:Space)(right:Bool)(p:OrbitPlane):
    HasFDerivAt (horizonOrbit S right)
      ((orbitNormalScale S right • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) p:=by
  cases right
  · have D:HasFDerivAt (fun q:OrbitPlane=>q.1*S.μ⁻¹)
      (S.μ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p:=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const S.μ⁻¹
    change HasFDerivAt (fun q:OrbitPlane=>(q.1*S.μ⁻¹,q.2))
      ((S.μ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p
    exact D.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  · have D:HasFDerivAt (fun q:OrbitPlane=>Real.pi-q.1*S.μ⁻¹)
      (-(S.μ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) p:=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul_const S.μ⁻¹).const_sub Real.pi
    change HasFDerivAt (fun q:OrbitPlane=>(Real.pi-q.1*S.μ⁻¹,q.2))
      ((-S.μ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p
    have E:(-S.μ⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ=-(S.μ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ):=by
      apply ContinuousLinearMap.ext
      intro v
      change (-S.μ⁻¹)*v.1=-(S.μ⁻¹*v.1)
      ring
    rw [E]
    exact D.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

theorem horizonOrbitD (S:Space)(right:Bool)(i:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (horizonOrbit S right p)):
    orbD i (f∘horizonOrbit S right) p=
      (if i=0 then orbitNormalScale S right else 1)*orbD i f (horizonOrbit S right p):=by
  have H:=hf.hasFDerivAt.comp p (horizonOrbit_hasFDerivAt S right p)
  unfold orbD
  rw [H.fderiv]
  have h01:i=0∨i=1:=by omega
  rcases h01 with rfl|rfl
  · have M:((orbitNormalScale S right • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (planarBasis 0)=(orbitNormalScale S right,0):=by
      ext <;> simp [planarBasis]
    rw [ContinuousLinearMap.comp_apply,M,ite_eq_left rfl]
    change fderiv ℝ f (horizonOrbit S right p) (orbitNormalScale S right,0)=_
    rw [show (orbitNormalScale S right,0)=(orbitNormalScale S right)•((1,0):OrbitPlane) by ext <;> simp,
      map_smul,smul_eq_mul]
    rfl
  · have M:((orbitNormalScale S right • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (planarBasis 1)=(0,1):=by
      ext <;> simp [planarBasis]
    rw [ContinuousLinearMap.comp_apply,M,ite_eq_right (by norm_num : (1:Fin 2)≠0),one_mul]
    rfl

theorem horizonConductivityProfile_smoothAt (S:Space)(right:Bool){p:OrbitPlane}
    (hy:p.2∈Ioo (0:ℝ) Real.pi):ContDiffAt ℝ ∞ (horizonConductivity S right) p:=
  (horizonNumerator_smooth S right).contDiffAt.div
    (horizonDenominator_smooth S right).contDiffAt (horizonDenominator_pos S right hy).ne'

theorem orbD_scale_local (i:Fin 2)(c:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p):orbD i (fun q=>c*f q) p=c*orbD i f p:=by
  unfold orbD
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem horizonWeightedEquation (S:Space)(Q:GlobalTwist S)(right:Bool){p:OrbitPlane}
    (hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    orbD 0 (fun z=>z.1*horizonConductivity S right z*orbD 0 (horizonTwist S Q right) z) p+
      orbD 1 (fun z=>z.1*horizonConductivity S right z*orbD 1 (horizonTwist S Q right) z) p=0:=by
  let a:=fun z=>S.U z/S.V z^3
  let q:=horizonOrbit S right p
  let u:=horizonTwist S Q right
  let G:=fun i:Fin 2=>fun z=>a z*orbD i Q.Y z
  have hq:q∈Exterior:=horizonOrbit_exterior S right hx hy
  have as:ContDiffAt ℝ ∞ a q:=(U_smooth S).contDiffAt.div ((V_smooth S).contDiffAt.pow 3)
    (pow_ne_zero _ (V_pos S hq).ne')
  have gs(i:Fin 2):ContDiffAt ℝ ∞ (G i) q:=as.mul (orbD_smooth Q.smooth i).contDiffAt
  have H0:∀z:OrbitPlane,z.1*horizonConductivity S right z*orbD 0 u z=
      orbitNormalScale S right*(G 0∘horizonOrbit S right) z:=by
    intro z
    change _*orbD 0 (Q.Y∘horizonOrbit S right) z=_
    rw [horizonConductivity_radius,horizonOrbitD S right 0 (Q.smooth.differentiable (by simp) _)]
    simp [G,a]
    ring
  have H1:∀z:OrbitPlane,z.1*horizonConductivity S right z*orbD 1 u z=
      (G 1∘horizonOrbit S right) z:=by
    intro z
    change _*orbD 1 (Q.Y∘horizonOrbit S right) z=_
    rw [horizonConductivity_radius,horizonOrbitD S right 1 (Q.smooth.differentiable (by simp) _)]
    simp [G,a]
  change orbD 0 (fun z=>z.1*horizonConductivity S right z*orbD 0 u z) p+
    orbD 1 (fun z=>z.1*horizonConductivity S right z*orbD 1 u z) p=0
  rw [funext H0,funext H1,orbD_scale_local 0 _ ((gs 0).differentiableAt (by simp) |>.comp p
      ((horizonOrbit_smooth S right).differentiable (by simp) p)),
    horizonOrbitD S right 0 ((gs 0).differentiableAt (by simp)),
    horizonOrbitD S right 1 ((gs 1).differentiableAt (by simp))]
  have H:=scalar_Y S Q hq
  change S.μ⁻¹^2*orbD 0 (G 0) q+orbD 1 (G 1) q=0 at H
  simp only [ite_true,one_mul,Fin.isValue,one_ne_zero,ite_false]
  rw [←orbitNormalScale_sq S right] at H
  linear_combination H

theorem radialFluxEquation (S:Space)(Q:GlobalTwist S)(right:Bool)
    {g:OrbitPlane→ℝ}(gs:ContDiff ℝ ∞ g)
    (hf:∀p,orbD 0 (horizonTwist S Q right) p=p.1*g p)
    {p:OrbitPlane}(hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    let b:=fun z=>horizonConductivity S right z*g z
    let c:=fun z=>horizonConductivity S right z*orbD 1 (horizonTwist S Q right) z
    2*b p+p.1*orbD 0 b p+orbD 1 c p=0:=by
  let a:=horizonConductivity S right
  let u:=horizonTwist S Q right
  let b:=fun z=>a z*g z
  let c:=fun z=>a z*orbD 1 u z
  have as:=horizonConductivityProfile_smoothAt S right hy
  have bs:ContDiffAt ℝ ∞ b p:=as.mul gs.contDiffAt
  have cs:ContDiffAt ℝ ∞ c p:=as.mul (orbD_smooth (horizonTwist_smooth S Q right) 1).contDiffAt
  have E0:(fun z=>z.1*a z*orbD 0 u z)=fun z=>z.1^2*b z:=by
    funext z
    rw [hf z]
    unfold b
    ring
  have E1:(fun z=>z.1*a z*orbD 1 u z)=fun z=>z.1*c z:=by funext z;unfold c;ring
  have H:=horizonWeightedEquation S Q right hx hy
  change orbD 0 (fun z=>z.1*a z*orbD 0 u z) p+orbD 1 (fun z=>z.1*a z*orbD 1 u z) p=0 at H
  rw [E0,E1] at H
  have d0':orbD 0 (fun z=>z.1^2*b z) p=2*p.1*b p+p.1^2*orbD 0 b p:=by
    have Xs:ContDiff ℝ ∞ (fun z:OrbitPlane=>z.1^2):=contDiff_fst.pow 2
    have D:=d_product 1 0 (Xs.differentiable (by simp) p) (bs.differentiableAt (by simp))
    simp only [d0,inv_one,one_mul] at D
    change orbD 0 (fun z=>z.1^2*b z) p=orbD 0 (fun z:OrbitPlane=>z.1^2) p*b p+p.1^2*orbD 0 b p at D
    have R:= (sliceX_hasDeriv Xs p.1 p.2).unique ((hasDerivAt_id p.1).pow 2)
    norm_num at R
    have R':orbD 0 (fun z:OrbitPlane=>z.1^2) p=2*p.1:=R
    rw [R'] at D
    exact D
  have d1':orbD 1 (fun z=>z.1*c z) p=p.1*orbD 1 c p:=by
    have Xs:ContDiff ℝ ∞ (fun z:OrbitPlane=>z.1):=contDiff_fst
    have D:=d_product 1 1 (Xs.differentiable (by simp) p) (cs.differentiableAt (by simp))
    simp only [d1] at D
    change orbD 1 (fun z=>z.1*c z) p=orbD 1 (fun z:OrbitPlane=>z.1) p*c p+p.1*orbD 1 c p at D
    have R:orbD 1 (fun z:OrbitPlane=>z.1) p=0:=(sliceY_hasDeriv Xs p.1 p.2).unique (hasDerivAt_const p.2 p.1)
    simpa [R] using D
  rw [d0',d1'] at H
  change 2*b p+p.1*orbD 0 b p+orbD 1 c p=0
  have E:p.1*(2*b p+p.1*orbD 0 b p+orbD 1 c p)=0:=by linear_combination H
  exact (mul_eq_zero.mp E).resolve_left hx.1.ne'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
