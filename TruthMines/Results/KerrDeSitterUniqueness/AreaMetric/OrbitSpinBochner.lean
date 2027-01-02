module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitGradientBochner
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetBochner
import Mathlib.Tactic

/-! # Physical normalized twist derivative and Bochner law on the orbit surface. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)

def rscale (m:ℝ)(x:RVec):RVec:=(m*x.1,m*x.2)
def orthoHessScale (m:ℝ)(H:OrthoHess):OrthoHess:=⟨m*H.xx,m*H.xy,m*H.yy⟩
def orbitTwistVector (μ:ℝ)(F:Fields)(p:Plane):RVec:=
  rscale ((F.axial p)^2)⁻¹ (orthoGrad μ F.conformal F.twist p)
def orbitTwistHess (μ:ℝ)(F:Fields)(p:Plane):OrthoHess:=
  orthoHessScale ((F.axial p)^2)⁻¹ (orthoHess μ F.conformal F.twist p)

theorem orbitWeight_sq {F:Fields}{p:Plane}(v:0<F.axial p):
    orbitTwistWeight F p=(((F.axial p)^2)⁻¹)^2:=by
  unfold orbitTwistWeight;rw [square_weight F v];field_simp [v.ne']

theorem orbitTwistVector_sq {μ:ℝ}{F:Fields}{p:Plane}(v:0<F.axial p):
    orbitSpinSq μ F p=rsq (orbitTwistVector μ F p):=by
  rw [orbit_spin_weight_eq v,orbitWeight_sq v,orthoNorm_eq]
  unfold rsq orbitTwistVector rscale rdot
  ring

theorem axial_gradient_midpoint {μ:ℝ}{F:Fields}{p:Plane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)(u:0<F.lapse p)(v:0<F.axial p):
    let x:=orthoGrad μ F.conformal (orbitLogDensity F) p
    let y:=orthoGrad μ F.conformal (orbitLogRatio F) p
    orthoGrad μ F.conformal (logRadius F) p=((x.1+y.1)/2,(x.2+y.2)/2):=by
  let t:=orbitLogDensity F;let s:=orbitLogRatio F
  have dt:DifferentiableAt ℝ t p:=(U.log u.ne').add (V.log v.ne')
  have ds:DifferentiableAt ℝ s p:=(V.log v.ne').sub (U.log u.ne')
  have E:(fun z=>(1/2:ℝ)*t z+(1/2:ℝ)*s z)=logRadius F:=by
    funext z;unfold t s orbitLogDensity orbitLogRatio logRadius;ring
  have G:=orthoGrad_linear (μ:=μ) (k:=F.conformal) (c:=1/2) dt (ds.const_mul (1/2))
  rw [E] at G
  have S:orthoGrad μ F.conformal (fun z=>(1/2:ℝ)*s z) p=rscale (1/2) (orthoGrad μ F.conformal s p):=by
    have R:=orthoGrad_linear (μ:=μ) (k:=F.conformal) (c:=1/2) ds (differentiableAt_const (0:ℝ))
    have Z:orthoGrad μ F.conformal (fun _=>0) p=(0,0):=by
      unfold orthoGrad orbitD; simp
    simp only [add_zero,Z,Prod.fst_zero,Prod.snd_zero] at R
    rw [R]
    rfl
  rw [G,S]
  unfold rscale
  ext <;> ring

theorem orbitWeight_pair {μ:ℝ}{F:Fields}{p:Plane}
    (V:DifferentiableAt ℝ F.axial p)(v:0<F.axial p)(u:Plane→ℝ):
    orthoPair μ F.conformal u (orbitTwistWeight F) p=
      -4*orbitTwistWeight F p*orthoPair μ F.conformal u (logRadius F) p:=by
  have d:HasDerivAt (fun t:ℝ=>Real.exp (-4*t)) (-4*Real.exp (-4*logRadius F p)) (logRadius F p):=by
    convert (((hasDerivAt_id (logRadius F p)).const_mul (-4:ℝ)).exp) using 1 <;> simp [mul_comm]
  exact orthoPair_chain (V.log v.ne') d

theorem orbitSpin_pair_rate {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(u:Plane→ℝ):
    let a:=F.conformal;let x:=orthoGrad μ a (orbitLogDensity F) p;let y:=orthoGrad μ a (orbitLogRatio F) p
    let q:=orthoGrad μ a u p;let z:=orbitTwistVector μ F p;let H:=orbitTwistHess μ F p
    orthoPair μ a u (orbitSpinSq μ F) p=
      2*H.pair q z-2*(rdot x q+rdot y q)*rsq z:=by
  let a:=F.conformal;let x:=orthoGrad μ a (orbitLogDensity F) p;let y:=orthoGrad μ a (orbitLogRatio F) p
  let q:=orthoGrad μ a u p;let z:=orbitTwistVector μ F p;let H:=orbitTwistHess μ F p
  let w:=orthoGrad μ a F.twist p;let R:=orthoHess μ a F.twist p
  have N:=O.mem_nhds hp
  have ar:=S.Areg.contDiffAt N;have Y:=S.Yreg.contDiffAt N;have V:=S.Vreg.contDiffAt N
  have U:=S.Ureg.contDiffAt N
  obtain ⟨up,vp⟩:=S.positive _ hp
  have vd:=V.differentiableAt (by norm_num);have ud:=U.differentiableAt (by norm_num)
  have f:ContDiffAt ℝ 2 (orbitTwistWeight F) p:=(contDiffAt_const.mul (V.log vp.ne')).exp
  have g:DifferentiableAt ℝ (gradSq μ a F.twist) p:=(orthoPair_reg (n:=1) (μ:=μ) (ar.of_le (by norm_num)) Y Y).differentiableAt (by norm_num)
  have E:orbitSpinSq μ F=ᶠ[𝓝 p] fun z=>orbitTwistWeight F z*gradSq μ a F.twist z:=by
    filter_upwards [N] with z hz
    exact orbit_spin_weight_eq (S.positive _ hz).2
  change _=_
  rw [orthoPair_congr E,orthoPair_mul (f.differentiableAt (by norm_num)) g,
    orbitWeight_pair vd vp,orthoPair_gradSq_rate hm (ar.differentiableAt (by norm_num)) Y,
    orthoPair_eq,axial_gradient_midpoint ud vd up vp,orbitWeight_sq vp,orthoNorm_eq]
  change _=2*H.pair q z-2*(rdot x q+rdot y q)*rsq z
  unfold H z orbitTwistVector orbitTwistHess orthoHessScale rscale OrthoHess.pair rsq rdot
  dsimp only
  ring

theorem orbit_spin_bochner {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(U:ContDiffAt ℝ 3 F.lapse p)(V:ContDiffAt ℝ 3 F.axial p)(Y:ContDiffAt ℝ 3 F.twist p):
    let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
    let T:=orthoHess μ a t p;let B:=orthoHess μ a s p;let H:=orbitTwistHess μ F p
    let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p;let z:=orbitTwistVector μ F p
    let K:=gaussianCurvature μ (orbitMetricFields a) p
    lap μ a l (orbitSpinSq μ F) p/2=H.normSq+K*rsq z+T.pair z z+2*B.pair z z-
      2*H.pair y z+(2*Λ+rsq z+2*rsq y+2*rdot x y)*rsq z:=by
  let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
  let T:=orthoHess μ a t p;let B:=orthoHess μ a s p;let H:=orbitTwistHess μ F p
  let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p;let z:=orbitTwistVector μ F p
  let K:=gaussianCurvature μ (orbitMetricFields a) p
  let w:=orthoGrad μ a F.twist p;let R:=orthoHess μ a F.twist p
  let v:=logRadius F
  let E:=gradSq μ a F.twist
  have N:=O.mem_nhds hp
  have ar:=S.Areg.contDiffAt N
  have Y2:ContDiffAt ℝ 2 F.twist p:=Y.of_le (by norm_num)
  obtain ⟨up,vp⟩:=S.positive _ hp
  have v2:ContDiffAt ℝ 2 v p:=(V.of_le (by norm_num: (2:ℕ∞ω)≤3)).log vp.ne'
  have f:ContDiffAt ℝ 2 (orbitTwistWeight F) p:=(contDiffAt_const.mul v2).exp
  have g:ContDiffAt ℝ 2 E p:=orthoPair_reg ar Y Y
  have eq:orbitSpinSq μ F=ᶠ[𝓝 p] fun z=>orbitTwistWeight F z*E z:=by
    filter_upwards [N] with q hq
    exact orbit_spin_weight_eq (S.positive _ hq).2
  have raw:=twist_gradient_bochner hm O S hp U V Y
  have Δv:lap μ a l v p= -Λ-orbitSpinSq μ F p/2+2*orthoPair μ a t v p:=(native_density_three_fields O S hp).2.2.2
  have pairW:orthoPair μ a (orbitTwistWeight F) E p=
      -8*orbitTwistWeight F p*R.pair (orthoGrad μ a v p) w:=by
    rw [orthoPair_comm,orbitWeight_pair (V.differentiableAt (by norm_num)) vp,orthoPair_comm,orthoPair_gradSq_rate hm (ar.differentiableAt (by norm_num)) Y2]
    change _=_
    ring
  have lapW:lap μ a l (orbitTwistWeight F) p=orbitTwistWeight F p*(-4*lap μ a l v p+16*gradSq μ a v p):=by
    unfold orbitTwistWeight
    rw [orthoLap_exp v2]
    ring
  have X:lap μ a l (orbitSpinSq μ F) p/2=
      orbitTwistWeight F p*(lap μ a l E p/2)+E p*(lap μ a l (orbitTwistWeight F) p/2)+
      orthoPair μ a (orbitTwistWeight F) E p:=by
    rw [lap_congr μ a l eq,orthoLap_mul f g];ring
  have mid:=axial_gradient_midpoint (μ:=μ) (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) up vp
  change lap μ a l (orbitSpinSq μ F) p/2=_
  rw [X,pairW,lapW,Δv,raw]
  -- All remaining terms are the common normalization of the actual tensors.
  rw [orbitTwistVector_sq vp,orbitWeight_sq vp,orthoNorm_eq,orthoPair_eq,orthoNorm_eq,mid]
  rw [show E p=rsq (orthoGrad μ a F.twist p) from orthoNorm_eq _ _ _ _]
  dsimp only [R,w,a,t,s]
  simp only [orbitTwistHess,orbitTwistVector,orthoHessScale,rscale,OrthoHess.normSq,OrthoHess.pair,rsq,rdot]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
