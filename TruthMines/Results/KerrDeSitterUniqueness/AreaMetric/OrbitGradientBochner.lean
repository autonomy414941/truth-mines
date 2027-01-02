module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitLogFieldEquations
import Mathlib.Tactic

/-! # Covariant gradients and scalar Bochner source terms for the
density, ratio, and twist. These identities are in the actual metric,
with the frame normalization made explicit. -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Bochner
local notation "Plane" => (ℝ×ℝ)

theorem orthoHess_const (μ:ℝ)(a:Plane→ℝ)(c:ℝ)(p:Plane):
    orthoHess μ a (fun _=>c) p=⟨0,0,0⟩:=by
  have E(i:OrbitSlot):orbitD i (fun _ :Plane=>c)=(fun _ :Plane=>(0:ℝ)):=by
    funext z;simp [orbitD]
  simp [orthoHess,orbitHess,E,orbitD]

theorem orthoHess_scale {μ m:ℝ}{a f:Plane→ℝ}{p:Plane}(hf:ContDiffAt ℝ 2 f p):
    orthoHess μ a (fun z=>m*f z) p=
      ⟨m*(orthoHess μ a f p).xx,m*(orthoHess μ a f p).xy,m*(orthoHess μ a f p).yy⟩:=by
  have H:=orthoHess_linear (c:=m) (μ:=μ) (k:=a) hf
    (contDiffAt_const (c:=(0:ℝ)))
  simp only [add_zero,orthoHess_const] at H
  simpa only [add_zero] using H

theorem orthoPair_scale_right {μ m:ℝ}{a u f:Plane→ℝ}{p:Plane}(hf:DifferentiableAt ℝ f p):
    orthoPair μ a u (fun z=>m*f z) p=m*orthoPair μ a u f p:=by
  have E:=orthoPair_linear (c:=m) (μ:=μ) (k:=a) (u:=u) hf (differentiableAt_const (0:ℝ))
  simpa only [add_zero,orthoPair_const] using E

theorem orthoPair_gradSq_rate {μ:ℝ}(hm:μ≠0){a f:Plane→ℝ}{p:Plane}
    (ha:DifferentiableAt ℝ a p)(hf:ContDiffAt ℝ 2 f p)(u:Plane→ℝ):
    orthoPair μ a u (gradSq μ a f) p=
      2*(orthoHess μ a f p).pair (orthoGrad μ a u p) (orthoGrad μ a f p):=by
  have E:=orthoPair_derivative hm ha hf hf u
  change orthoPair μ a u (gradSq μ a f) p=_ at E
  rw [E];ring

theorem orthoHess_pair_symm (S:OrthoHess)(u v:RVec):S.pair u v=S.pair v u:=by
  unfold OrthoHess.pair;ring

theorem density_drift_hess_pair {μ:ℝ}{F:Fields}{p:Plane}
    (ht:ContDiffAt ℝ 2 (orbitLogDensity F) p)(u v:RVec):
    (orthoHess μ F.conformal (orbitDensityDrift F) p).pair u v=
      3*(orthoHess μ F.conformal (orbitLogDensity F) p).pair u v:=by
  unfold orbitDensityDrift
  rw [orthoHess_scale ht]
  unfold OrthoHess.pair
  simp only;ring

theorem orbit_logarithm_reg {n:ℕ∞ω}{F:Fields}{p:Plane}
    (U:ContDiffAt ℝ n F.lapse p)(V:ContDiffAt ℝ n F.axial p)(u:0<F.lapse p)(v:0<F.axial p):
    ContDiffAt ℝ n (orbitLogDensity F) p∧ContDiffAt ℝ n (orbitLogRatio F) p∧
      ContDiffAt ℝ n (orbitDensityDrift F) p:=by
  have T:ContDiffAt ℝ n (orbitLogDensity F) p:=(U.log u.ne').add (V.log v.ne')
  exact ⟨T,(V.log v.ne').sub (U.log u.ne'),contDiffAt_const.mul T⟩

theorem density_gradient_bochner {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(U:ContDiffAt ℝ 3 F.lapse p)(V:ContDiffAt ℝ 3 F.axial p):
    let a:=F.conformal;let t:=orbitLogDensity F;let l:=orbitDensityDrift F
    let T:=orthoHess μ a t p;let x:=orthoGrad μ a t p
    let K:=gaussianCurvature μ (orbitMetricFields a) p
    lap μ a l (gradSq μ a t) p/2=T.normSq+K*gradSq μ a t p+T.pair x x:=by
  let a:=F.conformal;let t:=orbitLogDensity F;let l:=orbitDensityDrift F
  let T:=orthoHess μ a t p;let x:=orthoGrad μ a t p
  let K:=gaussianCurvature μ (orbitMetricFields a) p
  have ar:=S.Areg.contDiffAt (O.mem_nhds hp)
  obtain ⟨u,v⟩:=S.positive _ hp
  obtain ⟨t3,_,l3⟩:=orbit_logarithm_reg U V u v
  have t2:ContDiffAt ℝ 2 t p:=t3.of_le (by norm_num)
  have l2:ContDiffAt ℝ 2 l p:=l3.of_le (by norm_num)
  have e:lap μ a l t=ᶠ[𝓝 p] fun z=>2*gradSq μ a t z+(-2*Λ):=by
    filter_upwards [O.mem_nhds hp] with z hz
    have E:=(native_density_three_fields O S hz).1
    change lap μ a l t z=_
    rw [E];ring
  have d:(orthoPair μ a t (lap μ a l t) p)=4*T.pair x x:=by
    have G:DifferentiableAt ℝ (gradSq μ a t) p:=(orthoPair_reg (n:=1) (μ:=μ) (ar.of_le (by norm_num)) t2 t2).differentiableAt (by norm_num)
    rw [orthoPair_congr e,orthoPair_linear G
      (differentiableAt_const _),orthoPair_const,orthoPair_gradSq_rate hm (ar.differentiableAt (by norm_num)) t2]
    unfold T x
    ring
  have B:=orthoSurface_bochner hm ar l2 t3
  dsimp only at B ⊢
  change lap μ a l (gradSq μ a t) p/2=_
  rw [B,d,density_drift_hess_pair t2]
  dsimp only [T,x,K,a,t]
  ring

theorem ratio_gradient_bochner {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(U:ContDiffAt ℝ 3 F.lapse p)(V:ContDiffAt ℝ 3 F.axial p):
    let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
    let T:=orthoHess μ a t p;let B:=orthoHess μ a s p
    let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p
    let K:=gaussianCurvature μ (orbitMetricFields a) p
    lap μ a l (gradSq μ a s) p/2=B.normSq+K*gradSq μ a s p-T.pair y y+
      2*B.pair x y-orthoPair μ a s (orbitSpinSq μ F) p:=by
  let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
  let T:=orthoHess μ a t p;let B:=orthoHess μ a s p
  let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p
  let K:=gaussianCurvature μ (orbitMetricFields a) p
  have ar:=S.Areg.contDiffAt (O.mem_nhds hp)
  have Yr:=S.Yreg.contDiffAt (O.mem_nhds hp)
  obtain ⟨u,v⟩:=S.positive _ hp
  obtain ⟨t3,s3,l3⟩:=orbit_logarithm_reg U V u v
  have t2:ContDiffAt ℝ 2 t p:=t3.of_le (by norm_num)
  have s2:ContDiffAt ℝ 2 s p:=s3.of_le (by norm_num)
  have l2:ContDiffAt ℝ 2 l p:=l3.of_le (by norm_num)
  have ar1:=ar.differentiableAt (by norm_num)
  have dSpin:DifferentiableAt ℝ (orbitSpinSq μ F) p:=by
    unfold orbitSpinSq rotationSq
    have d1:DifferentiableAt ℝ (scale F.conformal) p:=(scale_C ar).differentiableAt (by norm_num)
    have d2:DifferentiableAt ℝ (conformalDot μ F.twist F.twist) p:=(cd_dot μ (n:=1) Yr Yr).differentiableAt (by norm_num)
    have d3:DifferentiableAt ℝ (fun z=>F.axial z^4) p:=(V.differentiableAt (by norm_num)).pow 4
    have v4:(F.axial p)^4≠0:=pow_ne_zero 4 v.ne'
    have d4:DifferentiableAt ℝ (fun z=>(F.axial z^4)⁻¹) p:=d3.inv (by exact v4)
    simp only [div_eq_mul_inv]
    exact d1.mul (d2.mul d4)
  have e:lap μ a l s=ᶠ[𝓝 p] fun z=>2*orthoPair μ a t s z+(-1)*orbitSpinSq μ F z:=by
    filter_upwards [O.mem_nhds hp] with z hz
    have E:=(native_density_three_fields O S hz).2.1
    change lap μ a l s z=_
    rw [E];ring
  have d:(orthoPair μ a s (lap μ a l s) p)=2*T.pair y y+2*B.pair x y-orthoPair μ a s (orbitSpinSq μ F) p:=by
    rw [orthoPair_congr e,orthoPair_linear ((orthoPair_reg (n:=1) (μ:=μ) (ar.of_le (by norm_num)) t2 s2).differentiableAt (by norm_num))
      (dSpin.const_mul _),orthoPair_scale_right dSpin,orthoPair_derivative hm ar1 t2 s2,
      orthoHess_pair_symm (orthoHess μ a s p)]
    unfold T B x y;ring
  have G:=orthoSurface_bochner hm ar l2 s3
  dsimp only at G ⊢
  change lap μ a l (gradSq μ a s) p/2=_
  rw [G,d,density_drift_hess_pair t2]
  dsimp only [T,B,x,y,K,a,t,s]
  ring

theorem twist_gradient_bochner {μ Λ:ℝ}(hm:μ≠0){F:Fields}{Ω:Set Plane}(O:IsOpen Ω)(S:F.Solves μ Λ Ω)
    {p:Plane}(hp:p∈Ω)(U:ContDiffAt ℝ 3 F.lapse p)(V:ContDiffAt ℝ 3 F.axial p)(Y:ContDiffAt ℝ 3 F.twist p):
    let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
    let T:=orthoHess μ a t p;let B:=orthoHess μ a s p;let H:=orthoHess μ a F.twist p
    let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p;let w:=orthoGrad μ a F.twist p
    let K:=gaussianCurvature μ (orbitMetricFields a) p
    lap μ a l (gradSq μ a F.twist) p/2=H.normSq+K*gradSq μ a F.twist p+
      T.pair w w+2*B.pair w w+4*H.pair x w+2*H.pair y w:=by
  let a:=F.conformal;let t:=orbitLogDensity F;let s:=orbitLogRatio F;let l:=orbitDensityDrift F
  let T:=orthoHess μ a t p;let B:=orthoHess μ a s p;let H:=orthoHess μ a F.twist p
  let x:=orthoGrad μ a t p;let y:=orthoGrad μ a s p;let w:=orthoGrad μ a F.twist p
  let K:=gaussianCurvature μ (orbitMetricFields a) p
  have ar:=S.Areg.contDiffAt (O.mem_nhds hp)
  obtain ⟨u,v⟩:=S.positive _ hp
  obtain ⟨t3,s3,l3⟩:=orbit_logarithm_reg U V u v
  have t2:ContDiffAt ℝ 2 t p:=t3.of_le (by norm_num)
  have s2:ContDiffAt ℝ 2 s p:=s3.of_le (by norm_num)
  have l2:ContDiffAt ℝ 2 l p:=l3.of_le (by norm_num)
  have Y2:ContDiffAt ℝ 2 F.twist p:=Y.of_le (by norm_num)
  have ar1:=ar.differentiableAt (by norm_num)
  have e:lap μ a l F.twist=ᶠ[𝓝 p] fun z=>4*orthoPair μ a t F.twist z+2*orthoPair μ a s F.twist z:=by
    filter_upwards [O.mem_nhds hp] with z hz
    exact (native_density_three_fields O S hz).2.2.1
  have d:(orthoPair μ a F.twist (lap μ a l F.twist) p)=
      4*T.pair w w+2*B.pair w w+4*H.pair x w+2*H.pair y w:=by
    have dT:=(orthoPair_reg (n:=1) (μ:=μ) (ar.of_le (by norm_num)) t2 Y2).differentiableAt (by norm_num)
    have dS:=(orthoPair_reg (n:=1) (μ:=μ) (ar.of_le (by norm_num)) s2 Y2).differentiableAt (by norm_num)
    rw [orthoPair_congr e,orthoPair_linear dT (dS.const_mul _),orthoPair_scale_right dS,
      orthoPair_derivative hm ar1 t2 Y2,orthoPair_derivative hm ar1 s2 Y2,
      orthoHess_pair_symm (orthoHess μ a F.twist p) w x,orthoHess_pair_symm (orthoHess μ a F.twist p) w y]
    dsimp only [T,B,H,x,y,w,a,t,s];ring
  have G:=orthoSurface_bochner hm ar l2 Y
  dsimp only at G ⊢
  change lap μ a l (gradSq μ a F.twist) p/2=_
  rw [G,d,density_drift_hess_pair t2]
  dsimp only [T,B,H,x,y,w,K,a,t,s]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
