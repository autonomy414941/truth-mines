module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.TargetBochner
import Mathlib.Tactic

/-! # Covariant Cauchy--Schwarz estimates for the actual area-metric jets.
The angular Hessian component contributes nonnegatively to the full norms. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

theorem dot_self_nonneg (μ:ℝ)(u:CoV):0≤dot μ u u:=by
  unfold dot; simp only [←sq]; positivity

theorem sqnorm_nonnegative (μ:ℝ)(B:Mat):0≤sqnorm μ B:=
  add_nonneg (mul_nonneg (sq_nonneg _) (dot_self_nonneg _ _)) (dot_self_nonneg _ _)

theorem dot_sq_le (μ:ℝ)(u v:CoV):(dot μ u v)^2≤dot μ u u*dot μ v v:=by
  unfold dot
  nlinarith only [mul_nonneg (sq_nonneg μ⁻¹) (sq_nonneg (u 0*v 1-u 1*v 0))]

theorem row_sq_le (μ:ℝ)(B:Mat)(v:CoV):
    dot μ (fun i=>dot μ (B i) v) (fun i=>dot μ (B i) v)≤sqnorm μ B*dot μ v v:=by
  have A:=mul_le_mul_of_nonneg_left (dot_sq_le μ (B 0) v) (sq_nonneg μ⁻¹)
  have C:=dot_sq_le μ (B 1) v
  unfold sqnorm
  change μ⁻¹^2*(dot μ (B 0) v*dot μ (B 0) v)+dot μ (B 1) v*dot μ (B 1) v≤_
  nlinarith only [A,C]

theorem contract_sq_le (μ:ℝ)(B:Mat)(u v:CoV):
    (contract μ B u v)^2≤dot μ u u*sqnorm μ B*dot μ v v:=by
  exact (dot_sq_le μ u _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (row_sq_le μ B v) (dot_self_nonneg _ _))

theorem gradSq_nonneg (μ:ℝ)(k f:OrbitPlane→ℝ)(p:OrbitPlane):0≤gradSq μ k f p:=
  mul_nonneg (Real.exp_nonneg _) (by rw [dot_forms];exact dot_self_nonneg _ _)

theorem spinSq_nonneg (μ:ℝ)(F:Fields)(p:OrbitPlane):0≤spinSq μ F p:=by
  unfold spinSq rotationSq
  exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (by rw [dot_forms];exact dot_self_nonneg _ _) (by positivity))

theorem hessNorm_nonneg (μ:ℝ)(k l f:OrbitPlane→ℝ)(p:OrbitPlane):0≤hessNorm μ k l f p:=
  mul_nonneg (sq_nonneg _) (add_nonneg (sqnorm_nonnegative _ _) (sq_nonneg _))

theorem spinDerivativeSq_nonneg (μ:ℝ)(F:Fields)(p:OrbitPlane):0≤spinDerivativeSq μ F p:=
  mul_nonneg (sq_nonneg _) (add_nonneg (sqnorm_nonnegative _ _) (sq_nonneg _))

theorem pairing_sq_le (μ:ℝ)(F:Fields)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    (pairing μ F f g p)^2≤gradSq μ F.k f p*gradSq μ F.k g p:=by
  have H:=mul_le_mul_of_nonneg_left (dot_sq_le μ (d f p) (d g p)) (sq_nonneg (scale F.k p))
  unfold pairing gradSq
  simp only [dot_forms]
  nlinarith only [H]

theorem hessPair_sq_le (μ:ℝ)(k l f u v:OrbitPlane→ℝ)(p:OrbitPlane):
    (hessPair μ k f u v p)^2≤
      hessNorm μ k l f p*gradSq μ k u p*gradSq μ k v p:=by
  let B:Mat:=fun i j=>orbitHess (conformalBase μ k) f i j p
  have H:=contract_sq_le μ B (d u p) (d v p)
  have S0:0≤scale k p:=Real.exp_nonneg _
  have E:=mul_le_mul_of_nonneg_left H (pow_nonneg S0 4)
  have extra:0≤(scale k p)^4*dot μ (d u p) (d u p)*dot μ (d v p) (d v p)*(dot μ (d l p) (d f p))^2:=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg S0 4) (dot_self_nonneg _ _)) (dot_self_nonneg _ _)) (sq_nonneg _)
  unfold hessPair hessNorm gradSq
  simp only [dot_forms]
  change (scale k p^2*contract μ B (d u p) (d v p))^2≤
    scale k p^2*(sqnorm μ B+(dot μ (d l p) (d f p))^2)*(scale k p*dot μ (d u p) (d u p))*(scale k p*dot μ (d v p) (d v p))
  nlinarith only [E,extra]

theorem gradSq_gradient_le {μ:ℝ}(hm:μ≠0){F:Fields}{f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hk:DifferentiableAt ℝ F.k p)(hf:ContDiffAt ℝ 2 f p):
    gradSq μ F.k (gradSq μ F.k f) p≤
      4*gradSq μ F.k f p*hessNorm μ F.k (logDensity F) f p:=by
  let B:Mat:=fun i j=>orbitHess (conformalBase μ F.k) f i j p
  have rate(i:OrbitSlot):orbitD i (gradSq μ F.k f) p=
      2*scale F.k p*dot μ (B i) (d f p):=by
    change orbitD i (pairing μ F f f) p=_
    rw [d_pairing hm hk hf hf]
    unfold dot B; ring
  have H:=row_sq_le μ B (d f p)
  have S0:0≤scale F.k p:=Real.exp_nonneg _
  have K:0≤4*(scale F.k p)^3:=mul_nonneg (by norm_num) (pow_nonneg S0 3)
  have E:=mul_le_mul_of_nonneg_left H K
  have extra:0≤4*(scale F.k p)^3*dot μ (d f p) (d f p)*(conformalDot μ (logDensity F) f p)^2:=
    mul_nonneg (mul_nonneg K (dot_self_nonneg _ _)) (sq_nonneg _)
  have L:gradSq μ F.k (gradSq μ F.k f) p=
      4*(scale F.k p)^3*dot μ (fun i=>dot μ (B i) (d f p)) (fun i=>dot μ (B i) (d f p)):=by
    unfold gradSq
    simp only [dot_forms]
    change scale F.k p*dot μ (fun i=>orbitD i (gradSq μ F.k f) p) (fun i=>orbitD i (gradSq μ F.k f) p)=_
    simp only [dot,rate];ring
  rw [L]
  unfold gradSq hessNorm
  rw [dot_forms]
  change _≤4*(scale F.k p*dot μ (d f p) (d f p))*(scale F.k p^2*(sqnorm μ B+(conformalDot μ (logDensity F) f p)^2))
  nlinarith only [E,extra]

theorem spinSq_rate {μ:ℝ}(hm:μ≠0){F:Fields}{p:OrbitPlane}
    (hk:DifferentiableAt ℝ F.k p)(V:DifferentiableAt ℝ F.axial p)
    (Y:ContDiffAt ℝ 2 F.twist p)(v:0<F.axial p)(i:OrbitSlot):
    orbitD i (spinSq μ F) p=2*scale F.k p/(F.axial p)^4*dot μ (spinHess μ F p i) (d F.twist p):=by
  let w:=logRadius F;let m:=expWeight (-4) w;let z:=gradSq μ F.k F.twist
  have dw:DifferentiableAt ℝ w p:=V.log v.ne'
  have de:HasDerivAt (fun t:ℝ=>Real.exp (-4*t)) ((-4)*m p) (w p):=by
    convert (((hasDerivAt_id (w p)).const_mul (-4:ℝ)).exp) using 1 <;> simp [m,expWeight,mul_comm]
  have dm:DifferentiableAt ℝ m p:=de.differentiableAt.comp p dw
  have dz:DifferentiableAt ℝ z p:=((hasDerivAt_scaleScalar _).differentiableAt.comp p hk).mul
    ((cd_dot μ (n:=1) Y Y).differentiableAt (by norm_num))
  have E:spinSq μ F=ᶠ[𝓝 p]fun q=>m q*z q:=by
    filter_upwards [V.continuousAt.tendsto.eventually (lt_mem_nhds v)] with q hq
    exact spinSq_factor hq
  rw [show orbitD i (spinSq μ F) p=orbitD i (fun q=>m q*z q) p from directional_congr _ E]
  rw [show orbitD i (fun q=>m q*z q) p=orbitD i m p*z p+m p*orbitD i z p from directional_mul_real _ dm dz]
  rw [show orbitD i m p=(-4*m p)*orbitD i w p from dir_chain dw de]
  change _*z p+m p*orbitD i (pairing μ F F.twist F.twist) p=_
  rw [d_pairing hm hk Y Y]
  unfold z gradSq spinHess dot
  simp only [dot_forms,dot,d]
  dsimp only [m,w]
  rw [square_weight F v]
  ring

theorem spinSq_gradient_le {μ:ℝ}(hm:μ≠0){F:Fields}{p:OrbitPlane}
    (hk:DifferentiableAt ℝ F.k p)(V:DifferentiableAt ℝ F.axial p)
    (Y:ContDiffAt ℝ 2 F.twist p)(v:0<F.axial p):
    gradSq μ F.k (spinSq μ F) p≤4*spinSq μ F p*spinDerivativeSq μ F p:=by
  let B:=spinHess μ F p
  have H:=row_sq_le μ B (d F.twist p)
  have S0:0≤scale F.k p:=Real.exp_nonneg _
  have K:0≤4*(scale F.k p)^3/(F.axial p)^8:=div_nonneg (mul_nonneg (by norm_num) (pow_nonneg S0 3)) (pow_nonneg v.le 8)
  have E:=mul_le_mul_of_nonneg_left H K
  have extra:0≤4*(scale F.k p)^3/(F.axial p)^8*dot μ (d F.twist p) (d F.twist p)*
      (conformalDot μ (logDensity F) F.twist p)^2:=
    mul_nonneg (mul_nonneg K (dot_self_nonneg _ _)) (sq_nonneg _)
  have L:gradSq μ F.k (spinSq μ F) p=
      4*(scale F.k p)^3/(F.axial p)^8*dot μ (fun i=>dot μ (B i) (d F.twist p)) (fun i=>dot μ (B i) (d F.twist p)):=by
    unfold gradSq
    simp only [dot_forms]
    change scale F.k p*dot μ (fun i=>orbitD i (spinSq μ F) p) (fun i=>orbitD i (spinSq μ F) p)=_
    simp only [dot,spinSq_rate hm hk V Y v]
    dsimp only [B]
    ring
  rw [L]
  unfold spinSq rotationSq spinDerivativeSq
  rw [dot_forms μ F.twist F.twist p]
  change _≤4*(scale F.k p*(dot μ (d F.twist p) (d F.twist p)/(F.axial p)^4))*((scale F.k p/(F.axial p)^2)^2*(sqnorm μ B+(conformalDot μ (logDensity F) F.twist p)^2))
  field_simp [v.ne'] at E extra ⊢
  nlinarith only [E,extra]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
