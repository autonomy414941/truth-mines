module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.BernsteinJetNorms
import Mathlib.Tactic

/-! # Twist-square source for the local Bernstein comparison.
The positive source is the norm of the actual twist one-form, even when
the shifted twist itself vanishes. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner

theorem lap_mul_native {μ:ℝ}{F:Fields}{p:OrbitPlane}{f g:OrbitPlane→ℝ}
    (dρ:DifferentiableAt ℝ (orbitRadius F) p)(nρ:orbitRadius F p≠0)
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    lap μ F.k (logDensity F) (fun q=>f q*g q) p=
      g p*lap μ F.k (logDensity F) f p+f p*lap μ F.k (logDensity F) g p+
      2*pairing μ F f g p:=by
  rw [lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,lap_eq_drift dρ nρ,drift_mul μ (orbitRadius F) hf hg]
  unfold pairing; ring

theorem normalizedTwist_rate {F:Fields}{p:OrbitPlane}
    (V:DifferentiableAt ℝ F.axial p)(Y:DifferentiableAt ℝ F.twist p)(v:0<F.axial p)(c:ℝ)(i:OrbitSlot):
    orbitD i (normalizedTwist F c (-2)) p=
      orbitD i F.twist p/(F.axial p)^2-2*normalizedTwist F c (-2) p*orbitD i (logRadius F) p:=by
  let w:=logRadius F;let m:=expWeight (-2) w
  have dw:DifferentiableAt ℝ w p:=V.log v.ne'
  have de:HasDerivAt (fun t:ℝ=>Real.exp (-2*t)) ((-2)*m p) (w p):=by
    convert (((hasDerivAt_id (w p)).const_mul (-2:ℝ)).exp) using 1 <;> simp [m,expWeight,mul_comm]
  have dm:DifferentiableAt ℝ m p:=de.differentiableAt.comp p dw
  have dY:orbitD i (fun q=>F.twist q-c) p=orbitD i F.twist p:=by
    have H:HasDerivAt (fun t:ℝ=>t-c) 1 (F.twist p):= (hasDerivAt_id _).sub_const c
    exact (dir_chain (v:=planarBasis i) Y H).trans (one_mul _)
  unfold normalizedTwist
  change orbitD i (fun q=>(F.twist q-c)*m q) p=_
  rw [show orbitD i (fun q=>(F.twist q-c)*m q) p=
    orbitD i (fun q=>F.twist q-c) p*m p+(F.twist p-c)*orbitD i m p from directional_mul_real _ (Y.sub_const c) dm,dY]
  rw [show orbitD i m p=(-2*m p)*orbitD i w p from dir_chain dw de]
  have Q:m p=((F.axial p)^2)⁻¹:=by
    dsimp only [m,expWeight,w]
    rw [show (-2:ℝ)*Real.log (F.axial p)= -Real.log ((F.axial p)^2) by rw [Real.log_pow];push_cast;ring,
      Real.exp_neg,Real.exp_log (pow_pos v 2)]
  change _=orbitD i F.twist p/(F.axial p)^2-2*((F.twist p-c)*m p)*orbitD i w p
  rw [Q];ring

theorem normalizedTwist_square_source {μ Λ:ℝ}{F:Fields}{Ω:Set OrbitPlane}
    (O:IsOpen Ω)(S:F.Solves μ Λ Ω)(hΛ:0≤Λ){p:OrbitPlane}(hp:p∈Ω)(c:ℝ):
    spinSq μ F p/2≤lap μ F.k (logDensity F) (fun q=>(normalizedTwist F c (-2) q)^2) p/2:=by
  let η:=normalizedTwist F c (-2);let w:=logRadius F
  have N:=O.mem_nhds hp
  have U:=S.Ureg.contDiffAt N;have V:=S.Vreg.contDiffAt N;have Y:=S.Yreg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have dr: DifferentiableAt ℝ (orbitRadius F) p:=(U.mul V).differentiableAt (by norm_num)
  have nr:orbitRadius F p≠0:=mul_ne_zero u.ne' v.ne'
  have dη:ContDiffAt ℝ 2 η p:=(Y.sub contDiffAt_const).mul (contDiffAt_const.mul (V.log v.ne')).exp
  have H:=normalizedTwist_warpedLap O S hp c
  rw [warpedLap_eq_drift (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) nr dη] at H
  have E:lap μ F.k (logDensity F) η p=η p*(4*gradSq μ F.k w p+spinSq μ F p+2*Λ/(F.axial p)^2):=by
    rw [lap_eq_drift dr nr]
    change drift μ (orbitRadius F) η p/areaScale F p=_ at H
    have A:scale F.k p=(areaScale F p)⁻¹:=by unfold scale areaScale;rw [show (-2:ℝ)*F.k p=-(2*F.k p) by ring,Real.exp_neg]
    rw [show scale F.k p*drift μ (orbitRadius F) η p=drift μ (orbitRadius F) η p/areaScale F p by rw [A];ring,H]
    unfold gradSq spinSq;rw [A];ring
  have rate(i:OrbitSlot):orbitD i η p=orbitD i F.twist p/(F.axial p)^2-2*η p*orbitD i w p:=
    normalizedTwist_rate (V.differentiableAt (by norm_num)) (Y.differentiableAt (by norm_num)) v c i
  have extra:0≤scale F.k p*(μ⁻¹^2*(orbitD 0 F.twist p/(F.axial p)^2-4*η p*orbitD 0 w p)^2+
      (orbitD 1 F.twist p/(F.axial p)^2-4*η p*orbitD 1 w p)^2):=
    mul_nonneg (Real.exp_nonneg _) (by positivity)
  have pos:0≤(η p)^2*(spinSq μ F p+2*Λ/(F.axial p)^2):=
    mul_nonneg (sq_nonneg _) (add_nonneg (spinSq_nonneg _ _ _) (div_nonneg (by positivity) (sq_nonneg _)))
  rw [show (fun q=>(normalizedTwist F c (-2) q)^2)=(fun q=>η q*η q) by funext q;ring,
    lap_mul_native dr nr dη dη,E]
  unfold gradSq spinSq rotationSq pairing at *
  simp only [dot_forms,dot,d,rate] at *
  change _≤(η p*(η p*(4*(scale F.k p*_)+_+_))+_+_)/2
  field_simp [v.ne'] at extra pos ⊢
  simp only [div_eq_mul_inv] at extra pos ⊢
  nlinarith only [extra,pos]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Bochner
