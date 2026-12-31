module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiMetricPullback
import Mathlib.Tactic

/-! # Exact area and angular momentum of the canonical confluent model -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

theorem model_invariant_algebra:
    4*Real.pi*M.horizonFactor S P Q H/M.xi S P Q H=M.model.horizonArea ∧
    M.model.komarAngularMomentum*(M.xi S P Q H)^2=M.α^4*|Q.polarCoordinate S P 0|:=by
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  let t:=M.model.s_p^2
  let α:=M.α
  have hΛ:=S.Λ_pos
  have r0:r≠0:=H.radiusPos.ne'
  have t0:0≤t:=sq_nonneg _
  obtain ⟨rel,_⟩:=confluent_parameter_relation S.Λ_pos H.Cpos H.radiusPos S.μ_pos H.eps H.const
    (H.polar_root S P Q) H.radius_eq
  change 1-(a/r)^2=(S.Λ*r^3/3)*(1+(a/r)^2)^2 at rel
  have te:t=(a/r)^2:=by unfold t;rw [M.spin,sq_abs]
  rw [←te] at rel
  have l:0<1-t:=by
    rw [rel]
    exact mul_pos (div_pos (mul_pos hΛ (pow_pos H.radiusPos _)) (by norm_num))
      (sq_pos_of_pos (by linarith))
  have t3:3-t≠0:=ne_of_gt (by linarith)
  have t3p:3+t≠0:=ne_of_gt (by positivity)
  have t1:1+t≠0:=ne_of_gt (by positivity)
  have nr:=M.radialNorm
  rw [M.cosmological] at nr
  change α^2*r^2=3*(1-t)/(S.Λ*(3+t)) at nr
  have nre:α^2*r^2*(S.Λ*(3+t))=3*(1-t):=(eq_div_iff (mul_ne_zero hΛ.ne' t3p)).mp nr
  have xi:M.xi S P Q H=(1+t)*(3-t)/(3+t):=by
    unfold xi
    change (3+2*t-t^2)/(3+t)=_
    ring
  have ae:|a|=M.model.s_p*r:=by
    rw [M.spin]
    change |a|=|a/r| * r
    rw [abs_div,abs_of_pos H.radiusPos,div_mul_cancel₀ _ r0]
  constructor
  · unfold horizonFactor radialFactor KerrNariaiParams.horizonArea
    rw [nr,xi,M.cosmological]
    change 4*Real.pi*(3*(1-t)/(S.Λ*(3+t))*(1+t))/((1+t)*(3-t)/(3+t))=
      12*Real.pi*(1-t)/(S.Λ*(3-t))
    field_simp [hΛ.ne',t3,t3p,t1]
    ring
  · have ers:α^4*r*S.Λ*(3+t)^2=3*(1-t)*(1+t)^2:=by
      apply mul_left_cancel₀ (mul_ne_zero hΛ.ne' (pow_ne_zero 3 r0))
      have sq:=congrArg (fun x:ℝ=>x^2) nre
      linear_combination sq+9*(1-t)*rel
    unfold KerrNariaiParams.komarAngularMomentum
    rw [xi,M.cosmological,ae]
    change (3*M.model.s_p*(1-t)/(S.Λ*(3-t)^2))*(((1+t)*(3-t)/(3+t))^2)=
      α^4*(M.model.s_p*r)
    field_simp [hΛ.ne',t3,t3p]
    linear_combination -M.model.s_p*ers

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
