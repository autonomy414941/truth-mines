module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentQuarticData
public import TruthMines.Results.KerrDeSitterUniqueness.NariaiParameterAlgebra
import Mathlib.Tactic

/-! # Extract the canonical rotating Kerr–Nariai parameters -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)

theorem polar_root:
    H.B=(Q.polarCoordinate S P 0)^2*(-H.ε+(S.Λ*H.C/3)*(Q.polarCoordinate S P 0)^2):=by
  have e:=H.polar 0 ⟨le_rfl,Real.pi_pos.le⟩
  rw [(Q.polar_endpoint_zero_rates S P).1] at e
  linear_combination -e

structure NormalizedModel where
  α : ℝ
  model : KerrNariaiParams
  αpos : 0<α
  scale : α^2*(-H.ε+(S.Λ*H.C/3)*(Q.polarCoordinate S P 0)^2)=H.C
  cosmological : model.Λ=S.Λ
  spin : model.s_p=|Q.polarCoordinate S P 0/Q.radialCoordinate S P 0|
  radialNorm : α^2*(Q.radialCoordinate S P 0)^2=
    3*(1-model.s_p^2)/(model.Λ*(3+model.s_p^2))
  factorNorm : α^2/(H.C*S.μ^2)=
    (3-6*model.s_p^2-(model.s_p^2)^2)/(3+model.s_p^2)

theorem normalized_model:Nonempty (NormalizedModel S P Q H):=by
  let r:=Q.radialCoordinate S P 0
  let a:=Q.polarCoordinate S P 0
  obtain ⟨α,α0,sc⟩:=carter_normalizing_scale (Λ:=S.Λ) (ε:= -H.ε) (a:=a) H.Cpos H.Bpos (H.polar_root S P Q)
  obtain ⟨rel,spinBound⟩:=confluent_parameter_relation S.Λ_pos H.Cpos H.radiusPos S.μ_pos
    H.eps H.const (H.polar_root S P Q) H.radius_eq
  change 1-(a/r)^2=(S.Λ*r^3/3)*(1+(a/r)^2)^2 at rel
  change (a/r)^2<2*Real.sqrt 3-3 at spinBound
  let M:KerrNariaiParams:={
    Λ:=S.Λ
    s_p:=|a/r|
    Λ_pos:=S.Λ_pos
    s_p_nonneg:=abs_nonneg _
    sub_ultracold:=by rw [sq_abs];exact spinBound }
  obtain ⟨rad,fac⟩:=confluent_norm_identities S.Λ_pos H.Cpos H.radiusPos S.μ_pos α0 H.eps H.radius_eq sc rel
  refine ⟨{ α:=α,model:=M,αpos:=α0,scale:=sc,cosmological:=rfl,spin:=rfl,radialNorm:=?_,factorNorm:=?_ }⟩
  · change _=3*(1-|a/r|^2)/(S.Λ*(3+|a/r|^2))
    rwa [sq_abs]
  · change _=(3-6*|a/r|^2-(|a/r|^2)^2)/(3+|a/r|^2)
    rwa [sq_abs]

end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
