module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiInvariantAlgebra
import Mathlib.Tactic

/-! # True equal horizon areas and absolute Komar invariant of the confluent model -/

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

theorem horizon_length (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    {x:ℝ}(hx:x=0∨x=Real.pi):
    areaCoord S x Real.pi*M.xi S P Q H=2*M.horizonFactor S P Q H:=by
  have e:=Q.horizon_cyclic_area S P hD ht hp hJ hx
  rw [hT,mul_zero,add_zero] at e
  have b:=M.polar_axis_normalized S P Q H hT
  apply mul_left_cancel₀ (Q.confluent_cyclic_ne S P hD ht hp hJ hT)
  linear_combination M.xi S P Q H*e-2*b

theorem input_horizon_area (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    {x:ℝ}(hx:x=0∨x=Real.pi):2*Real.pi*areaCoord S x Real.pi=M.model.horizonArea:=by
  have e:=M.horizon_length S P Q H hD ht hp hJ hT hx
  rw [←(M.model_invariant_algebra S P Q H).1]
  apply (eq_div_iff (M.xi_pos S P Q H).ne').2
  linear_combination 2*Real.pi*e

theorem input_komar (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    |P.J|=M.model.komarAngularMomentum:=by
  let a:=Q.polarCoordinate S P 0
  let d:=(Q.radialCoordinate S P 0)^2+a^2
  let ξ:=M.xi S P Q H
  let L:=areaCoord S 0 Real.pi
  have d0:d≠0:=(add_pos_of_pos_of_nonneg (sq_pos_of_pos H.radiusPos) (sq_nonneg a)).ne'
  have e:L^2*a=4*P.J*d^2:=Q.horizon_real_moment S P hD ht hp hJ (x:=0) (Or.inl rfl)
  have b:L*ξ=2*M.α^2*d:=by
    have t:=M.horizon_length S P Q H hD ht hp hJ hT (x:=0) (Or.inl rfl)
    rw [M.horizonFactor_eq S P Q H] at t
    linear_combination t
  have sq:=congrArg (fun z:ℝ=>z^2) b
  have z:P.J*ξ^2=M.α^4*a:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 d0)
    linear_combination (a*sq-ξ^2*e)/4
  have zz:=congrArg abs z
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ξ),abs_of_pos (pow_pos M.αpos 4)] at zz
  apply mul_right_cancel₀ (pow_ne_zero 2 (M.xi_pos S P Q H).ne')
  rw [(M.model_invariant_algebra S P Q H).2]
  exact zz

theorem input_equal_areas (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    S.horizonAreaLeft=M.model.horizonArea∧S.horizonAreaRight=M.model.horizonArea:=by
  have e0:S.horizonAreaLeft=2*Real.pi*areaCoord S 0 Real.pi:=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft areaCoord
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have eπ:S.horizonAreaRight=2*Real.pi*areaCoord S Real.pi Real.pi:=by
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaRight areaCoord
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    ring
  exact ⟨e0.trans (M.input_horizon_area S P Q H hD ht hp hJ hT (Or.inl rfl)),
    eπ.trans (M.input_horizon_area S P Q H hD ht hp hJ hT (Or.inr rfl))⟩

end NormalizedModel
end ConfluentQuarticData

theorem classify_confluent_rotating (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):
    ∃N:KerrNariaiParams,Nonempty (IsEquivariantlyIsometricToKerrNariai4 S N) ∧
      N.Λ=S.Λ ∧ S.horizonAreaLeft=N.horizonArea ∧ S.horizonAreaRight=N.horizonArea ∧
      N.komarAngularMomentum=|P.J|:=by
  obtain ⟨H⟩:=Q.confluent_quartic_data S P hD ht hp hJ hT
  obtain ⟨M⟩:=H.normalized_model S P Q
  obtain ⟨a,b⟩:=M.input_equal_areas S P Q H hD ht hp hJ hT
  exact ⟨M.model,M.actual_KN_isometry S P Q H hD ht hp hJ hT,M.cosmological,a,b,
    (M.input_komar S P Q H hD ht hp hJ hT).symm⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
