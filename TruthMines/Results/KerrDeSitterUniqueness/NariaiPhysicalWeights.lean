module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiMetricNormalization
import Mathlib.Tactic

/-! # The actual four positive orbit and Killing weights of the Nariai metric -/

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
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

theorem radial_orbit_weight (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈closedOrbitRect2):
    Real.exp (2*S.a p)*S.μ^2=M.sig0 S P Q H p.2/M.factorB S P Q H:=by
  rw [H.conformal p h,M.sig0_eq S P Q H hD ht hp hJ]
  unfold factorB
  rw [←M.factorNorm]
  change H.C*Q.sigma S P p*S.μ^2=
    M.α^2*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P p.2)^2)/(M.α^2/(H.C*S.μ^2))
  unfold sigma
  rw [Q.confluent_radius_constant S P hT p.1]
  field_simp [H.Cpos.ne',S.μ_pos.ne',M.αpos.ne']

theorem polar_orbit_weight (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    Real.exp (2*S.a p)=(Q.Py S P p.2/Q.polarCoordinate S P 0)^2*
      (M.sig0 S P Q H p.2/M.latitudeWeight S P Q H p.2):=by
  have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have e:=M.polar_scaled_square S P Q H hD ht hp hJ hc.2
  rw [H.conformal p hc,M.sig0_eq S P Q H hD ht hp hJ]
  unfold sigma
  rw [Q.confluent_radius_constant S P hT p.1]
  field_simp [M.pole_ne S P Q H hD ht hp hJ,(M.angular_weight_pos S P Q H hD ht hp hJ h.2).ne']
  field_simp [H.Cpos.ne'] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 M.αpos.ne')
  linear_combination -((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P p.2)^2)*e

theorem stationary_weight (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    (S.U p)^2=(M.timeScale S P Q H)^2*((Real.sin p.1)^2*M.sig0 S P Q H p.2/
      ((M.xi S P Q H)^2*(M.horizonFactor S P Q H)^2)):=by
  have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  rw [Q.confluent_lapse_separated S P hD ht hp hJ hT p h,H.lapse p.1 hc.1,mul_pow]
  have ep:(Real.exp (S.a p))^2=Real.exp (2*S.a p):=by rw [pow_two,←Real.exp_add];congr 1;ring
  rw [ep,H.conformal p hc]
  unfold timeScale sigma
  rw [M.sig0_eq S P Q H hD ht hp hJ,M.horizonFactor_eq S P Q H,
    Q.confluent_radius_constant S P hT p.1]
  simp only [mul_pow,Real.sq_sqrt H.Cpos.le]
  have r0:((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P 0)^2)≠0:=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos H.radiusPos) (sq_nonneg _)).ne'
  field_simp [r0,M.αpos.ne',(M.xi_pos S P Q H).ne']

theorem axial_weight (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    (S.V p)^2=M.latitudeWeight S P Q H p.2*(M.horizonFactor S P Q H)^2/
      ((M.xi S P Q H)^2*M.sig0 S P Q H p.2):=by
  let cp:=Q.cP.re
  let a:=Q.polarCoordinate S P 0
  let σ:=M.sig0 S P Q H p.2
  let w:=M.latitudeWeight S P Q H p.2
  let ξ:=M.xi S P Q H
  let F:=M.horizonFactor S P Q H
  have c0:cp≠0:=Q.confluent_cyclic_ne S P hD ht hp hJ hT
  have d0:ξ^2*σ≠0:=mul_ne_zero (pow_ne_zero 2 (M.xi_pos S P Q H).ne') (M.sig0_pos S P Q H p.2).ne'
  have py:Q.Py S P p.2= -cp*Real.exp (S.a p)*S.V p:=
    (Q.confluent_boost_and_polar S P hD ht hp hJ hT p h).2
  have ep:(Real.exp (S.a p))^2=Real.exp (2*S.a p):=by rw [pow_two,←Real.exp_add];congr 1;ring
  have hc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have e:=M.polar_scaled_square S P Q H hD ht hp hJ hc.2
  rw [py,mul_pow,mul_pow,neg_sq,ep,H.conformal p hc] at e
  have ss:σ=M.α^2*Q.sigma S P p:=by
    unfold σ
    rw [M.sig0_eq S P Q H hD ht hp hJ]
    unfold sigma
    rw [Q.confluent_radius_constant S P hT p.1]
  have ve:cp^2*σ*(S.V p)^2=a^2*w:=by
    rw [ss]
    field_simp [H.Cpos.ne'] at e
    apply mul_left_cancel₀ (pow_ne_zero 2 M.αpos.ne')
    linear_combination e
  have ae:cp*F=a*ξ:=M.polar_axis_normalized S P Q H hT
  have aa:=congrArg (fun z:ℝ=>z^2) ae
  change _=w*F^2/(ξ^2*σ)
  apply (eq_div_iff d0).2
  apply mul_left_cancel₀ (pow_ne_zero 2 c0)
  linear_combination ξ^2*ve-w*aa

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
