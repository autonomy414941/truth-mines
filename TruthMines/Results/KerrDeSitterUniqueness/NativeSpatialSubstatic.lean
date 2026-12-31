/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Tactic

/-! # Spatial substatic curvature of the native stationary slice

The spatial slice is the circle warp of the actual horizontal metric
Q by the axial radius V. The warped base Ricci and normalized angular
Ricci components below use the already computed true horizontal
connection and curvature. The normalized trace of the lapse Hessian
includes the angular term. The stationary Einstein equations and the
actual dual twist give (5.1)--(5.2) of the index argument.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def spatialHorizontalTrace (S:Space)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  ∑ i:OrbitSlot,∑ j:OrbitSlot,(Q S p)⁻¹ i j*horizHess S f i j p

def spatialHorizontalDot (S:Space)(f g:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  ∑ i:OrbitSlot,∑ j:OrbitSlot,(Q S p)⁻¹ i j*orbD i f p*orbD j g p

def spatialLapseRatio (S:Space)(p:OrbitPlane):ℝ:=
  spatialHorizontalTrace S S.U p/S.U p+
    spatialHorizontalDot S S.U S.V p/(S.U p*S.V p)

def spatialBaseRicci (S:Space)(p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  horizRic S p i j-horizHess S S.V i j p/S.V p

def spatialAngularRicci (S:Space)(p:OrbitPlane):ℝ:=
  -spatialHorizontalTrace S S.V p/S.V p

def spatialSubstaticBase (S:Space)(p:OrbitPlane)(i j:OrbitSlot):ℝ:=
  spatialBaseRicci S p i j-horizHess S S.U i j p/S.U p+
    spatialLapseRatio S p*Q S p i j

def spatialSubstaticAngular (S:Space)(p:OrbitPlane):ℝ:=
  spatialAngularRicci S p-spatialHorizontalDot S S.U S.V p/(S.U p*S.V p)+spatialLapseRatio S p

def spatialTwistB (S:Space)(T:GlobalTwist S)(p:OrbitPlane)(i:OrbitSlot):ℝ:=
  orbD i T.Y p/(2*(S.V p)^2)

def spatialTwistSq (S:Space)(T:GlobalTwist S)(p:OrbitPlane):ℝ:=
  ∑ i:OrbitSlot,∑ j:OrbitSlot,(Q S p)⁻¹ i j*spatialTwistB S T p i*spatialTwistB S T p j

theorem spatialHorizontalTrace_eq (S:Space)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    spatialHorizontalTrace S f p=(Real.exp (2*S.a p))⁻¹*lap S.μ f p:=by
  unfold spatialHorizontalTrace
  rw [Q_inv]
  simp [Fin.sum_univ_two,horizHess,horizGamma_eq,conformalSymbols,CircularNative.sym2]
  unfold lap
  field_simp [S.μ_pos.ne']
  ring

theorem spatialHorizontalDot_eq (S:Space)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    spatialHorizontalDot S f g p=(Real.exp (2*S.a p))⁻¹*dot S.μ f g p:=by
  unfold spatialHorizontalDot
  rw [Q_inv]
  simp [Fin.sum_univ_two,CircularNative.sym2]
  unfold dot
  ring

theorem spatialTwistSq_eq (S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    spatialTwistSq S T p=(Real.exp (2*S.a p))⁻¹*(dot S.μ T.Y T.Y p/(4*S.V p^4)):=by
  unfold spatialTwistSq spatialTwistB
  rw [Q_inv]
  simp [Fin.sum_univ_two,CircularNative.sym2]
  unfold dot
  by_cases hv:S.V p=0
  · simp [hv]
  · field_simp [hv]
    ring

private theorem conformalDot_eq_native (μ:ℝ)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ f g p=dot μ f g p:=by
  change μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
  ring

theorem spatialLapseRatio_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    spatialLapseRatio S p=2*spatialTwistSq S T p-S.Λ:=by
  have h:=scalar_U S T hp
  simp only [conformalEqU,conformalDot_eq_native] at h
  change lap S.μ S.U p+dot S.μ S.U S.V p/S.V p-
    S.U p*dot S.μ T.Y T.Y p/(2*S.V p^4)+S.Λ*Real.exp (2*S.a p)*S.U p=0 at h
  rw [spatialLapseRatio,spatialHorizontalTrace_eq,spatialHorizontalDot_eq,spatialTwistSq_eq]
  linear_combination (norm:= (field_simp [(U_pos S hp).ne',(V_pos S hp).ne',(Real.exp_pos _).ne'];ring))
    (S.U p*Real.exp (2*S.a p))⁻¹*h

theorem spatialDrag_twist_complement (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (i j:OrbitSlot):
    S.V p^2*orbD i S.drag p*orbD j S.drag p/(2*S.U p^2)=
      2*(spatialTwistSq S T p*Q S p i j-spatialTwistB S T p i*spatialTwistB S T p j):=by
  rw [spatialTwistSq_eq]
  unfold spatialTwistB Q dot
  fin_cases i <;> fin_cases j <;>
    simp [CircularNative.sym2,twist_dx_eq S T hp,twist_dy_eq S T hp]
  all_goals
    unfold weight
    field_simp [(U_pos S hp).ne',(V_pos S hp).ne',S.μ_pos.ne',(Real.exp_pos _).ne']
  all_goals ring

theorem spatialSubstaticBase_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (i j:OrbitSlot):
    spatialSubstaticBase S p i j=2*spatialTwistB S T p i*spatialTwistB S T p j:=by
  have E:=horizontal_einstein S hp i j
  have sym:Q S p j i=Q S p i j:=by fin_cases i <;> fin_cases j <;> simp [Q,CircularNative.sym2]
  rw [sym,spatialDrag_twist_complement S T hp] at E
  unfold spatialSubstaticBase spatialBaseRicci
  rw [spatialLapseRatio_eq S T hp]
  linarith

theorem spatialSubstaticAngular_eq (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    spatialSubstaticAngular S p=4*spatialTwistSq S T p:=by
  have h:=scalar_V S T hp
  simp only [conformalEqV,conformalDot_eq_native] at h
  change lap S.μ S.V p+dot S.μ S.U S.V p/S.U p+
    dot S.μ T.Y T.Y p/(2*S.V p^3)+S.Λ*Real.exp (2*S.a p)*S.V p=0 at h
  rw [spatialSubstaticAngular,spatialAngularRicci,spatialHorizontalTrace_eq,spatialHorizontalDot_eq,
    spatialLapseRatio_eq S T hp,spatialTwistSq_eq]
  linear_combination (norm:= (field_simp [(U_pos S hp).ne',(V_pos S hp).ne',(Real.exp_pos _).ne'];ring))
    -(S.V p*Real.exp (2*S.a p))⁻¹*h

theorem spatialSubstaticBase_quadratic (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior)
    (v:OrbitSlot→ℝ):
    (∑ i:OrbitSlot,∑ j:OrbitSlot,v i*spatialSubstaticBase S p i j*v j)=
      2*(∑ i:OrbitSlot,spatialTwistB S T p i*v i)^2:=by
  simp only [spatialSubstaticBase_eq S T hp,Fin.sum_univ_two]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
