/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistRadial3
import Mathlib.Tactic

/-! # Local radial conductivity away from the axis

The actual planar weighted flux and Euclidean radial conductivity
agree at positive normal radius using the actual off-axis derivative
formula. Local smoothness on the open planar domain suffices: no
evenness or smooth extension across the axis is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual weighted equation is a three-dimensional conductivity
equation at every positive radius. Neither a parity condition nor a
value of the derivative on the radial axis is imposed. -/
theorem radialLift3_weighted_flux_off_axis {a u:OrbitPlane→ℝ}
    {V:Set OrbitPlane}(hV:IsOpen V)(ha:ContDiffOn ℝ ∞ a V)(hu:ContDiffOn ℝ ∞ u V)
    {z:E₃}(hz:radialPoint z∈V)(hr:radialProj z≠0):
    conformalDiv 1 (fun p=>p.1*a p) u (radialPoint z)=
      ‖radialProj z‖*conductivityDiv (lift3 a) (lift3 u) z:=by
  let p:=radialPoint z
  let b:=fun q:OrbitPlane=>a q*orbD 0 u q/q.1
  let c:=fun q:OrbitPlane=>a q*orbD 1 u q
  have hrad:0<‖radialProj z‖:=norm_pos_iff.mpr hr
  have hs:=ha.contDiffAt (hV.mem_nhds hz)
  have us:=hu.contDiffAt (hV.mem_nhds hz)
  have ad:=hs.differentiableAt (by simp)
  have ud (i:OrbitSlot):DifferentiableAt ℝ (orbD i u) p:=
    ((us.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hi:DifferentiableAt ℝ (fun q:OrbitPlane=>q.1⁻¹) p:=
    (hasDerivAt_inv hrad.ne').differentiableAt.comp p differentiableAt_fst
  have bd:DifferentiableAt ℝ b p:=by
    unfold b
    simp only [div_eq_mul_inv]
    exact (ad.mul (ud 0)).mul hi
  have cd:DifferentiableAt ℝ c p:=ad.mul (ud 1)
  have rd:DifferentiableAt ℝ radialPoint z:=(radialPoint_hasFDerivAt hr).differentiableAt
  have b3:DifferentiableAt ℝ (lift3 b) z:=bd.comp z rd
  have c3:DifferentiableAt ℝ (lift3 c) z:=cd.comp z rd
  have flux(i:Fin 3){w:E₃}(hw:radialProj w≠0)(hwV:radialPoint w∈V):
      lift3 a w*partialDeriv i (lift3 u) w=
        if i=2 then lift3 c w else w i*lift3 b w:=by
    rw [lift3_partial hw ((hu.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp)) i]
    by_cases hi:i=2
    · rw [ite_eq_left hi,ite_eq_left hi]
      rfl
    · rw [ite_eq_right hi,ite_eq_right hi]
      change a (radialPoint w)*(w i/‖radialProj w‖*orbD 0 u (radialPoint w))=
        w i*(a (radialPoint w)*orbD 0 u (radialPoint w)/‖radialProj w‖)
      ring
  have hnear:∀ᶠ w in 𝓝 z,radialProj w≠0:=
    ((isClosed_singleton (X:=E₂) (x:=0)).isOpen_compl.preimage radialProj.continuous).mem_nhds hr
  have hVnear:∀ᶠ w in 𝓝 z,radialPoint w∈V:=
    (hV.preimage radialPoint_continuous).mem_nhds hz
  have H0:(fun w=>lift3 a w*partialDeriv 0 (lift3 u) w)=ᶠ[𝓝 z]
      fun w=>w 0*lift3 b w:=by
    filter_upwards [hnear,hVnear] with w hw hwV
    simpa using flux 0 hw hwV
  have H1:(fun w=>lift3 a w*partialDeriv 1 (lift3 u) w)=ᶠ[𝓝 z]
      fun w=>w 1*lift3 b w:=by
    filter_upwards [hnear,hVnear] with w hw hwV
    simpa using flux 1 hw hwV
  have H2:(fun w=>lift3 a w*partialDeriv 2 (lift3 u) w)=ᶠ[𝓝 z] lift3 c:=by
    filter_upwards [hnear,hVnear] with w hw hwV
    simpa using flux 2 hw hwV
  have hDiv:conductivityDiv (lift3 a) (lift3 u) z=
      2*b p+p.1*orbD 0 b p+orbD 1 c p:=by
    unfold conductivityDiv
    rw [Fin.sum_univ_three,partial_eq_germ 0 H0,partial_eq_germ 1 H1,partial_eq_germ 2 H2,
      partial_coordinate_product 0 0 b3,partial_coordinate_product 1 1 b3,
      lift3_partial hr bd 0,lift3_partial hr bd 1,lift3_partial hr cd 2]
    simp [stdBasis,lift3]
    change b p+z 0*(z 0/‖radialProj z‖*orbD 0 b p)+
      (b p+z 1*(z 1/‖radialProj z‖*orbD 0 b p))+orbD 1 c p=
      2*b p+‖radialProj z‖*orbD 0 b p+orbD 1 c p
    field_simp [hrad.ne']
    linear_combination -orbD 0 b p*radialNorm_sq z
  have hFb:(fun q:OrbitPlane=>q.1*a q*orbD 0 u q)=ᶠ[𝓝 p] fun q=>q.1^2*b q:=by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show 0<p.1 from hrad)] with q hq
    change q.1*a q*orbD 0 u q=q.1^2*(a q*orbD 0 u q/q.1)
    field_simp [show q.1≠0 from (show 0<q.1 from hq).ne']
  have Fb : orbD 0 (fun q:OrbitPlane=>q.1*a q*orbD 0 u q) p=
      orbD 0 (fun q:OrbitPlane=>q.1^2*b q) p:=by
    unfold orbD
    rw [hFb.fderiv_eq]
  have hFc:(fun q:OrbitPlane=>q.1*a q*orbD 1 u q)=fun q=>q.1*c q:=by
    funext q
    unfold c
    ring
  have F0:orbD 0 (Prod.fst:OrbitPlane→ℝ) p=1:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 0)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have F1:orbD 1 (Prod.fst:OrbitPlane→ℝ) p=0:=by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ) p (planarBasis 1)=_
    rw [ContinuousLinearMap.fderiv];rfl
  have F2:orbD 0 (fun q:OrbitPlane=>q.1^2) p=2*p.1:=by
    rw [show (fun q:OrbitPlane=>q.1^2)=(fun q=>q.1*q.1) by funext q;ring,
      orbD_mul_at differentiableAt_fst differentiableAt_fst,F0]
    ring
  have hs' : ContDiffAt ℝ ∞ (fun q:OrbitPlane=>q.1*a q) p:=contDiffAt_fst.mul hs
  have hsq : DifferentiableAt ℝ (fun q:OrbitPlane=>q.1^2) p:=differentiableAt_fst.pow 2
  rw [orbDiv1_eq hs' us,Fb,hFc,orbD_mul_at hsq bd,orbD_mul_at differentiableAt_fst cd,F2,F1,hDiv]
  change _=p.1*(2*b p+p.1*orbD 0 b p+orbD 1 c p)
  ring

/-- The actual lifted gradient has the two meridional components in
squared norm at positive radius. -/
theorem radialLift3_gradSq_off_axis {u:OrbitPlane→ℝ}{z:E₃}
    (hr:radialProj z≠0)(hu:DifferentiableAt ℝ u (radialPoint z)):
    gradSq (lift3 u) z=(orbD 0 u (radialPoint z))^2+(orbD 1 u (radialPoint z))^2:=by
  rw [gradSq,Fin.sum_univ_three,lift3_partial hr hu 0,lift3_partial hr hu 1,lift3_partial hr hu 2]
  simp
  field_simp [(norm_pos_iff.mpr hr).ne']
  linear_combination -(orbD 0 u (radialPoint z))^2*radialNorm_sq z

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
