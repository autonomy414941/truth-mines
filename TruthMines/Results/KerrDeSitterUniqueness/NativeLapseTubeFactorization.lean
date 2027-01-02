/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeHessian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # The positive lapse separates in the true normal coordinates

The mixed log-lapse derivative vanishes as a consequence of the
physical mixed Hessian identity. On the connected parameter
rectangle this gives an actual positive product, with factors
obtained by restriction to the initial leaf and to one normal
trajectory. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

def tubeLapse (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):ℝ:=S.U (φ z)

private theorem tube_scalar_space_section {f:OrbitPlane→ℝ}{s t:ℝ}
    (hf:DifferentiableAt ℝ f (s,t)):
    HasDerivAt (fun r=>f (r,t)) (orbitD 0 f (s,t)) s:=by
  have D:HasDerivAt (fun r:ℝ=>(r,t)) (planarBasis 0) s:=
    HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t)
  exact hf.hasFDerivAt.comp_hasDerivAt s D

private theorem eq_of_zero_interval_derivative {f:ℝ→ℝ}{a b x y:ℝ}
    (D:∀ t∈Ioo a b,HasDerivAt f 0 t)(hx:x∈Ioo a b)(hy:y∈Ioo a b):f x=f y:=by
  have C:ContinuousOn f (Ioo a b):=fun t ht=>(D t ht).continuousAt.continuousWithinAt
  have M:MonotoneOn f (Ioo a b):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) C
    · intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      exact (D t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      rw [(D t ht).deriv]
  have A:AntitoneOn f (Ioo a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _) C
    · intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      exact (D t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      rw [(D t ht).deriv]
  rcases le_total x y with h|h
  · exact le_antisymm (M hx hy h) (A hx hy h)
  · exact le_antisymm (A hy hx h) (M hy hx h)

variable {S:Space}(W:GlobalTwist S)
variable {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}{δ:ℝ}
variable (F:LapseNormalFamily S β φ δ)
include F

theorem LapseNormalFamily.tube_lapse_regular {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    ContDiffAt ℝ 2 (tubeLapse S φ) z :=
  ((U_smooth S).contDiffAt.of_le (by simp)).comp z
    ((F.regular z ⟨Ioo_subset_Icc_self hz.1,hz.2⟩).of_le (by norm_num))

theorem LapseNormalFamily.tube_lapse_pos {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):0<tubeLapse S φ z:=U_pos S (F.interiorImage hz)

def tubeLogRate (S:Space)(φ:OrbitPlane→OrbitPlane)(z:OrbitPlane):ℝ:=
  orbitD 1 (tubeLapse S φ) z/tubeLapse S φ z

variable (hc:∀ s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0)
variable (hm:∀ t∈Ioo (-δ) δ,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
  ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t))
include W hc hm

theorem LapseNormalFamily.tube_lograte_space_zero {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    HasDerivAt (fun s=>tubeLogRate S φ (s,z.2)) 0 z.1 := by
  let u:=tubeLapse S φ
  have reg:=F.tube_lapse_regular hz
  have d1:DifferentiableAt ℝ (orbitD 1 u) z:=
    (directional_contDiffAt (n:=1) (planarBasis 1) reg).differentiableAt (by norm_num)
  have e0:=tube_scalar_space_section (reg.differentiableAt (by norm_num))
  have e1:=tube_scalar_space_section d1
  have nz: u z≠0:=(F.tube_lapse_pos hz).ne'
  have D:=e1.div e0 nz
  have H:=F.tube_lapse_mixed_rate W hc hm hz
  change orbitD 0 (orbitD 1 u) z=orbitD 0 u z/u z*orbitD 1 u z at H
  change HasDerivAt (fun s=>tubeLogRate S φ (s,z.2))
    ((orbitD 0 (orbitD 1 u) z*u z-orbitD 1 u z*orbitD 0 u z)/(u z)^2) z.1 at D
  rw [H,show (orbitD 0 u z/u z*orbitD 1 u z*u z-orbitD 1 u z*orbitD 0 u z)=0 by
    field_simp [nz];ring,zero_div] at D
  exact D

/-- The exact mixed derivative of log U in the native strip coordinates. -/
theorem LapseNormalFamily.tube_log_mixed_zero {z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    orbitD 0 (orbitD 1 (fun w=>Real.log (tubeLapse S φ w))) z=0 := by
  let u:=tubeLapse S φ
  have e:orbitD 1 (fun w=>Real.log (u w))=ᶠ[𝓝 z] tubeLogRate S φ:=by
    filter_upwards [show ∀ᶠ w in 𝓝 z,w∈Ioo 0 1×ˢIoo (-δ) δ from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with w hw
    have reg:=(F.tube_lapse_regular hw).differentiableAt (by norm_num)
    have d:=orbitD_time_section (reg.log (F.tube_lapse_pos hw).ne')
    have D:=(orbitD_time_section reg).log (F.tube_lapse_pos hw).ne'
    exact d.unique D
  have d1:DifferentiableAt ℝ (orbitD 1 u) z:=
    (directional_contDiffAt (n:=1) (planarBasis 1) (F.tube_lapse_regular hz)).differentiableAt (by norm_num)
  have dr:DifferentiableAt ℝ (tubeLogRate S φ) z:=by
    unfold tubeLogRate
    simp only [div_eq_mul_inv]
    exact d1.mul (((F.tube_lapse_regular hz).differentiableAt (by norm_num)).inv (F.tube_lapse_pos hz).ne')
  change orbitD 0 (orbitD 1 (fun w=>Real.log (u w))) z=0
  unfold orbitD
  rw [e.fderiv_eq]
  exact (tube_scalar_space_section dr).unique (F.tube_lograte_space_zero W hc hm hz)

/-- The literal positive separated factors, not an abstract existence
assumption.  The meridional factor is the initial lapse; the normal
factor is its normalized value along the central trajectory. -/
theorem LapseNormalFamily.tube_lapse_factorization
    {z:OrbitPlane}(hz:z∈Ioo 0 1×ˢIoo (-δ) δ):
    tubeLapse S φ z=tubeLapse S φ (z.1,0)*
      (tubeLapse S φ ((1/2:ℝ),z.2)/tubeLapse S φ ((1/2:ℝ),0)) := by
  let u:=tubeLapse S φ
  let m:ℝ:=1/2
  have mI:m∈Ioo (0:ℝ) 1:=by norm_num [m]
  have h0:(0:ℝ)∈Ioo (-δ) δ:=⟨neg_lt_zero.mpr F.time_pos,F.time_pos⟩
  have E(t:ℝ)(ht:t∈Ioo (-δ) δ):
      tubeLogRate S φ (z.1,t)=tubeLogRate S φ (m,t):=
    eq_of_zero_interval_derivative (f:=fun s=>tubeLogRate S φ (s,t))
      (fun s hs=>F.tube_lograte_space_zero W hc hm (show (s,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩))
      hz.1 mI
  have D(s t:ℝ)(hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ):
      HasDerivAt (fun r=>u (s,r)) (orbitD 1 u (s,t)) t :=
    orbitD_time_section ((F.tube_lapse_regular (show (s,t)∈Ioo 0 1×ˢIoo (-δ) δ from
      ⟨hs,ht⟩)).differentiableAt (by norm_num))
  have p(s t:ℝ)(hs:s∈Ioo 0 1)(ht:t∈Ioo (-δ) δ):u (s,t)≠0:=
    (F.tube_lapse_pos (show (s,t)∈Ioo 0 1×ˢIoo (-δ) δ from ⟨hs,ht⟩)).ne'
  have d(t:ℝ)(ht:t∈Ioo (-δ) δ):HasDerivAt (fun r=>u (z.1,r)/u (m,r)) 0 t:=by
    have h:=(D z.1 t hz.1 ht).div (D m t mI ht) (p m t mI ht)
    have e:=E t ht
    change orbitD 1 u (z.1,t)/u (z.1,t)=orbitD 1 u (m,t)/u (m,t) at e
    field_simp [p _ _ hz.1 ht,p _ _ mI ht] at e
    rw [show (orbitD 1 u (z.1,t)*u (m,t)-u (z.1,t)*orbitD 1 u (m,t))=0 by
      linarith only [e],zero_div] at h
    exact h
  have e:=eq_of_zero_interval_derivative d hz.2 h0
  change u z=u (z.1,0)*(u (m,z.2)/u (m,0))
  field_simp [p _ _ mI hz.2,p _ _ mI h0] at e ⊢
  linarith only [e]

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
