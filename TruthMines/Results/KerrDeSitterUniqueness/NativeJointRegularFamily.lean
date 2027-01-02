/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.RouthianParametricDirect
public import TruthMines.Results.KerrDeSitterUniqueness.RegularLinearizedVariation
import Mathlib.Tactic

/-! # Moving-modulus native regular family

All fields are evaluated at the actual moving conformal coordinate
`(scale(t) x,y)`. The background scale is one. The radius retains
both sine factors and the fixed-charge twist retains its quartic
polar factor, so the physical parameter variation has a regular
polar representation even when the logarithmic target is singular.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

structure JointRegularFamily where
  r : JointPoint→ℝ
  a : JointPoint→ℝ
  b : JointPoint→ℝ
  W : JointPoint→ℝ
  scale : ℝ→ℝ
  r_smooth : ContDiff ℝ ∞ r
  a_smooth : ContDiff ℝ ∞ a
  b_smooth : ContDiff ℝ ∞ b
  W_smooth : ContDiff ℝ ∞ W
  scale_smooth : ContDiff ℝ ∞ scale

namespace JointRegularFamily

variable (F:JointRegularFamily)

def movingCoordinate (z:JointPoint):JointPoint:=(z.1,(F.scale z.1*z.2.1,z.2.2))

theorem movingCoordinate_smooth:ContDiff ℝ ∞ F.movingCoordinate:=
  contDiff_fst.prodMk (((F.scale_smooth.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd))

def R : JointPoint→ℝ:=F.r∘F.movingCoordinate
def A : JointPoint→ℝ:=F.a∘F.movingCoordinate
def C : JointPoint→ℝ:=F.b∘F.movingCoordinate
def Wm : JointPoint→ℝ:=F.W∘F.movingCoordinate

theorem R_smooth:ContDiff ℝ ∞ F.R:=F.r_smooth.comp F.movingCoordinate_smooth
theorem A_smooth:ContDiff ℝ ∞ F.A:=F.a_smooth.comp F.movingCoordinate_smooth
theorem C_smooth:ContDiff ℝ ∞ F.C:=F.b_smooth.comp F.movingCoordinate_smooth
theorem Wm_smooth:ContDiff ℝ ∞ F.Wm:=F.W_smooth.comp F.movingCoordinate_smooth

def radialFactor (z:JointPoint):ℝ:=Real.sin (F.scale z.1*z.2.1)*Real.exp (F.R z)

theorem radialFactor_smooth:ContDiff ℝ ∞ F.radialFactor:=
  (Real.contDiff_sin.comp ((F.scale_smooth.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).mul
    (Real.contDiff_exp.comp F.R_smooth)

def physicalTarget (Λ J:ℝ):JointTarget where
  ρ:=fun z=>Real.sin z.2.2*F.radialFactor z
  p:=fun z=>Real.log (Real.sin z.2.2)+F.A z
  q:=fun z=>Real.log (Real.sin z.2.2)+F.A z+F.C z
  Y:=fun z=>referenceTwist J z.2+Real.sin z.2.2^4*F.Wm z
  Λ:=Λ

def polarInterior : Set JointPoint:={z|z.2.2∈Ioo (0:ℝ) Real.pi}

theorem polarInterior_open:IsOpen polarInterior:=
  isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)

theorem physicalRho_smooth (Λ J:ℝ):ContDiff ℝ ∞ (F.physicalTarget Λ J).ρ:=
  (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).mul F.radialFactor_smooth

theorem physicalTwist_smooth (Λ J:ℝ):ContDiff ℝ ∞ (F.physicalTarget Λ J).Y:=
  ((referenceTwist_smooth J).comp contDiff_snd).add
    (((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).pow 4).mul F.Wm_smooth)

theorem physicalP_smoothOn (Λ J:ℝ):ContDiffOn ℝ ∞ (F.physicalTarget Λ J).p polarInterior:=by
  apply ContDiffOn.add _ F.A_smooth.contDiffOn
  apply ContDiffOn.log (Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  intro z hz
  exact (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'

theorem physicalQ_smoothOn (Λ J:ℝ):ContDiffOn ℝ ∞ (F.physicalTarget Λ J).q polarInterior:=
  (F.physicalP_smoothOn Λ J).add F.C_smooth.contDiffOn

theorem parameterRate_globalSmooth {f:JointPoint→ℝ}(fs:ContDiff ℝ ∞ f)(t:ℝ):
    ContDiff ℝ ∞ (parameterRate f t):=
  ((fs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const).comp
    (contDiff_const.prodMk contDiff_id)

def regularVariation (t:ℝ):RegularVariation where
  P:=parameterRate F.A t
  Z:=fun p=>(1/2:ℝ)*Real.exp (-2*F.A (t,p))*(Real.sin p.2)^2*parameterRate F.Wm t p
  s:=fun p=>parameterRate F.A t p+parameterRate F.C t p
  vRad:=parameterRate F.radialFactor t
  P_smooth:=parameterRate_globalSmooth F.A_smooth t
  Z_smooth:=((contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (F.A_smooth.comp (contDiff_const.prodMk contDiff_id))))).mul
      ((Real.contDiff_sin.comp contDiff_snd).pow 2)).mul (parameterRate_globalSmooth F.Wm_smooth t)
  s_smooth:=(parameterRate_globalSmooth F.A_smooth t).add (parameterRate_globalSmooth F.C_smooth t)
  vRad_smooth:=parameterRate_globalSmooth F.radialFactor_smooth t

theorem physical_parameterP (Λ J t:ℝ){p:OrbitPlane}(hp:p.2∈Ioo (0:ℝ) Real.pi):
    (F.physicalTarget Λ J).P t p=(F.regularVariation t).P p:=by
  have H:=jointSlice_time_rate (((F.physicalP_smoothOn Λ J).contDiffAt
    (polarInterior_open.mem_nhds (show (t,p)∈polarInterior from hp))).differentiableAt (by simp))
  have D:= (jointSlice_time_rate (F.A_smooth.differentiable (by simp) (t,p))).const_add
    (Real.log (Real.sin p.2))
  change HasDerivAt (fun s=>Real.log (Real.sin p.2)+F.A (s,p)) _ t at H
  exact H.unique D

theorem physical_parameters (Λ J t:ℝ){p:OrbitPlane}(hp:p.2∈Ioo (0:ℝ) Real.pi):
    (F.physicalTarget Λ J).s t p=(F.regularVariation t).s p:=by
  have H:=jointSlice_time_rate (((F.physicalQ_smoothOn Λ J).contDiffAt
    (polarInterior_open.mem_nhds (show (t,p)∈polarInterior from hp))).differentiableAt (by simp))
  have D:=((jointSlice_time_rate (F.A_smooth.differentiable (by simp) (t,p))).const_add
    (Real.log (Real.sin p.2))).add (jointSlice_time_rate (F.C_smooth.differentiable (by simp) (t,p)))
  exact H.unique D

theorem physical_parameterv (Λ J t:ℝ)(p:OrbitPlane):
    (F.physicalTarget Λ J).v t p=(F.regularVariation t).v p:=by
  have H:=jointSlice_time_rate ((F.physicalRho_smooth Λ J).differentiable (by simp) (t,p))
  have D:HasDerivAt (fun s=>Real.sin p.2*F.radialFactor (s,p)) (Real.sin p.2*
      parameterRate F.radialFactor t p) t:=
    (jointSlice_time_rate (F.radialFactor_smooth.differentiable (by simp) (t,p))).const_mul _
  exact H.unique D

theorem physical_parameterZ (Λ J t:ℝ){p:OrbitPlane}(hp:p.2∈Ioo (0:ℝ) Real.pi):
    (F.physicalTarget Λ J).Z t p=(F.regularVariation t).Z p:=by
  have H:=jointSlice_time_rate ((F.physicalTwist_smooth Λ J).differentiable (by simp) (t,p))
  have D:=((jointSlice_time_rate (F.Wm_smooth.differentiable (by simp) (t,p))).const_mul
    ((Real.sin p.2)^4)).const_add (referenceTwist J p)
  have DY:parameterRate (F.physicalTarget Λ J).Y t p=(Real.sin p.2)^4*parameterRate F.Wm t p:=
    H.unique D
  change (1/2:ℝ)*Real.exp (-2*(Real.log (Real.sin p.2)+F.A (t,p)))*
    parameterRate (F.physicalTarget Λ J).Y t p=_
  rw [DY,show -2*(Real.log (Real.sin p.2)+F.A (t,p))=
    -(Real.log (Real.sin p.2)+Real.log (Real.sin p.2))-2*F.A (t,p) by ring,
    sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_add,Real.exp_log
      (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2)]
  change _=(1/2:ℝ)*Real.exp (-2*F.A (t,p))*(Real.sin p.2)^2*parameterRate F.Wm t p
  field_simp [(Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne']

end JointRegularFamily
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
