/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Actual corner/open-axis overlap geometry

An outer logarithmic corner neighborhood maps into the true
physical open-axis margin. Conversely a fixed smaller physical
polar neighborhood is mapped by the genuine inverse polar chart
into a bounded logarithmic corner window. The two inward signs
are retained. These are only domain facts, not a change of
variables estimate or a compactness assertion. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem logCorner_outer_radius_bounds {r0 t θ:ℝ}(hr:0<r0)
    (ht:t∈Icc (-Real.log (5/4)) (Real.log 2)):
    r0/2≤logCornerRadius r0 (t,θ)∧logCornerRadius r0 (t,θ)≤5*r0/4:=by
  have hL:1/2≤Real.exp (-t):=by
    have H:=Real.exp_le_exp.mpr (show -Real.log 2≤-t by linarith [ht.2])
    rwa [Real.exp_neg,Real.exp_log (by norm_num:0<(2:ℝ)),show (2:ℝ)⁻¹=1/2 by norm_num] at H
  have hU:Real.exp (-t)≤5/4:=by
    have H:=Real.exp_le_exp.mpr (show -t≤Real.log (5/4) by linarith [ht.1])
    rwa [Real.exp_log (by norm_num:0<(5/4:ℝ))] at H
  unfold logCornerRadius
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hL hr.le]
  · nlinarith only [mul_le_mul_of_nonneg_left hU hr.le]

/-- The actual outer corner-axis overlap, including a small negative
range of the logarithmic time. The physical axial coordinate has
both strict positive horizon margins of size r0/4. -/
theorem logCorner_outer_axis_overlap {μ r0 δ t θ:ℝ}(hμ:0<μ)(hr:0<r0)(hrδ:r0≤δ)
    (hrx:r0≤μ*Real.pi/2)(left north:Bool)
    (ht:t∈Icc (-Real.log (5/4)) (Real.log 2))(hθ:θ∈Icc 0 (Real.pi/6)):
    let p:=logCornerMap μ left north r0 (t,θ)
    r0/4≤μ*p.1∧μ*p.1≤μ*Real.pi-r0/4∧
      p.2∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ):=by
  let r:=logCornerRadius r0 (t,θ)
  let X:=logCornerX r0 (t,θ)
  let Y:=logCornerY r0 (t,θ)
  let p:=logCornerMap μ left north r0 (t,θ)
  have hrp:0<r:=logCornerRadius_pos hr _
  have hR:=logCorner_outer_radius_bounds (θ:=θ) hr ht
  have hc:1/2≤Real.cos θ:=by
    have H:=Real.cos_le_cos_of_nonneg_of_le_pi hθ.1
      (show Real.pi/3≤Real.pi by linarith [Real.pi_pos])
      (show θ≤Real.pi/3 by linarith [hθ.2,Real.pi_pos])
    rwa [Real.cos_pi_div_three] at H
  have hs:Real.sin θ≤1/2:=by
    have H:=Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2)≤θ by linarith [hθ.1,Real.pi_pos])
      (show Real.pi/6≤Real.pi/2 by linarith [Real.pi_pos]) hθ.2
    rwa [Real.sin_pi_div_six] at H
  have hs0:0≤Real.sin θ:=Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (by linarith [hθ.2,Real.pi_pos])
  have hXL:r0/4≤X:=by
    change r0/4≤r*Real.cos θ
    calc _=(r0/2)*(1/2):=by ring
         _≤r*(1/2):=mul_le_mul_of_nonneg_right hR.1 (by norm_num)
         _≤_:=mul_le_mul_of_nonneg_left hc hrp.le
  have hXU:X≤5*r0/4:=
    (show X≤r from by
      change r*Real.cos θ≤r
      simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hrp.le).trans hR.2
  have hY0:0≤Y:=mul_nonneg hrp.le hs0
  have hYU:Y≤δ:=by
    calc Y=r*Real.sin θ:=rfl
         _≤r*(1/2):=mul_le_mul_of_nonneg_left hs hrp.le
         _≤(5*r0/4)*(1/2):=mul_le_mul_of_nonneg_right hR.2 (by norm_num)
         _≤δ:=by linarith
  have hPhys:μ*p.1=if left then X else μ*Real.pi-X:=by
    cases left <;> simp only [logCornerMap,logCornerSide,logCornerSign,Bool.false_eq_true,
      if_false,if_true,one_mul,p]
    all_goals change _=_
    all_goals field_simp [hμ.ne'] <;> ring
  change r0/4≤μ*p.1∧μ*p.1≤μ*Real.pi-r0/4∧_
  rw [hPhys]
  refine ⟨?_,?_,?_⟩
  · cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      linarith only [hXL,hXU,hrx,hr]
  · cases left <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      linarith only [hXL,hXU,hrx,hr]
  · cases north
    · change Real.pi+(-1)*Y∈Icc (Real.pi-δ) Real.pi
      exact ⟨by linarith,by linarith⟩
    · change 0+1*Y∈Icc 0 δ
      simpa using And.intro hY0 hYU

def logCornerInverseRadius (X Y:ℝ):ℝ:=Real.sqrt (X^2+Y^2)

def logCornerInversePoint (r0 X Y:ℝ):OrbitPlane:=
  (Real.log (r0/logCornerInverseRadius X Y),Real.arctan (Y/X))

/-- The inverse of the actual corner chart on a smaller physical
open-axis overlap, including the axis endpoint Y=0. -/
theorem logCorner_axis_outer_inverse {μ r0 X Y:ℝ}(hr:0<r0)
    (hX:X∈Icc (r0/8) (r0/2))(hY:Y∈Icc 0 (r0/16))(left north:Bool):
    let z:=logCornerInversePoint r0 X Y
    z.1∈Icc 0 (Real.log 8)∧z.2∈Icc 0 (Real.pi/6)∧
    logCornerMap μ left north r0 z=
      (logCornerSide left+logCornerSign left*X/μ,logCornerSide north+logCornerSign north*Y):=by
  let r:=logCornerInverseRadius X Y
  let z:=logCornerInversePoint r0 X Y
  have hXp:0<X:=by linarith [hX.1]
  have hr0:0≤r:=Real.sqrt_nonneg _
  have hR2:r^2=X^2+Y^2:=Real.sq_sqrt (by positivity)
  have hXL:X≤r:=by
    nlinarith only [hR2,sq_nonneg Y,hr0,hXp]
  have hrp:0<r:=hXp.trans_le hXL
  have hRlow:r0/8≤r:=hX.1.trans hXL
  have hXS:X^2≤(r0/2)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX.2) (add_nonneg hXp.le (by positivity))]
  have hYS:Y^2≤(r0/16)^2:=by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hY.2) (add_nonneg hY.1 (by positivity))]
  have hRupper:r≤r0:=by nlinarith only [hR2,hXS,hYS,hr0,hr]
  have hRat:0<r0/r:=div_pos hr hrp
  have htimeL:0≤z.1:=Real.log_nonneg ((le_div_iff₀ hrp).2 (by simpa using hRupper))
  have htimeU:z.1≤Real.log 8:=Real.log_le_log hRat ((div_le_iff₀ hrp).2 (by linarith))
  have hRatio:0≤Y/X:=div_nonneg hY.1 hXp.le
  have hRatioU:Y/X≤1/2:=(div_le_iff₀ hXp).2 (by linarith [hY.2,hX.1])
  have hθ0:0≤z.2:=Real.arctan_nonneg.mpr hRatio
  have hθU:z.2≤Real.pi/6:=(Real.arctan_le_self hRatio).trans
    (hRatioU.trans (by linarith [Real.pi_gt_three]))
  have hRadius:logCornerRadius r0 z=r:=by
    change r0*Real.exp (-Real.log (r0/r))=r
    rw [Real.exp_neg,Real.exp_log hRat]
    field_simp [hr.ne',hrp.ne']
  have hSS:1+(Y/X)^2=(X^2+Y^2)/X^2:=by
    field_simp [hXp.ne']
    ring
  have hDen:Real.sqrt (1+(Y/X)^2)=r/X:=by
    rw [hSS,Real.sqrt_div (by positivity),Real.sqrt_sq hXp.le]
    rfl
  have hcos:logCornerX r0 z=X:=by
    change logCornerRadius r0 z*Real.cos (Real.arctan (Y/X))=X
    rw [hRadius,Real.cos_arctan,hDen]
    field_simp [hXp.ne',hrp.ne']
  have hsin:logCornerY r0 z=Y:=by
    change logCornerRadius r0 z*Real.sin (Real.arctan (Y/X))=Y
    rw [hRadius,Real.sin_arctan,hDen]
    field_simp [hXp.ne',hrp.ne']
  refine ⟨⟨htimeL,htimeU⟩,⟨hθ0,hθU⟩,?_⟩
  change logCornerMap μ left north r0 z=_
  rw [logCornerMap,hcos,hsin]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
