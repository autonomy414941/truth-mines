/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistEquations
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
import Mathlib.Tactic

/-! # Exact target horocycle and relative-twist square equations

Here X=exp(2p), and C=(Y−c)(Y−d)/X. The mixed derivative terms
cancel using the actual normalized relative-twist gradient equation.
The exact weighted equations for X+C and for (Y−c)^2/X follow
without assuming a target-space maximum principle. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def targetAxialSquare (A:TargetBackground)(z:OrbitPlane):ℝ:=Real.exp (2*A.p z)

def targetHorocycleProduct (A:TargetBackground)(c₀ c₁:ℝ)(z:OrbitPlane):ℝ:=
  (A.Y z-c₁)*targetRelativeTwist A c₀ z

def targetHorocycle (A:TargetBackground)(c₀ c₁:ℝ)(z:OrbitPlane):ℝ:=
  targetAxialSquare A z+targetHorocycleProduct A c₀ c₁ z

theorem targetAxialSquare_pos (A:TargetBackground)(z:OrbitPlane):0<targetAxialSquare A z:=
  Real.exp_pos _

theorem targetHorocycleProduct_smoothAt (A:TargetBackground)(c₀ c₁:ℝ){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    ContDiffAt ℝ ∞ (targetHorocycleProduct A c₀ c₁) z:=
  (Ys.sub contDiffAt_const).mul (targetRelativeTwist_smoothAt A c₀ ps Ys)

theorem targetAxialSquare_smoothAt (A:TargetBackground){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z):ContDiffAt ℝ ∞ (targetAxialSquare A) z:=
  Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)

theorem targetHorocycle_smoothAt (A:TargetBackground)(c₀ c₁:ℝ){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    ContDiffAt ℝ ∞ (targetHorocycle A c₀ c₁) z:=
  (targetAxialSquare_smoothAt A ps).add (targetHorocycleProduct_smoothAt A c₀ c₁ ps Ys)

private theorem targetDrift_eq (μ:ℝ)(A:TargetBackground){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z):
    drift μ A.ρ f z=laplacian μ f z+targetGradientDot μ A.ρ f z/A.ρ z:=by
  unfold drift
  rw [laplacian_eq_dsum μ hf,dot_eq_dsum μ]
  rfl

private theorem drift_add_fields (μ:ℝ)(ρ:OrbitPlane→ℝ){f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f z)(hg:ContDiffAt ℝ ∞ g z):
    drift μ ρ (fun w=>f w+g w) z=drift μ ρ f z+drift μ ρ g z:=by
  have h:=conformalLap_linear μ 1 (hf.of_le (by simp:(2:ℕ∞ω)≤∞)) (hg.of_le (by simp:(2:ℕ∞ω)≤∞))
  simp only [one_mul] at h
  unfold drift
  rw [h,dot_eq_dsum μ,dot_eq_dsum μ,dot_eq_dsum μ]
  simp_rw [d_sumTwo μ _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  simp only [Fin.sum_univ_two]
  ring

private theorem posExp_derivative (t:ℝ):HasDerivAt (fun x:ℝ=>Real.exp (2*x)) (2*Real.exp (2*t)) t:=by
  simpa only [id_eq,mul_one,one_mul,mul_comm] using ((hasDerivAt_id t).const_mul (2:ℝ)).exp

private theorem posExp_derivative₂ (t:ℝ):HasDerivAt (fun x:ℝ=>2*Real.exp (2*x)) (4*Real.exp (2*t)) t:=by
  convert (posExp_derivative t).const_mul (2:ℝ) using 1
  ring

theorem targetAxialSquare_drift (μ:ℝ)(A:TargetBackground){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(heq:TargetEquationsAt μ A z):
    drift μ A.ρ (targetAxialSquare A) z=targetAxialSquare A z*
      (4*targetGradientDot μ A.p A.p z-2*targetPotential A z-4*targetTwistEnergy μ A z):=by
  have hp:=(targetRelativeTwist_weighted_equation μ A 0 ρs ps Ys hρ heq).1
  have H:=drift_chain μ A.ρ (f:=A.p) (φ:=fun x:ℝ=>Real.exp (2*x))
    (φ':=fun x:ℝ=>2*Real.exp (2*x)) (t:=4*Real.exp (2*A.p z))
    (ps.of_le (by simp)) (Eventually.of_forall posExp_derivative) (posExp_derivative₂ (A.p z))
  rw [hp,dot_eq_dsum μ] at H
  unfold targetAxialSquare targetGradientDot
  calc
    _ = _ := H
    _ = _ := by ring

theorem targetHorocycleProduct_drift (μ:ℝ)(A:TargetBackground)(c₀ c₁:ℝ){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(heq:TargetEquationsAt μ A z):
    drift μ A.ρ (targetHorocycleProduct A c₀ c₁) z=
      targetRelativeTwistCoefficient μ A z*targetHorocycleProduct A c₀ c₁ z+
      8*targetAxialSquare A z*targetTwistEnergy μ A z:=by
  let b:=targetRelativeTwist A c₀
  let u:=fun w=>A.Y w-c₁
  have bs:=targetRelativeTwist_smoothAt A c₀ ps Ys
  have us:ContDiffAt ℝ ∞ u z:=Ys.sub contDiffAt_const
  have hY:drift μ A.ρ A.Y z=4*targetGradientDot μ A.p A.Y z:=by
    rw [targetDrift_eq μ A Ys,(targetEquations_semilinear μ A ρs ps Ys hρ heq).2.2.2]
    ring
  have hu:drift μ A.ρ u z=drift μ A.ρ A.Y z:=by
    have H:=drift_chain μ A.ρ (f:=A.Y) (φ:=fun t:ℝ=>t-c₁) (φ':=fun _=>1)
      (t:=0) (Ys.of_le (by simp))
      (Eventually.of_forall fun t=>(hasDerivAt_id t).sub_const c₁)
      (hasDerivAt_const (A.Y z) (1:ℝ))
    simpa [u] using H
  have hb:drift μ A.ρ b z=targetRelativeTwistCoefficient μ A z*b z:=
    (targetRelativeTwist_weighted_equation μ A c₀ ρs ps Ys hρ heq).2
  have ud(i:Fin 2):d μ i u z=d μ i A.Y z:=by
    rw [show u=fun w=>A.Y w-c₁ from rfl,
      d_difference μ i (Ys.differentiableAt (by simp)) (differentiableAt_const c₁)]
    simp [d,directional_const]
  have bD(i:Fin 2):d μ i b z=
      Real.exp (-2*A.p z)*d μ i A.Y z-2*b z*d μ i A.p z:=
    targetRelativeTwist_gradient μ A c₀ ps Ys i
  have cross:conformalDot μ u b z=Real.exp (-2*A.p z)*targetGradientDot μ A.Y A.Y z-
      2*b z*targetGradientDot μ A.p A.Y z:=by
    rw [dot_eq_dsum μ]
    simp_rw [ud,bD]
    unfold targetGradientDot
    simp only [Fin.sum_univ_two]
    ring
  have hExp:Real.exp (2*A.p z)*Real.exp (-4*A.p z)=Real.exp (-2*A.p z):=by
    rw [←Real.exp_add]
    congr 1
    ring
  have hT:8*targetAxialSquare A z*targetTwistEnergy μ A z=
      2*Real.exp (-2*A.p z)*targetGradientDot μ A.Y A.Y z:=by
    unfold targetAxialSquare targetTwistEnergy
    have E:=hExp
    linear_combination (2*targetGradientDot μ A.Y A.Y z)*E
  change drift μ A.ρ (fun w=>u w*b w) z=_
  rw [drift_mul μ A.ρ (us.of_le (by simp)) (bs.of_le (by simp)),hu,hY,hb,cross,hT]
  change _=targetRelativeTwistCoefficient μ A z*(u z*b z)+_
  ring

/-- The horocycle equation, with the exact coefficient 2Λe^{2σ}.
The energy before conformal rescaling is 4(P+T). -/
theorem targetHorocycle_drift (μ:ℝ)(A:TargetBackground)(c₀ c₁:ℝ){z:OrbitPlane}
    (ρs:ContDiffAt ℝ ∞ A.ρ z)(ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z)
    (hρ:0<A.ρ z)(heq:TargetEquationsAt μ A z):
    drift μ A.ρ (targetHorocycle A c₀ c₁) z=
      4*(targetGradientDot μ A.p A.p z+targetTwistEnergy μ A z)*targetHorocycle A c₀ c₁ z-
      2*targetPotential A z*(targetAxialSquare A z-targetHorocycleProduct A c₀ c₁ z):=by
  unfold targetHorocycle
  rw [drift_add_fields μ A.ρ (targetAxialSquare_smoothAt A ps)
    (targetHorocycleProduct_smoothAt A c₀ c₁ ps Ys),
    targetAxialSquare_drift μ A ρs ps Ys hρ heq,targetHorocycleProduct_drift μ A c₀ c₁ ρs ps Ys hρ heq]
  unfold targetRelativeTwistCoefficient
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
