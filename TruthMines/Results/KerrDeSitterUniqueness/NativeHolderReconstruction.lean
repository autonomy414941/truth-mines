/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAuxiliaryElimination
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAffineFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularSpaceReconstruction
import Mathlib.Tactic

/-! # Reconstruction from the actual Holder branch

Once the four finite-Hölder profiles have their genuine smooth
representatives, the zero bordered residual yields all literal reduced
Einstein equations, both axis conditions and the corner-regular complex
constraint. The existing off-shell reconstruction gives a frozen
spacetime with the prescribed charges and area. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α

def smoothRegularFields (u:Fin 4→X)(hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ)):
    RegularTrialFields where
  r:=u 0
  a:=u 1
  b:=u 2
  W:=u 3
  r_smooth:=hs 0
  a_smooth:=hs 1
  b_smooth:=hs 2
  W_smooth:=hs 3
  r_reflected:=evenPeriodic_reflected (u 0)
  a_reflected:=evenPeriodic_reflected (u 1)
  b_reflected:=evenPeriodic_reflected (u 2)
  W_reflected:=evenPeriodic_reflected (u 3)

theorem holderZero_reconstruct (hα:0<α)(ha:α≤1)(Λ J:ℝ)(hΛ:0<Λ)(r₀:X)
    (u:Fin 4→X){k:ℝ}(hk:0<k)(area:ℝ)
    (hs:∀i,ContDiff ℝ ∞ (u i:OrbitPlane→ℝ))
    (hR:holderRegularResidual hα ha Λ J (u,k)=0)
    (hB:holderBoundaryRows ha r₀ (u,area)=0)
    (hQ:∀p∈closedOrbitRect2,
      (⟨u 0,u 1,u 2,u 3⟩:FiniteRegularTrialFields m α).regularConstraint k⁻¹ J p=0):
    ∃ S:Space,S.μ=k⁻¹∧S.Λ=Λ∧
      S.u₀=(fun p=>Real.exp (u 0 p-u 1 p))∧S.v₀=(fun p=>Real.exp (u 1 p))∧
      S.a=(u 2:OrbitPlane→ℝ)∧
      (∀x∈Ioo (0:ℝ) Real.pi,S.komarAngularMomentumSlice x=J)∧
      S.horizonAreaLeft=area∧
      S.horizonAreaRight=holderHorizonArea ha Real.pi (u 1) (u 2):=by
  let F:=smoothRegularFields u hs
  let A:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
  have row(p:OrbitPlane)(hp:p∈Exterior)(i:Fin 4):A.finiteRegularTrialRow k⁻¹ Λ J i p=0:=by
    have H:=holderRegularResidual_eval_finite hα ha u k⁻¹ Λ J hp i
    rw [inv_inv,hR] at H
    exact H.symm
  have r(p:OrbitPlane)(hp:p∈Exterior):
      routhianELk k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog p=0:=by
    change routhianELk k⁻¹ Λ A.rho A.conformalLogField A.routhianTargetLog p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).1,row p hp 0]
    ring
  have a(p:OrbitPlane)(hp:p∈Exterior):
      routhianELu k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p=0:=by
    change routhianELu k⁻¹ Λ A.rho A.conformalLogField A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.1,row p hp 1]
    ring
  have y(p:OrbitPlane)(hp:p∈Exterior):
      routhianELY k⁻¹ F.rho F.routhianTargetLog (F.twist J) p=0:=by
    change routhianELY k⁻¹ A.rho A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.2.1,row p hp 3]
    ring
  have c(p:OrbitPlane)(hp:p∈Exterior):
      routhianConstraintC k⁻¹ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p=0:=by
    change routhianConstraintC k⁻¹ Λ A.conformalLogField A.routhianTargetLog (A.twist J) p=0
    rw [(A.finite_routhian_rows hα ha k⁻¹ Λ J hp).2.2.2,row p hp 2,row p hp 1]
    ring
  have north:F.a (Real.pi/2,0)-F.b (Real.pi/2,0)=0:=by
    have e:=congrFun hB 0
    change evenEval (Real.pi/2,0) (u 1-u 2)=0 at e
    simpa [F,smoothRegularFields,EvenPeriodic2.sub_apply] using e
  have south:F.a (Real.pi/2,Real.pi)-F.b (Real.pi/2,Real.pi)=0:=by
    have e:=congrFun hB 1
    change evenEval (Real.pi/2,Real.pi) (u 1-u 2)=0 at e
    simpa [F,smoothRegularFields,EvenPeriodic2.sub_apply] using e
  have left:holderHorizonArea ha 0 (u 1) (u 2)=area:=by
    have e:=congrFun hB 3
    change holderHorizonArea ha 0 (u 1) (u 2)-area=0 at e
    exact sub_eq_zero.mp e
  obtain ⟨S,hμ,hΛ',hU,hV,hA,_,_,hJ,hL,hR'⟩:=
    F.reconstruct_space k⁻¹ Λ J (inv_pos.mpr hk) hΛ r a y c hQ north south
  refine ⟨S,hμ,hΛ',hU,hV,hA,hJ,?_,?_⟩
  · rw [←left,holderHorizonArea_apply]
    exact hL
  · rw [holderHorizonArea_apply]
    exact hR'

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
