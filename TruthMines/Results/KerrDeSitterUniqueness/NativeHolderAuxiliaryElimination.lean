/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderTrialEvaluation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCornerForcing
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAugmentedMap
import Mathlib.Tactic

/-! # Elimination of the auxiliary coefficients on the actual local branch

The genuine finite-regularity Noether identity applies to the vanishing
bordered equation. The same variable corner coefficients used by the
Banach map supply its exact complex forcing, so there are no auxiliary
physical degrees of freedom. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

theorem holderAugmentedMap_eliminate (hm:3≤m)(hα:0<α)(ha:α<1)
    (Λ J:ℝ)(r₀:X)(u:Fin 4→X){k:ℝ}(hk:0<k)(β:Fin 3→ℝ)(area:ℝ)
    (hz:∀j,(u,k)∈holderCornerDomain (m:=m) (C j) ha.le)
    (hzero:holderAugmentedMap C hα ha.le Λ J r₀ ((u,(k,β)),area)=0):
    let F:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
    β=0∧(∀p∈closedOrbitRect2,F.regularConstraint k⁻¹ J p=0)∧
      holderRegularResidual hα ha.le Λ J (u,k)=0∧
      holderBoundaryRows ha.le r₀ (u,area)=0:=by
  let F:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
  let e:Fin 3→Y:=fun j=>holderCornerCorrectionE (m:=m) (C j) ha.le (u,k)
  let g:Fin 3→Y:=fun j=>holderCornerCorrectionG (m:=m) (C j) ha.le (u,k)
  let E:Fin 3→OrbitPlane→ℝ:=fun j p=>e j p
  let G:Fin 3→OrbitPlane→ℝ:=fun j p=>g j p
  let f:Fin 3→OrbitPlane→ℝ:=fun j=>cornerCutoff j.succ (C j).ε
  have R:holderRegularResidual hα ha.le Λ J (u,k)=
      ![0,∑j,β j•e j,(∑j,β j•g j)-(∑j,β j•e j),0]:=by
    have h:=congrArg Prod.fst hzero
    change holderRegularResidual hα ha.le Λ J (u,k)-
      ![0,∑j,β j•e j,(∑j,β j•g j)-(∑j,β j•e j),0]=0 at h
    exact sub_eq_zero.mp h
  have ee(p:OrbitPlane):(∑j,β j•e j: Y) p=cornerPotential E β p:=by
    change evenEval p (∑j,β j•e j)=_
    rw [map_sum]
    simp [cornerPotential,E,map_smul]
  have ge(p:OrbitPlane):(∑j,β j•g j: Y) p=cornerPotential G β p:=by
    change evenEval p (∑j,β j•g j)=_
    rw [map_sum]
    simp [cornerPotential,G,map_smul]
  have row (p:OrbitPlane)(hp:p∈Exterior)(i:Fin 4):
      F.finiteRegularTrialRow k⁻¹ Λ J i p=
        ![(0:ℝ),cornerPotential E β p,cornerPotential G β p-cornerPotential E β p,0] i:=by
    have h:=holderRegularResidual_eval_finite hα ha.le u k⁻¹ Λ J hp i
    rw [inv_inv] at h
    change holderRegularResidual hα ha.le Λ J (u,k) i p=F.finiteRegularTrialRow k⁻¹ Λ J i p at h
    rw [←h,R]
    fin_cases i <;> simp [ee,ge,EvenPeriodic2.sub_apply]
    all_goals rfl
  have fs(i:Fin 3):ContDiff ℝ ∞ (f i):=(cornerCutoff_signed i.succ (C i).ε (C i).ε_pos.ne').smooth
  have f0(i:Fin 3):f i (cornerPoint 0)=0:=by
    have h:=(C i).cutoff_values (m:=m) ha.le 0
    simpa [f] using h
  have fk(i j:Fin 3):f i (cornerPoint j.succ)=(if i=j then 1 else 0):=by
    have h:=(C i).cutoff_values (m:=m) ha.le j.succ
    simpa [f] using h
  have hR(p:OrbitPlane)(hp:p∈Exterior):
      routhianELk k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog p=0:=by
    rw [(F.finite_routhian_rows hα ha.le k⁻¹ Λ J hp).1,row p hp 0]
    simp
  have hY(p:OrbitPlane)(hp:p∈Exterior):
      routhianELY k⁻¹ F.rho F.routhianTargetLog (F.twist J) p=0:=by
    rw [(F.finite_routhian_rows hα ha.le k⁻¹ Λ J hp).2.2.1,row p hp 3]
    simp
  have hE(p:OrbitPlane)(hp:p∈Exterior):
      routhianELu k⁻¹ Λ F.rho F.conformalLogField F.routhianTargetLog (F.twist J) p=
        F.rho p*cornerPotential E β p:=by
    rw [(F.finite_routhian_rows hα ha.le k⁻¹ Λ J hp).2.1,row p hp 1]
    rfl
  have hG(p:OrbitPlane)(hp:p∈Exterior):
      routhianConstraintC k⁻¹ Λ F.conformalLogField F.routhianTargetLog (F.twist J) p=
        cornerPotential G β p:=by
    rw [(F.finite_routhian_rows hα ha.le k⁻¹ Λ J hp).2.2.2,row p hp 2,row p hp 1]
    simp
  obtain ⟨hβ,hQ⟩:=F.finite_corner_augmentation hm hα ha (inv_pos.mpr hk) fs f0 fk β
    hR hY hE hG (fun i p hp=>holderCornerCorrection_forcing (m:=m) (C i) hm ha.le (hz i) hp)
  have hβ':β=0:=funext hβ
  rw [hβ',holderAugmentedMap_beta_zero] at hzero
  exact ⟨hβ',hQ,congrArg Prod.fst hzero,congrArg Prod.snd hzero⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
