/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderFunctionalCalculus
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularOperator
public import TruthMines.Core.Analysis.HolderSpaces.PeriodicCompactInclusion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # The actual scalar algebra of regular reflected coefficients -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
variable {m:ℕ}{α:ℝ≥0}
local notation "H" => EvenPeriodic2 m α

def evenEval (x:ℝ×ℝ):H→L[ℝ]ℝ:=
  (BoundedHolder.evalCLM x).comp (evenPeriodicSubmodule2 m α (2*Real.pi)).subtypeL

@[simp] theorem evenEval_apply (x:ℝ×ℝ)(u:H):evenEval x u=u x:=rfl

def evenConst (c:ℝ):H:=
  ⟨BoundedHolder.const c,(mem_evenPeriodicSubmodule2_iff _ _).2 (by simp)⟩

@[simp] theorem evenConst_apply (c:ℝ)(x:ℝ×ℝ):evenConst (m:=m) (α:=α) c x=c:=by
  change (BoundedHolder.const c : BoundedHolder (ℝ×ℝ) ℝ m α) x=c
  exact BoundedHolder.const_apply c x

@[simp] theorem evenMulCLM_apply (ha:α≤1)(u v:H)(x:ℝ×ℝ):
    evenMulCLM ha u v x=u x*v x:=BoundedHolder.mulCLM_apply ha u.val v.val x

def evenRepresentation (ha:α≤1):H→L[ℝ](H→L[ℝ]H):=by
  let L : H →ₗ[ℝ] (H→L[ℝ]H) :=
    { toFun := fun u => evenMulCLM (m:=m) ha u
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        apply EvenPeriodic2.ext
        intro x
        simp only [add_apply, evenMulCLM_apply, EvenPeriodic2.add_apply]
        ring
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        apply EvenPeriodic2.ext
        intro x
        simp only [evenMulCLM_apply, EvenPeriodic2.smul_apply,
          smul_apply, RingHom.id_apply]
        ring }
  refine boundedLinearRepresentation (H₀:=H) L (4*2^m) ?_
  intro u
  change ‖evenMulCLM (m:=m) ha u‖≤_
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖BoundedHolder.mulHolder ha u.val v.val‖≤_
  exact BoundedHolder.norm_mulHolder_le ha u.val v.val

@[simp] theorem evenRepresentation_apply (ha:α≤1)(u v:H)(x:ℝ×ℝ):
    evenRepresentation (m:=m) (α:=α) ha u v x=u x*v x:=by
  unfold evenRepresentation
  rw [boundedLinearRepresentation_apply]
  exact evenMulCLM_apply ha u v x

def evenMul (ha:α≤1)(u v:H):H:=evenRepresentation (m:=m) (α:=α) ha u v

@[simp] theorem evenMul_apply (ha:α≤1)(u v:H)(x:ℝ×ℝ):evenMul (m:=m) (α:=α) ha u v x=u x*v x:=
  evenRepresentation_apply ha u v x

theorem evenMul_smooth (ha:α≤1):ContDiff ℝ ∞ (fun z:H×H=>evenMul (m:=m) (α:=α) ha z.1 z.2):=
  ((evenRepresentation (m:=m) (α:=α) ha).contDiff.comp contDiff_fst).clm_apply contDiff_snd

def evenExp (ha:α≤1)(u:H):H:=
  representationExpMap (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha) (evenConst (m:=m) (α:=α) 1) u

@[simp] theorem evenExp_apply (ha:α≤1)(u:H)(x:ℝ×ℝ):evenExp (m:=m) (α:=α) ha u x=Real.exp (u x):=by
  simpa only [evenExp,representationExpMap,evenEval_apply] using representationExp_eval (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha) (evenEval (m:=m) (α:=α) x) (evenConst (m:=m) (α:=α) 1)
    (evenConst_apply (m:=m) (α:=α) 1 x) (fun v w=>evenRepresentation_apply ha v w x) u

theorem evenExp_smooth (ha:α≤1):ContDiff ℝ ∞ (evenExp (m:=m) (α:=α) ha):=
  representationExp_smooth (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha) (evenConst (m:=m) (α:=α) 1)

theorem evenExp_derivative (ha:α≤1)(u:H):
    fderiv ℝ (evenExp (m:=m) (α:=α) ha) u=evenMulCLM ha (evenExp (m:=m) (α:=α) ha u):=by
  apply ContinuousLinearMap.ext
  intro v
  apply EvenPeriodic2.ext
  intro x
  let L:=evenEval (m:=m) (α:=α) x
  have hD:=L.hasFDerivAt.comp u ((evenExp_smooth (m:=m) ha).differentiable
    (by simp) u).hasFDerivAt
  have hE:HasFDerivAt (Real.exp ∘ L) (Real.exp (u x) • L) u:=
    (Real.hasDerivAt_exp (u x)).comp_hasFDerivAt u L.hasFDerivAt
  have eq : (L ∘ evenExp (m:=m) (α:=α) ha) = (Real.exp ∘ L) := by
    funext w
    exact evenExp_apply ha w x
  rw [eq] at hD
  have eqv:=congrArg (fun D:H→L[ℝ]ℝ=>D v) (hD.unique hE)
  change (fderiv ℝ (evenExp (m:=m) (α:=α) ha) u v) x=Real.exp (u x)*v x at eqv
  rw [evenMulCLM_apply,evenExp_apply]
  exact eqv

def evenInverseDomain (ha:α≤1):Set H:={u|IsUnit (evenRepresentation (m:=m) (α:=α) ha u)}

theorem evenInverseDomain_open (ha:α≤1):IsOpen (evenInverseDomain (m:=m) (α:=α) ha):=by
  change IsOpen ((evenRepresentation (m:=m) (α:=α) ha) ⁻¹' {A : H→L[ℝ]H | IsUnit A})
  exact representationUnitDomain_open (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha)

def evenInverse (ha:α≤1)(u:H):H:=
  Ring.inverse (evenRepresentation (m:=m) (α:=α) ha u) (evenConst (m:=m) (α:=α) 1)

theorem evenInverse_apply (ha:α≤1){u:H}(hu:u∈evenInverseDomain (m:=m) (α:=α) ha)(x:ℝ×ℝ):
    evenInverse (m:=m) (α:=α) ha u x=(u x)⁻¹:=
  representationInverse_eval (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha) (evenEval (m:=m) (α:=α) x) (evenConst (m:=m) (α:=α) 1)
    (evenConst_apply (m:=m) (α:=α) 1 x) (fun v w=>evenRepresentation_apply ha v w x) u hu

theorem evenInverse_smoothAt (ha:α≤1){u:H}(hu:u∈evenInverseDomain (m:=m) (α:=α) ha):
    ContDiffAt ℝ ∞ (evenInverse (m:=m) (α:=α) ha) u:=
  representationInverse_smoothAt (H₀:=H) (evenRepresentation (m:=m) (α:=α) ha) (evenConst (m:=m) (α:=α) 1) u hu

theorem evenInverseDomain_of_actual_inverse (ha:α≤1)(u v:H)(h:∀x:ℝ×ℝ,u x*v x=1):
    u∈evenInverseDomain (m:=m) (α:=α) ha:=by
  change IsUnit (evenRepresentation (m:=m) (α:=α) ha u)
  refine ⟨⟨evenRepresentation (m:=m) (α:=α) ha u,evenRepresentation (m:=m) (α:=α) ha v,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro w
    apply EvenPeriodic2.ext
    intro x
    change evenRepresentation (m:=m) (α:=α) ha u (evenRepresentation (m:=m) (α:=α) ha v w) x=w x
    rw [evenRepresentation_apply,evenRepresentation_apply,←mul_assoc,h,one_mul]
  · apply ContinuousLinearMap.ext
    intro w
    apply EvenPeriodic2.ext
    intro x
    change evenRepresentation (m:=m) (α:=α) ha v (evenRepresentation (m:=m) (α:=α) ha u w) x=w x
    rw [evenRepresentation_apply,evenRepresentation_apply,←mul_assoc,mul_comm (v x) (u x),h,one_mul]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
