/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenHolderAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularOperator
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! # True sine-weighted first derivatives on angular Hölder spaces

Individual first derivatives have odd parity, so they are first taken
in the ambient bounded Hölder space. The sine-weighted
normal first derivative is then bounded operators into the reflected
space. This factorization through order m+1 (rather than the removable
cotangent operator of order m+2) records the actual compact lower-order
structure required by the B1 Fredholm derivative.
-/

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
local notation "E₁" => EvenPeriodic2 (m+1) α
local notation "E₀" => EvenPeriodic2 m α
local notation "H" => BoundedHolder (ℝ×ℝ) ℝ m α

def firstXCLM:E₁→L[ℝ]H:=
  (BoundedHolder.directionalCLM ((1:ℝ),(0:ℝ))).comp
    (evenPeriodicSubmodule2 (m+1) α (2*Real.pi)).subtypeL

@[simp] theorem firstXCLM_apply (u:E₁)(p:ℝ×ℝ):firstXCLM u p=partialX u p:=by
  change BoundedHolder.directionalCLM ((1:ℝ),(0:ℝ)) u.val p=_
  exact BoundedHolder.directionalCLM_apply ((1:ℝ),(0:ℝ)) u.val p

theorem firstX_norm_le (u:E₁):‖firstXCLM u‖≤‖u‖:=by
  have h:=ContinuousLinearMap.le_opNorm (BoundedHolder.directionalCLM (m:=m) (α:=α) (F:=ℝ) ((1:ℝ),(0:ℝ))) u.val
  change ‖firstXCLM u‖≤_ at h
  refine h.trans ?_
  have b:=BoundedHolder.norm_directionalCLM_le (m:=m) (α:=α) (F:=ℝ) ((1:ℝ),(0:ℝ))
  have h1:‖((1:ℝ),(0:ℝ))‖=1:=by simp [Prod.norm_def]
  rw [h1] at b
  simpa using mul_le_mul_of_nonneg_right b (norm_nonneg u.val)

theorem dx_period_x (u:E₁)(x y:ℝ):
    partialX u (x+2*Real.pi,y)=partialX u (x,y):=
  partialX_period_x (u.contDiff.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) u.period_x x y
theorem dx_period_y (u:E₁)(x y:ℝ):
    partialX u (x,y+2*Real.pi)=partialX u (x,y):=
  partialX_period_y (u.contDiff.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) u.period_y x y
theorem dx_odd_x (u:E₁)(x y:ℝ):partialX u (-x,y)=-partialX u (x,y):=by
  simpa using partialX_reflect_x (u.contDiff.differentiable (by exact_mod_cast Nat.succ_ne_zero m))
    (a:=0) (s:=1) (fun x y=>by simpa using u.even_x x y) x y
theorem dx_even_y (u:E₁)(x y:ℝ):partialX u (x,-y)=partialX u (x,y):=by
  simpa using partialX_reflect_y (u.contDiff.differentiable (by exact_mod_cast Nat.succ_ne_zero m))
    (a:=0) (fun x y=>by simpa using u.even_y x y) x y

theorem swap_partialX (ha:α≤1)(u:E₁)(x y:ℝ):
    partialX (swapCLM ha u) (y,x)=partialY u (x,y):=by
  have D:Differentiable ℝ (u:ℝ×ℝ→ℝ):=u.contDiff.differentiable (by simp)
  have eq:(swapCLM ha u:ℝ×ℝ→ℝ)=fun z=>u (z.2,z.1):=
    funext fun z=>swapCLM_apply ha u z.1 z.2
  rw [eq]
  exact partialX_swap D y x

def sine1 (ha:α≤1):BoundedHolder ℝ ℝ m α:=
  BoundedHolder.affineHolder (ContinuousLinearMap.id ℝ ℝ) (-Real.pi/2)
    ContinuousLinearMap.norm_id_le ha (cosHolder m α ha)

@[simp] theorem sine1_apply (ha:α≤1)(x:ℝ):sine1 (m:=m) ha x=Real.sin x:=by
  simp only [sine1,BoundedHolder.affineHolder_apply,ContinuousLinearMap.id_apply,cosHolder_apply]
  rw [show x+ -Real.pi/2=x-Real.pi/2 by ring,Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

private theorem fst_norm_le:
    ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖p.1‖≤1*‖p‖
  rw [one_mul,Prod.norm_def]
  exact le_max_left _ _

@[no_expose] def sineXHolder (ha:α≤1):H:=
  BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    fst_norm_le ha (sine1 ha)

@[simp] theorem sineXHolder_apply (ha:α≤1)(p:ℝ×ℝ):sineXHolder (m:=m) ha p=Real.sin p.1:=by
  simp [sineXHolder]

def sineXDerivativeCLM (ha:α≤1):E₁→L[ℝ]E₀:=
  ((BoundedHolder.mulCLM ha (sineXHolder ha)).comp firstXCLM).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u=>by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply,BoundedHolder.mulCLM_apply,firstXCLM_apply,sineXHolder_apply]
      exact ⟨fun x y=>by simp [dx_period_x,Real.sin_add_two_pi],
        fun x y=>by simp [dx_period_y],
        fun x y=>by simp [Real.sin_neg,dx_odd_x],
        fun x y=>by simp [dx_even_y]⟩

@[simp] theorem sineXDerivativeCLM_apply (ha:α≤1)(u:E₁)(p:ℝ×ℝ):
    sineXDerivativeCLM ha u p=Real.sin p.1*partialX u p:=
  (BoundedHolder.mulCLM_apply ha (sineXHolder ha) (firstXCLM u) p).trans
    (by rw [sineXHolder_apply,firstXCLM_apply])

def sineYDerivativeCLM (ha:α≤1):E₁→L[ℝ]E₀:=
  (swapCLM (m:=m) ha).comp ((sineXDerivativeCLM (m:=m) ha).comp (swapCLM (m:=m+1) ha))

@[simp] theorem sineYDerivativeCLM_apply (ha:α≤1)(u:E₁)(p:ℝ×ℝ):
    sineYDerivativeCLM ha u p=Real.sin p.2*partialY u p:=by
  rcases p with ⟨x,y⟩
  simp [sineYDerivativeCLM,swapCLM_apply,swap_partialX]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
