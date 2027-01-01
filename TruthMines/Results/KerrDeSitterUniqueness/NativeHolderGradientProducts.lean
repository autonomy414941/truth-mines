/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderFirstDerivatives
import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularOperator
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic

/-! # True first-order regular products on angular Hölder spaces

Individual first derivatives have odd parity, so they are first taken
in the ambient bounded Hölder space. Their pairs and the sine-weighted
normal first derivative are then bounded operators into the reflected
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
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
variable {m:ℕ}{α:ℝ≥0}
local notation "E₁" => EvenPeriodic2 (m+1) α
local notation "E₀" => EvenPeriodic2 m α
local notation "H" => BoundedHolder (ℝ×ℝ) ℝ m α

def dxProductRight (ha:α≤1)(u:E₁):E₁→L[ℝ]E₀:=
  ((BoundedHolder.mulCLM ha (firstXCLM u)).comp firstXCLM).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun v=>by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply,BoundedHolder.mulCLM_apply,firstXCLM_apply]
      exact ⟨fun x y=>by rw [dx_period_x,dx_period_x],
        fun x y=>by rw [dx_period_y,dx_period_y],
        fun x y=>by rw [dx_odd_x,dx_odd_x,neg_mul_neg],
        fun x y=>by rw [dx_even_y,dx_even_y]⟩

@[simp] theorem dxProductRight_apply (ha:α≤1)(u v:E₁)(p:ℝ×ℝ):
    dxProductRight ha u v p=partialX u p*partialX v p:=by
  change BoundedHolder.mulCLM ha (firstXCLM u) (firstXCLM v) p=_
  rw [BoundedHolder.mulCLM_apply,firstXCLM_apply,firstXCLM_apply]

section AbstractBilinear
variable {A B:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
  [NormedAddCommGroup B][NormedSpace ℝ B]

def boundedBilinear (L:A→ₗ[ℝ](A→L[ℝ]B))(C:ℝ)(h:∀u,‖L u‖≤C*‖u‖):
    A→L[ℝ](A→L[ℝ]B):=L.mkContinuous C h

@[simp] theorem boundedBilinear_apply (L:A→ₗ[ℝ](A→L[ℝ]B))(C:ℝ)
    (h:∀u,‖L u‖≤C*‖u‖)(u:A):boundedBilinear L C h u=L u:=rfl

end AbstractBilinear

def dxProductCLM (ha:α≤1):E₁→L[ℝ](E₁→L[ℝ]E₀):=by
  let L:E₁→ₗ[ℝ](E₁→L[ℝ]E₀):=
    { toFun:=fun u=>dxProductRight ha u
      map_add':=by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        apply EvenPeriodic2.ext
        intro p
        simp only [add_apply,EvenPeriodic2.add_apply,dxProductRight_apply]
        have hAdd:partialX ((u+v:E₁):ℝ×ℝ→ℝ) p=partialX u p+partialX v p:=by
          calc
            _=firstXCLM (u+v) p:=(firstXCLM_apply (u+v) p).symm
            _=firstXCLM u p+firstXCLM v p:=by rw [map_add,BoundedHolder.add_apply]
            _=_:=by rw [firstXCLM_apply,firstXCLM_apply]
        rw [hAdd,add_mul]
      map_smul':=by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        apply EvenPeriodic2.ext
        intro p
        simp only [smul_apply,EvenPeriodic2.smul_apply,RingHom.id_apply,dxProductRight_apply]
        have hSmul:partialX ((c•u:E₁):ℝ×ℝ→ℝ) p=c*partialX u p:=by
          calc
            _=firstXCLM (c•u) p:=(firstXCLM_apply (c•u) p).symm
            _=c*firstXCLM u p:=by rw [map_smul,BoundedHolder.smul_apply,smul_eq_mul]
            _=_:=by rw [firstXCLM_apply]
        rw [hSmul,mul_assoc] }
  have hbound:∀u:E₁,‖L u‖≤(4*2^m)*‖u‖:=by
    intro u
    change ‖dxProductRight ha u‖≤_
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖BoundedHolder.mulHolder ha (firstXCLM u) (firstXCLM v)‖≤_
    exact (BoundedHolder.norm_mulHolder_le ha _ _).trans
      (by gcongr <;> exact firstX_norm_le _)
  exact boundedBilinear (A:=E₁) (B:=E₀) L (4*2^m) hbound

@[simp] theorem dxProductCLM_apply (ha:α≤1)(u v:E₁)(p:ℝ×ℝ):
    dxProductCLM ha u v p=partialX u p*partialX v p:=by
  unfold dxProductCLM
  rw [boundedBilinear_apply]
  exact dxProductRight_apply ha u v p

theorem dxProduct_smooth (ha:α≤1):ContDiff ℝ ∞ (fun z:E₁×E₁=>dxProductCLM ha z.1 z.2):=
  ((dxProductCLM (m:=m) (α:=α) ha).contDiff.comp contDiff_fst).clm_apply contDiff_snd

def dyProduct (ha:α≤1)(u v:E₁):E₀:=
  swapCLM (m:=m) ha (dxProductCLM (m:=m) ha (swapCLM (m:=m+1) ha u) (swapCLM (m:=m+1) ha v))

theorem dyProduct_smooth (ha:α≤1):ContDiff ℝ ∞ (fun z:E₁×E₁=>dyProduct ha z.1 z.2):=by
  let SW:E₁→L[ℝ]E₁:=swapCLM (m:=m+1) ha
  let ST:E₀→L[ℝ]E₀:=swapCLM (m:=m) ha
  have A:ContDiff ℝ ∞ (fun z:E₁×E₁=>SW z.1):=SW.contDiff.comp contDiff_fst
  have B:ContDiff ℝ ∞ (fun z:E₁×E₁=>SW z.2):=SW.contDiff.comp contDiff_snd
  exact ST.contDiff.comp ((dxProduct_smooth (m:=m) (α:=α) ha).comp (A.prodMk B))

@[simp] theorem dyProduct_apply (ha:α≤1)(u v:E₁)(p:ℝ×ℝ):
    dyProduct ha u v p=partialY u p*partialY v p:=by
  rcases p with ⟨x,y⟩
  simp [dyProduct,swapCLM_apply,swap_partialX]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
