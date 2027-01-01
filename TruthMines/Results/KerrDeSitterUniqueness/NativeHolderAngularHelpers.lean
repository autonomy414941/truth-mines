/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularOperator
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Holder operations used by the native B1 residual maps

The canonical angular operator keeps these implementation helpers private.
The B1 residuals require the explicit coordinate operations on its
actual even-periodic Holder spaces. They are built directly from the
canonical directional, affine-pullback and multiplication maps. -/

@[expose] public noncomputable section
open scoped NNReal ContDiff
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

local notation "Plane" => ℝ × ℝ
variable {m : ℕ} {α : ℝ≥0}

theorem partialX_swap {f : Plane → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    partialX (fun z => f (z.2,z.1)) (x,y) = partialY f (y,x) := by
  have hs : Differentiable ℝ (fun z : Plane => f (z.2,z.1)) :=
    hf.comp (differentiable_snd.prodMk differentiable_fst)
  rw [partialX_eq_deriv _ _ (hs _), partialY_eq_deriv _ _ (hf _)]

@[no_expose] def evenCosX (m : ℕ) (α : ℝ≥0) (hα₁ : α ≤ 1) : EvenPeriodic2 m α := by
  refine ⟨BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα₁ (cosHolder m α hα₁), ?_⟩
  apply (mem_evenPeriodicSubmodule2_iff _ _).2
  simp [Real.cos_add_two_pi]

@[simp] theorem evenCosX_apply (m : ℕ) (α : ℝ≥0) (hα₁ : α ≤ 1) (x y : ℝ) :
    evenCosX m α hα₁ (x,y) = Real.cos x := by
  change BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα₁ (cosHolder m α hα₁) (x,y) = _
  simp

def evenMulCLM (hα₁ : α ≤ 1) (a : EvenPeriodic2 m α) :
    EvenPeriodic2 m α →L[ℝ] EvenPeriodic2 m α :=
  ((BoundedHolder.mulCLM hα₁ a.val).comp
    (evenPeriodicSubmodule2 m α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, BoundedHolder.mulCLM_apply]
      let U : EvenPeriodic2 m α := u
      exact ⟨fun x y => by change a (x+2*Real.pi,y)*U (x+2*Real.pi,y) = a (x,y)*U (x,y); rw [a.period_x,U.period_x],
        fun x y => by change a (x,y+2*Real.pi)*U (x,y+2*Real.pi) = a (x,y)*U (x,y); rw [a.period_y,U.period_y],
        fun x y => by change a (-x,y)*U (-x,y) = a (x,y)*U (x,y); rw [a.even_x,U.even_x],
        fun x y => by change a (x,-y)*U (x,-y) = a (x,y)*U (x,y); rw [a.even_y,U.even_y]⟩

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
