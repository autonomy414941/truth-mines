/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.Periodic
public import TruthMines.Core.Analysis.HolderSpaces.Derivative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Algebra.Ring.Periodic

/-! # Actual partial derivatives of even periodic functions -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

/-- First coordinate derivative of a function on the ordinary real plane. -/
def partialX (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)

/-- Second coordinate derivative. -/
def partialY (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)

@[simp] theorem partialX_directionalCLM {m : ℕ} {α : ℝ≥0}
    (u : BoundedHolder (ℝ × ℝ) ℝ (m+1) α) :
    (BoundedHolder.directionalCLM (1,0) u : ℝ × ℝ → ℝ) = partialX u :=
  funext (BoundedHolder.directionalCLM_apply (1,0) u)

@[simp] theorem partialY_directionalCLM {m : ℕ} {α : ℝ≥0}
    (u : BoundedHolder (ℝ × ℝ) ℝ (m+1) α) :
    (BoundedHolder.directionalCLM (0,1) u : ℝ × ℝ → ℝ) = partialY u :=
  funext (BoundedHolder.directionalCLM_apply (0,1) u)

theorem partialX_eq_deriv {f : ℝ × ℝ → ℝ}
    (x y : ℝ) (h : DifferentiableAt ℝ f (x,y)) :
    partialX f (x,y) = deriv (fun t => f (t,y)) x := by
  have h₁ : HasDerivAt (fun t : ℝ => (t,y)) ((1:ℝ), (0:ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (h.hasFDerivAt.comp_hasDerivAt x h₁).deriv.symm

theorem partialY_eq_deriv {f : ℝ × ℝ → ℝ} (x y : ℝ)
    (h : DifferentiableAt ℝ f (x,y)) :
    partialY f (x,y) = deriv (fun t => f (x,t)) y := by
  have h₁ : HasDerivAt (fun t : ℝ => (x,t)) ((0:ℝ), (1:ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (h.hasFDerivAt.comp_hasDerivAt y h₁).deriv.symm

private theorem deriv_periodic {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {P : ℝ} (hp : Function.Periodic f P) : Function.Periodic (deriv f) P := by
  intro x
  have h := (hf (x+P)).hasDerivAt.comp x ((hasDerivAt_id x).add_const P)
  change HasDerivAt (fun y => f (y+P)) _ x at h
  have he : (fun y => f (y+P)) = f := funext hp
  rw [he] at h
  simpa using h.deriv.symm

private theorem deriv_reflect {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ} {s : ℝ}
    (he : ∀ t, f (2*a-t) = s*f t) (x : ℝ) :
    deriv f (2*a-x) = -s*deriv f x := by
  have h := HasDerivAt.comp_const_sub (2*a) x (hf (2*a-x)).hasDerivAt
  have hfun : (fun t => f (2*a-t)) = (fun t => s*f t) := funext he
  rw [hfun] at h
  have h' := (hf x).hasDerivAt.const_mul s
  have heq := h.unique h'
  linarith

private theorem sliceX_diff {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (y : ℝ) :
    Differentiable ℝ (fun t => f (t,y)) :=
  fun x => ((hf (x,y)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).differentiableAt

private theorem sliceY_diff {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    Differentiable ℝ (fun t => f (x,t)) :=
  fun y => ((hf (x,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).differentiableAt

theorem partialX_period_x {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) {P : ℝ}
    (hp : ∀ x y, f (x+P,y) = f (x,y)) (x y : ℝ) :
    partialX f (x+P,y) = partialX f (x,y) := by
  rw [partialX_eq_deriv _ _ (hf _), partialX_eq_deriv _ _ (hf _)]
  exact deriv_periodic (sliceX_diff hf y) (fun t => hp t y) x

theorem partialX_period_y {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) {P : ℝ}
    (hp : ∀ x y, f (x,y+P) = f (x,y)) (x y : ℝ) :
    partialX f (x,y+P) = partialX f (x,y) := by
  rw [partialX_eq_deriv _ _ (hf _), partialX_eq_deriv _ _ (hf _)]
  rw [show (fun t => f (t,y+P)) = (fun t => f (t,y)) from funext (fun t => hp t y)]

theorem partialX_reflect_x {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) {a s : ℝ}
    (he : ∀ x y, f (2*a-x,y) = s*f (x,y)) (x y : ℝ) :
    partialX f (2*a-x,y) = -s*partialX f (x,y) := by
  rw [partialX_eq_deriv _ _ (hf _), partialX_eq_deriv _ _ (hf _)]
  exact deriv_reflect (sliceX_diff hf y) (fun t => he t y) x

theorem partialX_reflect_y {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ}
    (he : ∀ x y, f (x,2*a-y) = f (x,y)) (x y : ℝ) :
    partialX f (x,2*a-y) = partialX f (x,y) := by
  rw [partialX_eq_deriv _ _ (hf _), partialX_eq_deriv _ _ (hf _)]
  rw [show (fun t => f (t,2*a-y)) = (fun t => f (t,y)) from funext (fun t => he t y)]

/-- Evenness and 2π-periodicity imply evenness about every integer
multiple of π, so all first normal derivatives vanish there. -/
theorem evenPeriodic_reflect_pole_x {m : ℕ} {α : ℝ≥0} (u : EvenPeriodic2 m α)
    (k : ℤ) (x y : ℝ) :
    u (2*((k:ℝ)*Real.pi)-x,y) = u (x,y) := by
  have hp : Function.Periodic (fun t => u (t,y)) (2*Real.pi) := fun t => u.period_x t y
  have h := hp.int_mul k (-x)
  have he : -x+(k:ℝ)*(2*Real.pi) = 2*((k:ℝ)*Real.pi)-x := by ring
  rw [he] at h
  exact h.trans (u.even_x x y)

theorem partialX_pole_zero {m : ℕ} {α : ℝ≥0} (u : EvenPeriodic2 (m+1) α)
    (k : ℤ) (y : ℝ) : partialX u ((k:ℝ)*Real.pi,y) = 0 := by
  have hu : Differentiable ℝ (u : ℝ × ℝ → ℝ) := u.contDiff.differentiable (by simp)
  have h := partialX_reflect_x hu (a := (k:ℝ)*Real.pi) (s := 1)
    (fun x y => by simpa only [one_mul] using evenPeriodic_reflect_pole_x u k x y)
    ((k:ℝ)*Real.pi) y
  rw [show 2*((k:ℝ)*Real.pi)-(k:ℝ)*Real.pi = (k:ℝ)*Real.pi by ring] at h
  linarith

/-- Pure second derivative, bundled on the ordinary bounded spaces. -/
def partialXXCLM {m : ℕ} {α : ℝ≥0} :
    BoundedHolder (ℝ × ℝ) ℝ (m+2) α →L[ℝ] BoundedHolder (ℝ × ℝ) ℝ m α :=
  (BoundedHolder.directionalCLM (1,0)).comp (BoundedHolder.directionalCLM (1,0))

@[simp] theorem partialXXCLM_apply {m : ℕ} {α : ℝ≥0}
    (u : BoundedHolder (ℝ × ℝ) ℝ (m+2) α) (z : ℝ × ℝ) :
    partialXXCLM u z = partialX (partialX u) z := by
  simp only [partialXXCLM, ContinuousLinearMap.comp_apply, partialX_directionalCLM]

theorem norm_partialXXCLM_le {m : ℕ} {α : ℝ≥0} :
    ‖(partialXXCLM : BoundedHolder (ℝ × ℝ) ℝ (m+2) α →L[ℝ]
      BoundedHolder (ℝ × ℝ) ℝ m α)‖ ≤ 1 := by
  have h : ‖((1:ℝ),(0:ℝ))‖ = 1 := by simp [Prod.norm_def]
  unfold partialXXCLM
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h₁ := BoundedHolder.norm_directionalCLM_le (E := ℝ × ℝ) (F := ℝ)
    (m := m) (α := α) (1,0)
  have h₂ := BoundedHolder.norm_directionalCLM_le (E := ℝ × ℝ) (F := ℝ)
    (m := m+1) (α := α) (1,0)
  rw [h] at h₁ h₂
  exact (mul_le_mul h₁ h₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
