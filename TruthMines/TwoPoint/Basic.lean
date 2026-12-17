module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Two-point sets and parameterized curves

A line is given by any nonzero linear functional and a level.
For curves we only require differentiability at the parameters used. -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.TwoPoint

abbrev Plane := ℝ × ℝ

def AtMostTwo {α : Type*} (E : Set α) (f : α → ℝ) :=
  ∀ s ∈ E, ∀ t ∈ E, ∀ u ∈ E, f s = f t → f s = f u → s = t ∨ s = u ∨ t = u

def Twice {α : Type*} (E : Set α) (f : α → ℝ) (b : ℝ) :=
  ∃ s ∈ E, ∃ t ∈ E, s ≠ t ∧ f s = b ∧ f t = b

def proj (a b : ℝ) (p : Plane) := a * p.1 + b * p.2

def Sparse (S : Set Plane) :=
  ∀ a b, a ≠ 0 ∨ b ≠ 0 → AtMostTwo S (proj a b)

/-- Exactly two points on every real affine line. -/
def IsTwoPoint (S : Set Plane) :=
  Sparse S ∧ ∀ a b, a ≠ 0 ∨ b ≠ 0 → ∀ c, Twice S (proj a b) c

structure Curve where
  E : Set ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  dx : ℝ → ℝ
  dy : ℝ → ℝ
  mE : MeasurableSet E
  mx : Measurable x
  my : Measurable y
  mdx : Measurable dx
  mdy : Measurable dy
  diffx : ∀ t ∈ E, HasDerivAt x (dx t) t
  diffy : ∀ t ∈ E, HasDerivAt y (dy t) t

namespace Curve

def point (C : Curve) (t : ℝ) : Plane := (C.x t, C.y t)
def trace (C : Curve) := C.point '' C.E
def vel (C : Curve) (t : ℝ) : Plane := (C.dx t, C.dy t)

def Embedded (C : Curve) (S : Set Plane) :=
  InjOn C.point C.E ∧ C.trace ⊆ S

/-- Slopes giving two points for almost every level occupy at least seven
eighths of the normalized interval, measured by outer length. -/
def Full (C : Curve) :=
  ENNReal.ofReal (7/4) ≤ volume.restrict (Icc (-1 : ℝ) 1)
    {m | ∀ᵐ b : ℝ, Twice C.E (fun t => C.y t - m * C.x t) b}

@[fun_prop] theorem measurable_point (C : Curve) : Measurable C.point := C.mx.prodMk C.my
@[fun_prop] theorem measurable_vel (C : Curve) : Measurable C.vel := C.mdx.prodMk C.mdy
attribute [fun_prop] mx my mdx mdy

variable {C : Curve} {S : Set Plane}

theorem Embedded.mem (h : C.Embedded S) {t : ℝ} (ht : t ∈ C.E) : C.point t ∈ S :=
  h.2 ⟨_, ht, rfl⟩

theorem Embedded.measurable (h : C.Embedded S) : MeasurableSet C.trace :=
  C.mE.image_of_measurable_injOn C.measurable_point h.1

theorem Embedded.atMostTwo (h : C.Embedded S) (hs : Sparse S)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) : AtMostTwo C.E (proj a b ∘ C.point) := by
  intro s h₁ t h₂ u h₃ he hf
  exact (hs a b hab _ (h.mem h₁) _ (h.mem h₂) _ (h.mem h₃) he hf).imp
    (h.1 h₁ h₂) (Or.imp (h.1 h₁ h₃) (h.1 h₂ h₃))

theorem Embedded.atMostTwo_x (h : C.Embedded S) (hs : Sparse S) : AtMostTwo C.E C.x := by
  simpa [proj, Function.comp_def, point] using h.atMostTwo hs 1 0 (.inl one_ne_zero)

theorem Embedded.atMostTwo_y (h : C.Embedded S) (hs : Sparse S) : AtMostTwo C.E C.y := by
  simpa [proj, Function.comp_def, point] using h.atMostTwo hs 0 1 (.inr one_ne_zero)

end Curve

end TruthMines.TwoPoint
