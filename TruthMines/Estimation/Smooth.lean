module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth test functions on Euclidean space

Use endomorphisms of the real vector space of all smooth functions.
The coordinates are indexed by an arbitrary finite type. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module
namespace TruthMines.Estimation

variable {V : Type*} [Fintype V]

abbrev Space (V : Type*) := EuclideanSpace ℝ V

def smoothAlgebra (V : Type*) [Fintype V] : Subalgebra ℝ (Space V → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' := fun r => show ContDiff ℝ ∞ (fun _ : Space V => r) from contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg

abbrev Smooth (V : Type*) [Fintype V] := ↥(smoothAlgebra V)
abbrev Op (V : Type*) [Fintype V] := End ℝ (Smooth V)

theorem regular (f : Smooth V) : ContDiff ℝ ∞ f.val := f.property

theorem smoothDiff (f : Smooth V) : Differentiable ℝ f.val :=
  (regular f).differentiable (by simp)

theorem func_ext {f g : Smooth V} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (funext h)

@[simp] theorem eval_add (f g : Smooth V) (x : Space V) :
    (f + g).val x = f.val x + g.val x := rfl
@[simp] theorem eval_sub (f g : Smooth V) (x : Space V) :
    (f - g).val x = f.val x - g.val x := rfl
@[simp] theorem eval_mul (f g : Smooth V) (x : Space V) :
    (f * g).val x = f.val x * g.val x := rfl
@[simp] theorem eval_scale (r : ℝ) (f : Smooth V) (x : Space V) :
    (r • f).val x = r * f.val x := rfl
@[simp] theorem eval_zero (x : Space V) : (0 : Smooth V).val x = 0 := rfl
@[simp] theorem eval_one (x : Space V) : (1 : Smooth V).val x = 1 := rfl

theorem eval_sum {ι : Type*} (s : Finset ι) (g : ι → Smooth V) (x : Space V) :
    (∑ i ∈ s, g i).val x = ∑ i ∈ s, (g i).val x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, eval_add, ih]

/-- Linear function with coefficient vector u. -/
def linear (u : Space V) : Smooth V :=
  ⟨innerSL ℝ u, show ContDiff ℝ ∞ (innerSL ℝ u) from (innerSL ℝ u).contDiff⟩

@[simp] theorem eval_linear (v x : Space V) : (linear v).val x = ⟪v, x⟫ := rfl

def IsAffine (g : Smooth V) : Prop :=
  ∃ (u : Space V) (c : ℝ), ∀ x, g.val x = ⟪u, x⟫ + c

/-- Directional differentiation with a constant direction. -/
def D (u : Space V) : Op V where
  toFun := fun f => ⟨fun x => fderiv ℝ f.val x u,
    ((regular f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' := by
    intro f g
    apply func_ext
    intro x
    change fderiv ℝ (f.val + g.val) x u = _
    rw [fderiv_add (smoothDiff f x) (smoothDiff g x)]
    rfl
  map_smul' := by
    intro r f
    apply func_ext
    intro x
    change fderiv ℝ (r • f.val) x u = _
    rw [fderiv_const_smul (smoothDiff f x)]
    rfl

theorem eval_D (v : Space V) (g : Smooth V) (x : Space V) :
    (D v g).val x = fderiv ℝ g.val x v := rfl

theorem D_linear (v u : Space V) : D v (linear u) = ⟪u, v⟫ • 1 := by
  apply func_ext
  intro x
  rw [eval_D, linear, ContinuousLinearMap.fderiv, eval_scale, eval_one, mul_one]
  rfl

theorem D_one (v : Space V) : D v 1 = 0 := by
  apply func_ext
  intro x
  change fderiv ℝ (Function.const (Space V) (1 : ℝ)) x v = 0
  rw [fderiv_const]
  rfl

theorem D_mul (v : Space V) (g h : Smooth V) : D v (g * h) = D v g * h + g * D v h := by
  apply func_ext
  intro x
  have hh := ((smoothDiff g x).hasFDerivAt.mul (smoothDiff h x).hasFDerivAt).fderiv
  simp only [eval_add, eval_mul, eval_D]
  change fderiv ℝ (g.val * h.val) x v = _
  rw [hh]
  simp
  ring

end TruthMines.Estimation
