module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Matrix.Basic

/-! Inverted Cartesian coordinates on a spatial end.

The components are in the original Cartesian frame. The point p is Y/|Y|²,
where Y denotes the physical coordinates. A smooth function given only
near the origin may be extended arbitrarily by a cutoff. Only local
equalities will be imposed. -/
@[expose] public noncomputable section
open scoped ContDiff
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


abbrev Axis := Fin 4
abbrev Point := Axis → ℝ
abbrev Vec := Axis → ℂ
abbrev Mat := Matrix Axis Axis ℂ

def smooth : Subalgebra ℂ (Point → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Point => (0 : ℂ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : Point => (1 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    exact ContDiff.add (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  mul_mem' := by
    intro f g hf hg
    exact ContDiff.mul (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' c := by
    change ContDiff ℝ ∞ (fun _ : Point => c)
    exact contDiff_const

abbrev FieldFn := ↥smooth
abbrev MatFn := Matrix Axis Axis FieldFn

def value (x : Point) : FieldFn →ₐ[ℂ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def varCLM (i : Axis) : Point →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def coord (i : Axis) : FieldFn := ⟨varCLM i, (varCLM i).contDiff (n := ∞)⟩

def basis (i : Axis) : Point := Pi.single i 1

/-- Inverse squared radius. -/
def t : FieldFn := ∑ i, coord i ^ 2

def pd (v : Point) : Derivation ℂ FieldFn FieldFn where
  toFun f := ⟨fun p => fderiv ℝ f.val p v,
    ((show ContDiff ℝ ∞ f.val from f.property).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.val+g.val) p v = _
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hg : ContDiff ℝ ∞ g.val := g.property
    rw [fderiv_add (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (a • f.val) p v = _
    have hf : ContDiff ℝ ∞ f.val := f.property
    rw [fderiv_const_smul (hf.differentiable (by simp) p)]
    rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (fun _ : Point => (1 : ℂ)) p v = 0
    simp
  leibniz' f g := by
    apply Subtype.ext
    funext p
    change fderiv ℝ (f.val*g.val) p v = _
    have hf : ContDiff ℝ ∞ f.val := f.property
    have hg : ContDiff ℝ ∞ g.val := g.property
    rw [fderiv_mul (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
    rfl

def euler (f : FieldFn) : FieldFn := ∑ i, coord i * pd (basis i) f

/-- Physical Cartesian derivative acting on inverted-coordinate functions. -/
def cart (i : Axis) (f : FieldFn) : FieldFn :=
  t * pd (basis i) f - 2 * coord i * euler f

/-- After removing the common decay factor, t times this expression
is the physical derivative of t f. -/
def act (i : Axis) (f : FieldFn) : FieldFn :=
  cart i f - 2 * coord i * f

end Kelvin

end TruthMines.Results.RingSpinMoments
