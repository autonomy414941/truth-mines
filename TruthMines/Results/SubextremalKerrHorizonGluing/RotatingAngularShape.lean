module

public import TruthMines.Results.SubextremalKerrHorizonGluing.Volterra
public import TruthMines.Results.SubextremalKerrHorizonGluing.CompactIntegral
public import TruthMines.Results.SubextremalKerrHorizonGluing.PathRestriction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Rotating unit-determinant angular shape

The intrinsic bridge uses a genuine positive two-dimensional metric
whose principal axes rotate. Its mixed logarithmic derivative has a
nonzero antisymmetric memory, although the metric returns to the
same isotropic value. This term, together with the angular
contraction, is responsible for the signed axial torsion transfer.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

/-- Symmetric positive definite shape of determinant one. -/
def shape (ρ χ : ℝ) : Fin 3→ℝ :=
  ![Real.cosh ρ+Real.sinh ρ*Real.cos χ,
    Real.sinh ρ*Real.sin χ,
    Real.cosh ρ-Real.sinh ρ*Real.cos χ]

def shapeVelocity (ρ χ a d : ℝ) : Fin 3→ℝ :=
  ![Real.sinh ρ*a+Real.cosh ρ*a*Real.cos χ-Real.sinh ρ*Real.sin χ*d,
    Real.cosh ρ*a*Real.sin χ+Real.sinh ρ*Real.cos χ*d,
    Real.sinh ρ*a-Real.cosh ρ*a*Real.cos χ+Real.sinh ρ*Real.sin χ*d]

lemma shape_det (ρ χ : ℝ) : shape ρ χ 0*shape ρ χ 2-(shape ρ χ 1)^2=1 := by
  simp [shape]
  linear_combination Real.cosh_sq_sub_sinh_sq ρ -
    (Real.sinh ρ)^2 * Real.sin_sq_add_cos_sq χ

lemma shape_pos (ρ χ : ℝ) : 0<shape ρ χ 0 := by
  have hc := Real.cosh_pos ρ
  have h := Real.cosh_sq_sub_sinh_sq ρ
  have h₁ : |Real.sinh ρ|<Real.cosh ρ := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (Real.cosh ρ+Real.sinh ρ),
      sq_nonneg (Real.cosh ρ-Real.sinh ρ)]
  have hh : |Real.sinh ρ*Real.cos χ|≤|Real.sinh ρ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  simp only [shape,Matrix.cons_val_zero]
  linarith [(neg_abs_le (Real.sinh ρ*Real.cos χ))]

lemma shape_zero (χ : ℝ) : shape 0 χ=![1,0,1] := by
  funext i
  fin_cases i <;> simp [shape]

lemma shape_deriv {ρ χ : ℝ→ℝ} {a d t : ℝ}
    (hρ : HasDerivAt ρ a t) (hχ : HasDerivAt χ d t) (i : Fin 3) :
    HasDerivAt (fun v=>shape (ρ v) (χ v) i) (shapeVelocity (ρ t) (χ t) a d i) t := by
  fin_cases i
  · convert hρ.cosh.fun_add (hρ.sinh.fun_mul hχ.cos) using 1 <;> simp [shape,shapeVelocity] <;> ring
  · convert hρ.sinh.fun_mul hχ.sin using 1 <;> simp [shape,shapeVelocity] <;> ring
  · convert hρ.cosh.fun_sub (hρ.sinh.fun_mul hχ.cos) using 1 <;> simp [shape,shapeVelocity] <;> ring

/-- Entries of the inverse shape matrix times its tangent matrix.
The inverse is the cofactor matrix since the determinant is one. -/
def logarithmicVelocity (ρ χ a d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let m := shape ρ χ
  let h := shapeVelocity ρ χ a d
  !![m 2*h 0-m 1*h 1,m 2*h 1-m 1*h 2;
    -m 1*h 0+m 0*h 1,-m 1*h 1+m 0*h 2]

/-- Symmetric spin-two part of the logarithmic velocity. -/
def symmetricPart (ρ χ a d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := a*Real.cos χ-d*Real.sinh ρ*Real.cosh ρ*Real.sin χ
  let y := a*Real.sin χ+d*Real.sinh ρ*Real.cosh ρ*Real.cos χ
  !![x,y;y,-x]

/-- Rotation memory survives a loop even when the shape itself
returns to the identity. The sign is fixed by the displayed
orientation of the off-diagonal entries of the shape. -/
theorem logarithmic_decompose (ρ χ a d : ℝ) :
    logarithmicVelocity ρ χ a d=
      symmetricPart ρ χ a d+ (d*(Real.sinh ρ)^2)• (!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [logarithmicVelocity,symmetricPart,shapeVelocity,shape,smul_eq_mul]
  · linear_combination (a*Real.cos χ)*Real.cosh_sq_sub_sinh_sq ρ -
      (Real.cosh ρ*Real.sinh ρ*a)*Real.sin_sq_add_cos_sq χ
  · linear_combination (a*Real.sin χ)*Real.cosh_sq_sub_sinh_sq ρ -
      (d*(Real.sinh ρ)^2)*Real.sin_sq_add_cos_sq χ
  · linear_combination (a*Real.sin χ)*Real.cosh_sq_sub_sinh_sq ρ +
      (d*(Real.sinh ρ)^2)*Real.sin_sq_add_cos_sq χ
  · linear_combination -(a*Real.cos χ)*Real.cosh_sq_sub_sinh_sq ρ -
      (Real.cosh ρ*Real.sinh ρ*a)*Real.sin_sq_add_cos_sq χ

def mixedTrace (B C : Fin 2→Fin 2→ℝ) :=
  B 0 0*C 0 0+B 0 1*C 1 0+B 1 0*C 0 1+B 1 1*C 1 1

/-- Exact affine focusing and angular contraction from the same
nonlinear rotating metric. Distinct tangent directions may be used
for the two derivatives. -/
theorem logarithmic_trace (ρ χ a d e f : ℝ) :
    mixedTrace (logarithmicVelocity ρ χ a d) (logarithmicVelocity ρ χ e f)=
      2*(a*e+(Real.sinh ρ)^2*d*f) := by
  rw [logarithmic_decompose,logarithmic_decompose]
  simp [mixedTrace,symmetricPart,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination
    (2*a*e+2*d*f*(Real.sinh ρ)^2*(Real.cosh ρ)^2)*Real.sin_sq_add_cos_sq χ+
    (2*d*f*(Real.sinh ρ)^2)*Real.cosh_sq_sub_sinh_sq ρ

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
