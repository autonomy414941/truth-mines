module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothForm
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexScalar
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeWeights
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Hodge circle weights on genuine smooth forms

The complex structure acts pointwise on the actual real tangent spaces.
The usual circle character for Hodge type `(p,q)` is `z ↦ z^(p-q)`.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open TorusHodge TorusHodge.Spectral
open scoped ContDiff Manifold

noncomputable section

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [AddCommGroup F] [Module ℝ F]

/-- Hodge type `(p,k-p)` on a genuine smooth form, using exactly the
existing pointwise covector weight used for complex tori. -/
def SmoothForm.HasHodgeType {k : ℕ} (α : SmoothForm E M k) (p : ℕ) : Prop :=
  ∀ x : M, let a : Alt k E := α.field x; K a = weight k p • a

/-- The native form weight is equivalent to the existing circle character,
pointwise on each tangent space. -/
theorem SmoothForm.hasHodgeType_iff_rotationCharacter {k : ℕ}
    (a : SmoothForm E M k) (p : ℕ) :
    a.HasHodgeType p ↔ ∀ (x : M) (v : Fin k → E) (t : ℝ),
      (a.field x : Alt k E) (rotateSlots (E := E) v t) =
        Complex.exp (t • weight k p) * (a.field x : Alt k E) v :=
  forall_congr' fun x => hodgeWeight_iff_rotationCharacter (E := E) (a.field x : Alt k E) p

/-- A real bilinear form invariant under simultaneously applying the complex
structure is invariant under the whole circle. This is the passage from
the local Chern curvature identity to its weight-zero form. -/
theorem bilinear_circle_invariant_of_complexStructure
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hJ : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v)
    (z : ℂ) (hz : ‖z‖ = 1) (u v : E) :
    B (z • u) (z • v) = B u v := by
  have hJ₂ : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hcross : B (Complex.I • u) v = -B u (Complex.I • v) := by
    have h := hJ u (Complex.I • v)
    rw [hJ₂, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hs : z.re * z.re + z.im * z.im = 1 := by
    change Complex.normSq z = 1
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  rw [DerivativeTypes.complex_smul_components z u, DerivativeTypes.complex_smul_components z v]
  calc
    _ = (z.re * z.re + z.im * z.im) • B u v := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hJ, hcross]
      module
    _ = _ := by rw [hs, one_smul]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- An alternating two-covector as a real bilinear form, through the canonical
curry map on alternating forms. -/
def twoCovectorBilin (f : E [⋀^Fin 2]→L[ℝ] ℂ) : E →ₗ[ℝ] E →ₗ[ℝ] ℂ :=
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm
  let C := e.toLinearEquiv.toLinearMap.comp f.curryLeft.toLinearMap
  { toFun := fun u => (C u).toLinearMap
    map_add' := by intro a b; rw [map_add]; rfl
    map_smul' := by intro a b; rw [map_smul]; rfl }

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem twoCovectorBilin_apply (f : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    twoCovectorBilin f u v = f ![u, v] := by
  rw [show ![u, v] = Matrix.vecCons u (fun _ : Fin 1 => v) from
    congrArg (Matrix.vecCons u) (funext fun i => by fin_cases i; rfl)]
  rfl

/-- The complex structure test for a genuine smooth two-form gives it
circle type (1,1), through the canonical curry map on alternating forms. -/
theorem SmoothForm.hasHodgeType11_of_complexStructure
    (α : SmoothForm E M 2)
    (h : ∀ (x : M) (u v : E), α.field x (Matrix.vecCons (Complex.I • u) (fun _ : Fin 1 => Complex.I • v)) =
      α.field x (Matrix.vecCons u (fun _ : Fin 1 => v))) :
    α.HasHodgeType 1 := by
  apply (α.hasHodgeType_iff_rotationCharacter 1).2
  intro x w t
  let z := Complex.exp (t • Complex.I)
  have hz : ‖z‖ = 1 := by
    simpa only [z, Complex.real_smul] using Complex.norm_exp_ofReal_mul_I t
  let f : E [⋀^Fin 2]→L[ℝ] ℂ := α.field x
  let B := twoCovectorBilin f
  have hB (u v : E) : B u v = f (Matrix.vecCons u fun _ : Fin 1 => v) := rfl
  have hI (u v : E) : B (Complex.I • u) (Complex.I • v) = B u v := by
    rw [hB, hB]
    exact h x u v
  have hvec (p : Fin 2 → E) : Matrix.vecCons (p 0) (fun _ : Fin 1 => p 1) = p := by
    funext i
    fin_cases i <;> rfl
  have hrot := bilinear_circle_invariant_of_complexStructure B hI z hz (w 0) (w 1)
  rw [hB, hB, show Matrix.vecCons (z • w 0) (fun _ : Fin 1 => z • w 1) =
    (fun i => z • w i) from hvec (fun i => z • w i), hvec] at hrot
  change f (fun i => z • w i) = Complex.exp (t • weight 2 1) * f w
  have hw : weight 2 1 = 0 := by norm_num [weight]
  simpa only [hw, smul_zero, Complex.exp_zero, one_mul] using hrot

end
end TruthMines.Core.AlgebraicGeometry.Hodge
