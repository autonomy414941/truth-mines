module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ProjectorChern
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeAlgebra
import Mathlib.Data.Fin.VecNotation

/-!
# Coordinate evaluation of the projector first Chern form

This extracts the degree-two trace from the existing graded projector
curvature; no second definition of the Chern form is used.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped ContDiff Manifold
open TorusHodgeRiemann

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Evaluation of an actual smooth form on fixed tangent vectors. -/
def evalForm (x : M) {k : ℕ} (w : Fin k → E) : SmoothForm E M k →ₗ[ℝ] ℂ where
  toFun a := a.field x w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalForm_apply (x : M) {k : ℕ} (w : Fin k → E) (a : SmoothForm E M k) :
    evalForm x w a = a.field x w := rfl

variable [FiniteDimensional ℝ E]

/-- A zero-form multiplies the other form by its value at the point. -/
theorem wedge_degreeZero_field {k : ℕ}
    (a : SmoothForm E M 0) (b : SmoothForm E M k) (x : M) (w : Fin k → E) :
    (a.wedge b).field x (w ∘ finCongr (Nat.zero_add k)) =
      a.field x Fin.elim0 * b.field x w := by
  rw [SmoothForm.wedge_field]
  exact wedgeCovector_degreeZero_eval (a.field x) (b.field x) w

/-- Exterior multiplication of two one-forms is the antisymmetric product
of their ordinary covector evaluations. -/
theorem wedge_degreeOne_field
    (a b : SmoothForm E M 1) (x : M) (u v : E) :
    (a.wedge b).field x ![u,v] =
      a.field x (fun _ => u) * b.field x (fun _ => v) -
        a.field x (fun _ => v) * b.field x (fun _ => u) := by
  rw [SmoothForm.wedge_field]
  have h :=
    wedgeCovector_one_eval (a.field x) (b.field x) (![u,v] : Fin 2 → E)
  rw [Fin.sum_univ_two] at h
  have hId : (![u,v] : Fin 2 → E) ∘ finCongr (Nat.add_comm 1 1) = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h0 : (![u,v] : Fin 2 → E) ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 => v) := by
    funext i
    fin_cases i
    rfl
  have h1 : (![u,v] : Fin 2 → E) ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => u) := by
    funext i
    fin_cases i
    rfl
  erw [hId, h0, h1] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at h
  rw [sub_eq_add_neg]
  exact h

namespace SmoothFormMatrix

variable [IsManifold 𝓘(ℝ,E) ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem projectorCurvatureForm_one
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    projectorCurvatureForm p 1 = Matrix.trace (wedge p (wedge (exteriorDerivative p) (exteriorDerivative p))) := by
  apply DirectSum.of_injective (β := SmoothForm E M) 2
  calc
    _ = Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * 1)) :=
      of_projectorCurvatureForm hp 1
    _ = _ := by
      rw [show 2 * 1 = 2 by rfl, pow_two, ← ofHomogeneous_wedge, ← ofHomogeneous_wedge]
      let q := wedge p (wedge (exteriorDerivative p) (exteriorDerivative p))
      simp only [Matrix.trace, Matrix.diag, ofHomogeneous_apply]
      change (∑ i, DirectSum.of (SmoothForm E M) 2 (q i i)) =
        DirectSum.of (SmoothForm E M) 2 (∑ i, q i i)
      exact (map_sum (DirectSum.of (SmoothForm E M) 2) (fun i => q i i) Finset.univ).symm

/-- The actual degree-two projector form is the trace of the projector
times the antisymmetrized product of its two first derivatives. -/
theorem projectorCurvatureForm_one_field
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) (x : M) (u v : E) :
    (projectorCurvatureForm p 1).field x ![u,v] =
      Matrix.trace (p.map (evalDegreeZero x) *
        ((exteriorDerivative p).map (evalForm x (fun _ : Fin 1 => u)) *
          (exteriorDerivative p).map (evalForm x (fun _ : Fin 1 => v)) -
        (exteriorDerivative p).map (evalForm x (fun _ : Fin 1 => v)) *
          (exteriorDerivative p).map (evalForm x (fun _ : Fin 1 => u)))) := by
  rw [projectorCurvatureForm_one p hp]
  change evalForm x (![u,v] : Fin 2 → E) (Matrix.trace
    (wedge p (wedge (exteriorDerivative p) (exteriorDerivative p)))) = _
  have hzero (a : SmoothForm E M 0) (b : SmoothForm E M 2) :
      evalForm x (![u,v] : Fin 2 → E) (a.wedge b) =
        a.field x Fin.elim0 * evalForm x (![u,v] : Fin 2 → E) b :=
    wedge_degreeZero_field a b x (![u,v] : Fin 2 → E)
  have hone (a b : SmoothForm E M 1) :
      evalForm x (![u,v] : Fin 2 → E) (a.wedge b) =
        evalForm x (fun _ : Fin 1 => u) a * evalForm x (fun _ : Fin 1 => v) b -
        evalForm x (fun _ : Fin 1 => v) a * evalForm x (fun _ : Fin 1 => u) b :=
    wedge_degreeOne_field a b x u v
  simp only [Matrix.trace, Matrix.diag, wedge_apply, map_sum, hzero, hone, evalDegreeZero_apply,
    Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply, Finset.sum_sub_distrib]

/-- In degree two the normalized closed representative is the wedge of
the normalization constant with the canonical projector curvature form. -/
theorem projectorChernClosedForm_one_eq_normalized
    (p : Matrix ι ι (SmoothForm E M 0)) (hp : wedge p p = p) :
    projectorChernClosedForm p hp 1 =
      closedWedge (closedConstantZeroForm (chernNormalization 1))
        (⟨projectorCurvatureForm p 1, LinearMap.mem_ker.mpr (projectorCurvatureForm_closed hp 1)⟩ :
          ↥(closedForms (E := E) (M := M) 2)) := by
  apply Subtype.ext
  apply DirectSum.of_injective (β := SmoothForm E M) 2
  calc
    _ = smoothExteriorConstants (chernNormalization 1) *
        Matrix.trace (ofHomogeneous p * (ofHomogeneous (exteriorDerivative p)) ^ (2 * 1)) :=
      of_projectorChernClosedForm p hp 1
    _ = _ := by
      symm
      rw [closedWedge_val, closedConstantZeroForm_val]
      calc
        _ = DirectSum.of (SmoothForm E M) 0 (constantZeroForm (chernNormalization 1)) *
            DirectSum.of (SmoothForm E M) (2 * 1) (projectorCurvatureForm p 1) :=
          (smoothExterior_of_mul (constantZeroForm (chernNormalization 1)) (projectorCurvatureForm p 1)).symm
        _ = _ := by rw [of_projectorCurvatureForm hp 1, smoothExteriorConstants_apply]

end SmoothFormMatrix

end
end TruthMines.Core.AlgebraicGeometry.Hodge
