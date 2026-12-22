module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Completion
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Time-zero multiplication on a reflected physical Hilbert space

The input is the original integral pairing on a dense linear map, not a
postulated representation of boundary observables. Stability of the test
domain under pointwise multiplication is required only before quantization.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

open MeasureTheory
variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The time-zero observables, future test functions, original measure and reflection
supply raw multiplication and the original reflected Gram pairing, but no
operator, operator bound, algebra representation or reconstruction formula. -/
structure IsSliceDatum (μ : Measure X) (θ : C(X,X))
    (A : StarSubalgebra ℂ C(X,ℂ)) (V : Submodule ℂ C(X,ℂ)) (q : V →ₗ[ℂ] H) : Prop where
  dense : DenseRange q
  unit : (1:C(X,ℂ)) ∈ V
  mul_mem : ∀ (f : A) (v : V), f.val * v.val ∈ V
  functional : ∀ (f : A) (a : C(ℂ,ℂ)), a.comp f.val ∈ A
  fixes : ∀ (f : A) (x : X), f.val (θ x) = f.val x
  gram : ∀ v w : V, inner ℂ (q v) (q w) =
    ∫ x, star (v.val (θ x)) * w.val x ∂μ

variable {μ : Measure X} {θ : C(X,X)}
  {A : StarSubalgebra ℂ C(X,ℂ)} {V : Submodule ℂ C(X,ℂ)} {q : V →ₗ[ℂ] H}

/-- Pointwise multiplication by a slice function on the original test domain. -/
def IsSliceDatum.raw (D : IsSliceDatum μ θ A V q) (f : A) : V →ₗ[ℂ] V where
  toFun v := ⟨f.val * v.val, D.mul_mem f v⟩
  map_add' v w := Subtype.ext (mul_add _ _ _)
  map_smul' c v := by
    apply Subtype.ext
    ext x
    change f.val x * (c * v.val x) = c * (f.val x * v.val x)
    ring

/-- The sharp bound uses the actual measure. No full support or faithfulness
on the pointwise function algebra is assumed. -/
def IsBoundaryRepresentation (D : IsSliceDatum μ θ A V q)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  (∀ (f : A) (v : V), π f (q v) = q (D.raw f v)) ∧
    ∀ (f : A) (C : ℝ), 0 ≤ C → (‖π f‖ ≤ C ↔ ∀ᵐ x ∂μ, ‖f.val x‖ ≤ C)

/-- A list entry (d,f) waits d lattice steps and then inserts f.
Zero gaps allow distinct insertions on precisely the same slice. -/
def operatorWord {B : Type*} (π : B → (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (Ω : H) : List (ℕ × B) → H
  | [] => Ω
  | (d,f) :: more => (T ^ d) (π f (operatorWord π T Ω more))

/-- The explicit classical product at cumulative times, independent of the
quantum reconstruction or its recursively constructed state. -/
def productAt {B : Type*} (eval : B → X → ℂ) (translate : ℕ → X → X)
    (t : ℕ) : List (ℕ × B) → X → ℂ
  | [], _ => 1
  | (d,f) :: more, x => eval f (translate (t+d) x) * productAt eval translate (t+d) more x

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
