module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Primitive lifting in tensor powers of Lefschetz modules

The ground field has characteristic zero. We work with unital subalgebras of
linear operators, with the ordinary trace and no closure under taking adjoints.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
open scoped TensorProduct

variable {K ι U : Type*} [Field K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

/-- Endomorphisms having zero trace pairing with every member of C.
The endomorphism being tested need not itself belong to C. -/
def traceAnnihilator (C : Subalgebra K (End K U)) : Submodule K (End K U) where
  carrier := {x | ∀ a ∈ C, trace K U (x * a) = 0}
  add_mem' := by
    intro x y hx hy a ha
    rw [add_mul, map_add, hx a ha, hy a ha, zero_add]
  zero_mem' := by intros a ha; rw [zero_mul, map_zero]
  smul_mem' := by
    intro c x hx a ha
    rw [smul_mul_assoc, map_smul, hx a ha, smul_zero]

/-- Multiplication of a two-factor correspondence by the sum of the two
raising classes is the anticommutator. -/
def plusAction (E : End K U) : End K (End K U) := mulLeft K E + mulRight K E

/-- Actual primitive representatives are allowed in the whole matrix
algebra, with no requirement to preserve the grading. -/
def ambientLifts (C : Subalgebra K (End K U)) (E : End K U) : Submodule K (End K U) :=
  ker (plusAction E) ⊔ traceAnnihilator C

/-- Degree-preserving members of C primitive modulo its trace radical. -/
def numericalPrimitive (C : Subalgebra K (End K U)) (H E : End K U) :
    Submodule K (End K U) :=
  C.toSubmodule ⊓ ker (mulLeft K H - mulRight K H) ⊓
    (traceAnnihilator C).comap (plusAction E)

/-- Dimension of the obstruction to finding primitive representatives
with the same pairings against C. -/
def liftingDefect (C : Subalgebra K (End K U)) (H E : End K U) : ℕ :=
  finrank K ((numericalPrimitive C H E).map (ambientLifts C E).mkQ)

/-- Coordinate action on the i-th factor of the tensor power, in the
basis indexed by words. -/
def slot {m : ℕ} (i : Fin m) (a : End K (ι → K)) :
    End K ((Fin m → ι) → K) where
  toFun v x := a (fun t => v (Function.update x i t)) (x i)
  map_add' := by
    intro u v; funext x
    exact congrFun (map_add a (fun t => u (Function.update x i t))
      (fun t => v (Function.update x i t))) (x i)
  map_smul' := by
    intro c v; funext x
    exact congrFun (map_smul a c (fun t => v (Function.update x i t))) (x i)

/-- Diagonal Lie action on the m auxiliary factors. -/
def slots (m : ℕ) (a : End K (ι → K)) :
    End K ((Fin m → ι) → K) := ∑ i : Fin m, slot i a

/-- Permute the auxiliary factors. -/
def place {m : ℕ} (K ι : Type*) [Field K] (σ : Perm (Fin m)) :
    End K ((Fin m → ι) → K) where
  toFun v x := v (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The tensor power with one distinguished factor. -/
abbrev Power (K ι : Type*) [Field K] (m : ℕ) :=
  (ι → K) ⊗[K] ((Fin m → ι) → K)

/-- Sum of the actions in all m+1 positions. -/
def total (m : ℕ) (a : End K (ι → K)) : End K (Power K ι m) :=
  TensorProduct.map a 1 + TensorProduct.map 1 (slots m a)

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Partial trace closure in dual form. The test runs over all operators
on the first factor. -/
def partialTraceClosed (A : Subalgebra K (End K U))
    (C : Subalgebra K (End K (U ⊗[K] W))) : Prop :=
  ∀ x ∈ C, ∃ a ∈ A, ∀ b : End K U,
    trace K (U ⊗[K] W) (TensorProduct.map b 1 * x) = trace K U (b * a)

/-- In every tensor exponent, and for arbitrary larger systems of
correspondences closed under partial trace, either the lowering belongs
to A and the primitive defect vanishes, or it has the maximal exponential
growth rate up to a polynomial factor. -/
def Claim.tensorGap : Prop :=
  ∀ {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [Nonempty ι]
    (A : Subalgebra K (End K (ι → K))) (h e f : End K (ι → K)),
    h ∈ A → e ∈ A → h.IsSemisimple →
    h * e - e * h = (2 : K) • e →
    h * f - f * h = (-2 : K) • f →
    e * f - f * e = h →
    ∀ (m : ℕ) (C : Subalgebra K (End K (Power K ι m))),
    (∀ a ∈ A, TensorProduct.map a 1 ∈ C) →
    (∀ a ∈ A, TensorProduct.map 1 (slots m a) ∈ C) →
    (∀ σ : Perm (Fin m), TensorProduct.map 1 (place K ι σ) ∈ C) →
    partialTraceClosed A C →
    ∀ s ∈ C, s * s = 1 → s * total m h = total m h * s →
    s * total m e = -(total m e * s) →
    let δ := liftingDefect C (total m h) (total m e)
    let d := Fintype.card ι
    (f ∈ A ∧ δ = 0) ∨
    (f ∉ A ∧ d ^ (2 * m) ≤ δ * (d ^ 2 + m - 1).choose m)

end
end TruthMines.Results.LefschetzPrimitiveLifting
