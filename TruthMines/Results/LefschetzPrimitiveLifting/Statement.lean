module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Primitive lifting in tensor powers of Lefschetz modules

The ground field has characteristic zero. We work with unital subalgebras of
linear operators, with a rational subalgebra, trace and Poincaré transpose.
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

/-- Dimension of a space of correspondences measured modulo all
ambient lifts with the same trace tests. -/
def obstructionRank (Q L : Submodule K (End K U)) : ℕ :=
  finrank K (Q.map L.mkQ)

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

variable [CharZero K] [Module ℚ U] [IsScalarTower ℚ K U]

/-- Resolution by integral cohomological weights. There is no choice of
geometric coordinates attached to a weight. -/
def rationalGrading (R : Subalgebra ℚ (End K U)) (h : End K U) : Prop :=
  ∃ (I : Finset ℤ) (p : ℤ → End K U),
    ∑ i ∈ I, p i = 1 ∧
    ∀ i ∈ I, p i ∈ R ∧ h * p i = (i : K) • p i ∧ p i * h = (i : K) • p i

/-- The rational correspondences are permitted to have infinite rational
dimension inside the finite-dimensional coefficient space. -/
def rationalSystem (R : Subalgebra ℚ (End K U)) (A : Subalgebra K (End K U))
    (h e : End K U) : Prop :=
  Submodule.span K (R : Set (End K U)) = A.toSubmodule ∧
  (∀ x ∈ R, ∃ q : ℚ, trace K U x = (q : K)) ∧
  h ∈ R ∧ e ∈ R ∧ rationalGrading R h

/-- Rules for Poincaré transpose on rational correspondences. The ambient
extension need only be linear, so mixed parity is allowed. -/
def transposeOn (R : Subalgebra ℚ (End K U)) (h e : End K U)
    (D : End K (End K U)) : Prop :=
  D h = -h ∧ D e = e ∧
  (∀ a ∈ R, D a ∈ R ∧ D (D a) = a ∧ trace K U (D a) = trace K U a) ∧
  (∀ a ∈ R, ∀ b ∈ R, D (a*b) = D b * D a)

/-- The signed intersection in the coordinates where left multiplication
by the grading sign interchanges primitives and commutants. -/
def signedSquare (D : End K (End K U)) (s x : End K U) : K :=
  trace K U (D (s*x) * (s*x))

/-- The lowering belongs to the correspondence algebra, and every
numerical primitive has a primitive representative in C, or there is
a rational negative definite subspace of numerical primitives on every
power, all of whose nonzero elements lack even ambient representatives.
We bound the dimension after extension of scalars and passage to the
obstruction quotient. -/
def Claim.tensorGap : Prop :=
  ∀ {K ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [Nonempty ι]
    (A : Subalgebra K (End K (ι → K))) (R : Subalgebra ℚ (End K (ι → K)))
    (h e f : End K (ι → K)) (D : End K (End K (ι → K))),
    rationalSystem R A h e → transposeOn R h e D →
    h.IsSemisimple →
    h * e - e * h = (2 : K) • e →
    h * f - f * h = (-2 : K) • f →
    e * f - f * e = h →
    ∀ (m : ℕ) (C : Subalgebra K (End K (Power K ι m))),
    (∀ a ∈ A, TensorProduct.map a 1 ∈ C) →
    (∀ a ∈ A, TensorProduct.map 1 (slots m a) ∈ C) →
    (∀ σ : Perm (Fin m), TensorProduct.map 1 (place K ι σ) ∈ C) →
    partialTraceClosed A C →
    ∀ (Dt : End K (End K (Power K ι m))),
    (∀ a ∈ R, ∀ σ : Perm (Fin m),
      Dt (TensorProduct.map a (place K ι σ)) = TensorProduct.map (D a) (place K ι σ⁻¹)) →
    ∀ s ∈ C, s * s = 1 → s * total m h = total m h * s →
    s * total m e = -(total m e * s) →
    let P := numericalPrimitive C (total m h) (total m e)
    let L := ambientLifts C (total m e)
    let d := Fintype.card ι
    (f ∈ A ∧ P ≤ (ker (plusAction (total m e)) ⊓ C.toSubmodule) ⊔ traceAnnihilator C) ∨
    (f ∉ A ∧ ∃ z ∈ R,
      let S := Set.range (fun σ : Perm (Fin m) => s * TensorProduct.map z (place K ι σ))
      Submodule.span K S ≤ P ∧
      d ^ (2*m) ≤ obstructionRank (Submodule.span K S) L * (d ^ 2 + m - 1).choose m ∧
      ∀ x ∈ Submodule.span ℚ S, x ≠ 0 →
        x ∉ L ∧ ∃ q : ℚ, q < 0 ∧ signedSquare Dt s x = (q : K))

end
end TruthMines.Results.LefschetzPrimitiveLifting
