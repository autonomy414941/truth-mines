module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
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

/-- Multiplication of a two-factor correspondence by the sum of the two
raising classes is the anticommutator. -/
def plusAction (E : End K U) : End K (End K U) := mulLeft K E + mulRight K E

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

/-- Cohomological parity in weight i, i.e. degree n + i. -/
def parity (n : ℕ) (i : ℤ) : ℤ := if ((n : ℤ) + i) % 2 = 0 then 1 else -1

/-- The intersection of two correspondences in operator coordinates.
Here D is adjoint for the Poincaré form and ε is cohomological parity. -/
def intersection (ε : End K U) (D : End K (End K U)) (x y : End K U) : K :=
  trace K U (ε * x * D y)

variable [CharZero K] [Module ℚ U] [IsScalarTower ℚ K U]

/-- Resolution by integral cohomological weights. There is no choice of
geometric coordinates attached to a weight. -/
def rationalGrading (R : Subalgebra ℚ (End K U)) (h : End K U) : Prop :=
  ∃ (I : Finset ℤ) (p : ℤ → End K U),
    ∑ i ∈ I, p i = 1 ∧
    ∀ i ∈ I, p i ∈ R ∧ h * p i = (i : K) • p i ∧ p i * h = (i : K) • p i

/-- A rational algebra of even correspondences in a graded Poincaré
space of formal dimension n. The grading h is degree minus n. No
rational structure on the ambient vector space is required. -/
structure Correspondences (n : ℕ) (R : Subalgebra ℚ (End K U)) (h e ε : End K U)
    (D : End K (End K U)) : Prop where
  grading : rationalGrading R h
  raising : e ∈ R
  rational : ∀ a ∈ R, ∃ q : ℚ, trace K U a = (q : K)
  degree : ∀ (i : ℤ) (v : U), h v = (i : K) • v → ε v = parity n i • v
  form : ∃ B : LinearMap.BilinForm K U, B.Nondegenerate ∧ (∀ v w, B w v = B (ε v) w) ∧
    ∀ a : End K U, IsAdjointPair B B a (D a)
  weight : D h = -h
  ample : D e = e
  closure : ∀ a ∈ R, D a ∈ R ∧ ε*a = a*ε

/-- Equality to zero against rational intersection tests. The tested
vector may be a completely arbitrary ambient endomorphism. -/
def invisible (R : Subalgebra ℚ (End K U)) (ε : End K U) (D : End K (End K U)) :
    Submodule K (End K U) :=
  ⨅ a : R, ker (trace K U ∘ₗ mulRight K (D a) ∘ₗ mulLeft K ε)

/-- Middle correspondences killed by the sum of the two ample classes
modulo numerical equivalence. -/
def middle (R : Subalgebra ℚ (End K U)) (h e ε : End K U)
    (D : End K (End K U)) (x : End K U) : Prop :=
  x ∈ R ∧ h*x = x*h ∧ plusAction e x ∈ invisible R ε D

/-- The intersection form on the middle degree of the square, with
the Hodge sign. The inequality is over the rationals, even for a
coefficient field with no ordering. -/
def negative (n : ℕ) (ε : End K U) (D : End K (End K U)) (x : End K U) : Prop :=
  ∃ q : ℚ, q < 0 ∧ (-1 : K)^n * intersection ε D x x = (q : K)

/-- All vectors with an exactly primitive representative giving the
same intersection numbers. The representative need not be rational,
a correspondence, or even of weight zero. -/
def liftable (R : Subalgebra ℚ (End K U)) (e ε : End K U)
    (D : End K (End K U)) : Submodule K (End K U) :=
  ker (plusAction e) ⊔ invisible R ε D

/-- Repair inside rational correspondences with the weight preserved. -/
def repair (R : Subalgebra ℚ (End K U)) (h e ε : End K U) (D : End K (End K U)) : Prop :=
  ∀ x, middle R h e ε D x → ∃ y ∈ R, h*y = y*h ∧ plusAction e y = 0 ∧
    x - y ∈ invisible R ε D

variable [Fintype ι]

/-- Compatibility of the correspondence algebra on a tensor power.
The last condition is contraction with the auxiliary diagonal. Its
dual identity is required against *ambient* first-factor tests.
Place permutations are unsigned. -/
structure Compatible (n : ℕ) (R : Subalgebra ℚ (End K (ι → K)))
    (h e ε : End K (ι → K)) (D : End K (End K (ι → K)))
    (m : ℕ) (N : Subalgebra ℚ (End K (Power K ι m))) (δ : End K (Power K ι m))
    (Dt : End K (End K (Power K ι m))) : Prop where
  system : Correspondences (n*(m+1)) N (total m h) (total m e) δ Dt
  first : ∀ a ∈ R, TensorProduct.map a 1 ∈ N
  diagonal : ∀ a ∈ R, total m a ∈ N
  permutations : ∀ σ : Perm (Fin m), TensorProduct.map 1 (place K ι σ) ∈ N
  transpose : ∀ a ∈ R, ∀ σ : Perm (Fin m),
    Dt (TensorProduct.map a (place K ι σ)) = TensorProduct.map (D a) (place K ι σ⁻¹)
  contraction : ∀ x ∈ N, ∃ a ∈ R, ∀ b : End K (ι → K),
    trace K _ (δ * TensorProduct.map b 1 * x) = trace K _ (ε * b * a)

/-- Either the ambient lowering is rational and every numerical middle
primitive repairs on the square and on all compatible powers, or the
lowering is outside even the coefficient span and a rational numerical
middle primitive of strictly negative signed intersection has no ambient
primitive representative. On each compatible power the negative definite
space has large rank even after extending coefficients and quotienting by
all liftable vectors. The square conclusion requires no power hypotheses. -/
def Claim.tensorGap : Prop :=
  ∀ {K ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [Nonempty ι]
    (n : ℕ) (R : Subalgebra ℚ (End K (ι → K)))
    (h e f ε : End K (ι → K)) (D : End K (End K (ι → K))),
    Correspondences n R h e ε D →
    h * e - e * h = (2 : K) • e →
    h * f - f * h = (-2 : K) • f →
    e * f - f * e = h →
    (f ∈ R ∧ repair R h e ε D ∧
      ∀ (m : ℕ) (N : Subalgebra ℚ (End K (Power K ι m))) δ Dt,
        Compatible n R h e ε D m N δ Dt → repair N (total m h) (total m e) δ Dt) ∨
    (f ∉ Submodule.span K (R : Set (End K (ι → K))) ∧
      (∃ x, middle R h e ε D x ∧ negative n ε D x ∧ x ∉ liftable R e ε D) ∧
      ∀ (m : ℕ) (N : Subalgebra ℚ (End K (Power K ι m))) δ Dt,
        Compatible n R h e ε D m N δ Dt →
        ∃ W : Submodule ℚ (End K (Power K ι m)),
          (∀ x ∈ W, middle N (total m h) (total m e) δ Dt x) ∧
          (∀ x ∈ W, x ≠ 0 → negative (n*(m+1)) δ Dt x ∧ x ∉ liftable N (total m e) δ Dt) ∧
          let d := Fintype.card ι
          d ^ (2*m) ≤ obstructionRank (Submodule.span K (W : Set _))
            (liftable N (total m e) δ Dt) * (d ^ 2 + m - 1).choose m)

end
end TruthMines.Results.LefschetzPrimitiveLifting
