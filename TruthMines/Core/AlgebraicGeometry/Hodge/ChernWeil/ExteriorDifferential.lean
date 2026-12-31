module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ExteriorRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The differential on the exterior ring of smooth forms

The genuine exterior derivative acts on the native direct sum by raising the
degree. It is a square-zero derivation twisted by the degree parity.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

private def parityAt (k : ℕ) : SmoothForm E M k →+ SmoothExteriorRing E M :=
  (DirectSum.of (SmoothForm E M) k).comp
    (((-1 : ℝ) ^ k) • (LinearMap.id : SmoothForm E M k →ₗ[ℝ] SmoothForm E M k)).toAddMonoidHom

omit [FiniteDimensional ℝ E] in
private theorem of_cast_smoothForm {k l : ℕ} (h : k = l) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) l (cast (congrArg (SmoothForm E M) h) a) =
      DirectSum.of (SmoothForm E M) k a := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] in
private theorem cast_smul_smoothForm {k l : ℕ} (h : k = l) (r : ℝ) (a : SmoothForm E M k) :
    cast (congrArg (SmoothForm E M) h) (r • a) =
      r • cast (congrArg (SmoothForm E M) h) a := by
  cases h
  rfl

/-- Parity multiplies each homogeneous degree by its Koszul sign. -/
public def smoothExteriorParity : SmoothExteriorRing E M →+* SmoothExteriorRing E M :=
  DirectSum.toSemiring (parityAt (E := E) (M := M))
    (by
      change DirectSum.of (SmoothForm E M) 0
        (((-1 : ℝ) ^ 0) • (GradedMonoid.GOne.one : SmoothForm E M 0)) = 1
      simp only [pow_zero, one_smul]
      exact (DirectSum.one_def (SmoothForm E M)).symm)
    (by
      intro k l a b
      change DirectSum.of (SmoothForm E M) (k + l) (((-1 : ℝ) ^ (k + l)) • a.wedge b) =
        DirectSum.of (SmoothForm E M) k (((-1 : ℝ) ^ k) • a) *
          DirectSum.of (SmoothForm E M) l (((-1 : ℝ) ^ l) • b)
      have h (r s : ℝ) : (r • a).wedge (s • b) = (r * s) • a.wedge b := by
        calc
          (r • a).wedge (s • b) = r • a.wedge (s • b) :=
            (SmoothForm.wedgeFixedRight (s • b)).map_smul r a
          _ = r • s • a.wedge b :=
            congrArg (r • ·) ((SmoothForm.wedgeFixedLeft a).map_smul s b)
          _ = (r * s) • a.wedge b := smul_smul r s _
      rw [smoothExterior_of_mul, h, pow_add])

/-- On a homogeneous form parity is the standard sign. -/
@[simp] public theorem smoothExteriorParity_of {k : ℕ} (a : SmoothForm E M k) :
    smoothExteriorParity (DirectSum.of (SmoothForm E M) k a) =
      DirectSum.of (SmoothForm E M) k (((-1 : ℝ) ^ k) • a) := by
  rw [smoothExteriorParity, DirectSum.toSemiring_of]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The exterior differential on the native direct sum shifts each form degree by one. -/
public def smoothExteriorDifferential : SmoothExteriorRing E M →+ SmoothExteriorRing E M :=
  DirectSum.toAddMonoid (fun k =>
    (DirectSum.of (SmoothForm E M) (k + 1)).comp
      (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k).toAddMonoidHom)

/-- This is the actual manifold derivative on homogeneous forms. -/
@[simp] public theorem smoothExteriorDifferential_of {k : ℕ} (a : SmoothForm E M k) :
    smoothExteriorDifferential (DirectSum.of (SmoothForm E M) k a) =
      DirectSum.of (SmoothForm E M) (k + 1) a.exteriorDerivative := by
  rw [smoothExteriorDifferential, DirectSum.toAddMonoid_of]
  rfl

/-- The genuine exterior derivative is a graded derivation on the exterior ring. -/
public theorem smoothExteriorDifferential_mul (x y : SmoothExteriorRing E M) :
    smoothExteriorDifferential (x * y) =
      smoothExteriorDifferential x * y + smoothExteriorParity x * smoothExteriorDifferential y := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro l b
      simp only [smoothExterior_of_mul, smoothExteriorDifferential_of, smoothExteriorParity_of,
        SmoothForm.exteriorDerivative_wedge, map_add]
      rw [of_cast_smoothForm (Nat.add_right_comm k 1 l),
        ← cast_smul_smoothForm (Nat.add_assoc k l 1).symm,
        of_cast_smoothForm (Nat.add_assoc k l 1).symm]
      have h : (((-1 : ℝ) ^ k) • a).wedge b.exteriorDerivative =
          ((-1 : ℝ) ^ k) • a.wedge b.exteriorDerivative :=
        (SmoothForm.wedgeFixedRight b.exteriorDerivative).map_smul _ a
      rw [h]
    · intro u v hu hv
      simp only [mul_add, map_add, hu, hv]
      abel
  · intro u v hu hv
    simp only [add_mul, map_add, hu, hv]
    abel

/-- The ordinary exterior differential squares to zero on the direct sum of all degrees. -/
public theorem smoothExteriorDifferential_sq (x : SmoothExteriorRing E M) :
    smoothExteriorDifferential (smoothExteriorDifferential x) = 0 := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    rw [smoothExteriorDifferential_of, smoothExteriorDifferential_of,
      show a.exteriorDerivative.exteriorDerivative = 0 from
        SmoothForm.ext a.exteriorDerivative_exteriorDerivative, map_zero]
  · intro u v hu hv
    simp only [map_add, hu, hv, add_zero]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
public theorem smoothExterior_of_smul {k : ℕ} (r : ℝ) (a : SmoothForm E M k) :
    DirectSum.of (SmoothForm E M) k (r • a) =
      r • DirectSum.of (SmoothForm E M) k a :=
  (DirectSum.lof ℝ ℕ (SmoothForm E M) k).map_smul r a

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Graded commutativity in the exterior ring. -/
public theorem homogeneousExterior_swap {k l : ℕ} (a : SmoothForm E M k) (b : SmoothForm E M l) :
    DirectSum.of (SmoothForm E M) l b * DirectSum.of (SmoothForm E M) k a =
      ((-1 : ℝ) ^ (k*l)) •
        (DirectSum.of (SmoothForm E M) k a * DirectSum.of (SmoothForm E M) l b) := by
  rw [smoothExterior_of_mul, smoothExterior_of_mul,
    ← of_cast_smoothForm (Nat.add_comm l k) (b.wedge a), a.wedge_swap b, smoothExterior_of_smul]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
public theorem smoothExteriorParity_involutive (a : SmoothExteriorRing E M) :
    smoothExteriorParity (smoothExteriorParity a) = a := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · intro k x
    simp only [smoothExteriorParity_of, smul_smul, ← mul_pow]
    norm_num
  · intro x y hx hy
    simp only [map_add, hx, hy]

public theorem smoothExteriorDifferential_parity (a : SmoothExteriorRing E M) :
    smoothExteriorDifferential (smoothExteriorParity a) =
      -(smoothExteriorParity (smoothExteriorDifferential a)) := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · intro k x
    have h (r : ℝ) : (r • x).exteriorDerivative = r • x.exteriorDerivative :=
      (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k).map_smul r x
    simp only [smoothExteriorParity_of, smoothExteriorDifferential_of, h, ← map_neg]
    have hsign : ((-1 : ℝ) ^ (k + 1)) • x.exteriorDerivative =
        -(((-1 : ℝ) ^ k) • x.exteriorDerivative) := by
      rw [pow_succ', ← smul_smul]
      exact neg_one_smul ℝ (((-1 : ℝ) ^ k) • x.exteriorDerivative)
    rw [hsign]
    exact congrArg _ (neg_neg (((-1 : ℝ) ^ k) • x.exteriorDerivative)).symm
  · intro x y hx hy
    simp only [map_add, hx, hy, neg_add]

/-- The exterior differential in the direct sum is real-linear. -/
public def smoothExteriorDifferentialLinear : SmoothExteriorRing E M →ₗ[ℝ] SmoothExteriorRing E M where
  __ := smoothExteriorDifferential
  map_smul' r a := by
    change smoothExteriorDifferential (r • a) = r • smoothExteriorDifferential a
    refine DirectSum.induction_on a ?_ ?_ ?_
    · simp
    · intro k x
      have h : (r • x).exteriorDerivative = r • x.exteriorDerivative :=
        (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k).map_smul r x
      simp only [← smoothExterior_of_smul, smoothExteriorDifferential_of, h]
    · intro x y hx hy
      simp only [smul_add, map_add, hx, hy]

@[simp] public theorem smoothExteriorDifferentialLinear_apply (a : SmoothExteriorRing E M) :
    smoothExteriorDifferentialLinear a = smoothExteriorDifferential a := by
  unfold smoothExteriorDifferentialLinear
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] in
public theorem smoothExteriorComponent_of (i j : ℕ) (x : SmoothForm E M j) :
    DirectSum.component ℝ ℕ (SmoothForm E M) i (DirectSum.of (SmoothForm E M) j x) =
      if h : j = i then h ▸ x else 0 := DirectSum.component.of (R := ℝ) (M := SmoothForm E M) i j x

/-- Projection of the exterior differential to degree zero is zero. -/
public theorem smoothExteriorDifferential_component_zero (a : SmoothExteriorRing E M) :
    DirectSum.component ℝ ℕ (SmoothForm E M) 0 (smoothExteriorDifferential a) = 0 := by
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp
  · intro k x
    rw [smoothExteriorDifferential_of, smoothExteriorComponent_of, dite_eq_right (Nat.succ_ne_zero k)]
  · intro x y hx hy
    simp [hx, hy]

/-- The exterior differential at the successor degree is the geometric degreewise derivative. -/
public theorem smoothExteriorDifferential_component_succ (a : SmoothExteriorRing E M) (k : ℕ) :
    DirectSum.component ℝ ℕ (SmoothForm E M) (k + 1) (smoothExteriorDifferential a) =
      (DirectSum.component ℝ ℕ (SmoothForm E M) k a).exteriorDerivative := by
  change _ = (SmoothForm.exteriorDerivativeLinear (E := E) (M := M) k) _
  refine DirectSum.induction_on a ?_ ?_ ?_
  · simp only [map_zero]
  · intro j x
    rw [smoothExteriorDifferential_of, smoothExteriorComponent_of, smoothExteriorComponent_of]
    by_cases h : j = k
    · subst j
      simp [SmoothForm.exteriorDerivativeLinear_apply]
    · have hs : j + 1 ≠ k + 1 := fun e => h (Nat.add_right_cancel e)
      simp only [dite_eq_right h, dite_eq_right hs, map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]


end

end TruthMines.Core.AlgebraicGeometry.Hodge
