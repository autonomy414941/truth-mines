module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRhamCup
public import Mathlib.Algebra.DirectSum.Ring

/-!
# The exterior ring of genuine smooth differential forms

The actual direct sum of all smooth form degrees, using Mathlib's native
graded ring construction and the geometric wedge, with constants in
degree zero.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped DirectSum ContDiff Manifold

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]

/-- The degree-zero unit is the constant function one. -/
public instance smoothFormGOne : GradedMonoid.GOne (SmoothForm E M) where
  one := constantZeroForm 1

/-- Graded multiplication is the genuine manifold exterior product. -/
public instance smoothFormGMul : GradedMonoid.GMul (SmoothForm E M) where
  mul := SmoothForm.wedge

/-- The exterior product is a graded monoid with the geometric degree transports. -/
public instance smoothFormGMonoid : GradedMonoid.GMonoid (SmoothForm E M) where
  one_mul a := by
    obtain ⟨k, a⟩ := a
    apply Sigma.ext (Nat.zero_add k)
    exact heq_of_cast_eq _ (constantZeroForm_wedge_one_left a)
  mul_one a := by
    obtain ⟨k, a⟩ := a
    apply Sigma.ext (Nat.add_zero k)
    exact heq_of_eq (constantZeroForm_wedge_one_right a)
  mul_assoc a b c := by
    obtain ⟨k, a⟩ := a
    obtain ⟨l, b⟩ := b
    obtain ⟨m, c⟩ := c
    apply Sigma.ext (Nat.add_assoc k l m)
    exact heq_of_cast_eq _ (SmoothForm.wedge_assoc a b c)

/-- Exterior multiplication distributes over addition in each graded component. -/
public instance smoothFormGNonUnitalNonAssocSemiring :
    DirectSum.GNonUnitalNonAssocSemiring (SmoothForm E M) where
  mul_zero a := (SmoothForm.wedgeFixedLeft a).map_zero
  zero_mul b := (SmoothForm.wedgeFixedRight b).map_zero
  mul_add a b c := (SmoothForm.wedgeFixedLeft a).map_add b c
  add_mul a b c := (SmoothForm.wedgeFixedRight c).map_add a b

/-- Natural scalar constants sit in degree zero. -/
public instance smoothFormGSemiring : DirectSum.GSemiring (SmoothForm E M) where
  natCast n := n • constantZeroForm 1
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul (constantZeroForm (E := E) (M := M) 1) n

/-- The smooth exterior product gives Mathlib's graded ring structure on forms. -/
public instance smoothFormGRing : DirectSum.GRing (SmoothForm E M) where
  intCast
    | .ofNat n => n • constantZeroForm 1
    | .negSucc n => -((n + 1) • constantZeroForm 1)
  intCast_ofNat _ := rfl
  intCast_negSucc_ofNat _ := rfl

/-- The ordinary direct-sum ring of actual complex-valued smooth forms. -/
public abbrev SmoothExteriorRing
    (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ⨁ k, SmoothForm E M k

/-- The ring is Mathlib's direct-sum ring, using the additive groups of the
native smooth-form submodules in each degree. -/
public instance smoothExteriorRingRing : Ring (SmoothExteriorRing E M) := by
  letI : ∀ k : ℕ, AddCommGroup (SmoothForm E M k) := fun k =>
    Submodule.addCommGroup (R := ℝ) (M := FormField E M k) (smoothFormSubmodule E M k)
  exact DirectSum.ring (SmoothForm E M)

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- This ring's homogeneous multiplication is the geometric exterior product. -/
public theorem smoothExterior_of_mul {k l : ℕ} (a : SmoothForm E M k) (b : SmoothForm E M l) :
    DirectSum.of (SmoothForm E M) k a * DirectSum.of (SmoothForm E M) l b =
      DirectSum.of (SmoothForm E M) (k + l) (a.wedge b) :=
  DirectSum.of_mul_of a b


omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Complex scalars enter the exterior ring as genuine degree-zero constant forms. -/
public def smoothExteriorConstants : ℂ →+* SmoothExteriorRing E M where
  toFun z := DirectSum.of (SmoothForm E M) 0 (constantZeroForm z)
  map_zero' := by rw [constantZeroForm_zero, map_zero]
  map_one' := (DirectSum.one_def (SmoothForm E M)).symm
  map_add' z w := by rw [constantZeroForm_add, map_add]
  map_mul' z w := by rw [smoothExterior_of_mul, constantZeroForm_wedge_constant]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Evaluation of the scalar embedding retains a constant zero-form. -/
@[simp] public theorem smoothExteriorConstants_apply (z : ℂ) :
    smoothExteriorConstants (E := E) (M := M) z =
      DirectSum.of (SmoothForm E M) 0 (constantZeroForm z) := by
  simp [smoothExteriorConstants]

end

end TruthMines.Core.AlgebraicGeometry.Hodge
