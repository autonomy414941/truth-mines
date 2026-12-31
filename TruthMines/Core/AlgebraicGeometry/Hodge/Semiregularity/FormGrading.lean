module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Grading
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ExteriorDifferential

/-!
# Complex scalars and the integer grading on smooth forms

The underlying ring is the existing direct sum of all smooth
complex-valued differential forms. The grading is extended by zero
in negative degrees. Scalar multiplication is exterior multiplication
by the corresponding constant zero-form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms

open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

local notation "Ω" => SmoothExteriorRing E M
local notation "ins" => DirectSum.of (SmoothForm E M)

/-- The constant function embedding is central. -/
theorem constants_commute (c : ℂ) (x : Ω) : smoothExteriorConstants c * x =
    x * smoothExteriorConstants c := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    simpa using (homogeneousExterior_swap (constantZeroForm c) a).symm
  · intro x y hx hy
    rw [mul_add, add_mul, hx, hy]

scoped instance complexAlgebra : Algebra ℂ (SmoothExteriorRing E M) :=
  smoothExteriorConstants.toAlgebra' constants_commute

theorem smul_eq (c : ℂ) (x : Ω) : c • x = smoothExteriorConstants c * x := rfl

/-- All k-forms in degree k, extended by zero to negative degrees. -/
def degree (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]
    (n : ℤ) : Submodule ℂ (SmoothExteriorRing E M) where
  carrier := {x | x = 0 ∨ ∃ (k : ℕ) (a : SmoothForm E M k), n = k ∧
    x = DirectSum.of (SmoothForm E M) k a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | ⟨k, a, rfl, rfl⟩) hy
    · rwa [zero_add]
    rcases hy with rfl | ⟨l, b, h, rfl⟩
    · rw [add_zero]; exact Or.inr ⟨k, a, rfl, rfl⟩
    obtain rfl := Nat.cast_injective (R := ℤ) h
    exact Or.inr ⟨k, a + b, rfl, (map_add _ _ _).symm⟩
  smul_mem' := by
    rintro c x (rfl | ⟨k, a, rfl, rfl⟩)
    · exact Or.inl (smul_zero _)
    rw [smul_eq, smoothExteriorConstants_apply, smoothExterior_of_mul]
    exact Or.inr ⟨0+k, _, by simp, rfl⟩

theorem of_mem {k : ℕ} (a : SmoothForm E M k) : ins k a ∈ degree E M k :=
  Or.inr ⟨k, a, rfl, rfl⟩

/-- The coordinate projection with values in the exterior ring. -/
def part (n : ℤ) : Ω →+ Ω :=
  DirectSum.toAddMonoid fun k => if (k : ℤ) = n then ins k else 0

theorem part_of (n : ℤ) {k : ℕ} (a : SmoothForm E M k) :
    part n (ins k a) = if (k : ℤ) = n then ins k a else 0 := by
  rw [part, DirectSum.toAddMonoid_of]
  split <;> rfl

def projection (n : ℤ) : Ω →ₗ[ℂ] Ω where
  __ := part n
  map_smul' c x := by
    change part n (c • x) = c • (part n x)
    refine DirectSum.induction_on x ?_ ?_ ?_
    · simp
    · intro k a
      rw [smul_eq, smoothExteriorConstants_apply, smoothExterior_of_mul, part_of, part_of]
      by_cases h : (k : ℤ) = n
      · simp only [zero_add, ite_eq_left h, smul_eq,
          smoothExteriorConstants_apply, smoothExterior_of_mul]
      · simp only [zero_add, ite_eq_right h, smul_zero]
    · intro x y hx hy
      rw [smul_add, map_add, map_add, smul_add, hx, hy]

instance grading : GradedAlgebra (degree E M) where
  one_mem := Or.inr ⟨0, constantZeroForm 1, by simp, DirectSum.one_def _⟩
  mul_mem := by
    rintro i j x y (rfl | ⟨k, a, rfl, rfl⟩) hy
    · rw [zero_mul]; exact (degree _ _ _).zero_mem
    rcases hy with rfl | ⟨l, b, rfl, rfl⟩
    · rw [mul_zero]; exact (degree _ _ _).zero_mem
    rw [smoothExterior_of_mul, ← Nat.cast_add]
    exact of_mem _
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ <|
    internal_of_components _ projection
      (by
        rintro i x (rfl | ⟨k, a, rfl, rfl⟩)
        · exact map_zero _
        exact (part_of _ a).trans (ite_eq_left rfl))
      (by
        rintro i j h x (rfl | ⟨k, a, rfl, rfl⟩)
        · exact map_zero _
        exact (part_of _ a).trans (ite_eq_right h))
      (by
        intro x
        refine DirectSum.induction_on x (Submodule.zero_mem _) ?_ ?_
        · intro k a
          exact le_iSup (degree E M) k (of_mem a)
        · exact fun _ _ => Submodule.add_mem _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms
