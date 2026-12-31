module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.FormGrading
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.MatrixTrace

/-!
# The graded differential algebra of smooth complex-valued forms
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms

open scoped ContDiff Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E]

local notation "Ω" => SmoothExteriorRing E M
local notation "ins" => DirectSum.of (SmoothForm E M)

theorem parity_eq (x : Ω) : gradedSign (degree E M) x = smoothExteriorParity x := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro k a
    rw [gradedSign_apply _ (of_mem a), smoothExteriorParity_of]
    rcases Nat.even_or_odd k with h | h
    · rw [ite_eq_left (Int.even_coe_nat k |>.mpr h), h.neg_one_pow, one_smul]
    · have hn : ¬Even (k : ℤ) := fun h' => (Nat.not_even_iff_odd.mpr h)
        ((Int.even_coe_nat k).mp h')
      rw [ite_eq_right hn, h.neg_one_pow, neg_one_smul ℝ a, map_neg]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Exterior differentiation is complex linear on forms. -/
def d : Ω →ₗ[ℂ] Ω where
  __ := smoothExteriorDifferential
  map_smul' c x := by
    change smoothExteriorDifferential (c • x) = c • smoothExteriorDifferential x
    rw [smul_eq, smul_eq, smoothExteriorDifferential_mul, smoothExteriorConstants_apply,
      smoothExteriorParity_of, pow_zero, one_smul, smoothExteriorDifferential_of,
      constantZeroForm_exteriorDerivative, map_zero, zero_mul, zero_add]

variable (E M)

/-- The de Rham differential, before connection change. -/
def deRham : CurvedAlgebra ℂ Ω where
  degree := degree E M
  grading := grading
  D := d
  F := 0
  leibniz x y := by
    rw [parity_eq]
    exact smoothExteriorDifferential_mul x y
  square x := by
    rw [zero_mul, mul_zero, sub_self]
    exact smoothExteriorDifferential_sq x
  curvature_closed := map_zero _
  raises := by
    rintro n x (rfl | ⟨k, a, rfl, rfl⟩)
    · rw [map_zero]; exact (degree _ _ _).zero_mem
    change smoothExteriorDifferential (ins k a) ∈ degree E M ((k:ℤ)+1)
    rw [smoothExteriorDifferential_of, ← Nat.cast_succ]
    exact of_mem _
  curvature := (degree _ _ _).zero_mem

variable {E M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem parity_mul {k l : ℕ} (a : SmoothForm E M k) (b : SmoothForm E M l) :
    smoothExteriorParity (ins l b) * ins k a =
      ((-1 : ℝ)^l) • (ins l b * ins k a) := by
  rw [smoothExteriorParity_of, smoothExterior_of_mul, smoothExterior_of_mul,
    ← smoothExterior_of_smul]
  exact congrArg _ ((SmoothForm.wedgeFixedRight a).map_smul _ _)

/-- The scalar differential algebra is graded commutative. -/
theorem gradedComm : (deRham E M).GradedComm := by
  rintro n x (rfl | ⟨k, a, rfl, rfl⟩) y
  · rw [zero_mul, mul_zero]
  change ins k a * y = (if Even (k:ℤ) then y else gradedSign (degree E M) y) * ins k a
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left ((Int.even_coe_nat k).mpr hk)]
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro l b
      rw [homogeneousExterior_swap b a, Nat.mul_comm l k, pow_mul, hk.neg_one_pow,
        one_pow, one_smul]
    · intro x y hx hy
      rw [mul_add, add_mul, hx, hy]
  · have hn : ¬Even (k : ℤ) := fun h => (Nat.not_even_iff_odd.mpr hk)
      ((Int.even_coe_nat k).mp h)
    rw [ite_eq_right hn, parity_eq]
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro l b
      rw [homogeneousExterior_swap b a, Nat.mul_comm l k, pow_mul, hk.neg_one_pow,
        parity_mul]
    · intro x y hx hy
      rw [mul_add, map_add, add_mul, hx, hy]

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Forms
