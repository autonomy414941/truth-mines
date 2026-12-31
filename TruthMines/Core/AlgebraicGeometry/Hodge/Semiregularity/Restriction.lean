module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Corner

/-!
# Restriction of the curved algebra to a parallel summand
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra.Parallel

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
  {A : CurvedAlgebra K R} (p : A.Parallel)

theorem even : A.s p.e = p.e := by
  simpa using A.parity 0 _ p.constant

theorem commute : A.F * p.e = p.e * A.F := by
  apply sub_eq_zero.mp
  rw [← A.diff_square, p.parallel, map_zero]

theorem supported_diff (x : p.End) : A.D x.val ∈ p.supported := by
  have hl := A.diff_mul p.e x.val
  have hr := A.diff_mul x.val p.e
  rw [x.property.1, p.parallel, p.even, zero_mul, zero_add] at hl
  rw [x.property.2, p.parallel, mul_zero, add_zero] at hr
  exact ⟨hl.symm, hr.symm⟩

/-- Covariant derivative restricted to the image. -/
def D : p.End →ₗ[K] p.End :=
  (A.D.comp p.inc).codRestrict p.supported.toSubmodule p.supported_diff

/-- The image curvature is the ambient curvature times the projector. -/
def F : p.End :=
  ⟨A.F * p.e, by rw [← mul_assoc, ← p.commute, mul_assoc, p.idem.eq],
    by rw [mul_assoc, p.idem.eq]⟩

/-- Endomorphism algebra of the parallel summand. -/
def algebra : CurvedAlgebra K p.End where
  degree := p.degree
  grading := p.grading
  D := p.D
  F := p.F
  leibniz x y := by
    apply p.inc_injective
    rw [map_add, p.inc_mul, p.inc_mul, p.inc_sign]
    exact A.diff_mul _ _
  square x := by
    apply p.inc_injective
    change A.D (A.D x.val) = A.F * p.e * x.val - x.val * (A.F * p.e)
    rw [A.diff_square, mul_assoc, x.property.1, p.commute, ← mul_assoc x.val, x.property.2]
  curvature_closed := by
    apply p.inc_injective
    change A.D (A.F * p.e) = 0
    rw [A.diff_mul, A.curvature_closed, p.parallel, zero_mul, mul_zero, zero_add]
  raises n x hx := A.raises _ (p.inc x) hx
  curvature := by
    change A.F * p.e ∈ A.degree 2
    simpa using SetLike.mul_mem_graded A.curvature p.constant

/-- Cut down a differential ideal to the summand. -/
def restrict (I : A.DifferentialIdeal) : p.algebra.DifferentialIdeal where
  sub := I.sub.comap p.inc
  homogeneous i x hx := by
    change p.inc (GradedAlgebra.proj p.degree i x) ∈ I.sub
    rw [p.inc_proj]
    exact I.homogeneous i _ hx
  stable x hx := I.stable (p.inc x) hx
  left x y hy := I.left (p.inc x) (p.inc y) hy
  right x y hy := I.right (p.inc x) (p.inc y) hy

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra.Parallel
