module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Connection
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# Endomorphisms of a direct summand

For a parallel idempotent p, the ring pAp has unit p and the induced
curvature is Fp. The inclusion is linear and multiplicative, but
need not preserve the unit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- A projection preserved by the connection. -/
structure Parallel (A : CurvedAlgebra K R) where
  e : R
  idem : IsIdempotentElem e
  constant : e ∈ A.degree 0
  parallel : A.D e = 0

namespace Parallel

variable {A : CurvedAlgebra K R} (p : A.Parallel)

/-- Endomorphisms supported on the image of the projector. -/
def supported : NonUnitalSubalgebra K R where
  carrier := {x : R | p.e * x = x ∧ x * p.e = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' {x y} hx hy := by
    exact ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  mul_mem' {x y} hx hy := by
    exact ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
  smul_mem' r x hx := by
    exact ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

/-- The corner algebra pAp. -/
abbrev End := ↥p.supported

instance endRing : Ring p.End where
  one := ⟨p.e, p.idem.eq, p.idem.eq⟩
  one_mul x := Subtype.ext x.property.1
  mul_one x := Subtype.ext x.property.2

instance endAlgebra : Algebra K p.End :=
  Algebra.ofModule (fun r x y => Subtype.ext (smul_mul_assoc r x.val y.val))
    (fun r x y => Subtype.ext (mul_smul_comm r x.val y.val))

/-- The inclusion of the corner into the ambient algebra. -/
def inc : p.End →ₗ[K] R := p.supported.toSubmodule.subtype

theorem inc_mul (x y : p.End) : p.inc (x * y) = p.inc x * p.inc y := rfl

theorem inc_injective : Function.Injective p.inc := Subtype.val_injective

/-- Compression by the projector. -/
def compress : R →ₗ[K] p.End :=
  ((LinearMap.mulRight K p.e).comp (LinearMap.mulLeft K p.e)).codRestrict
    p.supported.toSubmodule (by
      intro x
      change p.e * (p.e * x * p.e) = p.e * x * p.e ∧ p.e * x * p.e * p.e = p.e * x * p.e
      rw [← mul_assoc, ← mul_assoc p.e p.e, p.idem.eq, mul_assoc (p.e * x), p.idem.eq]
      exact ⟨rfl, rfl⟩)

theorem compress_inc (x : p.End) : p.compress (p.inc x) = x := by
  apply Subtype.ext
  change p.e * x.val * p.e = x.val
  rw [x.property.1, x.property.2]

/-- The induced grading. -/
def degree (n : ℤ) : Submodule K p.End := (A.degree n).comap p.inc

theorem compress_total (x : R) : p.compress x ∈ ⨆ i, p.degree i := by
  induction x using Decomposition.inductionOn A.degree with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | @homogeneous i x =>
    apply (le_iSup p.degree i)
    change p.e * x.val * p.e ∈ A.degree i
    simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded p.constant x.property) p.constant

instance grading : GradedAlgebra p.degree where
  one_mem := p.constant
  mul_mem := by
    intro i j x y hx hy
    exact SetLike.mul_mem_graded (A := A.degree) (gi := p.inc x) (gj := p.inc y)
      (i := i) (j := j) hx hy
  toDecomposition := IsInternal.chooseDecomposition _ <|
    internal_of_components _ (fun i => (p.compress.comp (GradedAlgebra.proj A.degree i)).comp p.inc)
      (by
        intro i x hx
        change p.compress (decompose A.degree (p.inc x) i) = x
        change p.inc x ∈ A.degree i at hx
        rw [decompose_of_mem_same _ hx, p.compress_inc])
      (by
        intro i j hij x hx
        change p.compress (decompose A.degree (p.inc x) i) = 0
        change p.inc x ∈ A.degree j at hx
        rw [decompose_of_mem_ne _ hx hij, map_zero])
      (fun x => (p.compress_inc x) ▸ p.compress_total (p.inc x))

theorem inc_proj (i : ℤ) (x : p.End) :
    p.inc (GradedAlgebra.proj p.degree i x) = GradedAlgebra.proj A.degree i (p.inc x) := by
  induction x using Decomposition.inductionOn p.degree with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | @homogeneous j x =>
    have h : p.inc x ∈ A.degree j := x.property
    rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply]
    by_cases hij : j = i
    · subst i
      rw [decompose_of_mem_same _ x.property, decompose_of_mem_same _ h]
    · rw [decompose_of_mem_ne _ x.property hij, decompose_of_mem_ne _ h hij, map_zero]

theorem inc_sign (x : p.End) : p.inc (gradedSign p.degree x) = A.s (p.inc x) := by
  induction x using Decomposition.inductionOn p.degree with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | @homogeneous j x =>
    rw [gradedSign_apply _ x.property, A.parity j _ x.property]
    split
    · rfl
    · exact map_neg _ _

end Parallel
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.CurvedAlgebra
