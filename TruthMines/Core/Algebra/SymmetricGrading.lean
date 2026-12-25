/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The basis-independent standard grading of a module's symmetric algebra -/

@[expose] public noncomputable section
open scoped DirectSum
namespace TruthMines.Core.Algebra.SymmetricGrading
universe u
variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

/-- Products of degree-one generators in the native symmetric algebra. -/
abbrev gradedPiece (n : ℕ) : Submodule R (SymmetricAlgebra R M) := (SymmetricAlgebra.ι R M).range ^ n

/-- The universal graded algebra map sending each generator to degree one. -/
def weightDecomposition : SymmetricAlgebra R M →ₐ[R] ⨁ n : ℕ, gradedPiece R M n :=
  SymmetricAlgebra.lift ((DirectSum.lof R ℕ (fun i ↦ ↥(gradedPiece R M i)) 1).comp
    ((SymmetricAlgebra.ι R M).codRestrict _ fun m ↦ by simpa only [pow_one] using
      (LinearMap.mem_range_self (SymmetricAlgebra.ι R M) m)))

private theorem weight_generator (m : M) : weightDecomposition R M (SymmetricAlgebra.ι R M m) =
    DirectSum.of (fun i ↦ ↥(gradedPiece R M i)) 1 ⟨SymmetricAlgebra.ι R M m,
      by simpa only [gradedPiece,pow_one] using LinearMap.mem_range_self (SymmetricAlgebra.ι R M) m⟩ :=
  SymmetricAlgebra.lift_ι_apply _ m

theorem weight_pure (n : ℕ) (x : gradedPiece R M n) :
    weightDecomposition R M x = DirectSum.of (fun i ↦ ↥(gradedPiece R M i)) n x := by
  obtain ⟨a,ha⟩ := x
  change weightDecomposition R M a = _
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [AlgHom.commutes,DirectSum.algebraMap_apply]; rfl
  | add a b n ha hb ea eb => rw [map_add,ea,eb,← map_add]; rfl
  | mem_mul c hc n a ha ea =>
    obtain ⟨v,rfl⟩ := hc
    rw [map_mul,weight_generator,ea,DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

/-- The intrinsic grading, with no choice of basis or freeness assumption. -/
scoped instance gradedSymmetric : GradedAlgebra (gradedPiece R M) :=
  GradedAlgebra.ofAlgHom _ (weightDecomposition R M)
    (by
      apply SymmetricAlgebra.algHom_ext
      ext m
      change DirectSum.coeAlgHom (gradedPiece R M) (weightDecomposition R M (SymmetricAlgebra.ι R M m)) = _
      rw [weight_generator, DirectSum.coeAlgHom_of]
      rfl)
    (weight_pure R M)

variable {R M} {ι : Type u}

/-- A basis identifies the intrinsic degree-n piece with native homogeneous
polynomials; thus changing a frame never changes the chosen grading. -/
theorem degree_in_frame (b : Module.Basis ι R M) (n : ℕ) :
    (gradedPiece R M n).map (SymmetricAlgebra.equivMvPolynomial b).toAlgHom.toLinearMap =
      MvPolynomial.homogeneousSubmodule ι R n := by
  let e := (SymmetricAlgebra.equivMvPolynomial b).toAlgHom
  have h : (SymmetricAlgebra.ι R M).range.map e.toLinearMap = MvPolynomial.homogeneousSubmodule ι R 1 := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    have hb : (SymmetricAlgebra.ι R M).range =
        (Submodule.span R (Set.range b)).map (SymmetricAlgebra.ι R M) := by
      rw [b.span_eq,Submodule.map_top]
    rw [hb,Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
    congr 2
    funext i; exact SymmetricAlgebra.equivMvPolynomial_ι_apply b i
  change ((SymmetricAlgebra.ι R M).range ^ n).map e.toLinearMap = _
  rw [Submodule.map_pow _ e,h,MvPolynomial.homogeneousSubmodule_one_pow]

end TruthMines.Core.Algebra.SymmetricGrading
