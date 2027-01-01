/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalConeFiber
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # The normal cone is the spectrum of the associated graded algebra

This computes every homogeneous piece, its degree, and multiplication in the actual
quotient ring that occurs on the zero fibre. -/

open scoped DirectSum
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

abbrev nextPower (n : ℕ) : Submodule R ↥(I^n : Ideal R) :=
  Submodule.comap (I^n : Ideal R).subtype (I^(n+1) : Ideal R)

abbrev gradedPiece (n : ℕ) := ↥(I^n : Ideal R) ⧸ nextPower I n

def coefficientAt (n : ℕ) : reesAlgebra I →ₗ[R] ↥(I^n : Ideal R) where
  toFun f := ⟨f.val.coeff n,f.property n⟩
  map_add' f g := Subtype.ext (Polynomial.coeff_add f.val g.val n)
  map_smul' a f := Subtype.ext (Polynomial.coeff_smul a f.val n)

/-- The graded components of an ordinary Rees polynomial. -/
def gradedCoordinates : reesAlgebra I →ₗ[R] ⨁ n, gradedPiece I n where
  toFun f := { toFun := fun n ↦ (nextPower I n).mkQ (coefficientAt I n f)
               support' := Trunc.mk ⟨f.val.support.val,fun n ↦ by
                 by_cases h : n ∈ f.val.support
                 · exact Or.inl h
                 · right
                   have e : coefficientAt I n f = 0 :=
                     Subtype.ext (Polynomial.notMem_support_iff.mp h)
                   rw [e,map_zero]⟩ }
  map_add' f g := DFinsupp.ext fun n ↦ ((nextPower I n).mkQ.comp (coefficientAt I n)).map_add f g
  map_smul' a f := DFinsupp.ext fun n ↦ ((nextPower I n).mkQ.comp (coefficientAt I n)).map_smul a f

theorem gradedCoordinates_surjective : Function.Surjective (gradedCoordinates I) := by
  classical
  intro y
  choose a ha using fun n ↦ (nextPower I n).mkQ_surjective (y n)
  let p : Polynomial R := ∑ n ∈ y.support, Polynomial.monomial n (a n).val
  have hc (n : ℕ) : p.coeff n = if n ∈ y.support then (a n).val else 0 := by
    simp [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  have hp : p ∈ reesAlgebra I := by
    intro n; rw [hc]; split_ifs; exact (a n).property; exact (I^n).zero_mem
  refine ⟨⟨p,hp⟩,DFinsupp.ext fun n ↦ ?_⟩
  change (nextPower I n).mkQ (coefficientAt I n ⟨p,hp⟩) = y n
  by_cases h : n ∈ y.support
  · have e : coefficientAt I n ⟨p,hp⟩ = a n := Subtype.ext (by change p.coeff n = _; simpa [h] using hc n)
    rw [e,ha]
  · have e : coefficientAt I n ⟨p,hp⟩ = 0 := Subtype.ext (by change p.coeff n = _; simpa [h] using hc n)
    rw [e,map_zero,DFinsupp.notMem_support_iff.mp h]

theorem ker_gradedCoordinates : (gradedCoordinates I).ker =
    (I.map (algebraMap R (reesAlgebra I))).restrictScalars R := by
  ext p
  change (gradedCoordinates I) p = 0 ↔ p ∈ I.map (algebraMap R (reesAlgebra I))
  rw [← ker_specialMap,specialMap_mem_ker]
  constructor
  · intro e n
    exact (Submodule.Quotient.mk_eq_zero (nextPower I n)).mp (congrArg (fun x : ⨁ i, gradedPiece I i ↦ x n) e)
  · intro h
    apply DFinsupp.ext
    intro n
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h n)

def conormalCoordinates : (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) →+
    (⨁ n, gradedPiece I n) :=
  QuotientAddGroup.lift (I.map (algebraMap R (reesAlgebra I))).toAddSubgroup
    (gradedCoordinates I).toAddMonoidHom (fun p hp ↦
      show (gradedCoordinates I) p = 0 from
        (show p ∈ (gradedCoordinates I).ker from (ker_gradedCoordinates I).symm ▸ hp))

/-- Canonical graded-piece decomposition of the affine normal-cone ring. -/
def conormalGrading :
    (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) ≃+ (⨁ n, gradedPiece I n) := by
  apply AddEquiv.ofBijective (conormalCoordinates I)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change p ∈ (I.map (algebraMap R (reesAlgebra I))).restrictScalars R
    rw [← ker_gradedCoordinates]
    exact hx
  · intro x
    obtain ⟨p,hp⟩ := gradedCoordinates_surjective I x
    exact ⟨Ideal.Quotient.mk _ p,hp⟩

theorem conormalGrading_mk (p : reesAlgebra I) :
    conormalGrading I (Ideal.Quotient.mk _ p) = gradedCoordinates I p := rfl

theorem conormalGrading_smul (r : R)
    (z : reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) :
    conormalGrading I (r • z) = r • conormalGrading I z := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (gradedCoordinates I).map_smul r p

/-- The normal-cone decomposition is linear over the original coefficient ring. -/
def conormalGradingLinear :
    (reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))) ≃ₗ[R] (⨁ n, gradedPiece I n) :=
  { conormalGrading I with map_smul' := conormalGrading_smul I }

/-- A homogeneous representative of degree n in the actual special-fibre algebra. -/
def coneMonomial (n : ℕ) (a : ↥(I^n : Ideal R)) :
    reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I)) :=
  Ideal.Quotient.mk _ ⟨Polynomial.monomial n a.val,reesAlgebra.monomial_mem.mpr a.property⟩

theorem conormalGrading_monomial (n : ℕ) (a : ↥(I^n : Ideal R)) :
    conormalGrading I (coneMonomial I n a) = DFinsupp.single (β := gradedPiece I) n ((nextPower I n).mkQ a) := by
  apply DFinsupp.ext
  intro i
  change (nextPower I i).mkQ (coefficientAt I i ⟨Polynomial.monomial n a.val,_⟩) = _
  by_cases h : i = n
  · subst i; rw [DFinsupp.single_eq_same]; congr 1; apply Subtype.ext
    exact Polynomial.coeff_monomial_same _ _
  · rw [DFinsupp.single_eq_of_ne h]
    have e : coefficientAt I i ⟨Polynomial.monomial n a.val,reesAlgebra.monomial_mem.mpr a.property⟩ = 0 :=
      Subtype.ext (by change (Polynomial.monomial n a.val).coeff i = 0; simp [Polynomial.coeff_monomial,Ne.symm h])
    rw [e,map_zero]

theorem coneMonomial_mul (i j : ℕ) (a : ↥(I^i : Ideal R)) (b : ↥(I^j : Ideal R)) :
    coneMonomial I i a * coneMonomial I j b = coneMonomial I (i+j)
      ⟨a.val*b.val,by rw [pow_add]; exact Ideal.mul_mem_mul a.property b.property⟩ := by
  unfold coneMonomial
  rw [← map_mul]
  congr 1
  exact Subtype.ext (Polynomial.monomial_mul_monomial _ _ _ _)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
