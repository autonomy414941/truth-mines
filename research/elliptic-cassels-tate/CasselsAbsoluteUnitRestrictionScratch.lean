import CasselsUnramifiedPrereq
import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

open CategoryTheory
open CasselsFiniteNativeGlueScratch
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
noncomputable section

namespace CasselsAbsoluteUnitRestrictionScratch

variable {K L : Type} [Field K] [Field L]

/-- Use the same chosen lift as Mathlib's absolute Galois homomorphism. -/
abbrev absoluteClosureLift (f : K →+* L) :
    letI := f.toAlgebra
    AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  letI := f.toAlgebra
  IsAlgClosed.lift

abbrev absoluteClosureRingHom (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (absoluteClosureLift f).toRingHom

theorem absoluteMap_commutes (f : K →+* L) (s : Field.absoluteGaloisGroup L)
    (x : AlgebraicClosure K) :
    absoluteClosureRingHom f ((show Gal(AlgebraicClosure K/K) from Field.absoluteGaloisGroup.map f s) x) =
      (show Gal(AlgebraicClosure L/L) from s) (absoluteClosureRingHom f x) := by
  let := f.toAlgebra
  let := (absoluteClosureLift f).toAlgebra
  let σ : Gal(AlgebraicClosure L/L) := s
  exact (σ.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) x

/-- The actual inclusion of multiplicative coefficients, with the
equivariance forced by the ordinary Galois restriction. -/
def absoluteUnitCoefficient (f : K →+* L) :
    TopRep.res (Field.absoluteGaloisGroup.map f) (AbsoluteUnitTop K) ⟶ AbsoluteUnitTop L :=
  discreteTopHom (Rep.ofHom
    ⟨(Units.map (absoluteClosureRingHom f).toMonoidHom).toAdditive.toIntLinearMap,
      fun s => by
        apply LinearMap.ext
        intro x
        apply congrArg Additive.ofMul
        apply Units.ext
        exact absoluteMap_commutes f s x.toMul.val⟩ :
    Rep.res (Field.absoluteGaloisGroup.map f) (AbsoluteUnitRep K) ⟶ AbsoluteUnitRep L)

/-- Actual continuous Galois cohomology of the algebraic closure units,
using Mathlib's group and cohomology maps. -/
abbrev absoluteUnitRestriction (f : K →+* L) (n : ℕ) :
    continuousCohomology n (AbsoluteUnitTop K) ⟶ continuousCohomology n (AbsoluteUnitTop L) :=
  ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (absoluteUnitCoefficient f) n

#print axioms absoluteMap_commutes
#print axioms absoluteUnitRestriction

end CasselsAbsoluteUnitRestrictionScratch
