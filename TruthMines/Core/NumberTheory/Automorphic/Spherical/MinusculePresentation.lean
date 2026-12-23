/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculeMonomial
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Polynomial/Laurent presentation of the finite-place spherical algebra

This records the full monomial presentation, before identifying the
generators with normalized elementary symmetric Laurent polynomials.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

abbrev SatakeExponents (n : ℕ) := (Fin n → ℕ) × ℤ

abbrev SatakeExponentAlgebra (n : ℕ) := AddMonoidAlgebra ℂ (SatakeExponents n)

private def monomialAt (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (ell : AscendingWeight (n+1)) : LocalHecke (n+1) v :=
  let a := (weightExponentEquiv n).symm ell
  minusculeMonomial v a.1 a.2

private theorem monomialAt_leading (v : FinPlace K) [hC : Fact (HasUniformizerCartan (n+1) v)]
    (ell : AscendingWeight (n+1)) :
    HasLeadingWeight v hC.out (monomialAt v ell) ell := by
  let a := (weightExponentEquiv n).symm ell
  have h := minusculeMonomial_hasLeadingWeight v a.1 a.2
  change HasLeadingWeight v hC.out (monomialAt v ell)
    ((weightExponentEquiv n) ((weightExponentEquiv n).symm ell)) at h
  rw [Equiv.apply_symm_apply] at h
  exact h

@[no_expose]
def minusculeMonomialBasis (v : FinPlace K) [hC : Fact (HasUniformizerCartan (n+1) v)] :
    Module.Basis (AscendingWeight (n+1)) ℂ (LocalHecke (n+1) v) :=
  let P := fun ell => cartanCoefficients v hC.out (monomialAt v ell)
  let B := triangularBasis P dominanceHeight
    (fun ell => (monomialAt_leading v ell).1)
    (fun ell eta hne h => hasLeadingWeight_height v hC.out (monomialAt v ell) ell eta
      (monomialAt_leading v ell) hne h)
  B.map (cartanCoefficients v hC.out).symm

theorem minusculeMonomialBasis_apply (v : FinPlace K) [hC : Fact (HasUniformizerCartan (n+1) v)]
    (ell : AscendingWeight (n+1)) :
    minusculeMonomialBasis v ell =
      minusculeMonomial v ((weightExponentEquiv n).symm ell).1 ((weightExponentEquiv n).symm ell).2 := by
  unfold minusculeMonomialBasis
  rw [Module.Basis.map_apply,triangularBasis,Module.Basis.mk_apply]
  exact (cartanCoefficients v hC.out).symm_apply_apply _

def minusculePresentationHom (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    SatakeExponentAlgebra n →ₐ[ℂ] LocalHecke (n+1) v :=
  AddMonoidAlgebra.lift ℂ (LocalHecke (n+1) v) (SatakeExponents n) (minusculeMonomialHom n v)

private def minusculePresentationLinear (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    SatakeExponentAlgebra n ≃ₗ[ℂ] LocalHecke (n+1) v :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).trans
    ((Finsupp.domLCongr (weightExponentEquiv n)).trans (minusculeMonomialBasis v).repr.symm)

/-- The scalar and noncentral minuscule operators have no polynomial/Laurent
relations and their monomials span every actual double-coset operator. -/
@[no_expose]
def minusculePresentation (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    SatakeExponentAlgebra n ≃ₐ[ℂ] LocalHecke (n+1) v := by
  let E := minusculePresentationLinear (n := n) v
  have hLin : (minusculePresentationHom (n := n) v).toLinearMap = E.toLinearMap := by
    apply AddMonoidAlgebra.lhom_ext'
    intro a
    apply LinearMap.ext
    intro b
    change minusculePresentationHom v (AddMonoidAlgebra.single a b) =
      E (AddMonoidAlgebra.single a b)
    rw [minusculePresentationHom,AddMonoidAlgebra.lift_single]
    change b • minusculeMonomial v a.1 a.2 = (minusculeMonomialBasis v).repr.symm
      (Finsupp.domLCongr (R := ℂ) (weightExponentEquiv n) (AddMonoidAlgebra.single a b).coeff)
    rw [AddMonoidAlgebra.coeff_single,Finsupp.domLCongr_single,Module.Basis.repr_symm_single,
      minusculeMonomialBasis_apply,Equiv.symm_apply_apply]
  have hfun : (minusculePresentationHom (n := n) v : SatakeExponentAlgebra n → LocalHecke (n+1) v) =
      (E : SatakeExponentAlgebra n → LocalHecke (n+1) v) :=
    congrArg (fun F : SatakeExponentAlgebra n →ₗ[ℂ] LocalHecke (n+1) v => ⇑F) hLin
  exact AlgEquiv.ofBijective (minusculePresentationHom v) (hfun.symm ▸ E.bijective)

theorem minusculePresentation_central (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (m : ℤ) :
    minusculePresentation v (AddMonoidAlgebra.single ((0,m) : SatakeExponents n) 1) =
      cartanOperator v (constantCartanWeight (n+1) m) := by
  change minusculePresentationHom v (AddMonoidAlgebra.single ((0,m) : SatakeExponents n) 1) = _
  rw [minusculePresentationHom,AddMonoidAlgebra.lift_single,one_smul]
  exact minusculeMonomial_zeroNoncentral v m

theorem minusculePresentation_noncentral (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (i : Fin n) :
    minusculePresentation v (AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n) 1) =
      cartanOperator v (jumpCartanWeight i) := by
  change minusculePresentationHom v (AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n) 1) = _
  rw [minusculePresentationHom,AddMonoidAlgebra.lift_single,one_smul]
  exact minusculeMonomial_singleNoncentral v i


end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
