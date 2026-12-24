/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.DominanceHeight
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The genuine Cartan basis of the local spherical Hecke algebra
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def cartanCoefficients (v : FinPlace K) :
    LocalHecke n v ≃ₗ[ℂ] (AscendingWeight n →₀ ℂ) :=
  (MulOpposite.opLinearEquiv ℂ).symm.trans
    ((evaluateEquiv (Hyperspecial n v) (cosetRepresentation ℂ (Hyperspecial n v))).trans
      ((doubleCoefficientEquiv (Hyperspecial n v) (sphericalCosetSupport_finite v)).trans
        (Finsupp.domLCongr (cartanLabels v).symm)))

theorem cartanCoefficients_apply (v : FinPlace K)
    (t : LocalHecke n v) (ell : AscendingWeight n) :
    cartanCoefficients v t ell = (symbol (Hyperspecial n v) t).val.coeff
      (QuotientGroup.mk (uniformizerDiagonal v ell.val)) := by
  change (Finsupp.domLCongr (R := ℂ) (cartanLabels v).symm
    (doubleCoefficientEquiv (Hyperspecial n v) (sphericalCosetSupport_finite v)
      (symbol (Hyperspecial n v) t))) ell = _
  rw [Finsupp.domLCongr_apply,Finsupp.domCongr_apply]
  change doubleCoefficientEquiv (Hyperspecial n v) (sphericalCosetSupport_finite v)
    (symbol (Hyperspecial n v) t) ((cartanLabels v).symm.symm ell) = _
  rw [Equiv.symm_symm]
  calc
    _ = (symbol (Hyperspecial n v) t).val.coeff (QuotientGroup.mk (cartanLabels v ell).out) :=
      doubleCoefficientEquiv_apply (R := ℂ) (Hyperspecial n v) (sphericalCosetSupport_finite v)
        (symbol (Hyperspecial n v) t) (cartanLabels v ell)
    _ = _ := invariant_coeff_of_doubleClass_eq (Hyperspecial n v) (symbol (Hyperspecial n v) t)
      (DoubleCoset.out_eq' (cartanLabels v ell))

theorem cartanCoefficients_operator (v : FinPlace K)
    (ell : AscendingWeight n) :
    cartanCoefficients v (cartanOperator v ell) = Finsupp.single ell 1 := by
  classical
  apply Finsupp.ext
  intro eta
  rw [cartanCoefficients_apply]
  have he : (QuotientGroup.mk (uniformizerDiagonal v eta.val) :
      FinitePlaceGL n v ⧸ Hyperspecial n v) ∈
        doubleCosetSupport (Hyperspecial n v) (uniformizerDiagonal v ell.val) ↔ eta = ell := by
    rw [← doubleOfCoset_eq_iff,doubleOfCoset_mk]
    change cartanDoubleCoset v eta = cartanDoubleCoset v ell ↔ eta = ell
    exact (cartanDoubleCoset_injective v).eq_iff
  calc
    _ = if (QuotientGroup.mk (uniformizerDiagonal v eta.val) :
          FinitePlaceGL n v ⧸ Hyperspecial n v) ∈
        doubleCosetSupport (Hyperspecial n v) (uniformizerDiagonal v ell.val) then 1 else 0 :=
      symbol_doubleCoset_coeff (R := ℂ) (Hyperspecial n v) (uniformizerDiagonal v ell.val)
        (sphericalCosetSupport_finite v _) (QuotientGroup.mk (uniformizerDiagonal v eta.val))
    _ = _ := by simp [Finsupp.single_apply,he,eq_comm]

theorem cartanCoefficients_product_bound (v : FinPlace K)
    (ell eta nu : AscendingWeight n)
    (h : cartanCoefficients v (cartanOperator v ell * cartanOperator v eta) nu ≠ 0) :
    weightDegree nu = weightDegree ell + weightDegree eta ∧
      ∀ k, cartanPrefix ell k + cartanPrefix eta k ≤ cartanPrefix nu k := by
  rw [cartanCoefficients_apply] at h
  obtain ⟨hdeg,hp⟩ := cartanOperator_mul_support v ell eta nu h
  exact ⟨hdeg,fun k => hp k.val (Nat.le_of_lt_succ k.isLt)⟩

theorem cartanCoefficients_product_highest (v : FinPlace K)
    (ell eta : AscendingWeight n) :
    cartanCoefficients v (cartanOperator v ell * cartanOperator v eta) (addWeight ell eta) ≠ 0 := by
  rw [cartanCoefficients_apply]
  exact cartanOperator_mul_leading v ell eta

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
