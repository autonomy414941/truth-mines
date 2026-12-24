/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteMatrixConjDescent
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FiniteCentralizers

/-! # Compatibility of the rational norm with the finite Shintani bijection -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K]

/-- The existing arithmetic Frobenius generates the finite-field Galois group. -/
theorem finiteFrobeniusGenerator :
    Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic k K) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨i,rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).surjective g
  apply Subgroup.mem_zpowers_iff.mpr
  exact ⟨i.val,by rw [zpow_natCast]⟩

/-- The actual relation used by the rational norm is the existing finite
Shintani twisted conjugacy relation for arithmetic Frobenius. -/
theorem cyclicTwistedSetoid_frobenius (n : ℕ) :
    cyclicTwistedSetoid (FiniteField.frobeniusAlgEquivOfAlgebraic k K) n =
      residueTwistedSetoid k K n := by
  ext a b
  rw [cyclicTwistedSetoid_iff,residueTwistedSetoid_iff]

/-- The rational and finite Shintani constructions use exactly the same
Frobenius-twisted centralizer subgroup. -/
theorem twistedCentralizer_frobenius (n : ℕ) (a : GeneralLinearGroup (Fin n) K) :
    twistedCentralizer (FiniteField.frobeniusAlgEquivOfAlgebraic k K) n a =
      finiteTwistedCentralizer k a := by
  ext g
  rw [mem_twistedCentralizer_iff]
  change _ ↔ (MulAut.conj a * glFrobenius k K n) g = g
  rw [MulAut.mul_apply,MulAut.conj_apply]
  exact mul_inv_eq_iff_eq_mul.symm

/-- On each residue-field class the rational representative gives the
very same class as Core's established finite Shintani bijection. -/
theorem residueShintaniNorm_eq_rationalRepresentative (n : ℕ)
    (a : GeneralLinearGroup (Fin n) K) :
    residueShintaniNorm k K n (Quotient.mk _ a) =
      ConjClasses.mk (rationalNormRepresentative (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
        finiteFrobeniusGenerator n a) := by
  apply residueShintaniNorm_eq_mk_of_isConj
  have h := rationalNormRepresentative_spec (FiniteField.frobeniusAlgEquivOfAlgebraic k K)
    finiteFrobeniusGenerator n a
  simpa only [cyclicNorm,FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,glFrobenius] using h

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
