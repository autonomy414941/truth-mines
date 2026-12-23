module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-!
# The actual finite fields of Frobenius fixed points

The residue-field Frobenius on an algebraic closure has its usual
finite fixed fields. Their degrees and the fact that finite
coefficient systems have a common period are the arithmetic
inputs to the Lang calculation for general linear groups.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial
open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable (k E : Type*) [Field k] [Fintype k] [Field E] [Algebra k E]
variable [Algebra.IsAlgebraic k E]

/-- The actual subfield fixed by a power of finite-field Frobenius. -/
def frobFixedField (m : ℕ) : IntermediateField k E :=
  IntermediateField.fixedField (Subgroup.zpowers ((FiniteField.frobeniusAlgEquivOfAlgebraic k E) ^ m))

theorem mem_frobFixedField_iff (m : ℕ) (x : E) :
    x ∈ frobFixedField k E m ↔ (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m) x = x := by
  unfold frobFixedField
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h
    exact h _ ⟨1, by simp⟩
  · intro h a ha
    obtain ⟨j, rfl⟩ := ha
    exact MulAction.mem_fixedBy_zpow (show x ∈ MulAction.fixedBy E
      (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m) from h) j

theorem mem_frobFixedField_iff_power (m : ℕ) (x : E) :
    x ∈ frobFixedField k E m ↔ x ^ Fintype.card k ^ m = x := by
  rw [mem_frobFixedField_iff, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

private def fixedPoly (m : ℕ) : E[X] := X ^ Fintype.card k ^ m - X

omit [Algebra k E] [Algebra.IsAlgebraic k E] in
private theorem fixedPoly_ne_zero (m : ℕ) (hm : 0 < m) : fixedPoly k E m ≠ 0 :=
  FiniteField.X_pow_card_pow_sub_X_ne_zero E hm.ne' Fintype.one_lt_card

omit [Algebra.IsAlgebraic k E] in
private theorem fixedPoly_separable (m : ℕ) (hm : 0 < m) : (fixedPoly k E m).Separable := by
  have hq : (Fintype.card k : E) = 0 := by
    rw [← map_natCast (algebraMap k E), FiniteField.cast_card_eq_zero, map_zero]
  have hpow : ((Fintype.card k ^ m : ℕ) : E) = 0 := by
    rw [Nat.cast_pow, hq, zero_pow hm.ne']
  exact galois_poly_separable (ringChar E) _ ((CharP.cast_eq_zero_iff E (ringChar E) _).mp hpow)

private def fixedFieldRootsEquiv [DecidableEq E] (m : ℕ) (hm : 0 < m) :
    frobFixedField k E m ≃ ↥(fixedPoly k E m).roots.toFinset :=
  Equiv.subtypeEquivRight fun x ↦ by
    rw [mem_frobFixedField_iff_power, Multiset.mem_toFinset,
      Polynomial.mem_roots (fixedPoly_ne_zero k E m hm)]
    simp [fixedPoly, Polynomial.IsRoot, sub_eq_zero]

theorem finite_frobFixedField (m : ℕ) (hm : 0 < m) :
    Finite (frobFixedField k E m) := by
  classical
  exact Finite.of_equiv _ (fixedFieldRootsEquiv k E m hm).symm

section Cardinality

variable [IsAlgClosed E]

/-- The true field fixed by the m-th Frobenius has q^m elements. -/
theorem card_frobFixedField (m : ℕ) (hm : 0 < m) :
    Nat.card (frobFixedField k E m) = Fintype.card k ^ m := by
  classical
  have hS : (fixedPoly k E m).Splits := IsAlgClosed.splits _
  have hdeg : (fixedPoly k E m).natDegree = Fintype.card k ^ m :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq E hm.ne' Fintype.one_lt_card
  have hn := Polynomial.nodup_roots (fixedPoly_separable k E m hm)
  rw [Nat.card_congr (fixedFieldRootsEquiv k E m hm), Nat.card_eq_fintype_card,
    Fintype.card_coe, Multiset.toFinset_card_of_nodup hn, ← hS.natDegree_eq_card_roots, hdeg]

/-- In particular this field has its precise extension degree, not
merely a bound on the cardinality of the fixed locus. -/
theorem finrank_frobFixedField (m : ℕ) (hm : 0 < m) :
    Module.finrank k (frobFixedField k E m) = m := by
  let : Finite (frobFixedField k E m) := finite_frobFixedField k E m hm
  let : Fintype (frobFixedField k E m) := Fintype.ofFinite _
  have h := Module.card_eq_pow_finrank (K := k) (V := frobFixedField k E m)
  rw [← Nat.card_eq_fintype_card, card_frobFixedField k E m hm] at h
  exact (Nat.pow_right_injective Fintype.one_lt_card) h.symm

end Cardinality

/-- Every coefficient in the algebraic closure is fixed by some
positive Frobenius power. -/
theorem exists_pos_fixed_frob_pow (x : E) :
    ∃ m : ℕ, 0 < m ∧ (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m) x = x := by
  let L := IntermediateField.adjoin k ({x} : Set E)
  let : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let : Fintype L := Fintype.ofEquiv (Fin (Module.finrank k L) → k)
    (Module.finBasis k L).equivFun.symm.toEquiv
  let z : L := ⟨x, IntermediateField.subset_adjoin k {x} (by simp)⟩
  refine ⟨Module.finrank k L, Module.finrank_pos, ?_⟩
  rw [← mem_frobFixedField_iff, mem_frobFixedField_iff_power]
  have hz := FiniteField.pow_card z
  rw [Module.card_eq_pow_finrank (K := k) (V := L)] at hz
  exact congrArg Subtype.val hz

/-- Finite systems of coefficients in the algebraic closure have a
common positive period. -/
theorem exists_common_frob_period {ι : Type*} [Fintype ι] (x : ι → E) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ι, (FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ m) (x i) = x i := by
  classical
  choose s hs hfix using fun i : ι ↦ exists_pos_fixed_frob_pow k E (x i)
  refine ⟨∏ i, s i, Finset.prod_pos fun i _ ↦ hs i, ?_⟩
  intro i
  have hi : s i ∣ ∏ j, s j := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := hi
  have hpow (r : ℕ) : ((FiniteField.frobeniusAlgEquivOfAlgebraic k E ^ s i) ^ r) (x i) = x i := by
    induction r with
    | zero => rfl
    | succ r hr =>
      simpa only [pow_succ', AlgEquiv.mul_apply, hr] using hfix i
  rw [hm, pow_mul]
  exact hpow m

end TruthMines.Core.NumberTheory.Automorphic.Shintani
