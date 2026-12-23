/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CentralClass
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LeadingProduct
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.WeightExponents

/-!
# Actual minuscule monomials indexed by all ascending Cartan labels
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local instance localHeckeCommSemiring (v : FinPlace K) [Fact (HasUniformizerCartan n v)] :
    CommSemiring (LocalHecke n v) :=
  { (inferInstance : Semiring (LocalHecke n v)) with
    mul_comm := localHecke_mul_comm v Fact.out }

private def multipleWeight (a : ℕ) (ell : AscendingWeight n) : AscendingWeight n :=
  ⟨fun i => (a : ℤ) * ell.val i,fun _ _ h =>
    mul_le_mul_of_nonneg_left (ell.property h) (Int.natCast_nonneg a)⟩

private theorem hasLeadingWeight_mul_pow (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (t : LocalHecke n v) (ell eta : AscendingWeight n) (h : HasLeadingWeight v hC t ell)
    (d : ℕ) :
    HasLeadingWeight v hC (t * cartanOperator v eta ^ d) (addWeight ell (multipleWeight d eta)) := by
  induction d with
  | zero =>
    have he : addWeight ell (multipleWeight 0 eta) = ell := by
      apply Subtype.ext
      funext i
      simp [addWeight,multipleWeight]
    rwa [pow_zero,mul_one,he]
  | succ d ih =>
    have he : addWeight (addWeight ell (multipleWeight d eta)) eta =
        addWeight ell (multipleWeight (d+1) eta) := by
      apply Subtype.ext
      funext i
      change (ell.val i + (d : ℤ)*eta.val i) + eta.val i =
        ell.val i + ((d+1 : ℕ) : ℤ)*eta.val i
      push_cast
      ring
    rw [pow_succ,← mul_assoc,← he]
    exact hasLeadingWeight_mul_operator v hC _ _ eta ih

private def partialWeight (S : Finset (Fin n)) (exps : Fin n → ℕ) (central : ℤ) :
    AscendingWeight (n+1) :=
  ⟨fun i => central + ∑ j ∈ S, if j.val < i.val then (exps j : ℤ) else 0,
    fun i k hik => by
      apply add_le_add (le_refl central)
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : j.val < i.val
      · have hk : j.val < k.val := hi.trans_le hik
        simp [hi,hk]
      · by_cases hk : j.val < k.val <;> simp [hi,hk]⟩

private theorem partialWeight_empty (exps : Fin n → ℕ) (central : ℤ) :
    partialWeight ∅ exps central = constantCartanWeight (n+1) central := by
  apply Subtype.ext
  funext i
  simp [partialWeight,constantCartanWeight]

private theorem partialWeight_insert (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (exps : Fin n → ℕ) (central : ℤ) :
    partialWeight (insert i S) exps central =
      addWeight (partialWeight S exps central) (multipleWeight (exps i) (jumpCartanWeight i)) := by
  apply Subtype.ext
  funext j
  change central + (∑ l ∈ insert i S, if l.val < j.val then (exps l : ℤ) else 0) =
    central + (∑ l ∈ S, if l.val < j.val then (exps l : ℤ) else 0) +
      (exps i : ℤ) * (if i.val < j.val then 1 else 0)
  rw [Finset.sum_insert hi]
  by_cases hj : i.val < j.val
  · simp only [hj,ite_true,mul_one]
    ac_rfl
  · simp [hj]

def minusculeMonomial (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (exps : Fin n → ℕ) (central : ℤ) : LocalHecke (n+1) v :=
  cartanOperator v (constantCartanWeight (n+1) central) *
    ∏ j, cartanOperator v (jumpCartanWeight j) ^ exps j

theorem minusculeMonomial_hasLeadingWeight (v : FinPlace K) [hc : Fact (HasUniformizerCartan (n+1) v)]
    (exps : Fin n → ℕ) (central : ℤ) :
    HasLeadingWeight v hc.out (minusculeMonomial v exps central) (weightOfExponents exps central) := by
  let a := cartanOperator v (constantCartanWeight (n+1) central)
  let b (i : Fin n) := cartanOperator v (jumpCartanWeight i) ^ exps i
  have hPart (s : Finset (Fin n)) :
      HasLeadingWeight v hc.out (a * (∏ j ∈ s, b j)) (partialWeight s exps central) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,mul_one,partialWeight_empty]
      exact cartanOperator_hasLeadingWeight v hc.out _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,partialWeight_insert s hi]
      have he : a * (b i * (∏ j ∈ s, b j)) = (a * (∏ j ∈ s, b j)) * b i := by ac_rfl
      rw [he]
      exact hasLeadingWeight_mul_pow v hc.out _ _ _ ih (exps i)
  exact hPart Finset.univ

def minusculeMonomialHom (n : ℕ) (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)] :
    Multiplicative ((Fin n → ℕ) × ℤ) →* LocalHecke (n+1) v where
  toFun a := minusculeMonomial v a.toAdd.1 a.toAdd.2
  map_one' := by simp [minusculeMonomial,cartanOperator_constant_zero]
  map_mul' a b := by
    change minusculeMonomial v (a.toAdd.1+b.toAdd.1) (a.toAdd.2+b.toAdd.2) =
      minusculeMonomial v a.toAdd.1 a.toAdd.2 * minusculeMonomial v b.toAdd.1 b.toAdd.2
    simp only [minusculeMonomial, ← cartanOperator_constant_add,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
    ac_rfl

theorem minusculeMonomial_zeroNoncentral (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (m : ℤ) :
    minusculeMonomial v (0 : Fin n → ℕ) m = cartanOperator v (constantCartanWeight (n+1) m) := by
  simp [minusculeMonomial]

theorem minusculeMonomial_singleNoncentral (v : FinPlace K) [Fact (HasUniformizerCartan (n+1) v)]
    (i : Fin n) :
    minusculeMonomial v (Pi.single i 1) 0 = cartanOperator v (jumpCartanWeight i) := by
  unfold minusculeMonomial
  rw [cartanOperator_constant_zero,one_mul,Finset.prod_eq_single i]
  · simp
  · intro j _ h; rw [Pi.single_eq_of_ne h,pow_zero]
  · simp


end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
