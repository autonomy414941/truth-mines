/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.CartanBasis
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.TriangularFamily

/-!
# Leading labels of products of genuine double-coset generators
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem weightDegree_add (ell eta : AscendingWeight n) :
    weightDegree (addWeight ell eta) = weightDegree ell + weightDegree eta := by
  simp [weightDegree,addWeight,Finset.sum_add_distrib]

theorem cartanPrefix_add (ell eta : AscendingWeight n) (k : Fin (n+1)) :
    cartanPrefix (addWeight ell eta) k = cartanPrefix ell k + cartanPrefix eta k := by
  simp [cartanPrefix,prefixSum,addWeight,Finset.sum_add_distrib]

def HasLeadingWeight (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (t : LocalHecke n v) (ell : AscendingWeight n) : Prop :=
  cartanCoefficients v hC t ell ≠ 0 ∧
    ∀ nu, cartanCoefficients v hC t nu ≠ 0 →
      weightDegree nu = weightDegree ell ∧ ∀ k, cartanPrefix ell k ≤ cartanPrefix nu k

theorem cartanOperator_hasLeadingWeight (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (ell : AscendingWeight n) : HasLeadingWeight v hC (cartanOperator v ell) ell := by
  classical
  unfold HasLeadingWeight
  rw [cartanCoefficients_operator]
  refine ⟨by simp,fun nu h => ?_⟩
  have e : ell = nu := by
    by_contra hne
    exact h (Finsupp.single_eq_of_ne (fun hEq => hne hEq.symm))
  subst nu
  exact ⟨rfl,fun _ => le_rfl⟩

private theorem cartanExpansion (v : FinPlace K) (hC : HasUniformizerCartan n v) (t : LocalHecke n v) :
    (∑ i ∈ (cartanCoefficients v hC t).support, cartanCoefficients v hC t i • cartanOperator v i) = t := by
  classical
  apply (cartanCoefficients v hC).injective
  rw [map_sum]
  calc
    _ = ∑ i ∈ (cartanCoefficients v hC t).support, Finsupp.single i (cartanCoefficients v hC t i) :=
      Finset.sum_congr rfl (fun i _ => by simp [map_smul,cartanCoefficients_operator,Finsupp.smul_single])
    _ = _ := Finsupp.sum_single _

private theorem cartanCoefficients_mul_operator (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (t : LocalHecke n v) (eta nu : AscendingWeight n) :
    cartanCoefficients v hC (t * cartanOperator v eta) nu =
      ∑ i ∈ (cartanCoefficients v hC t).support, cartanCoefficients v hC t i *
        cartanCoefficients v hC (cartanOperator v i * cartanOperator v eta) nu := by
  classical
  conv_lhs => rw [← cartanExpansion v hC t]
  rw [Finset.sum_mul,map_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_mul_assoc,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem hasLeadingWeight_mul_operator (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (t : LocalHecke n v) (ell eta : AscendingWeight n) (ht : HasLeadingWeight v hC t ell) :
    HasLeadingWeight v hC (t * cartanOperator v eta) (addWeight ell eta) := by
  classical
  constructor
  · rw [cartanCoefficients_mul_operator]
    have hEq :
        (∑ i ∈ (cartanCoefficients v hC t).support, cartanCoefficients v hC t i *
          cartanCoefficients v hC (cartanOperator v i * cartanOperator v eta) (addWeight ell eta)) =
        cartanCoefficients v hC t ell *
          cartanCoefficients v hC (cartanOperator v ell * cartanOperator v eta) (addWeight ell eta) := by
      apply Finset.sum_eq_single ell
      · intro i hi hne
        have he : cartanCoefficients v hC
            (cartanOperator v i * cartanOperator v eta) (addWeight ell eta) = 0 := by
          by_contra hp
          have hiAll := ht.2 i (Finsupp.mem_support_iff.mp hi)
          have hpAll := (cartanCoefficients_product_bound v hC i eta (addWeight ell eta) hp).2
          apply hne
          apply Subtype.ext
          apply eq_of_all_prefixSums_eq
          intro k hk
          let j : Fin (n+1) := ⟨k,Nat.lt_succ_of_le hk⟩
          have hj := hpAll j
          rw [cartanPrefix_add] at hj
          have hie : cartanPrefix i j = cartanPrefix ell j :=
            le_antisymm ((add_le_add_iff_right (cartanPrefix eta j)).mp hj) (hiAll.2 j)
          exact hie
        rw [he,mul_zero]
      · intro hn
        exact (hn (Finsupp.mem_support_iff.mpr ht.1)).elim
    rw [hEq]
    exact mul_ne_zero ht.1 (cartanCoefficients_product_highest v hC ell eta)
  · intro nu hn
    rw [cartanCoefficients_mul_operator] at hn
    have hTerm : ∃ i ∈ (cartanCoefficients v hC t).support,
        cartanCoefficients v hC t i *
          cartanCoefficients v hC (cartanOperator v i * cartanOperator v eta) nu ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (Finset.sum_eq_zero h)
    obtain ⟨i,hi,hz⟩ := hTerm
    have hit := ht.2 i (Finsupp.mem_support_iff.mp hi)
    have hik : cartanCoefficients v hC (cartanOperator v i * cartanOperator v eta) nu ≠ 0 := by
      by_contra he
      exact hz (by simp [he])
    have hProd := cartanCoefficients_product_bound v hC i eta nu hik
    constructor
    · rw [weightDegree_add,hProd.1,hit.1]
    · intro k
      rw [cartanPrefix_add]
      exact (add_le_add (hit.2 k) (le_refl (cartanPrefix eta k))).trans (hProd.2 k)

/-- Coefficients outside the leading label are strictly lower in the
well-founded dominance height, for the actual convolution basis. -/
theorem hasLeadingWeight_height (v : FinPlace K) (hC : HasUniformizerCartan n v)
    (t : LocalHecke n v) (ell nu : AscendingWeight n) (h : HasLeadingWeight v hC t ell)
    (hne : nu ≠ ell) (hcoeff : cartanCoefficients v hC t nu ≠ 0) :
    dominanceHeight nu < dominanceHeight ell :=
  dominanceHeight_lt ell nu (h.2 nu hcoeff).1 (h.2 nu hcoeff).2 hne

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
