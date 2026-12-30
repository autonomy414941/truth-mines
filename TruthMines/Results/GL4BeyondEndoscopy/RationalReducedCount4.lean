-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRationalShell4
public import TruthMines.Results.GL4BeyondEndoscopy.RationalMonogenicGlobalCount4
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalIndexDefinitions
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Comparison of ordinary integer and ideal-indexed reduced counts -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "A" => 𝓞 ℚ

theorem rationalIndexIdeal4_mul (m n : ℕ) :
    rationalIndexIdeal4 (m*n)=rationalIndexIdeal4 m*rationalIndexIdeal4 n := by
  apply rationalIdeal4_absNorm_injective
  rw [map_mul,rationalIndexIdeal4_absNorm,rationalIndexIdeal4_absNorm,rationalIndexIdeal4_absNorm]

theorem rationalIndexIdeal4_dvd (m n : ℕ) :
    rationalIndexIdeal4 m ∣ rationalIndexIdeal4 n ↔ m∣n := by
  constructor
  · rintro ⟨I,hI⟩
    refine ⟨I.absNorm,?_⟩
    exact (rationalIndexIdeal4_absNorm n).symm.trans
      ((congrArg Ideal.absNorm hI).trans (by rw [map_mul,rationalIndexIdeal4_absNorm]))
  · rintro ⟨k,rfl⟩
    exact ⟨rationalIndexIdeal4 k,rationalIndexIdeal4_mul m k⟩

theorem rationalFinPlaceAbsNorm4 (v : FinPlace ℚ) :
    v.asIdeal.absNorm=v.resPrime.val :=
  v.absNorm_of_rank_one (by simp)

theorem rationalIndexIdeal4_prime (v : FinPlace ℚ) :
    rationalIndexIdeal4 v.resPrime.val=v.asIdeal := by
  rw [←rationalFinPlaceAbsNorm4 v,rationalIdeal4_eq_span_absNorm]

theorem rationalPrimeIdeal_dvd4 (v : FinPlace ℚ) (m : ℕ) :
    v.asIdeal ∣ rationalIndexIdeal4 m ↔ v.resPrime.val∣m := by
  rw [←rationalIndexIdeal4_prime v,rationalIndexIdeal4_dvd]

theorem rationalPrimeIdeal_square_dvd4 (v : FinPlace ℚ) (m : ℕ) :
    v.asIdeal^2 ∣ rationalIndexIdeal4 m ↔ v.resPrime.val*v.resPrime.val∣m := by
  rw [pow_two,←rationalIndexIdeal4_prime v,←rationalIndexIdeal4_mul,rationalIndexIdeal4_dvd]

theorem rationalIndexIdeal4_squarefree (m : ℕ) :
    Squarefree m ↔ ¬∃ v : FinPlace ℚ, v.asIdeal^2∣rationalIndexIdeal4 m := by
  constructor
  · intro h ⟨v,hv⟩
    exact Nat.squarefree_iff_prime_squarefree.mp h _ v.resPrime.property
      ((rationalPrimeIdeal_square_dvd4 v m).mp hv)
  · intro h
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd=>h ⟨ratPlaceOfPrime p hp,?_⟩
    apply (rationalPrimeIdeal_square_dvd4 _ m).mpr
    rwa [ratPlaceOfPrime_resPrime4]

/-- The count of distinct actual rational ideal primes is the count of
ordinary integer prime factors, with no change of the prime labels. -/
def rationalPrimeFactorsEquiv4 (m : ℕ) (hm : 0<m) :
    {v : FinPlace ℚ // v.asIdeal ∣ rationalIndexIdeal4 m} ≃ {p : ℕ // p∈m.primeFactors} where
  toFun v := ⟨v.val.resPrime.val,Nat.mem_primeFactors.mpr
    ⟨v.val.resPrime.property,(rationalPrimeIdeal_dvd4 _ _).mp v.property,hm.ne'⟩⟩
  invFun p := ⟨ratPlaceOfPrime p.val (Nat.mem_primeFactors.mp p.property).1,
    (rationalPrimeIdeal_dvd4 _ _).mpr (by rw [ratPlaceOfPrime_resPrime4]; exact (Nat.mem_primeFactors.mp p.property).2.1)⟩
  left_inv v := Subtype.ext (ratFinPlaceEquiv.symm_apply_apply v.val)
  right_inv p := Subtype.ext (ratPlaceOfPrime_resPrime4 p.val (Nat.mem_primeFactors.mp p.property).1)

theorem rationalIdealMoebius4 (m : ℕ) (hm : 0<m) :
    UniqueFactorizationMonoid.moebius (rationalIndexIdeal4 m)=ArithmeticFunction.moebius m := by
  rw [idealMoebius_eq_finplace,ite_eq_right (rationalIndexIdeal4_ne_bot hm)]
  by_cases hs : Squarefree m
  · rw [ite_eq_right ((rationalIndexIdeal4_squarefree m).mp hs),
      ArithmeticFunction.moebius_apply_of_squarefree hs]
    congr 1
    rw [Nat.card_congr (rationalPrimeFactorsEquiv4 m hm),Nat.card_eq_fintype_card,Fintype.card_coe,
      ArithmeticFunction.cardFactors_apply,←List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
    rfl
  · have hex : ∃ v : FinPlace ℚ, v.asIdeal^2 ∣ rationalIndexIdeal4 m := by
      by_contra! hn
      exact hs ((rationalIndexIdeal4_squarefree m).mpr (by simpa only [not_exists] using hn))
    rw [ite_eq_left hex,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

/-- Actual ordered pairs of nonzero rational ideals with product (m)
are the finite integer divisor antidiagonal. -/
def rationalFactorPairsEquiv4 (m : ℕ) (hm : 0<m) :
    {x : Ideal A × Ideal A // x.1≠⊥ ∧ x.2≠⊥ ∧ x.1*x.2=rationalIndexIdeal4 m} ≃
      {x : ℕ×ℕ // x∈m.divisorsAntidiagonal} where
  toFun x := ⟨(x.val.1.absNorm,x.val.2.absNorm),Nat.mem_divisorsAntidiagonal.mpr
    ⟨by rw [←map_mul,x.property.2.2,rationalIndexIdeal4_absNorm],hm.ne'⟩⟩
  invFun x := ⟨(rationalIndexIdeal4 x.val.1,rationalIndexIdeal4 x.val.2),
    rationalIndexIdeal4_ne_bot (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.property)),
    rationalIndexIdeal4_ne_bot (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal x.property)),
    by rw [←rationalIndexIdeal4_mul,(Nat.mem_divisorsAntidiagonal.mp x.property).1]⟩
  left_inv x := Subtype.ext (Prod.ext (rationalIdeal4_eq_span_absNorm _) (rationalIdeal4_eq_span_absNorm _))
  right_inv x := Subtype.ext (Prod.ext (rationalIndexIdeal4_absNorm _) (rationalIndexIdeal4_absNorm _))

/-- The frozen reduced coefficient is exactly the existing global
all-rank coefficient, including singular and reducible quartics. -/
theorem quarticReducedCoeffZ_eq_globalReduced4 (a : Fin 3→ℤ) (c : ℤ)
    (m : ℕ) (hm : 0<m) :
    quarticReducedCoeffZ a c m=globalReducedIdealCoeff ℚ 4
      (fun i => (a i:A)) (c:A) (rationalIndexIdeal4 m) := by
  rw [globalReducedIdealCoeff,←(rationalFactorPairsEquiv4 m hm).symm.tsum_eq]
  have h (x : {x : ℕ×ℕ // x∈m.divisorsAntidiagonal}) :
      UniqueFactorizationMonoid.moebius ((rationalFactorPairsEquiv4 m hm).symm x).val.1 *
        (globalIdealCount ℚ 4 (fun i =>(a i:A)) (c:A) ((rationalFactorPairsEquiv4 m hm).symm x).val.2 : ℤ)
      = ArithmeticFunction.moebius x.val.1 * (quarticIdealCountZ a c x.val.2:ℤ) := by
    change UniqueFactorizationMonoid.moebius (rationalIndexIdeal4 x.val.1)*
      (globalIdealCount ℚ 4 (fun i => (a i:A)) (c:A) (rationalIndexIdeal4 x.val.2):ℤ)=_
    rw [rationalIdealMoebius4 _ (Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal x.property)),
      ←quarticIdealCountZ_eq_globalIdealCount4 a c (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal x.property))]
  simp_rw [h]
  rw [tsum_fintype]
  unfold quarticReducedCoeffZ
  rw [←Nat.sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.moebius x * (quarticIdealCountZ a c y:ℤ))]
  simpa only [Finset.attach_eq_univ] using (Finset.sum_attach m.divisorsAntidiagonal (fun x : ℕ×ℕ => ArithmeticFunction.moebius x.1 * (quarticIdealCountZ a c x.2:ℤ))).symm

end TruthMines.Results.GL4BeyondEndoscopy
