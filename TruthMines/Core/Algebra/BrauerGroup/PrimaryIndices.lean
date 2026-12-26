/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.IndexProduct
public import TruthMines.Core.Algebra.BrauerGroup.SylowSplitting
public import TruthMines.Core.GroupTheory.CyclicPrimaryParts
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Primary indices of actual Brauer classes

The primary parts of a Brauer class have prime-power index. Their
indices multiply to the original index, and each is exactly its
corresponding prime-power factor. This uses the native cyclic
subgroup decomposition, period-index prime support, splitting
fields and tensor-product index divisibility.
-/

@[expose] public noncomputable section

open TruthMines.Core.GroupTheory

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable {K : Type u} [Field K] (x : _root_.BrauerGroup.{u,u} K)

local notation "P" => Nat.primeFactors (orderOf x)

/-- The primary part is an actual integral power of the native
Brauer class, canonically specified by the cyclic CRT map. -/
def brauerPrimaryPart (p : P) : _root_.BrauerGroup.{u,u} K :=
  cyclicPrimaryPart x (brauerGroup_isOfFinOrder x).orderOf_pos.ne' p

theorem brauerPrimaryPart_orderOf (p : P) :
    orderOf (brauerPrimaryPart x p) = (p:ℕ)^(orderOf x).factorization p :=
  cyclicPrimaryPart_orderOf x _ p

theorem brauerPrimaryPart_prod : ∏ p : P, brauerPrimaryPart x p = x :=
  cyclicPrimaryPart_prod x _

theorem brauerPrimaryPart_index_dvd (p : P) :
    brauerIndex (brauerPrimaryPart x p) ∣ brauerIndex x := by
  obtain ⟨i,hi⟩ := cyclicPrimaryPart_mem x (brauerGroup_isOfFinOrder x).orderOf_pos.ne' p
  change x^i = brauerPrimaryPart x p at hi
  rw [← hi]
  exact brauerIndex_zpow_dvd x i

/-- The index and the period have the same actual finite set of
prime divisors, allowing the primary family to be indexed by either. -/
theorem brauerIndex_primeFactors_eq :
    (brauerIndex x).primeFactors = (orderOf x).primeFactors := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
  exact and_congr_right (fun hp => and_congr (brauerIndex_prime_dvd_iff x hp)
    (iff_of_true (brauerIndex_pos x).ne' (brauerGroup_isOfFinOrder x).orderOf_pos.ne'))

/-- A primary Brauer class has prime-power index, using the actual
period-index prime support theorem. -/
theorem brauerPrimaryPart_index_pow (p : P) :
    brauerIndex (brauerPrimaryPart x p) =
      (p:ℕ)^(brauerIndex (brauerPrimaryPart x p)).factorization p := by
  let y := brauerPrimaryPart x p
  let n := brauerIndex y
  have hp : (p:ℕ).Prime := Nat.prime_of_mem_primeFactors p.prop
  change n = (p:ℕ)^n.factorization p
  apply Nat.eq_pow_of_factorization_eq_single (brauerIndex_pos y).ne'
  ext q
  by_cases hq : q = (p:ℕ)
  · subst q
    simp [n]
  · rw [Finsupp.single_eq_of_ne hq]
    by_contra hne
    have hmem : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      exact hne
    have hprime := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    have hperiod := (brauerIndex_prime_dvd_iff y hprime).1 hdvd
    change q ∣ orderOf (brauerPrimaryPart x p) at hperiod
    rw [brauerPrimaryPart_orderOf] at hperiod
    exact hq ((Nat.prime_dvd_prime_iff_eq hprime hp).1 (hprime.dvd_of_dvd_pow hperiod))

/-- The index equals the product of the indices of its primary
parts: each divides the original index, they are pairwise coprime,
and tensor-product index divisibility supplies the reverse. -/
theorem brauerIndex_primary_prod :
    brauerIndex x = ∏ p : P, brauerIndex (brauerPrimaryPart x p) := by
  classical
  let a (p : P) := brauerIndex (brauerPrimaryPart x p)
  have hpair : Pairwise (fun p q => Nat.Coprime (a p) (a q)) := by
    intro p q hne
    dsimp only [a]
    rw [brauerPrimaryPart_index_pow x p,brauerPrimaryPart_index_pow x q]
    have hp := Nat.prime_of_mem_primeFactors p.prop
    have hq := Nat.prime_of_mem_primeFactors q.prop
    have h : Nat.Coprime (p:ℕ) (q:ℕ) :=
      hp.coprime_iff_not_dvd.2 (fun h => hne (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)))
    exact h.pow _ _
  have hprodDvd : (∏ p : P, a p) ∣ brauerIndex x := by
    have hZ : (∏ p : P, (a p:ℤ)) ∣ (brauerIndex x:ℤ) :=
      Fintype.prod_dvd_of_coprime (fun _ _ hne => (hpair hne).cast (R:=ℤ))
        (fun p => Int.natCast_dvd_natCast.mpr (brauerPrimaryPart_index_dvd x p))
    exact_mod_cast hZ
  have hxDvd := brauerIndex_prod_dvd Finset.univ (brauerPrimaryPart x)
  rw [brauerPrimaryPart_prod] at hxDvd
  exact Nat.dvd_antisymm hxDvd hprodDvd

/-- Each actual primary factor has the corresponding exact
prime-power degree of the original division representative. -/
theorem brauerPrimaryPart_index (p : P) :
    brauerIndex (brauerPrimaryPart x p) = (p:ℕ)^(brauerIndex x).factorization p := by
  classical
  have hfac := congrArg (fun n : ℕ => n.factorization p) (brauerIndex_primary_prod x)
  change (brauerIndex x).factorization p =
    (∏ q : P,brauerIndex (brauerPrimaryPart x q)).factorization p at hfac
  rw [Nat.factorization_prod_apply (fun q _ => (brauerIndex_pos _).ne')] at hfac
  have hsum : (∑ q : P, (brauerIndex (brauerPrimaryPart x q)).factorization p) =
      (brauerIndex (brauerPrimaryPart x p)).factorization p := by
    apply Finset.sum_eq_single p
    · intro q _ hne
      rw [brauerPrimaryPart_index_pow x q,(Nat.prime_of_mem_primeFactors q.prop).factorization_pow]
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  rw [hsum] at hfac
  conv_lhs => rw [brauerPrimaryPart_index_pow x p]
  rw [hfac]

end TruthMines.Core.Algebra.BrauerGroup
