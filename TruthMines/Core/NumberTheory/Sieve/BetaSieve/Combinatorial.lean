module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Combinatorial inclusion-exclusion with stopped prime prefixes

A decreasing-prime prefix is tested when its last (least) prime is
included. The signed error in the resulting truncated inclusion-exclusion
sum is the sum over the first failing prefixes, with the product over all
strictly smaller primes still present.

Reference: T. Tao, 254A Notes 4, Proposition 14, equations (17)–(18).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset
open scoped Classical

/-- The decreasing-prefix set ending at p. -/
def upperPrefix (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter (fun q => p ≤ q)

/-- No prefix fails, with A the already selected preceding primes. -/
def survives (bad : Finset ℕ → Prop) (A S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ¬ bad (A ∪ upperPrefix S p)

/-- The whole nonempty prefix fails, and every proper prefix passes. -/
def critical (bad : Finset ℕ → Prop) (A S : Finset ℕ) : Prop :=
  S.Nonempty ∧ bad (A ∪ S) ∧ ∀ p ∈ S, upperPrefix S p ≠ S → ¬ bad (A ∪ upperPrefix S p)

/-- Least selected prime, with zero at the empty prefix. -/
def leastPrime (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- The signed product of the prime coefficients. -/
def signedProduct (g : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, -g p

/-- Inclusion-exclusion truncated at the prescribed prefixes. -/
noncomputable def survivingSum (bad : Finset ℕ → Prop) (A P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, if survives bad A S then signedProduct g S else 0

/-- Exact signed error from first failing prefixes and all remaining smaller primes. -/
noncomputable def failureSum (bad : Finset ℕ → Prop) (A P : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, if critical bad A S then
    signedProduct g S * ∏ p ∈ P.filter (fun p => p < leastPrime S), (1-g p) else 0

private theorem upperPrefix_insert_top {S : Finset ℕ} {p : ℕ} (hlt : ∀ q ∈ S, q < p) :
    upperPrefix (insert p S) p = {p} := by
  ext q
  simp only [upperPrefix,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hq,hpq⟩
    rcases hq with h | h
    · exact h
    · exact False.elim ((not_lt.mpr hpq) (hlt q h))
  · rintro rfl
    exact ⟨Or.inl rfl,le_rfl⟩

private theorem upperPrefix_insert_of_le {S : Finset ℕ} {p q : ℕ} (h : q ≤ p) :
    upperPrefix (insert p S) q = insert p (upperPrefix S q) := by
  ext r
  simp only [upperPrefix,mem_filter,mem_insert]
  constructor
  · rintro ⟨hr,hqr⟩
    exact hr.elim Or.inl (fun hr=>Or.inr ⟨hr,hqr⟩)
  · rintro (rfl | ⟨hr,hqr⟩)
    · exact ⟨Or.inl rfl,h⟩
    · exact ⟨Or.inr hr,hqr⟩

private theorem survives_insert {bad : Finset ℕ → Prop} {A S : Finset ℕ} {p : ℕ}
    (hlt : ∀ q ∈ S, q < p) :
    survives bad A (insert p S) ↔ ¬ bad (insert p A) ∧ survives bad (insert p A) S := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [upperPrefix_insert_top hlt] using h p (mem_insert_self p S)
    · intro q hq
      simpa only [upperPrefix_insert_of_le (hlt q hq).le,union_insert,insert_union] using
        h q (mem_insert_of_mem hq)
  · rintro ⟨hp,hs⟩ q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa [upperPrefix_insert_top hlt] using hp
    · simpa only [upperPrefix_insert_of_le (hlt q hq).le,union_insert,insert_union] using hs q hq

private theorem critical_insert_empty (bad : Finset ℕ → Prop) (A : Finset ℕ) (p : ℕ) :
    critical bad A ({p} : Finset ℕ) ↔ bad (insert p A) := by
  simp [critical,upperPrefix]

private theorem critical_insert_nonempty {bad : Finset ℕ → Prop} {A S : Finset ℕ}
    {p : ℕ} (hne : S.Nonempty) (hlt : ∀ q ∈ S, q < p) :
    critical bad A (insert p S) ↔ ¬ bad (insert p A) ∧ critical bad (insert p A) S := by
  have hp : p ∉ S := fun h=>lt_irrefl _ (hlt p h)
  have hproper : upperPrefix (insert p S) p ≠ insert p S := by
    rw [upperPrefix_insert_top hlt]
    obtain ⟨q,hq⟩ := hne
    intro h
    have hq' : q ∈ insert p S := mem_insert_of_mem hq
    rw [← h,mem_singleton] at hq'
    exact (hlt q hq).ne hq'
  have hproper' (q:ℕ) (hq:q ∈ S) :
      upperPrefix (insert p S) q ≠ insert p S ↔ upperPrefix S q ≠ S := by
    rw [upperPrefix_insert_of_le (hlt q hq).le]
    have hp' : p ∉ upperPrefix S q := fun h=>hp (mem_filter.mp h).1
    constructor
    · intro h he
      exact h (congrArg (insert p) he)
    · intro h he
      have he' := congrArg (fun T:Finset ℕ=>T.erase p) he
      rw [erase_insert hp',erase_insert hp] at he'
      exact h he'
  constructor
  · rintro ⟨_,hb,h⟩
    refine ⟨?_,hne,?_,?_⟩
    · simpa [upperPrefix_insert_top hlt] using h p (mem_insert_self p S) hproper
    · simpa only [union_insert,insert_union] using hb
    · intro q hq hqp
      simpa only [upperPrefix_insert_of_le (hlt q hq).le,union_insert,insert_union] using
        h q (mem_insert_of_mem hq) ((hproper' q hq).mpr hqp)
  · rintro ⟨hb,hne',hbad,h⟩
    refine ⟨⟨p,mem_insert_self p S⟩,?_,?_⟩
    · simpa only [union_insert,insert_union] using hbad
    · intro q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa [upperPrefix_insert_top hlt] using hb
      · simpa only [upperPrefix_insert_of_le (hlt q hq).le,union_insert,insert_union] using
          h q hq ((hproper' q hq).mp hqp)

theorem leastPrime_mem {S : Finset ℕ} (h : S.Nonempty) : leastPrime S ∈ S := by
  rw [leastPrime,dite_eq_left h]
  exact min'_mem _ _

theorem leastPrime_le {S : Finset ℕ} {p : ℕ} (hp : p∈S) : leastPrime S ≤ p := by
  rw [leastPrime,dite_eq_left (show S.Nonempty from ⟨p,hp⟩)]
  exact min'_le S p hp

private theorem leastPrime_insert {S : Finset ℕ} {p : ℕ} (hne:S.Nonempty)
    (hlt : ∀ q ∈ S, q < p) : leastPrime (insert p S) = leastPrime S := by
  apply le_antisymm (leastPrime_le (mem_insert_of_mem (leastPrime_mem hne)))
  have hmin : leastPrime (insert p S) ∈ insert p S :=
    leastPrime_mem ⟨p,mem_insert_self p S⟩
  rcases mem_insert.mp hmin with h | h
  · rw [h]
    exact (hlt _ (leastPrime_mem hne)).le
  · exact leastPrime_le h

private theorem lower_filter_insert {P : Finset ℕ} {p t : ℕ} (ht : t≤p) :
    (insert p P).filter (fun q=>q < t) = P.filter (fun q=>q < t) := by
  ext q
  simp only [mem_filter,mem_insert]
  constructor
  · rintro ⟨rfl|h,hq⟩
    · exact False.elim ((not_lt.mpr ht) hq)
    · exact ⟨h,hq⟩
  · exact fun h=>⟨Or.inr h.1,h.2⟩

private theorem signedProduct_insert (g:ℕ→ℝ) {S:Finset ℕ} {p:ℕ} (hp:p∉S) :
    signedProduct g (insert p S) = (-g p)*signedProduct g S := by
  simp [signedProduct,prod_insert hp]

private theorem survivingSum_insert (bad:Finset ℕ→Prop) (A P:Finset ℕ) (g:ℕ→ℝ) (p:ℕ)
    (hlt : ∀ q ∈ P, q < p) :
    survivingSum bad A (insert p P) g =
      survivingSum bad A P g +
      if bad (insert p A) then 0 else (-g p)*survivingSum bad (insert p A) P g := by
  classical
  have hp : p ∉ P := fun h=>lt_irrefl _ (hlt p h)
  unfold survivingSum
  rw [sum_powerset_insert hp]
  congr 1
  by_cases hb : bad (insert p A)
  · simp only [hb,ite_true]
    refine sum_eq_zero fun S hS=>?_
    rw [survives_insert (fun q hq=>hlt q (mem_powerset.mp hS hq))]
    simp [hb]
  · simp only [hb,ite_false]
    rw [mul_sum]
    refine sum_congr rfl fun S hS=>?_
    rw [survives_insert (fun q hq=>hlt q (mem_powerset.mp hS hq))]
    have hpS : p∉S := fun h=>hp (mem_powerset.mp hS h)
    simp only [hb,not_false_eq_true,true_and,signedProduct_insert g hpS]
    split_ifs <;> simp

private theorem failureSum_insert (bad:Finset ℕ→Prop) (A P:Finset ℕ) (g:ℕ→ℝ) (p:ℕ)
    (hlt : ∀ q ∈ P, q < p) :
    failureSum bad A (insert p P) g =
      failureSum bad A P g +
      if bad (insert p A) then (-g p)*∏ q ∈ P, (1-g q)
      else (-g p)*failureSum bad (insert p A) P g := by
  classical
  have hp : p ∉ P := fun h=>lt_irrefl _ (hlt p h)
  unfold failureSum
  rw [sum_powerset_insert hp]
  have hfirst :
      (∑ S ∈ P.powerset, if critical bad A S then
        signedProduct g S * ∏ q ∈ (insert p P).filter (fun q=>q < leastPrime S), (1-g q)
        else 0) = ∑ S∈P.powerset, if critical bad A S then
        signedProduct g S * ∏ q ∈ P.filter (fun q=>q < leastPrime S), (1-g q) else 0 := by
    refine sum_congr rfl fun S hS=>?_
    split_ifs with hc
    · rw [lower_filter_insert (hlt _ (mem_powerset.mp hS (leastPrime_mem hc.1))).le]
    · rfl
  rw [hfirst]
  congr 1
  by_cases hb : bad (insert p A)
  · simp only [hb,ite_true]
    rw [sum_eq_single (∅ : Finset ℕ)]
    · have hf : (insert p P).filter (fun q=>q < leastPrime ({p}:Finset ℕ))=P := by
        have he : leastPrime ({p}:Finset ℕ)=p := by simp [leastPrime]
        rw [he,lower_filter_insert le_rfl,filter_eq_self.mpr hlt]
      rw [insert_empty_eq,critical_insert_empty,ite_eq_left hb,hf]
      simp [signedProduct]
    · intro S hS hne
      have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr hne
      rw [critical_insert_nonempty hSne (fun q hq=>hlt q (mem_powerset.mp hS hq))]
      simp [hb]
    · intro h
      exact False.elim (h (mem_powerset.mpr (empty_subset _)))
  · simp only [hb,ite_false]
    rw [mul_sum]
    refine sum_congr rfl fun S hS=>?_
    by_cases hSe : S=∅
    · subst S
      simp [critical,hb]
    · have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr hSe
      have hSlt : ∀ q ∈ S, q < p := fun q hq=>hlt q (mem_powerset.mp hS hq)
      have hpS : p∉S := fun h=>hp (mem_powerset.mp hS h)
      rw [critical_insert_nonempty hSne hSlt]
      simp only [hb,not_false_eq_true,true_and,leastPrime_insert hSne hSlt,
        lower_filter_insert (hSlt _ (leastPrime_mem hSne)).le,signedProduct_insert g hpS]
      split_ifs <;> ring

/-- Exact combinatorial stopped-prefix inclusion-exclusion, including the
signed first-failure correction (the depth-one case is the ordered
Buchstab identity, `Finset.prod_one_sub_ordered`). Specializing the prefix tests by parity
gives the two classical combinatorial sieves. -/
theorem truncated_prefix_sum_eq (bad:Finset ℕ→Prop) (g:ℕ→ℝ) (A P:Finset ℕ) :
    survivingSum bad A P g = (∏ p∈P, (1-g p))-failureSum bad A P g := by
  classical
  induction P using Finset.strongInductionOn generalizing A with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · let p := P.max' hP
      let R := P.erase p
      have hp : p∈P := max'_mem _ _
      have hpR : p∉R := notMem_erase _ _
      have hR : R ⊂ P := erase_ssubset hp
      have heq : insert p R=P := insert_erase hp
      have hlt (q:ℕ) (hq:q ∈ R) : q < p := by
        have h := mem_erase.mp hq
        exact lt_of_le_of_ne (le_max' _ _ h.2) h.1
      have h1 := ih R hR A
      have h2 := ih R hR (insert p A)
      rw [← heq,survivingSum_insert bad A R g p hlt,failureSum_insert bad A R g p hlt,
        prod_insert hpR,h1]
      by_cases hb : bad (insert p A)
      · simp only [hb,ite_true]
        ring
      · simp only [hb,ite_false,h2]
        ring
    · have h : P=∅ := not_nonempty_iff_eq_empty.mp hP
      subst P
      simp [survivingSum,failureSum,survives,critical,signedProduct]

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
