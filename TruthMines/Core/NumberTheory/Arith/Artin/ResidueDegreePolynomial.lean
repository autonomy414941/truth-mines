module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ByContra

/-! # Recovering a residue-degree multiset from its Euler denominator -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open Polynomial Multiset
open scoped Classical

variable {F : Type*} [Field F] [CharZero F]

/-- The denominator of a local permutation Euler factor written as the
product of the denominator contributed by each positive residue degree. -/
def residueDegreePolynomial (m : Multiset ℕ) : F[X] :=
  (m.map fun n => 1-X^n).prod

private theorem residueDegreePolynomial_const (m : Multiset ℕ)
    (hm : ∀ n ∈ m, 0<n) :
    (residueDegreePolynomial (F := F) m).coeff 0 = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [residueDegreePolynomial]
  | cons n m ih =>
    have hn := hm n (mem_cons_self n m)
    have hm' (x : ℕ) (hx : x ∈ m) := hm x (mem_cons_of_mem hx)
    unfold residueDegreePolynomial
    rw [Multiset.map_cons,Multiset.prod_cons,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul',
      if_neg (by omega),sub_zero]
    exact ih hm'

private theorem residueDegreePolynomial_coeff_min (m : Multiset ℕ) {d : ℕ}
    (hd : 0<d) (hm : ∀ n ∈ m, d≤n) :
    (residueDegreePolynomial (F := F) m).coeff d = -(m.count d : F) := by
  induction m using Multiset.induction_on with
  | empty => simp [residueDegreePolynomial,coeff_one,hd.ne']
  | cons n m ih =>
    have hn := hm n (mem_cons_self n m)
    have hm' (x : ℕ) (hx : x ∈ m) := hm x (mem_cons_of_mem hx)
    have hpos (x : ℕ) (hx : x ∈ m) := lt_of_lt_of_le hd (hm' x hx)
    unfold residueDegreePolynomial
    rw [Multiset.map_cons,Multiset.prod_cons,sub_mul,one_mul,coeff_sub,coeff_X_pow_mul']
    change (residueDegreePolynomial (F := F) m).coeff d -
      (if n ≤ d then (residueDegreePolynomial (F := F) m).coeff (d-n) else 0) = _
    rw [ih hm']
    by_cases h : d=n
    · subst n
      simp [residueDegreePolynomial_const m hpos]
      ring
    · have hn' : ¬ n ≤ d := by omega
      simp [hn',Multiset.count_cons,h,Ne.symm h]

private theorem one_sub_X_pow_ne_zero (n : ℕ) (hn : 0<n) :
    (1-X^n : F[X]) ≠ 0 := by
  intro h
  have hh := congrArg (fun P : F[X] => P.coeff n) h
  simpa [coeff_sub,coeff_one,coeff_X_pow,hn.ne'] using hh

/-- Over a characteristic-zero field the local denominator recovers the
full multiset of positive residue degrees. This lets a permutation
character relation be reused for any good local factor depending only
on the residue degree, not merely for zeta factors themselves. -/
theorem residueDegreePolynomial_injective_positive
    (m n : Multiset ℕ) (hm : ∀ x ∈ m, 0<x) (hn : ∀ x ∈ n, 0<x)
    (h : residueDegreePolynomial (F := F) m = residueDegreePolynomial n) :
    m=n := by
  induction m using Multiset.strongInductionOn generalizing n with
  | ih m ih =>
    by_cases hcommon : ∃ a, a ∈ m ∧ a ∈ n
    · obtain ⟨a,ham,han⟩ := hcommon
      have hcancel : residueDegreePolynomial (F := F) (m.erase a) =
          residueDegreePolynomial (n.erase a) := by
        have h' : (1-X^a) * residueDegreePolynomial (F := F) (m.erase a) =
            (1-X^a) * residueDegreePolynomial (n.erase a) := by
          calc
            _ = residueDegreePolynomial m := by
              rw [← Multiset.cons_erase ham]
              simp [residueDegreePolynomial]
            _ = residueDegreePolynomial n := h
            _ = _ := by
              rw [← Multiset.cons_erase han]
              simp [residueDegreePolynomial]
        exact mul_left_cancel₀ (one_sub_X_pow_ne_zero a (hm a ham)) h'
      have he := ih (m.erase a) (Multiset.erase_lt.mpr ham) (n.erase a)
        (fun x hx => hm x (Multiset.mem_of_mem_erase hx))
        (fun x hx => hn x (Multiset.mem_of_mem_erase hx)) hcancel
      rw [← Multiset.cons_erase ham, ← Multiset.cons_erase han, he]
    · by_contra hne
      have hex : ∃ a : ℕ, a ∈ m ∨ a ∈ n := by
        by_contra! hh
        apply hne
        have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => (hh x).1 hx)
        have hn0 : n = 0 := Multiset.eq_zero_of_forall_notMem (fun x hx => (hh x).2 hx)
        rw [hm0,hn0]
      let d := Nat.find hex
      have hdmem : d ∈ m ∨ d ∈ n := Nat.find_spec hex
      have hdpos : 0<d := hdmem.elim (hm d) (hn d)
      have hdm (a : ℕ) (ha : a ∈ m) : d≤a := Nat.find_min' hex (Or.inl ha)
      have hdn (a : ℕ) (ha : a ∈ n) : d≤a := Nat.find_min' hex (Or.inr ha)
      have hh := congrArg (fun P : F[X] => P.coeff d) h
      rw [residueDegreePolynomial_coeff_min m hdpos hdm,
        residueDegreePolynomial_coeff_min n hdpos hdn] at hh
      have hc : m.count d = n.count d := by exact_mod_cast neg_inj.mp hh
      rcases hdmem with hdmem | hdmem
      · exact hcommon ⟨d,hdmem,Multiset.count_ne_zero.mp (by rw [← hc]; exact Multiset.count_ne_zero.mpr hdmem)⟩
      · exact hcommon ⟨d,Multiset.count_ne_zero.mp (by rw [hc]; exact Multiset.count_ne_zero.mpr hdmem),hdmem⟩

end TruthMines.Core.NumberTheory.Arith
