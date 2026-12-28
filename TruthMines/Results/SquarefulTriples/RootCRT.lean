module

public import TruthMines.Results.SquarefulTriples.RootProduct

/-!
# Splitting the congruence counts over prime powers
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples

theorem rootCount_mul {a b : ℕ} (h : a.Coprime b) (n : ℤ) :
    rootCount (a*b) n = rootCount a n * rootCount b n := by
  let e := ZMod.chineseRemainder h
  unfold rootCount
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x^2 = (n : ZMod (a*b)) ↔ ((e x).1^2 = _ ∧ (e x).2^2 = _)
  rw [← e.injective.eq_iff,map_pow,map_intCast,Prod.ext_iff]
  rfl

lemma rootCount_one (n : ℤ) : rootCount 1 n = 1 := by
  let _ : Unique (SquareRoots 1 n) :=
    ⟨⟨⟨0,Subsingleton.elim _ _⟩⟩,fun _ => Subsingleton.elim _ _⟩
  exact Nat.card_unique

lemma rootCount_prod {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) (n : ℤ) :
    rootCount ((∏ p ∈ S, p)^3) n = ∏ p ∈ S, rootCount (p^3) n := by
  induction S using Finset.induction_on with
  | empty => simp [rootCount_one]
  | @insert p S hp ih =>
    have ht (q) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    have hpr := h p (mem_insert_self _ _)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpr (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,prod_insert hp,mul_pow,rootCount_mul (hc.pow 3 3),ih ht]

theorem rootCount_squarefree {m : ℕ} (h : Squarefree m) (n : ℤ) :
    rootCount (m^3) n = ∏ p ∈ m.primeFactors, rootCount (p^3) n := by
  rw [← rootCount_prod (fun _ hp => (Nat.mem_primeFactors.mp hp).1),Nat.prod_primeFactors_of_squarefree h]

end SquarefulTriples
