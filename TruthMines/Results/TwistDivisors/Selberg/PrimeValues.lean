module

public import TruthMines.Results.TwistDivisors.Selberg.Linear

/-! # Realizing arbitrary bounded prime data by completely multiplicative sequences -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

def generated (a : ℕ → ℂ) : Coeff :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => a p ^ k, by simp⟩

lemma at_prime (a : ℕ → ℂ) (p : Nat.Primes) : generated a p = a p := by
  change (if p.val = 0 then _ else _) = _
  rw [ite_eq_right p.2.ne_zero,p.2.factorization,Finsupp.prod_single_index (by simp),pow_one]

lemma generated_linear (a : ℕ → ℂ) (h : ∀ n, ‖a n‖ ≤ 1) : Linear (generated a) where
  one := by simp [generated]
  mul m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [generated,ArithmeticFunction.coe_mk,ite_eq_right hm,ite_eq_right hn,
      ite_eq_right (mul_ne_zero hm hn),Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  bound n := by
    by_cases hn : n = 0
    · simp [hn]
    simp only [generated,ArithmeticFunction.coe_mk,ite_eq_right hn,Finsupp.prod,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun p _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h p)

lemma from_primes (a : Nat.Primes → ℂ) (h : ∀ p, ‖a p‖ ≤ 1) :
    ∃ f : Coeff, Linear f ∧ ∀ p : Nat.Primes, f p = a p := by
  let b (n : ℕ) := if hp : n.Prime then a ⟨n,hp⟩ else 0
  have hb (n : ℕ) : ‖b n‖ ≤ 1 := by unfold b;split;exact h _;simp
  refine ⟨_,generated_linear b hb,fun p => ?_⟩
  rw [at_prime]
  exact dite_eq_left p.2

end TruthMines.Results.TwistDivisors.Selberg
