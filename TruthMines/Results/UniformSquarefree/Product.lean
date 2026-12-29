module

public import TruthMines.Results.UniformSquarefree.Compare

/-! # Only the distinct primes of the auxiliary integer cost a factor -/

@[expose] public section

open Filter Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma bad_product {D : ℕ} (hD : 0 < D) {B : ℝ} (hB : 1 ≤ B) (s : Finset Nat.Primes) :
    ∏ p ∈ s, (if p.val ∣ D then B else 1) ≤ B ^ #D.primeFactors := by
  rw [← prod_filter,prod_const]
  apply pow_le_pow_right₀ hB
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ he => Subtype.ext he)
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨p.property,(mem_filter.mp hp).2,hD.ne'⟩

lemma compare_product {d k D : ℕ} {f : ℤ[X]} {c : ℝ} (hf : Simple f)
    (hd : f.natDegree ≤ d) (hk : 2 ≤ k) (ha : Admissible f k)
    (hD : 0 < D) (ht : Thin f k D) (hc : HasProd (fun p : Nat.Primes => 1 - loss d p) c) :
    c ≤ (cost d k) ^ #(D * (cut d).factorial).primeFactors * density f k := by
  have hh := product_limit (frequencies hf hk)
  refine le_of_tendsto_of_tendsto hc (hh.const_mul _) (Eventually.of_forall fun s => ?_)
  have hp (p : Nat.Primes) : 0 ≤ 1 - frequency f k p.val := by
    obtain ⟨n,hn⟩ := ha p
    exact (factor_positive (p := p) hn).le
  refine (prod_le_prod₀ (s := s) (fun p _ => (sub_pos.mpr (loss_lt d p)).le)
    (fun p _ => compare hd hk ha ht p)).trans ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (bad_product (Nat.mul_pos hD (Nat.factorial_pos _)) (cost_ge d k) s)
    (prod_nonneg fun p _ => hp p)

end UniformSquarefree
