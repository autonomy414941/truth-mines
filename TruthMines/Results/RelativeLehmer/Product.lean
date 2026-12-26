module

public import TruthMines.Core.NumberTheory.TotallyPadic.Local

/-!
# Row amplification along a totally p-adic orbit

Combining the local Frobenius gain with chordal amplification yields a
factor `(1/p)^(j+1)` on every row product over the conjugates of `x`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Finset
open scoped Classical
attribute [local instance] primes_fact

variable {q : Nat.Primes} {x y : A}

private lemma first (σ : A →+* PadicAlgCl q.val) (x : A) (r : ℕ) :
    ∏ z ∈ conjugates q x, chord (σ x ^ (q.val^r)) (σ z) ≤ 1/(q.val:ℝ) := by
  have h := local_gain_iterate r q σ x
  rw [map_prod,norm_prod] at h
  simp only [map_sub,map_pow] at h
  simp only [chord,prod_div_distrib,prod_mul_distrib,prod_const,card_conjugates]
  have hmax : max 1 ‖σ x ^ (q.val^r)‖ = max 1 ‖σ x‖ ^ (q.val^r) := by
    rw [norm_pow]
    rcases le_total ‖σ x‖ 1 with h|h
    · rw [max_eq_left h,max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
    · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]
  rw [hmax, pow_right_comm (max 1 ‖σ x‖),div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem row_product (σ : A →+* PadicAlgCl q.val) (hy : y ∈ conjugates q x)
    {i j : ℕ} (hij : j ≤ i) :
    ∏ z ∈ conjugates q x, chord (σ (y^(q.val^i))) (σ (z^(q.val^j))) ≤
      (1/(q.val:ℝ))^(j+1) := by
  have hs : conjugates q x = conjugates q y := by
    have he := mem_conjugates.mp hy
    rw [isConjRoot_def] at he
    rw [conjugates, conjugates, orbit, orbit, he]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [hs,add_comm j,pow_add]
  simp only [map_pow,pow_mul]
  exact amplify _ _ σ (first σ y r) j

end TruthMines.Results.RelativeLehmer
