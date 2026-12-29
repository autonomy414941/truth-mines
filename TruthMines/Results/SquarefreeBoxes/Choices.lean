module

public import TruthMines.Results.SquarefreeBoxes.Roots

/-!
# Subpolynomial cost of the possible squarefree divisors

All choices of a divisor, weighted by a bounded cost per prime, can be
summed together in one finite Euler product.
-/

@[expose] public section

open Finset Real
noncomputable section
namespace SquarefreeBoxes

theorem divisor_choices {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    (s : Finset ℕ) (hs : ∀ b ∈ s, b ∣ n ∧ Squarefree b) :
    ∑ b ∈ s, B ^ #b.primeFactors ≤ (1+B) ^ #n.primeFactors := by
  rw [← prod_const, prod_one_add]
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (hs a ha).2,
        ← Nat.prod_primeFactors_of_squarefree (hs b hb).2, he]
  · intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (Nat.primeFactors_mono (hs b hb).1 hn.ne')
  · intro a _
    rw [prod_const]
  · intros; positivity

theorem choice_growth {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → B ^ #n.primeFactors ≤ C * (n : ℝ)^ε := by
  obtain ⟨K,hK⟩ := exists_nat_ge (B ^ ε⁻¹)
  have hBp := zero_lt_one.trans_le hB
  refine ⟨B^K, pow_pos hBp _, ?_⟩
  intro n hn
  let S := n.primeFactors
  let f (p : ℕ) := if p < K then B else 1
  have he (p : ℕ) (hp : p ∈ S) : B ≤ f p * (p : ℝ)^ε := by
    have hu : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le
    unfold f
    split
    · exact le_mul_of_one_le_right hBp.le (one_le_rpow hu hε.le)
    · rename_i h
      rw [one_mul]
      have h' := rpow_le_rpow (rpow_nonneg hBp.le ε⁻¹)
        (hK.trans (Nat.cast_le.mpr (le_of_not_gt h))) hε.le
      rwa [rpow_inv_rpow hBp.le hε.ne'] at h'
  rw [← prod_const]
  refine (prod_le_prod₀ (fun _ _ => hBp.le) he).trans ?_
  rw [prod_mul_distrib, finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) ε, ← Nat.cast_prod]
  refine mul_le_mul ?_ (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))) hε.le) (by positivity) (by positivity)
  unfold f
  rw [← prod_filter, prod_const]
  apply pow_le_pow_right₀ hB
  exact (card_le_card (show (S.filter fun p => p < K) ⊆ range K from
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le

end SquarefreeBoxes
