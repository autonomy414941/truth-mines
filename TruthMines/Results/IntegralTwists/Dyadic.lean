module

public import TruthMines.Results.IntegralTwists.Pairs
public import TruthMines.Core.NumberTheory.PowerFree.FiniteCounting

/-!
# Summing height intervals

We only need bounds on arbitrary finite subsets, so we can start
each interval at the smallest remaining height. There is no need
for a preliminary bound on the largest solution.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

variable {F : ℤ[X]} {k : ℕ}

theorem pairs (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 0 < k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ y v : ℕ, 0 < y → 0 < v → ∀ X : ℝ, 1 ≤ X →
      ∀ S : Finset (ℤ × ℤ), (∀ i ∈ S, Collision F k y v (fun H => 1 ≤ H ∧ H ≤ X) i) →
        (#S : ℝ) ≤ K * X^ε * distortion ((y : ℝ)^(exponent F k)) ((v : ℝ)^(exponent F k)) := by
  obtain ⟨K,hK,hs⟩ := dyadic_pairs hF hn hk
  have hq := neg_neg_of_pos he
  refine ⟨geometric (-ε)*K,mul_pos (geometric_pos hq) hK,?_⟩
  intro y v hy hv X hX S h
  let u (i : ℤ × ℤ) := ht F (F.eval i.1 / (y : ℤ)^k)
  let d := distortion ((y : ℝ)^(exponent F k)) ((v : ℝ)^(exponent F k))
  have hd : 0 < d := zero_lt_one.trans_le (distortion_one (by positivity) (by positivity))
  have hu (i : ℤ × ℤ) (hi : i ∈ S) : 1 ≤ u i ∧ u i ≤ X := by
    obtain ⟨_,_,_,a,_,ha,_,_,hj⟩ := h i hi
    unfold u
    rwa [ha, Int.mul_ediv_cancel _ (by positivity)]
  have hb (B : ℝ) (hB : 1 ≤ B) (s : Finset (ℤ × ℤ)) (ht : s ⊆ S)
      (hx : ∀ i ∈ s, B ≤ u i ∧ u i ≤ 2*B) :
      ∑ _i ∈ s, (1 : ℝ) ≤ K*X^ε*d * B^(-ε) := by
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rcases s.eq_empty_or_nonempty with h0 | ⟨j,hj⟩
    · rw [h0,card_empty,Nat.cast_zero]; positivity
    apply le_trans (hs y v hy hv B hB s ?_)
    · have hle := (hx j hj).1.trans (hu j (ht hj)).2
      have hh := rpow_le_rpow (by linarith : 0 ≤ B) hle he.le
      rw [rpow_neg (by linarith : 0 ≤ B), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ K*d)).trans_eq (by unfold d; ring)
    intro i hi
    obtain ⟨h₁,h₂,h₃,a,b,ha,hb',he',_⟩ := h i (ht hi)
    refine ⟨h₁,h₂,h₃,a,b,ha,hb',he',?_⟩
    have hw := hx i hi
    unfold u at hw
    rwa [ha, Int.mul_ediv_cancel _ (by positivity)] at hw
  have hh := dyadic_sum (fun _ => 1) u hq (by positivity : 0 ≤ K*X^ε*d)
    (le_refl 1) S (fun i hi => (hu i hi).1) hb
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_rpow,mul_assoc,d] using hh

end IntegralTwists
