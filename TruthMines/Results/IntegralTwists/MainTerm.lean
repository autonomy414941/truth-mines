module

public import TruthMines.Results.IntegralTwists.Tail
public import TruthMines.Results.IntegralTwists.Constant

/-!
# Counting the inputs with small extraction factors

The total discrepancy over both rays is controlled by one application
of the variable-endpoint sieve on each ray. Rounding the endpoints
introduces a separate error linear in the extraction cutoff.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists


private lemma rounding {R E E' b N t m B : ℝ} (hb : 0 ≤ b ∧ b ≤ 1) (hm : 0 ≤ m)
    (hm' : m ≤ 1) (hB : 0 ≤ B) (hN : t+B < N ∧ N ≤ t+B+1)
    (he : |R - (E + b*E')| ≤ 6*B+3) :
    |R - (1+b)*t*m| ≤ 8*B+5 + |E-N*m| + |E'-N*m| := by
  have ha : |b * (E'-N*m)| ≤ |E'-N*m| := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  have hd : |(1+b)*(N-t)*m| ≤ 2*(B+1) := by
    have hu : 0 ≤ N-t := by linarith [hN.1]
    have hh := hb.1
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hm').trans
      (mul_le_mul (by linarith [hb.2]) (by linarith [hN.2]) hu (by norm_num))
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hd
  obtain ⟨h₅,h₆⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by linarith [neg_le_abs (E-N*m)],by linarith [le_abs_self (E-N*m)]⟩

variable {F : ℤ[X]} {k : ℕ}

theorem truncated_error (hF : Simple F) (hn : 2 ≤ F.natDegree) (hk : 2 ≤ k)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      |total F k X (small T) - partialMain F k X T| ≤
        C * (T + (X * T^(exponent F k))^(1/(k : ℝ)+δ)) := by
  have hn' : 0 < F.natDegree := by omega
  have hk' : 0 < k := by omega
  have hg := simple_reflected hF
  obtain ⟨B,h⟩ := input_windows hn k
  obtain ⟨C,hC,hc⟩ := extraction_error hF.ne_zero (power_divisors hF) hk hd
  obtain ⟨D,hD,hd'⟩ := extraction_error hg.ne_zero (power_divisors hg) hk hd
  let L : ℝ := 8*B+5
  let q := 1/(k : ℝ)+δ
  have hw := width_pos hn' B
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L + (C+D) * (width F B)^q,by positivity,?_⟩
  intro X T hX hT
  let N := fun y : ℕ => cutoff F k B X (y : ℝ)
  let M := cutoff F k B X T
  have hx := (zero_lt_one.trans_le hX).le
  have ht := (zero_lt_one.trans_le hT).le
  have hy (y : ℕ) (e : y ∈ small T) := ((mem_small ht).mp e).1
  have hu (y : ℕ) (e : y ∈ small T) : N y ≤ M :=
    cutoff_mono hn' hk' B hx (Nat.cast_nonneg _) ((mem_small ht).mp e).2
  have hm : 1 ≤ M := cutoff_pos ..
  have h₁ := hc M hm (small T) hy N hu
  have h₂ := hd' M hm (small T) hy N hu
  simp only [mass_reflected] at h₂
  rw [total,partialMain,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ y ∈ small T, (L +
      |(extracted F k (N y) y : ℝ) - N y * mass F k y| +
      |(extracted (reflected F) k (N y) y : ℝ) - N y * mass F k y|))
  · apply sum_le_sum
    intro y e
    have hr := radius_pos hn'
    have hz := endpoint_bounds B
      (by positivity : 0 ≤ radius F * (X*(y : ℝ)^(exponent F k)))
    rw [momentTerm,amplitude,show (1 + back F k)*radius F*X*
      ((y : ℝ)^(exponent F k) * mass F k y) =
      (1 + back F k)*(radius F * (X*(y : ℝ)^(exponent F k)))*mass F k y by ring]
    exact rounding (back_bounds F k) (mass_bounds hF hk (hy y e)).1
      (mass_le_one hF hk (hy y e)) (Nat.cast_nonneg _) hz (h X hx y (hy y e)).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,add_assoc]
  apply (add_le_add (mul_le_mul_of_nonneg_right (card_small ht) hL.le)
    (add_le_add h₁ h₂)).trans
  rw [← add_mul,mul_comm T L]
  have hq : 0 ≤ q := by unfold q; positivity
  have hm' : (M : ℝ)^q ≤ (width F B)^q * (X * T^(exponent F k))^q := by
    rw [← mul_rpow hw.le (by positivity)]
    exact rpow_le_rpow (by positivity) (cutoff_le hn' hk' B hX hT) hq
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ C+D))).trans
  rw [← mul_assoc (C+D),mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) (by positivity))

end IntegralTwists
