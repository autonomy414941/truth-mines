module

public import TruthMines.Results.WilsonElectricTail.Coefficients

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

private theorem split (n : ℕ) : ∃ a b : ℕ, a+b = n ∧
    2^n * (a.factorial * b.factorial) ≤ (n+1)*n.factorial := by
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image (Finset.range (n+1)) (Nat.choose n)
    (Finset.nonempty_range_iff.mpr (by omega))
  have h := Finset.sum_le_card_nsmul _ _ _ hm
  rw [Nat.sum_range_choose, Finset.card_range, smul_eq_mul] at h
  have e := Finset.mem_range.mp ha
  refine ⟨a,n-a,by omega, (Nat.mul_le_mul_right _ h).trans_eq ?_⟩
  rw [mul_assoc, ← mul_assoc (n.choose a), Nat.choose_mul_factorial_mul_factorial (by omega)]

private theorem split_four (n : ℕ) : ∃ m : Fin 4 → ℕ, (∑ i, m i) = n ∧
    4^n * (∏ i, (m i).factorial) ≤ (n+1)^3 * n.factorial := by
  obtain ⟨i,j,rfl,h⟩ := split n
  obtain ⟨a,b,rfl,hi⟩ := split i
  obtain ⟨c,d,rfl,hj⟩ := split j
  let n := a+b+(c+d)
  refine ⟨![a,b,c,d], ?_, ?_⟩
  · rw [Fin.sum_univ_four]; exact add_assoc _ _ _
  rw [Fin.prod_univ_four]
  change 4^n * (a.factorial * b.factorial * c.factorial * d.factorial) ≤ _
  calc
    _ = 2^n * ((2^(a+b) * (a.factorial * b.factorial)) *
        (2^(c+d) * (c.factorial * d.factorial))) := by
      rw [show (4 : ℕ) = 2*2 by norm_num, mul_pow, show 2^n = 2^(a+b)*2^(c+d) from pow_add _ _ _]
      ring
    _ ≤ 2^n * (((n+1) * (a+b).factorial) * ((n+1) * (c+d).factorial)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (hi.trans (Nat.mul_le_mul_right _ (by dsimp [n]; omega)))
        (hj.trans (Nat.mul_le_mul_right _ (by dsimp [n]; omega))))
    _ = (n+1)^2 * (2^n * ((a+b).factorial * (c+d).factorial)) := by ring
    _ ≤ (n+1)^2 * ((n+1) * n.factorial) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← mul_assoc, ← pow_succ]

/-- Polynomial loss only, by choosing a large multinomial term. -/
theorem allocation {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ m : Fin 4 → ℕ, (∑ i, m i) = n ∧
      (b^n / n.factorial) / ((n : ℝ)+1)^7 ≤ ∏ i, mainTerm (b/2) (m i) := by
  obtain ⟨m,hm,h⟩ := split_four n
  refine ⟨m,hm,?_⟩
  have h₁ : ∏ i, (m i + 1) ≤ (n+1)^4 := by
    have he (i : Fin 4) : m i + 1 ≤ n+1 := by
      apply Nat.succ_le_succ
      exact (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hm
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => he i)
  have he : 4^n * (∏ i, (m i + 1).factorial) ≤ (n+1)^7 * n.factorial := by
    simp_rw [Nat.factorial_succ, Finset.prod_mul_distrib]
    rw [mul_left_comm, show (n+1)^7 = (n+1)^4 * (n+1)^3 by ring, mul_assoc]
    exact Nat.mul_le_mul h₁ h
  have hr : (4:ℝ)^n * (∏ i, ((m i + 1).factorial : ℝ)) ≤
      ((n:ℝ)+1)^7 * (n.factorial : ℝ) := by exact_mod_cast he
  unfold mainTerm
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hm,
    show b/2/2 = b/4 by ring, div_pow, div_div, div_div, mul_comm (n.factorial : ℝ)]
  exact div_le_div_of_nonneg_left (pow_nonneg hb.le _) (by positivity) hr

end TruthMines.Results.WilsonElectricTail
