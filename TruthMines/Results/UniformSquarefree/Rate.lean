module

public import TruthMines.Results.UniformSquarefree.Statement
public import TruthMines.Results.UniformSquarefree.Distribution

/-! # Uniform local bounds even when the polynomial reduces to zero -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {f : ℤ[X]} {k : ℕ} {p : Nat.Primes}

lemma rate_lower (ha : Admissible f k) :
    1 ≤ (p.val : ℝ)^k * (1 - frequency f k p.val) := by
  obtain ⟨n,hn⟩ := ha p
  have hp := Nat.cast_pos (α := ℝ) |>.mpr p.property.pos
  have he := factor_positive (p := p) hn
  rw [TruthMines.Core.NumberTheory.PowerFree.frequency] at he ⊢
  have hh := (div_lt_one (pow_pos hp k)).mp (sub_pos.mp he)
  rw [rho_eq_card, ← Nat.cast_pow] at hh
  have hh' : rho f (p.val^k) + 1 ≤ (p.val : ℝ)^k := by
    rw [rho_eq_card]
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_lt.mp hh)
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (pow_pos hp _).ne']
  linarith

lemma rate_upper (ha : Admissible f k) :
    frequency f k p.val ≤ (f.natDegree + (1 : ℝ)) / p.val := by
  obtain ⟨n,hn⟩ := ha p
  obtain ⟨ι,_,r,d,hi,hd,he⟩ := prime_classes f p.property k
  have hl (i : ι) : p.val ≤ d i := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow p.property).mp (hd i)
    cases j with
    | zero =>
      rw [pow_zero] at hj
      have hu := single_le_sum (f := fun a => if n ≡ r a [MOD d a] then (1 : ℝ) else 0)
        (fun a _ => by split <;> norm_num) (mem_univ i)
      rw [← he,congruence,ite_eq_right hn,hj,ite_eq_left Nat.modEq_one] at hu
      norm_num at hu
    | succ j =>
      rw [hj]
      exact Nat.le_of_dvd (pow_pos p.property.pos _) (dvd_pow_self _ (Nat.succ_ne_zero _))
  have hp := Nat.cast_pos (α := ℝ) |>.mpr p.property.pos
  have hq := pow_pos p.property.pos k
  have hh : rho f (p.val^k) = ∑ i, (p.val : ℝ)^k / d i := by
    simp only [TruthMines.Core.NumberTheory.PowerFree.rho,rawCount,he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simpa only [oneCount,Nat.cast_pow] using oneCount_exact (r i) hq (hd i)
  rw [TruthMines.Core.NumberTheory.PowerFree.frequency,hh,sum_div]
  calc
    _ ≤ ∑ _ : ι, (1 : ℝ) / p.val := by
      refine sum_le_sum fun i _ => ?_
      rw [div_right_comm,div_self (pow_pos hp _).ne']
      exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (hl i))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hi) hp.le

end UniformSquarefree
