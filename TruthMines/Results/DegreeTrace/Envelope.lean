module

public import TruthMines.Results.DegreeTrace.Expansion

/-!
# A majorant for the mixed Taylor remainder
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def envelope (k : ℕ) (δ : ℝ) (m d : ℕ) : ℝ := exp (2*m*k*δ)/2^d

lemma envelope_pos (k : ℕ) (δ : ℝ) (m d : ℕ) : 0 < envelope k δ m d := by
  unfold envelope
  positivity

lemma envelope_zero (hδ : 0 ≤ δ) (k m : ℕ) : 1 ≤ envelope k δ m 0 := by
  rw [envelope,pow_zero,div_one,one_le_exp_iff]
  positivity

lemma envelope_shift (hj : j ≤ d) (k : ℕ) (δ : ℝ) (m : ℕ) :
    envelope k δ m (d-j) = 2^j * envelope k δ m d := by
  unfold envelope
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),
    mul_comm ((2:ℝ)^j),mul_assoc _ ((2:ℝ)^j),← pow_add,Nat.add_sub_of_le hj]

lemma envelope_row (ha : a ≤ k) (hδ : 0 ≤ δ) (d : ℕ) :
    ∑ j ∈ range (d+1), (a.choose j:ℝ)*(2*δ)^j ≤ exp (2*k*δ) := by
  trans (2*δ+1)^a
  · rw [add_pow]
    simp only [one_pow,mul_one]
    rw [show (fun j => (a.choose j:ℝ)*(2*δ)^j) = (fun j => (2*δ)^j*(a.choose j:ℝ)) from
      funext fun _ => mul_comm _ _]
    rcases le_total d a with h|h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
        (fun i _ _ => by positivity)
    apply le_of_eq
    symm
    refine (sum_subset (range_mono (Nat.succ_le_succ h)) fun i _ hi => ?_)
    simp at hi
    simp [Nat.choose_eq_zero_of_lt (by omega : a < i)]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp (2*δ)) a).trans ?_
  rw [← exp_nat_mul,exp_le_exp,show 2*(k:ℝ)*δ = k*(2*δ) by ring]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity)

lemma envelope_step (ha : a ≤ k) (hδ : 0 ≤ δ) (m d : ℕ) :
    (a.choose d:ℝ)*δ^d +
      (∑ j ∈ range d, (a.choose j:ℝ)*(δ^j * envelope k δ m (d-j))) ≤
        envelope k δ (m+1) d := by
  trans (∑ j ∈ range (d+1), (a.choose j:ℝ)*(2*δ)^j)*envelope k δ m d
  · rw [sum_range_succ,add_mul]
    conv_rhs => rw [add_comm]
    apply add_le_add
    · rw [mul_pow,show (a.choose d:ℝ)*(2^d*δ^d)*envelope k δ m d =
        a.choose d*δ^d*(2^d*envelope k δ m d) by ring,← envelope_shift le_rfl,Nat.sub_self]
      exact le_mul_of_one_le_right (by positivity) (envelope_zero hδ k m)
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [envelope_shift (mem_range.mp hj).le,mul_pow]
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (envelope_row ha hδ d)
    (envelope_pos k δ m d).le).trans ?_
  rw [envelope,envelope,← mul_div_assoc,← exp_add,Nat.cast_succ]
  exact le_of_eq (by congr 2; ring)

end

end TruthMines.Results.DegreeTrace
