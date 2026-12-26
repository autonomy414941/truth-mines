module

public import TruthMines.Results.BlackwellFeedback.Binomial

/-!
# A uniform estimate for truncated rows

Among the allowable numbers of unmarked locations, select one
large term of a truncated negative binomial sum. Pascal's rule
handles all truncations, even when the unconstrained maximum
would lie beyond the last allowed term.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Payload.Trim

open Finset Real Feedback
open scoped Classical BigOperators

variable {x z : ℝ} {i j : ℕ}

private def row (z : ℝ) (i j : ℕ) :=
  ∑ k ∈ range (j+1), ((i+k).choose k : ℝ) * z^k

private theorem next (z : ℝ) (i j : ℕ) :
    row z (i+1) (j+1) = row z i (j+1) + z * row z (i+1) j := by
  unfold row
  rw [sum_range_succ' _ (j+1),sum_range_succ' _ (j+1),mul_sum]
  simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one]
  rw [add_right_comm _ (1:ℝ),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+1+(k+1) = i+(k+1)+1 by omega,Nat.choose_succ_succ,
    show i+1+k = i+(k+1) by omega,Nat.cast_add,pow_succ]
  ring

private theorem longer (hz : 0 ≤ z) (i j : ℕ) : row z i j ≤ row z i (j+1) := by
  unfold row
  rw [sum_range_succ _ (j+1)]
  exact le_add_of_nonneg_right (by positivity)

private theorem covers (hx : 1 ≤ x) (hz : 0 ≤ z) (hxz : x*z ≤ 1) (i j : ℕ) :
    ((i+j).choose i : ℝ) * x^i ≤ (x+(1-x*z))^(i+j) * row z i j := by
  have hx' : 0 ≤ x := by linarith
  have hc : 0 ≤ 1-x*z := by linarith
  have hh : x ≤ x+(1-x*z) := by linarith
  induction i generalizing j with
  | zero =>
    have he : 1 ≤ row z 0 j := by
      have ha := single_le_sum (s := range (j+1))
        (f := fun k ↦ ((0+k).choose k : ℝ) * z^k)
        (fun k _ ↦ by positivity) (mem_range.mpr (show 0 < j+1 by omega))
      simpa only [row,zero_add,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul] using ha
    simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hx.trans hh) (n := j)) he
  | succ i ih =>
    induction j with
    | zero =>
      simpa [row] using pow_le_pow_left₀ hx' hh (i+1)
    | succ j hj =>
      have h := ih (j+1)
      rw [show i+1+j = i+(j+1) by omega] at hj
      rw [show i+1+(j+1) = i+(j+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
        add_mul,pow_succ x,pow_succ (x+(1-x*z))]
      have ht := mul_le_mul_of_nonneg_right (longer hz (i+1) j)
        (show 0 ≤ (x+(1-x*z))^(i+(j+1))*(1-x*z) by positivity)
      rw [pow_succ x] at hj
      rw [next] at ht ⊢
      linarith only [mul_le_mul_of_nonneg_right h hx',hj,ht]


/-- The factor from one initial silence, in nats. -/
def cost (r : ℝ) := log (exp r + (1 - exp (-r)))

theorem best_term {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) :
    ∃ k ≤ j, log ((i+j).choose i) - log ((i+k).choose k) + (i+2*(k:ℝ))*r ≤
      ((i:ℝ)+j)*cost r + log ((i:ℝ)+j+1) := by
  let z := exp (-2*r)
  have hz : 0 < z := exp_pos _
  have hxz : exp r*z = exp (-r) := by
    unfold z
    rw [← exp_add]
    ring_nf
  have he : exp (-r) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hs : 0 < exp r + (1 - exp (-r)) := by linarith only [he,exp_pos r]
  let w (k : ℕ) := ((i+k).choose k : ℝ)*z^k
  obtain ⟨k,hk,h⟩ := exists_max_image (range (j+1)) w (by simp)
  have hk' : k ≤ j := Nat.le_of_lt_succ (mem_range.mp hk)
  refine ⟨k,hk',?_⟩
  have ha := covers (one_le_exp hr) hz.le (hxz.le.trans he) i j
  rw [hxz] at ha
  have hb : row z i j ≤ ((i:ℝ)+j+1)*w k := by
    have hu := sum_le_sum h
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) i])
      (show 0 ≤ w k by unfold w; positivity))
  have hc := ha.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le _))
  have h₁ := Nat.choose_pos (show i ≤ i+j by omega)
  have h₂ := Nat.choose_pos (show k ≤ i+k by omega)
  have hd := log_le_log (by positivity) hc
  unfold w at hd
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp,Nat.cast_add,show log z = -2*r from log_exp _] at hd
  unfold cost
  linarith only [hd]

end TruthMines.BMC.Payload.Trim
