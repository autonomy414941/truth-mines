module

public import TruthMines.Results.SpinTransport.Displacement
public import TruthMines.Results.SpinTransport.Transfer

/-!
# Conservation and the displacement formula

The mass of the infinite-chain correlation is exactly one. Indeed, the
variance of the change in a length-`k` block is bounded independently of
`k`, while the profile sum differs from `k` times the total mass by at
most twice the absolute second moment.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {t : ℝ}

private lemma deficit (ht : 0 ≤ t) (k l : ℕ) :
    HasSum (fun d => (weight k l 0 - weight k l d) * shell t d)
      (weight k l 0 * (∑' d, shell t d) - evaluate k l (bulk t)) := by
  have hh : Summable (shell t) := Summable.of_abs (by simpa using shell_summable ht 0)
  exact ((hh.hasSum.mul_left _).sub (profile_sum ht k l)).congr_fun (fun d => sub_mul ..)

private lemma compare_mass (ht : 0 ≤ t) (k : ℕ) :
    |(k:ℝ) * (∑' d, shell t d) - evaluate k 1 (bulk t)| ≤
      2 * ∑' d : ℕ, (d:ℝ)^2 * |shell t d| := by
  have h := deficit ht k 1
  rw [weight_block] at h
  have hu := (shell_summable ht 2).hasSum.mul_left 2
  have he (d : ℕ) : |((k:ℝ) - weight k 1 d) * shell t d| ≤ 2*((d:ℝ)^2 * |shell t d|) := by
    obtain ⟨hl,hr⟩ := weight_cost k 1 d
    rw [weight_block] at hl hr
    rw [abs_mul, abs_of_nonneg hl, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using hr) (abs_nonneg _)
  exact abs_le.mpr ⟨hasSum_le (fun d => (abs_le.mp (he d)).1) hu.neg h,
    hasSum_le (fun d => (abs_le.mp (he d)).2) h hu⟩

theorem sum_rule (ht : 0 < t) : (∑' d, shell t d) = 1 := by
  let M := ∑' d : ℕ, (d:ℝ)^2 * |shell t d|
  let s := ∑' d, shell t d
  by_contra hn
  have hs : 0 < |s-1| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*M + 8*t^2) / |s-1|)
  rw [div_lt_iff₀ hs] at hk
  have hv := variance_block ht k
  rw [variance, weight_block] at hv
  have hh : |evaluate k 1 (bulk t) - (k:ℝ)| ≤ 8*t^2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have he := (abs_sub_le (k*s) (evaluate k 1 (bulk t)) k).trans
    (add_le_add (compare_mass ht.le k) hh)
  rw [show (k:ℝ)*s - k = k*(s-1) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at he
  exact (not_lt_of_ge he) hk

theorem variance_formula (ht : 0 < t) (k l : ℕ) :
    HasSum (fun d => 2 * ((weight k l 0 - weight k l d) * shell t d)) (variance t k l) := by
  have h := (deficit ht.le k l).mul_left 2
  rwa [sum_rule ht, mul_one] at h

end TruthMines.Results.SpinTransport
