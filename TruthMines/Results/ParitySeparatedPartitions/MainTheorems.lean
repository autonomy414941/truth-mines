module

public import TruthMines.Results.ParitySeparatedPartitions.MasterBound
public import TruthMines.Results.ParitySeparatedPartitions.Ratio5
public import TruthMines.Results.ParitySeparatedPartitions.OddConventionA
public import TruthMines.Results.ParitySeparatedPartitions.EvenConventionA
public import TruthMines.Results.ParitySeparatedPartitions.OddRatioFive
public import TruthMines.Results.ParitySeparatedPartitions.Ratio2BW

/-!
# Parity-Separated Partitions: Main Theorems

Public facade exporting the complete formal resolutions of all four conjectured inequalities
in Conjectures 10.1 and 10.3 and the follow-up threshold problems in Remarks 10.2 and 10.6 of
A. M. Alanazi, G. Kalita, P. J. Mahanta, and M. P. Saikia,
*"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"*
(`arXiv:2611.38934v1`, November 2026), alongside the unified all-`n` thresholds,
intermediate bounds, and sharp boundary witnesses.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ParitySeparatedPartitions

/-- **Conjecture 10.1 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in the Ballantine–Welch convention, `q_ed_ou .bw n < q_od_eu .bw n` for every even `n > 6`. -/
theorem even_bw_q_ed_ou_lt_q_od_eu {n : ℕ} (heven : Even n) (hn : 6 < n) :
    q_ed_ou .bw n < q_od_eu .bw n := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  exact conjecture_parity_even_bw (by omega)

/-- **Conjecture 10.1 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in Convention (A), `q_od_eu .andrews n < q_ed_ou .andrews n` for every odd `n > 15`. -/
theorem odd_andrews_q_od_eu_lt_q_ed_ou {n : ℕ} (hodd : Odd n) (hn : 15 < n) :
    q_od_eu .andrews n < q_ed_ou .andrews n := by
  rcases hodd with ⟨m, rfl⟩
  exact conjecture_parity_odd_andrews (by omega)

/-- **Conjecture 10.3 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in Convention (A), `5 * q_od_eu .andrews n < q_eu_od .andrews n` for every even `n ≥ 2`. -/
theorem even_andrews_5_mul_q_od_eu_lt_q_eu_od {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    5 * q_od_eu .andrews n < q_eu_od .andrews n := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by omega
  rw [h2m]
  exact conjecture_ratio5_even_andrews (by omega)

/-- **Unified Ratio-5 Inequality in Convention (A)**
(combining Conjecture 10.3 (first part) and Remark 10.6 of `arXiv:2611.38934v1`):
in Convention (A), `5 * q_od_eu .andrews n < q_eu_od .andrews n` for every integer `n ≥ 61`
of either parity (sharp at `n = 59`, since every odd `n ≤ 59` satisfies the reverse inequality). -/
theorem andrews_5_mul_q_od_eu_lt_q_eu_od_of_ge_61 {n : ℕ} (hn : 61 ≤ n) :
    5 * q_od_eu .andrews n < q_eu_od .andrews n := by
  by_cases hmod : n % 2 = 0
  · exact even_andrews_5_mul_q_od_eu_lt_q_eu_od ⟨n / 2, by omega⟩ (by omega)
  · exact odd_andrews_5_mul_q_od_eu_lt_q_eu_od ⟨n / 2, by omega⟩ hn

/-- **Conjecture 10.3 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
in the Ballantine–Welch convention, `2 * p_ed_ou .bw n < p_ou_ed .bw n` for `n = 23`
and every `n ≥ 25`. -/
theorem bw_two_mul_p_ed_ou_lt_p_ou_ed {n : ℕ} (hn : n = 23 ∨ 25 ≤ n) :
    2 * p_ed_ou .bw n < p_ou_ed .bw n :=
  conjecture_ratio2_bw hn

/-- Stronger intermediate bound for Conjecture 10.3 (first part) (Remark 10.4 of `arXiv:2611.38934v1`):
in Convention (A), `4 * q_od_eu .andrews n < partCount (n / 2)` for every even `n ≥ 2`. -/
theorem even_andrews_4_mul_q_od_eu_lt_partCount_half {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    4 * q_od_eu .andrews n < partCount (n / 2) := by
  rcases heven with ⟨m, rfl⟩
  have h2m : m + m = 2 * m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [h2m, hdiv]
  exact q_od_eu_andrews_mul_4_lt_partCount (by omega)

/-- Boundary failure cases showing that the thresholds `n > 6` and `n > 15` in Conjecture 10.1
and the threshold `n ≥ 25` in the second part of Conjecture 10.3 cannot be lowered by `1`:
equality at `n = 6` (`3 = 3`), reversal at `n = 15` (`7 < 8`), and failure at `n = 24`
(`320 ≤ 322`). -/
theorem sharp_boundary_witnesses :
    q_od_eu .bw 6 = q_ed_ou .bw 6 ∧
    q_ed_ou .andrews 15 < q_od_eu .andrews 15 ∧
    p_ou_ed .bw 24 ≤ 2 * p_ed_ou .bw 24 :=
  ⟨conjecture_parity_even_bw_sharp_6,
   conjecture_parity_odd_andrews_sharp_15,
   conjecture_ratio2_bw_sharp_24⟩

end TruthMines.Results.ParitySeparatedPartitions
