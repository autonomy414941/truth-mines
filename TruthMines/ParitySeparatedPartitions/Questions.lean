import TruthMines.Frontier
import TruthMines.ParitySeparatedPartitions.MainTheorems

/-!
# Named Questions and Frontier for Parity-Separated Integer Partitions

Registers the settled theorems resolving all four conjectured inequalities in
Conjectures 10.1 and 10.3 of A. M. Alanazi, G. Kalita, P. J. Mahanta, and M. P. Saikia,
*"Inequalities and Parity Biases involving Partitions with Parts Separated by Parity"*
(`arXiv:2611.38934v1`, November 2026), together with the unified half-weight upper bound
`q_ed_ou .bw n ≤ partCount (n / 2)` and both Section 10 follow-up inequalities
(Remarks 10.2 and 10.6).
-/

set_option autoImplicit false

namespace TruthMines.ParitySeparatedPartitions

/-! ## Settled questions -/

/-- **Conjecture 10.1 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
In the Ballantine–Welch convention, `q_ed_ou .bw n < q_od_eu .bw n` for every even `n > 6`
(sharp at `n = 6`, where both equal `3`). -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "even_bw_q_ed_ou_lt_q_od_eu"]
def ParitySeparatedEvenBiasBW : Prop :=
  ∀ n : ℕ, Even n → 6 < n → q_ed_ou .bw n < q_od_eu .bw n

theorem paritySeparatedEvenBiasBW_proved : ParitySeparatedEvenBiasBW :=
  fun _ heven hn => even_bw_q_ed_ou_lt_q_od_eu heven hn

/-- **Conjecture 10.1 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
In Convention (A), `q_od_eu .andrews n < q_ed_ou .andrews n` for every odd `n > 15`
(sharp at `n = 15`, where `7 < 8`). -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "odd_andrews_q_od_eu_lt_q_ed_ou"]
def ParitySeparatedOddBiasAndrews : Prop :=
  ∀ n : ℕ, Odd n → 15 < n → q_od_eu .andrews n < q_ed_ou .andrews n

theorem paritySeparatedOddBiasAndrews_proved : ParitySeparatedOddBiasAndrews :=
  fun _ hodd hn => odd_andrews_q_od_eu_lt_q_ed_ou hodd hn

/-- **Conjecture 10.3 (first part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
In Convention (A), `5 * q_od_eu .andrews n < q_eu_od .andrews n` for every even `n ≥ 2`. -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "even_andrews_five_mul_q_od_eu_lt_q_eu_od"]
def ParitySeparatedRatioFiveEvenAndrews : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n → 5 * q_od_eu .andrews n < q_eu_od .andrews n

theorem paritySeparatedRatioFiveEvenAndrews_proved : ParitySeparatedRatioFiveEvenAndrews :=
  fun _ heven hn => even_andrews_five_mul_q_od_eu_lt_q_eu_od heven hn

/-- **Conjecture 10.3 (second part) of Alanazi–Kalita–Mahanta–Saikia** (`arXiv:2611.38934v1`):
In the Ballantine–Welch convention, `2 * p_ed_ou .bw n < p_ou_ed .bw n` for `n = 23`
and every `n ≥ 25` (sharp at `n = 24`, where `320 ≤ 322`). -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "bw_two_mul_p_ed_ou_lt_p_ou_ed"]
def ParitySeparatedRatioTwoBW : Prop :=
  ∀ n : ℕ, n = 23 ∨ 25 ≤ n → 2 * p_ed_ou .bw n < p_ou_ed .bw n

theorem paritySeparatedRatioTwoBW_proved : ParitySeparatedRatioTwoBW :=
  fun _ hn => bw_two_mul_p_ed_ou_lt_p_ou_ed hn

/-- **Unified Half-Weight Upper Bound for `q_ed_ou .bw`**
(observed for even `8 ≤ n ≤ 400` in Remark 10.2 of `arXiv:2611.38934v1` and proved here
for all positive integers `n` of both parities in `MasterBound.lean`):
`q_ed_ou .bw n ≤ partCount (n / 2)` for every `n ≥ 1`. -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "q_ed_ou_bw_le_partCount_half"]
def ParitySeparatedUpperHalfBoundBW : Prop :=
  ∀ n : ℕ, 1 ≤ n → q_ed_ou .bw n ≤ partCount (n / 2)

theorem paritySeparatedUpperHalfBoundBW_proved : ParitySeparatedUpperHalfBoundBW :=
  fun _ hn => q_ed_ou_bw_le_partCount_half hn

/-- **Odd-`n` Ratio-Five Threshold in Convention (A)**
(Remark 10.6 of `arXiv:2611.38934v1`, observed there for odd `61 ≤ n ≤ 400` with failures
for odd `n ≤ 59`, and proved unconditionally in `OddRatioFive.lean` together with complete
reversal `q_eu_od .andrews n ≤ 5 * q_od_eu .andrews n` for every odd `n < 61`):
`5 * q_od_eu .andrews n < q_eu_od .andrews n` for every odd `n ≥ 61`. -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "odd_andrews_five_mul_q_od_eu_lt_q_eu_od"]
def ParitySeparatedRatioFiveOddAndrews : Prop :=
  ∀ n : ℕ, Odd n → 61 ≤ n → 5 * q_od_eu .andrews n < q_eu_od .andrews n

theorem paritySeparatedRatioFiveOddAndrews_proved : ParitySeparatedRatioFiveOddAndrews :=
  fun _ hodd hn => odd_andrews_five_mul_q_od_eu_lt_q_eu_od hodd hn

/-- **Even-`n` Comparison in Convention (A)**
(Remark 10.2 of `arXiv:2611.38934v1`, observed there for even `n ≤ 400`, and proved
unconditionally in `EvenConventionA.lean`):
`q_od_eu .andrews n < q_ed_ou .andrews n` for every even `n ≥ 2`. -/
@[open_question, search_keys "2611.38934" "partitions with parts separated by parity" "even_andrews_q_od_eu_lt_q_ed_ou"]
def ParitySeparatedEvenBiasAndrews : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n → q_od_eu .andrews n < q_ed_ou .andrews n

theorem paritySeparatedEvenBiasAndrews_proved : ParitySeparatedEvenBiasAndrews :=
  fun _ heven hn => even_andrews_q_od_eu_lt_q_ed_ou heven hn

end TruthMines.ParitySeparatedPartitions
