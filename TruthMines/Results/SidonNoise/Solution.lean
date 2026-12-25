module

public import TruthMines.Results.SidonNoise.Statement
import TruthMines.Results.SidonNoise.Lower

/-!
# A uniform upper rate for integer Sidon codes
-/

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset Function Real
open scoped Classical

/-- For every fixed alphabet size q ≥ 2, the base-q asymptotic rate of codes
with distinct unordered integer sums is at most log_q(q + 0.9√q − 0.5) / 2.
Here the exponent and its slack are given in nats. -/
public theorem integer_sidon_rate : Claim.integer_sidon_rate := by
  intro q hq ε he
  have ht : unit 16103 * (1:ℕ) ≤ target q := by
    have h : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hs : (1.4:ℝ) ≤ √(q:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    apply (le_sqrt (by norm_num [unit]) (size_pos hq).le).mpr
    unfold size unit
    push_cast
    linarith
  exact Filter.eventually_atTop.1 (full_range q hq ht _ (lt_add_of_pos_right _ he))

end TruthMines.Results.SidonNoise
