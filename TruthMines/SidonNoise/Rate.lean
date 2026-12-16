module

public import TruthMines.SidonNoise.Lower

/-!
# A uniform upper rate for integer Sidon codes
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonNoise

open Finset Function Real
open scoped Classical

/-- For every fixed alphabet size q ≥ 2, the base-q asymptotic rate of codes
with distinct unordered integer sums is at most log_q(q + 0.9√q − 0.5) / 2.
Here the exponent and its slack are given in nats. -/
theorem integer_sidon_rate (q : ℕ) (hq : 2 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n → Fin q), Sidon C →
      (C.card : ℝ) ≤ exp (n * (log ((q:ℝ) + 0.9 * √(q:ℝ) - 0.5) / 2 + ε)) := by
  have ht : unit 16103 * (1:ℕ) ≤ target q := by
    have h : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hs : (1.4:ℝ) ≤ √(q:ℝ) := (le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    apply (le_sqrt (by norm_num [unit]) (size_pos hq).le).mpr
    unfold size unit
    push_cast
    linarith
  exact Filter.eventually_atTop.1 (full_range q hq ht _ (lt_add_of_pos_right _ he))

end TruthMines.SidonNoise
