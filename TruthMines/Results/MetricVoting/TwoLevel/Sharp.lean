module

public import TruthMines.Results.MetricVoting.TwoLevel.Statement
import TruthMines.Results.MetricVoting.TwoLevel.Lower
import TruthMines.Results.MetricVoting.TwoLevel.Upper

/-! # Exact finite and unrestricted-count thresholds for two-level biases -/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

/-- Equation (3) gives the optimal factor for each candidate count at least four. -/
theorem sharp {k : ℕ} (hk : 0 < k) (D : ℝ) :
    Strict k D ↔ Family (1 / (k : ℝ)) D := by
  exact ⟨necessary hk,fun h => (generalized hk h).weak.strict⟩

/-- The factor remains sharp with arbitrary voter locations, weak
comparisons and candidate distances from the benchmark in {0,r}. -/
theorem sharp_weak {k : ℕ} (hk : 0 < k) (D : ℝ) :
    Weak k D ↔ Family (1 / (k : ℝ)) D := by
  exact ⟨fun h => necessary hk h.strict,fun h => (generalized hk h).weak⟩

/-- The same threshold for the simultaneous generalized (0,1,2,3) inequalities. -/
theorem sharp_generalized {k : ℕ} (hk : 0 < k) (D : ℝ) :
    Generalized k D ↔ Family (1 / (k : ℝ)) D :=
  ⟨fun h => (sharp_weak hk D).mp h.weak,generalized hk⟩

/-- The limiting family characterizes simultaneous attainability at all counts. -/
theorem uniform (D : ℝ) :
    (∀ k : ℕ, 0 < k → Strict k D) ↔ Family 0 D := by
  exact ⟨fun h => limit_of_family fun k hk => (sharp hk D).mp (h k hk),
    fun h _ hk => (sharp hk D).mpr (family_of_limit h hk)⟩

theorem uniform_weak (D : ℝ) :
    (∀ k : ℕ, 0 < k → Weak k D) ↔ Family 0 D := by
  exact ⟨fun h => limit_of_family fun k hk => (sharp_weak hk D).mp (h k hk),
    fun h _ hk => (sharp_weak hk D).mpr (family_of_limit h hk)⟩

theorem enclosure :
    (¬ ∀ k : ℕ, 0 < k → Strict k 2.11263537) ∧
      (∀ k : ℕ, 0 < k → Weak k 2.11263538) := by
  rw [uniform,uniform_weak]
  exact ⟨fun h => (lower_decimal h).false,upper_decimal⟩

end TruthMines.MetricVoting.TwoLevel
