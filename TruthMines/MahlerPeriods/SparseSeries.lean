module

public import TruthMines.MahlerPeriods.BlockEstimate
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Subseries of the Fredholm series

The set of positions can be any subset of the natural numbers.
We make no computability or regularity assumption on it.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Finset Filter Topology
open scoped Classical

/-- Keep exactly the powers indexed by A in the Fredholm series at 1/b. -/
def sparseValue (q b : ℕ) (A : Set ℕ) : ℂ :=
  ∑' n, A.indicator (fun k => (b : ℂ)⁻¹ ^ (q ^ k)) n

namespace Gaps

variable {b q : ℕ}

def positions (A : Set ℕ) (H : ℕ) : Finset ℕ :=
  (range H).filter fun n => n ∈ A

def partialSum (q b : ℕ) (A : Set ℕ) (H : ℕ) : ℂ :=
  ∑ n ∈ positions A H, (b : ℂ)⁻¹ ^ (q ^ n)

theorem mem_positions {A : Set ℕ} {n H : ℕ} :
    n ∈ positions A H ↔ n < H ∧ n ∈ A := by
  simp [positions]

theorem norm_inv_lt_one (hb : 1 < b) : ‖(b : ℂ)⁻¹‖ < 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact (inv_le_half hb).trans_lt (by norm_num)

theorem summable_powers (hq : 1 < q) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z ^ (q ^ n)) :=
  (summable_geometric_of_norm_lt_one hz).comp_injective (Nat.pow_right_injective hq)

theorem partialSum_eq (q b : ℕ) (A : Set ℕ) (H : ℕ) :
    partialSum q b A H = ∑ n ∈ range H, A.indicator (fun k => (b : ℂ)⁻¹ ^ (q ^ k)) n := by
  simp only [partialSum, positions, sum_filter, Set.indicator]

theorem tendsto_partialSum (hq : 1 < q) (hb : 1 < b) (A : Set ℕ) :
    Tendsto (partialSum q b A) atTop (𝓝 (sparseValue q b A)) := by
  simp_rw [funext (partialSum_eq q b A)]
  exact ((summable_powers hq (norm_inv_lt_one hb)).indicator A).tendsto_sum_tsum_nat

end Gaps

end TruthMines.MahlerPeriods
