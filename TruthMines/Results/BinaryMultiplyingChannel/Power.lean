module

public import TruthMines.Results.BinaryMultiplyingChannel.Reblock

/-!
# Credit per symbol under reblocking

The compression bill of independent symbols is additive. Consequently
the per-symbol credit of a proposed group strategy can be claimed on the
original source.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} [Fintype Ω] {k : ℕ}

theorem count_block (x : Ω → X) (v : Word X k) :
    count (block k x) v = ∏ i, count x (v i) := by
  let s (i : Fin k) := ({w | x w = v i} : Finset Ω)
  refine Eq.trans ?_ (Fintype.card_piFinset s)
  unfold count
  congr 1
  ext w
  simp [Fintype.mem_piFinset, s, funext_iff, block]

theorem logCount_block (x : Ω → X) (w : Word Ω k) :
    logCount (block k x) w = ∑ i, logCount x (w i) := by
  rw [logCount, count_block, Nat.cast_prod, log_prod]
  · rfl
  · intro i _
    exact (count_pos x (w i)).ne'

theorem avg_blocks [Nonempty Ω] (f : Ω → ℝ) (k : ℕ) :
    avg (fun w : Word Ω k ↦ ∑ i, f (w i)) = k * avg f := by
  rw [Finset.expect_sum_comm _ _ (fun (w : Word Ω k) i ↦ f (w i))]
  simp [avg_eval, nsmul_eq_mul]

theorem avg_logCount_block [Nonempty Ω] (x : Ω → X) (k : ℕ) :
    avg (logCount (block k x)) = k * avg (logCount x) := by
  simp_rw [funext (logCount_block (k := k) x)]
  exact avg_blocks _ _

theorem Joint.power [Nonempty Ω] [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y}
    (h : Joint x y) (hk : 0 < k) : credit (block k x) (block k y) ≤ k * credit x y := by
  have hc := cost_le (h.reblock hk)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr hk)] at hc
  rw [credit, credit, avg_logCount_block, avg_logCount_block]
  linarith

end TruthMines.BMC
