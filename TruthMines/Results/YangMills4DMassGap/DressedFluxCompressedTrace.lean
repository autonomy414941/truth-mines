/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Actual compressed Hilbert trace estimate for the connected remainder

For a true finite set of modes of the native thermal Hilbert eigenbasis,
the normalized trace of two insertions separated by a complementary
propagator obeys the operator-norm bound. This does not assert the
physical reduction to that trace (or the existence of the limiting law),
which requires the glued-sector estimates of the source.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.DressedFlux

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators InnerProductSpace Topology Classical
open Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The normalized diagonal trace of a true operator compressed to an
actual finite set of the Hilbert basis's modes. -/
def compressedConnectedTrace (T : ThermalTransfer H) (S : Finset T.Index)
    (A B R : H →L[ℂ] H) : ℂ :=
  (∑ i ∈ S, ⟪T.basis i,A (R (B (T.basis i)))⟫_ℂ)/(S.card : ℂ)

/-- Actual normalized trace bound; R is the true complementary
propagator when the spectral reduction is available. -/
theorem compressedConnectedTrace_norm_le (T : ThermalTransfer H) (S : Finset T.Index)
    (A B R : H →L[ℂ] H) (hS : S.Nonempty) :
    ‖compressedConnectedTrace T S A B R‖ ≤ ‖A‖*‖B‖*‖R‖ := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  unfold compressedConnectedTrace
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hp).2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, ‖A‖*‖B‖*‖R‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hu : ‖T.basis i‖=1 := T.basis.orthonormal.1 i
      have h3 : ‖R (B (T.basis i))‖ ≤ ‖R‖*‖B‖ :=
        (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (by simpa [hu] using B.le_opNorm (T.basis i)) (norm_nonneg R))
      have h4 := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg A))
      have h5 := (norm_inner_le_norm (𝕜:=ℂ) (T.basis i) (A (R (B (T.basis i))))).trans
        (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
      simpa [hu,mul_comm,mul_left_comm,mul_assoc] using h5
    _ = _ := by simp [mul_comm]

/-- Conditional final connected remainder bound: an actual covariance
sequence approximating the exact compressed trace with vanishing error
inherits its limiting exponential bound. Each volume has its own
native Hilbert space and eigenbasis. -/
theorem covariance_limit_of_compressed_trace {Hn : ℕ → Type*}
    [∀ n, NormedAddCommGroup (Hn n)] [∀ n, InnerProductSpace ℂ (Hn n)]
    [∀ n, CompleteSpace (Hn n)] (T : ∀ n, ThermalTransfer (Hn n))
    (S : ∀ n, Finset (T n).Index) (hS : ∀ n, (S n).Nonempty)
    (A B R : ∀ n, Hn n →L[ℂ] Hn n) (cov : ℕ → ℂ) (c : ℂ)
    {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (g : ℕ) (r : ℕ → ℝ)
    (hA : ∀ n, ‖A n‖ ≤ a) (hB : ∀ n, ‖B n‖ ≤ b)
    (hR : ∀ n, ‖R n‖ ≤ r n)
    (hr : Tendsto r atTop (𝓝 (Real.exp (-κ*(g:ℝ)))))
    (herr : Tendsto (fun n => ‖cov n-compressedConnectedTrace (T n) (S n)
      (A n) (B n) (R n)‖) atTop (𝓝 0))
    (hcov : Tendsto cov atTop (𝓝 c)) :
    ‖c‖ ≤ a*b*Real.exp (-κ*(g:ℝ)) := by
  have hbound (n : ℕ) : ‖cov n‖ ≤
      ‖cov n-compressedConnectedTrace (T n) (S n) (A n) (B n) (R n)‖+a*b*r n := by
    let tr := compressedConnectedTrace (T n) (S n) (A n) (B n) (R n)
    have ht := compressedConnectedTrace_norm_le (T n) (S n) (A n) (B n) (R n) (hS n)
    have htr : ‖tr‖ ≤ a*b*r n := ht.trans
      (mul_le_mul (mul_le_mul (hA n) (hB n) (norm_nonneg _) ha)
        (hR n) (norm_nonneg _) (mul_nonneg ha hb))
    calc
      ‖cov n‖ = ‖cov n-tr+tr‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right htr _)
  exact le_of_tendsto_of_tendsto hcov.norm
    (by simpa using herr.add (hr.const_mul (a*b))) (Eventually.of_forall hbound)

end TruthMines.Results.YangMills4DMassGap.DressedFlux
