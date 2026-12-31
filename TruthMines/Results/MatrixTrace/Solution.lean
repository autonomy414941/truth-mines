module

public import TruthMines.Results.MatrixTrace.Statement
import TruthMines.Results.MatrixTrace.Decoder
import TruthMines.Results.CircularTrace.Budget

/-!
# Proofs for quasipolynomial worst-case matrix trace reconstruction
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.MatrixTrace

open Finset Real Filter AverageTrace CircularTrace
open scoped Classical

/-- For every fixed deletion probability in (0,1), at all sufficiently
large side lengths, one deterministic decoder recovers every binary
square matrix with failure probability at most exp(-n²) from at most
exp(25 (log n)^266) independent submatrix traces. -/
public theorem matrix_trace_reconstruction : Claim.matrix_trace_reconstruction := by
  intro p
  filter_upwards [horizon_eventually p,(tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0)).eventually
    (horizon_eventually p)] with n hn hs
  obtain ⟨R,H⟩ := hn
  obtain ⟨T,H'⟩ := hs
  let L := 5*(log n)^266
  have hh : log n ≤ (log n)^266 := by simpa using H.power (show 1 ≤ 266 by decide)
  have hl : 1 ≤ L := by unfold L; linarith [H.one]
  have hl' : log (↑(n^2:ℕ):ℝ) ≤ L := by
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
    unfold L
    linarith [H.pos]
  obtain ⟨D,hD⟩ := finite_decoder (candidates n n) (submatrix p n)
    (zero_le_one.trans hl) (count L) (fun _ hx _ hy hn =>
      test H (candidate_iff.mp hx) (candidate_iff.mp hy) hn)
  refine ⟨count L,D,(count_bound hl).trans_eq (by unfold L; ring_nf),fun U hu => ?_⟩
  have hc : ((candidates n n).card:ℝ) ≤ 2^(n^2) := by
    rw [sq,pow_mul]
    exact_mod_cast candidate_card n n
  have ht := risk_bound H' hl'
  rw [Nat.cast_pow] at ht
  exact (hD U (candidate_iff.mpr hu)).trans (le_trans (by gcongr) ht)

end TruthMines.Results.MatrixTrace
