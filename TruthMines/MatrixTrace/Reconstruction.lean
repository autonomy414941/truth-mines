module

public import TruthMines.MatrixTrace.Decoder
public import TruthMines.CircularTrace.Budget

/-!
# Quasipolynomial sample complexity for worst-case matrix trace reconstruction

The comparison is Zhong and Zhang, Trace reconstruction of matrices
and hypermatrices, Theorem 1.1(1), arXiv:2407.11795. Their bound for
binary square matrices is exp(O(n^(3/7) (log n)^(10/3))).

We allow row marks to carry triangular states on a common column mask.
The first unequal row supplies a small nonzero signal. The induction on
rows amplifies this distinction at the cost of a polynomial in log n
in both ranks. A joint inverse and bounded empirical tests then give one
decoder. The theorem concerns sample complexity only.
-/

@[expose] public section

namespace TruthMines.MatrixTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace CircularTrace

open Filter
open scoped Classical

/-- For every fixed deletion probability in (0,1), at all sufficiently
large side lengths, one deterministic decoder recovers every binary
square matrix with failure probability at most exp(-n²) from at most
exp(25 (log n)^266) independent submatrix traces. -/
theorem matrix_trace_reconstruction (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (D : List Grid → Grid),
      (m:ℝ) ≤ exp (25*(log n)^266) ∧ ∀ U, Square n U →
        prob (sample (submatrix p n U) m) (fun u => D u ≠ U) ≤ exp (-(n:ℝ)^2) := by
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

end

end TruthMines.MatrixTrace
