module

public import TruthMines.SyncTrace.Finite
public import TruthMines.SyncTrace.Moments
public import TruthMines.SyncTrace.Tail

/-!
# Quasipolynomial worst-case trace reconstruction over oblivious synchronization channels

Each input bit independently emits a random binary word. The decoder sees
only the concatenation. Correlations within one emission are unrestricted.
For background see Cheraghchi, Downs, Ribeiro and Veliche, arXiv:2102.09490,
Sections 1.3 and 1.4. Our signal condition is nonvanishing contrast at one.

The source separation uses the frequency induction in AverageTrace.
Inverting a random block uses a scalar length equation and a triangular
system for the two forcing terms. Off-diagonal errors caused by earlier
letters in the same block always have lower rank.
-/

@[expose] public section

namespace TruthMines.SyncTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate


open Filter

/-- For every fixed binary block channel with a common length law,
a finite positive exponential moment and different expected one counts,
one deterministic decoder for each sufficiently large length n works
simultaneously for all words of that length. It uses at most
exp(11 (log n)^131) independent traces and has exponentially small error.
This is a sample bound, with no bound on decoding time. -/
theorem sync_trace_reconstruction (D : BlockChannel) (h : D.Light)
    (hne : D.ones 0 ≠ D.ones 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (decode : List Bits → Bits),
      (k:ℝ) ≤ exp (11*(log n)^131) ∧ ∀ x : Bits, x.length = n →
        D.failure x k decode ≤ exp (-(a*n)) := by
  obtain ⟨H,hH,hr⟩ := h.regular hne
  obtain ⟨c,K,hc,_,ht⟩ := h.exponential
  obtain ⟨a,ha,hs⟩ := BlockChannel.exponential_sum hc
  refine ⟨a,ha,?_⟩
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hr,hs,finite_eventually H hH,BlockChannel.log_power_small hc,
    hh.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 1),
    hh.eventually (eventually_ge_atTop K)] with n hn he hf hu h₀ hl hK
  obtain ⟨decode,hd⟩ := hf.2 _ hn
  refine ⟨samples (log n),decode,hf.1,fun x hx => ?_⟩
  have hb := D.batch_compare (F := fun u => flag (decode u ≠ x))
    (fun _ => ⟨flag_pos _,flag_le _⟩) x (samples (log n)) n
  rw [hx] at hb
  exact hb.trans ((add_le_add (hd x hx)
    (BlockChannel.discard_le h₀ hl hu hf.1 hK (ht n))).trans he)

end

end TruthMines.SyncTrace
