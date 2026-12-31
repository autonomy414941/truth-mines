module

public import TruthMines.Results.HyperTrace.Statement
import TruthMines.Results.HyperTrace.Separation
import TruthMines.Results.HyperTrace.Candidates
import TruthMines.Results.MatrixTrace.Decoder

/-!
# Proofs for quasipolynomial worst-case hypermatrix trace reconstruction
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.HyperTrace

open Finset Real Filter AverageTrace MatrixTrace CircularTrace
open scoped ComplexConjugate Classical

private lemma large_enough {p : Parameter} {d n R : ℕ} {S : ℝ}
    (h : Horizon p n R S) (hd : 1 ≤ d) :
    10 ≤ (↑(n^d:ℕ):ℝ) ∧ 100 ≤ 3*S^degree d ∧ (↑(n^d:ℕ):ℝ) ≤ exp (3*S^degree d) := by
  have he : d+1 ≤ degree d := by unfold degree; omega
  have hh : S ≤ S^degree d := by simpa using h.power (show 1 ≤ degree d by omega)
  have hn : (n:ℝ) ≤ (n:ℝ)^d := by simpa using h.power_s hd
  rw [Nat.cast_pow]
  refine ⟨by linarith [h.large,h.self],by linarith [h.large],?_⟩
  have ht : (d:ℝ) ≤ S^d := by
    refine le_trans (b := (2:ℝ)^d) ?_ (pow_le_pow_left₀ (by norm_num) (by linarith [h.large]) _)
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hx := mul_le_mul_of_nonneg_right ht h.pos.le
  rw [← pow_succ] at hx
  rw [← h.exponent d,exp_le_exp]
  linarith [h.power he,h.pos]

/-- At every fixed deletion probability in (0,1), the side-length
threshold is independent of the dimension. The decoder sees only
the nested lists of surviving bits. -/
public theorem hypermatrix_trace_reconstruction : Claim.hypermatrix_trace_reconstruction := by
  intro p
  filter_upwards [horizon_eventually p] with n hn
  obtain ⟨R,H⟩ := hn
  intro d hd
  let L := 3*(log n)^degree d
  obtain ⟨hs,hl,hb⟩ := large_enough H hd
  have hl' : 1 ≤ L := by unfold L; linarith
  obtain ⟨D,hD⟩ := finite_decoder (pool n d) (slices p n d)
    (zero_le_one.trans hl') (count L) (fun _ hx _ hy hn =>
      test H (pool_iff.mp hx) (pool_iff.mp hy) hn)
  refine ⟨count L,D,(count_bound hl').trans_eq (by unfold L degree; ring_nf),fun X hx => ?_⟩
  have hc : ((pool n d).card:ℝ) ≤ 2^(n^d) := by exact_mod_cast pool_card n d
  have ht := finite_risk hs hl hb
  rw [Nat.cast_pow] at ht
  exact (hD X (pool_iff.mpr hx)).trans (le_trans (by gcongr) ht)

end TruthMines.Results.HyperTrace
