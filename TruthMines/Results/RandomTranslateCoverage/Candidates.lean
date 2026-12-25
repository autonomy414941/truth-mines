module

public import TruthMines.Results.RandomTranslateCoverage.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite list from partial knowledge of the shifts

The order of the quantifiers matters. The witness used for concentration is
chosen before S. The list, in turn, uses only S and a fixed finite net. It
does not depend on either the witness or the unknown full set of shifts.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P S : Finset (ZMod N)) (net : Finset ℂ)

/-- All unsampled shifts detected by at least one test in a fixed net. -/
noncomputable def candidates (k r : ℝ) : Finset (ZMod N) := by
  classical
  exact net.biUnion fun z =>
    univ.filter fun b => b ∉ S ∧ r ≤ ‖discrepancy W P S b k z‖

theorem candidates_card {A k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hz : ∀ z ∈ net, ‖z‖ ≤ 1)
    (hA : 0 ≤ A) (hm : ∀ j ≠ 0, ‖phaseSum P j‖ ≤ A) :
    ((candidates W P S net k r).card : ℝ) ≤ net.card * (A ^ 2 * N / (r * k) ^ 2) := by
  classical
  unfold candidates
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun z h => list_bound W P S z hk hr hW (hz z h) hA hm _ ?_
  exact fun b hb => (mem_filter.mp hb).2

/-- Under the private contribution condition, for each b we can choose one
witness z before thinning. Every outcome S missing b and approximating the
mean at that z suffices to list b. -/
theorem witness_before_sampling {k L J t r d : ℝ}
    (hk : 0 < k) (hP : P.card ≤ k) (hL : 1 ≤ L) (hJ : 0 ≤ J)
    (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hd : DifferenceBound P J)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hr : 4 * r ≤ (1 / (2 * L)) ^ (1 / t))
    (hnet : ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ w ∈ net, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ d)
    {B : Finset (ZMod N)} (hB : PrivateSurplus W P B (k / L))
    {b : ZMod N} (hb : b ∈ B) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ S : Finset (ZMod N), b ∉ S →
      (S.card * J + P.card * (S.card * (P.card : ℝ) / N)) / k * d ≤ r →
      ‖discrepancy W P S b k z -
        ∑ R ∈ B.powerset, (subsetMass B R t : ℂ) * discrepancy W P R b k z‖ ≤ r →
      b ∈ candidates W P S net k (2 * r) := by
  classical
  obtain ⟨z, hz, hsig⟩ := hB.thinned_test hW hk hP hL ht ht' hb
  obtain ⟨w, hw, hw', hdist⟩ := hnet z hz
  refine ⟨z, hz, ?_⟩
  intro S hbs hmesh hmean
  rw [thinned_discrepancy, norm_sub_rev] at hmean
  have hwz := (discrepancy_lipschitz W P S b hW hk hJ hd hz hw').trans
    ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans hmesh)
  apply mem_biUnion.mpr
  refine ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hbs, ?_⟩⟩
  have h₁ := norm_sub_norm_le (discrepancy W P B b k (1 - t + t * z))
    (discrepancy W P S b k z)
  have h₂ := norm_sub_norm_le (discrepancy W P S b k z) (discrepancy W P S b k w)
  linarith

end TruthMines.Results.RandomTranslateCoverage
