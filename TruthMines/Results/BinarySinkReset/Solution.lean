module

public import TruthMines.Results.BinarySinkReset.Statement
import TruthMines.Results.BinarySinkReset.Range
import TruthMines.Results.BinarySinkReset.Reach

/-!
# Proofs for Binary Reset Thresholds with a Sink
-/

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.BinarySinkReset

private lemma lower_full (m : ℕ) {k : ℕ} (hk : 0 < k) (hd : 4 ∣ k) :
    (m + 10) * k + 5 * m + 16 ≤ ((engine m).machine k).resetThreshold := by
  obtain ⟨w, hw, z, hz⟩ :=
    ((engine m).machine k).exists_resetWord_of_isSynchronizing (resettable m k)
  have he : z = sink (Place m) k :=
    (hz (sink _ k)).symm.trans ((engine m).sink_eval w)
  subst z
  obtain ⟨u, hu, hr⟩ := (engine m).compress hk hd w univ (fun x _ => hz (home k x))
  have hl : live m u = ∅ := hr _ (subset_univ _) (notMem_erase _ _)
  have hc : (univ : Live m).card = m + 10 := by simp [Place]; omega
  rw [hc, hw] at hu
  have := corridor_bound hl
  omega

private lemma optimize (m k : ℕ) (hl : m + 1 ≤ k) (hu : k ≤ m + 9) :
    (m + k + 10) ^ 2 + 10 * (m + k + 10) ≤ 4 * ((m + 10) * k + 5 * m + 16) + 127 := by
  have hp : (0 : ℤ) ≤ ((m : ℤ) + 9 - k) * ((k : ℤ) - m - 1) := mul_nonneg (by omega) (by omega)
  zify
  nlinarith

public theorem binary_sink_threshold : Claim.binary_sink_threshold := by
  intro n hn
  let k := 4 * ((n - 2) / 8)
  let m := n - k - 10
  have he : n = m + k + 10 := by unfold m k; omega
  have hk : 0 < k := by unfold k; omega
  have hl : m + 1 ≤ k := by unfold m k; omega
  have hu : k ≤ m + 9 := by unfold m k; omega
  refine ⟨m, k, ?_, (engine m).sink_step, resettable m k, ?_⟩
  · simp [State, Place]
    omega
  rw [he]
  have := lower_full m hk (show 4 ∣ k from ⟨_, rfl⟩)
  exact (optimize m k hl hu).trans (by omega)

end TruthMines.Results.BinarySinkReset
