import TruthMines.BroadcastPotential.Population
import TruthMines.BroadcastPotential.Transfer

/-!
# A lower bound for the potential-optimal price of stability

For every sufficiently large n there is a strictly positive undirected
broadcast game with exactly one player at every non-root vertex in which
even the cheapest global minimizer of Rosenthal's potential costs at least
log log n / (768 log log log n) times the optimum.

This addresses the potential-optimal ratio of Kawase and Makino (2013).
The ordinary price of stability minimizes over the larger class of all
pure equilibria.
-/

namespace TruthMines.BroadcastPotential

open ShapleyNetworkDesignPoS ShapleyNetworkGame Finset Real

/-- An asymptotic lower bound with all game and minimization quantifiers
explicit. The player set is I, the root is none, and player i starts at
some i. All logarithms are natural. -/
theorem potentialOptimal_lower :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
        (G : ShapleyNetworkGame (Option I) I),
      Fintype.card I = n ∧ G.src = some ∧ (∀ i, G.dst i = none) ∧
      (∀ e ∈ G.graph.edgeSet, 0 < G.cost e) ∧ 0 < G.optSocialCost ∧
      0 < log (log (log n)) ∧
      (∃ σ : G.Profile, ∀ τ, G.rosenthalPotential σ ≤ G.rosenthalPotential τ) ∧
      ∀ σ : G.Profile, (∀ τ, G.rosenthalPotential σ ≤ G.rosenthalPotential τ) →
        G.IsPureNash σ ∧
        log (log n) / (768 * log (log (log n))) ≤ G.socialCost σ / G.optSocialCost := by
  refine ⟨capacity 1, fun n hn => ?_⟩
  obtain ⟨m, hm, hl, hu⟩ := fit n hn
  obtain ⟨a, ha⟩ := attainable hm hl
  have hp := (opt_bounds hm a).1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < log (log (log n)) := log_pos (by linarith [depth_lower hm hl])
  refine ⟨Players m a, inferInstance, inferInstance, broadcast m a, ha, rfl, fun _ => rfl,
    cost_strict hm a, hp, hlog, ?_, ?_⟩
  · classical
    let G := broadcast m a
    let _ := Fintype.ofFinite G.Profile
    obtain ⟨σ, _, hs⟩ := exists_min_image (univ : Finset G.Profile) G.rosenthalPotential univ_nonempty
    exact ⟨σ, fun τ => hs τ (mem_univ _)⟩
  intro σ hs
  have hmin : Minimum (broadcast m a) σ := hs
  refine ⟨hmin.nash, (div_le_div_iff₀ (by positivity) hp).mpr ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (loglog_estimate hm hl hu) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (broadcast_ratio hm hmin) hlog.le
  linarith

end TruthMines.BroadcastPotential
