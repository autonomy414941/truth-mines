import TruthMines.ShapleyPoSLogLog.Charging

/-!
# O(log log n) Price of Stability for General Undirected Shapley Network Design Games

This module combines the band potential inequality (`Charging.band_potential_inequality`) with the
close-squared threshold recurrence (`Recurrence.close_squared_threshold_recurrence`) to establish
an unconditional `O(log log n)` upper bound on:

1. the social cost of every global minimizer of Rosenthal's potential
   (`rosenthalMinimizer_socialCost_le_logLog`),
2. the best pure Nash equilibrium social cost (`bestNashSocialCost_le_logLog`), and
3. the price of stability (`priceOfStability_le_logLog` and
   `exists_const_priceOfStability_le_logLog`),

for all general undirected Shapley network design games (`TruthMines.ShapleyNetworkDesignPoS.ShapleyNetworkGame`)
with arbitrary terminal pairs `(s_i, t_i)`.

This improves Mamageishvili's `O((log log n)^2)` bound (arXiv:2612.09624, Theorem 2) to
`O(log log n)`. For the potential-minimizer ratio (`socialCost σ / OPT`), this matches
this repository's `Omega(log log n / log log log n)` lower bound
(`TruthMines.BroadcastPotential.potentialOptimal_lower`, merged PR #724) up to a
`log log log n` factor (improving Kawase–Makino's `Omega(sqrt(log log n))` lower bound);
for the ordinary price of stability over all pure Nash equilibria, the best known lower bound
for general terminal pairs remains a constant. The explicit constant `shapleyPoSConst` is not
optimized.
-/

namespace TruthMines.ShapleyPoSLogLog

open scoped BigOperators
open SimpleGraph TruthMines.ShapleyNetworkDesignPoS

/-- The explicit universal constant `C` in the `O(log log n)` price-of-stability upper bound. -/
noncomputable def shapleyPoSConst : ℝ :=
  let C : ℝ := (2 : ℝ) ^ 38 + 200
  20 * C * C + 8 * C * (5 : ℝ) + 24 * C

lemma shapleyPoSConst_pos : 0 < shapleyPoSConst := by
  unfold shapleyPoSConst
  norm_num

section MainTheorems

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Every finite Shapley network design game admits a global minimizer of Rosenthal's potential. -/
theorem exists_rosenthalMinimizer (G : ShapleyNetworkGame V Player) :
    ∃ σ : G.Profile, ∀ ρ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential ρ := by
  classical
  let _ : Fintype G.Profile := Fintype.ofFinite G.Profile
  obtain ⟨σ₀, _⟩ := G.exists_isPureNash
  have hne : (Finset.univ : Finset G.Profile).Nonempty := ⟨σ₀, Finset.mem_univ σ₀⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset G.Profile)
    G.rosenthalPotential hne
  exact ⟨σ, fun ρ ↦ hmin ρ (Finset.mem_univ ρ)⟩

/-- **Main social-cost bound for global potential minimizers**:
For every undirected Shapley network design game `G` with `n` players, every global minimizer `σ`
of Rosenthal's potential satisfies
`socialCost σ ≤ shapleyPoSConst * logLogScale n * socialCost τ`
for every feasible profile `τ`. -/
theorem rosenthalMinimizer_socialCost_le_logLog
    (G : ShapleyNetworkGame V Player) (σ τ : G.Profile)
    (hmin : ∀ ρ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential ρ) :
    G.socialCost σ ≤ shapleyPoSConst * logLogScale (Fintype.card Player) * G.socialCost τ := by
  classical
  set n : ℕ := Fintype.card Player
  have hℓ1 : 1 ≤ logLogScale n := one_le_logLogScale n
  have hsc_nn : 0 ≤ G.socialCost τ := G.socialCost_nonneg τ
  have hrhs_nn : 0 ≤ shapleyPoSConst * logLogScale n * G.socialCost τ :=
    mul_nonneg (mul_nonneg shapleyPoSConst_pos.le (by linarith)) hsc_nn
  by_cases hn0 : n = 0
  · have hσ0 : G.socialCost σ = 0 := by
      unfold ShapleyNetworkGame.socialCost
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hpos : 0 < G.edgeLoad σ e := (Finset.mem_filter.mp he).2
      have hle : G.edgeLoad σ e ≤ n := by
        unfold ShapleyNetworkGame.edgeLoad
        exact (Finset.card_filter_le _ _).trans (by simp [n])
      omega
    rw [hσ0]; exact hrhs_nn
  · have hload_le : ∀ e ∈ G.graph.edgeFinset, G.edgeLoad σ e ≤ n := by
      intro e _
      unfold ShapleyNetworkGame.edgeLoad
      exact (Finset.card_filter_le _ _).trans (by simp [n])
    have hC1 : (1 : ℝ) ≤ (2 : ℝ) ^ 38 + 200 := by norm_num
    have hrec := close_squared_threshold_recurrence
      (E := G.graph.edgeFinset) (cost := G.cost) (hcost := fun e _ ↦ G.cost_nonneg e)
      (load := G.edgeLoad σ) (n := n) (hload := hload_le)
      (OPT := G.socialCost τ) (C := (2 : ℝ) ^ 38 + 200) (hOPT := hsc_nn) (hC := hC1)
      (K := 5) (hK := by norm_num)
      (hband := fun G_thr hG1 hGn ↦ band_potential_inequality G σ τ hmin G_thr hG1 hGn)
    have hsc_eq : G.socialCost σ =
        ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 1 ≤ G.edgeLoad σ e), G.cost e := rfl
    rw [hsc_eq]
    simpa [shapleyPoSConst] using hrec

/-- **Best pure Nash social cost bound**:
For every undirected Shapley network design game `G` with `n` players,
`bestNashSocialCost G ≤ shapleyPoSConst * logLogScale n * optSocialCost G`. -/
theorem bestNashSocialCost_le_logLog (G : ShapleyNetworkGame V Player) :
    G.bestNashSocialCost ≤
      shapleyPoSConst * logLogScale (Fintype.card Player) * G.optSocialCost := by
  obtain ⟨τ, hτ⟩ := G.exists_optSocialCost_eq
  obtain ⟨σ, hmin⟩ := exists_rosenthalMinimizer G
  have hNash : G.IsPureNash σ := isPureNash_of_rosenthalMinimizer G σ hmin
  have hbest_le : G.bestNashSocialCost ≤ G.socialCost σ := by
    unfold ShapleyNetworkGame.bestNashSocialCost
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨ρ, _, rfl⟩
      exact G.socialCost_nonneg ρ
    · exact ⟨σ, hNash, rfl⟩
  rw [← hτ]
  exact hbest_le.trans (rosenthalMinimizer_socialCost_le_logLog G σ τ hmin)

/-- **O(log log n) Price of Stability upper bound** for general undirected Shapley network design
games with arbitrary terminal pairs. -/
theorem priceOfStability_le_logLog (G : ShapleyNetworkGame V Player) :
    G.priceOfStability ≤ shapleyPoSConst * logLogScale (Fintype.card Player) := by
  unfold ShapleyNetworkGame.priceOfStability
  obtain ⟨τ, hτ⟩ := G.exists_optSocialCost_eq
  have hopt_nn : 0 ≤ G.optSocialCost := by rw [← hτ]; exact G.socialCost_nonneg τ
  have hℓ1 : 1 ≤ logLogScale (Fintype.card Player) := one_le_logLogScale (Fintype.card Player)
  have hrhs_nn : 0 ≤ shapleyPoSConst * logLogScale (Fintype.card Player) :=
    mul_nonneg shapleyPoSConst_pos.le (by linarith)
  rcases eq_or_lt_of_le hopt_nn with h0 | hpos
  · rw [← h0, div_zero]; exact hrhs_nn
  · rw [div_le_iff₀ hpos]
    exact bestNashSocialCost_le_logLog G

end MainTheorems

/-- **Unfolded existential form of the O(log log n) Price of Stability upper bound**:
There exists a universal constant `C > 0` such that every general undirected Shapley network
design game `G` with `n` players satisfies
`priceOfStability G ≤ C * log (log (n + 3) + 2)`. -/
theorem exists_const_priceOfStability_le_logLog :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
        (G : ShapleyNetworkGame V Player),
        G.priceOfStability ≤ C * Real.log (Real.log ((Fintype.card Player : ℝ) + 3) + 2) :=
  ⟨shapleyPoSConst, shapleyPoSConst_pos, fun G ↦ priceOfStability_le_logLog G⟩

end TruthMines.ShapleyPoSLogLog
