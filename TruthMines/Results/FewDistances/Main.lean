module

public import TruthMines.Results.FewDistances.Coordinates
public import TruthMines.Core.NumberTheory.Transcendence.Packing

/-!
# A subexponential dependence on the number of distances

Swanepoel's conjecture (Discrete Math. 197–198 (1999), Conjecture 1,
arXiv:0712.0953) predicts at most (k+1)^d points in any d-dimensional
real normed space with at most k positive distances. The general upper
bounds include 2^(kd) there and k^O(d·3^d) in Polyanskii (Discrete Math.
340 (2017), Theorem 2, arXiv:1610.04400). Here we obtain
(k+1)^O(d√k), improving both for e.g. k = d tending to infinity.

The proof packs the points in a product of O(√k) copies of the original
space at a radius polynomial in k. The number of factors comes from
charging conflicts among scales to consecutive gaps in the distance list.
-/

@[expose] public section

namespace TruthMines.FewDistances
open Finset

/-- Uniform over all norms and all ratios between the distances. -/
theorem few_distances_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) (k : ℕ) (hk : 1 ≤ k)
    (hS : #(distances S) ≤ k) :
    #S ≤ (1 + 4 * (k+1)^8) ^ (((12*k).sqrt + 1) * Module.finrank ℝ E) := by
  let K : ℝ := k + 1
  have hK : 2 ≤ K := by
    have e : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold K
    linarith
  obtain ⟨I, F, hI, hb, hs⟩ := separated_image hS (K := K) rfl hK
  have h := Core.NumberTheory.Transcendence.Packing.card_le
    (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 ≤ K ^ 8) S F 0
    (by simpa only [dist_zero_right] using hb) (fun _ hx _ hy hn => hs _ hx _ hy hn)
  have dim : Module.finrank ℝ (I → E) = #I * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
  rw [dim, show 1 + 2 * K ^ 8 / (1 / 2) = 1 + 4 * K ^ 8 by ring] at h
  have hp : (1 : ℝ) ≤ 1 + 4 * K ^ 8 := by exact le_add_of_nonneg_right (by positivity)
  have e := h.trans (pow_le_pow_right₀ hp (Nat.mul_le_mul_right (Module.finrank ℝ E) hI))
  unfold K at e
  exact_mod_cast e

end TruthMines.FewDistances
