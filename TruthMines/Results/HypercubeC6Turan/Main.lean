module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.NormNum
public import TruthMines.Results.HypercubeC6Turan.Averaging

/-!
# Headline Upper Bounds on the Hypercube `C₆` Edge Turán Density

This module derives the clean finite-`n` and asymptotic upper bounds for `C₆`-free subgraphs of the
`n`-dimensional hypercube `Qₙ` from the exact 4-cube flag-algebra / Kronecker SDP certificate in
`TruthMines.Results.HypercubeC6Turan.Averaging`:

* `hypercube_c6_edge_density_le_exact_const`: for every `n ≥ 4` and `C₆`-free subgraph `G ≤ Qₙ`,
  `edgeDensity G ≤ 36037459 / 100663296 + 228 / (n - 3)`.
* `hypercube_c6_edge_density_le`: for every `n ≥ 4`, `edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`.
* `hypercube_c6_edge_density_lt_baber`: for every `n ≥ 29347`, `edgeDensity G < 36577 / 100000`,
  strictly improving Baber (2012, `arXiv:1201.3587`, Theorem 4.1).
* `hypercube_c6_edge_density_lt_prior_lean`: for every `n ≥ 33047`, `edgeDensity G < 3649 / 10000`.
* `hypercube_c6_edge_density_lt_strict`: for every `n ≥ 24000000000`, `edgeDensity G < 179 / 500`.
* `hypercube_c6_asymptotic_exact_bound`: `∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ G, IsC6Free G → edgeDensity G < 36037459 / 100663296 + ε` (yielding `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`).
* `hypercube_c6_asymptotic_bound`: `∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ G, IsC6Free G → edgeDensity G < 179 / 500 + ε`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC6Turan

/-- Exact-constant finite-`n` upper bound: for every `n ≥ 4` and every `C₆`-free subgraph
`G ≤ Qₙ`, `edgeDensity G ≤ TARGET_NUM / DENOM + 228 / (n - 3)`, where
`TARGET_NUM / DENOM = 36037459 / 100663296 < 179 / 500`. -/
theorem hypercube_c6_edge_density_le_exact_const {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤ (TARGET_NUM : ℝ) / (DENOM : ℝ) + 228 / ((n : ℝ) - 3) := by
  have hex := hypercube_c6_edge_density_exact hn hG
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hS2 : (0 : ℝ) < (SCALE_S2 : ℝ) := by unfold SCALE_S2; norm_num
  have h1 : (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) ≤
      (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
    apply div_le_div_of_nonneg_left (by unfold G_DIRTY; norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hS2)
  have h2 : (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) ≤
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) := by
    apply div_le_div_of_nonneg_left (by unfold D1_INT; norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hS2)
  have hcoeff : ((G_DIRTY : ℝ) + (D1_INT : ℝ) + (D2_INT : ℝ)) / (SCALE_S2 : ℝ) ≤ 228 := by
    unfold G_DIRTY D1_INT D2_INT SCALE_S2
    norm_num
  have htail :
      (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
      (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) ≤ 228 / ((n : ℝ) - 3) := by
    have hsum :
        (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
        (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) +
        (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) =
        (((G_DIRTY : ℝ) + (D1_INT : ℝ) + (D2_INT : ℝ)) / (SCALE_S2 : ℝ)) / ((n : ℝ) - 3) := by
      field_simp
    rw [hsum]
    exact div_le_div_of_nonneg_right hcoeff (le_of_lt hn3)
  linarith

/-- Clean finite-`n` upper bound: for every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`. -/
theorem hypercube_c6_edge_density_le {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤ (179 : ℝ) / 500 + 228 / ((n : ℝ) - 3) := by
  have h1 := hypercube_c6_edge_density_le_exact_const hn hG
  have hc : (TARGET_NUM : ℝ) / (DENOM : ℝ) ≤ (179 : ℝ) / 500 := by
    unfold TARGET_NUM DENOM
    norm_num
  linarith

/-- Finite-`n` strict improvement over Baber (2012, `arXiv:1201.3587`, Theorem 4.1, `0.36577`):
every `C₆`-free subgraph of `Qₙ` with `n ≥ 29347` has edge density strictly below `36577 / 100000`. -/
theorem hypercube_c6_edge_density_lt_baber {n : ℕ} (hn : 29347 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (36577 : ℝ) / 100000 := by
  have h1 := hypercube_c6_edge_density_le (by omega) hG
  have hnR : (29347 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have htail : 228 / ((n : ℝ) - 3) < (777 : ℝ) / 100000 := by
    rw [div_lt_div_iff₀ hn3 (by norm_num)]
    linarith
  linarith

/-- Finite-`n` strict improvement over `3649 / 10000 = 0.3649`: every `C₆`-free subgraph of `Qₙ`
with `n ≥ 33047` has edge density strictly below `3649 / 10000`. -/
theorem hypercube_c6_edge_density_lt_prior_lean {n : ℕ} (hn : 33047 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (3649 : ℝ) / 10000 := by
  have h1 := hypercube_c6_edge_density_le (by omega) hG
  have hnR : (33047 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have htail : 228 / ((n : ℝ) - 3) < (69 : ℝ) / 10000 := by
    rw [div_lt_div_iff₀ hn3 (by norm_num)]
    linarith
  linarith

/-- Strict finite-`n` bound below `179 / 500 = 0.358`: because the exact certified constant
`36037459 / 100663296` lies strictly below `179 / 500`, every `C₆`-free subgraph of `Qₙ` with
`n ≥ 24000000000` has edge density strictly less than `179 / 500`. -/
theorem hypercube_c6_edge_density_lt_strict {n : ℕ} (hn : 24000000000 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (179 : ℝ) / 500 := by
  have h1 := hypercube_c6_edge_density_le_exact_const (by omega) hG
  have hnR : (24000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hgap : 228 / ((n : ℝ) - 3) < (179 : ℝ) / 500 - (TARGET_NUM : ℝ) / (DENOM : ℝ) := by
    have hval : (179 : ℝ) / 500 - (TARGET_NUM : ℝ) / (DENOM : ℝ) = (121 : ℝ) / 12582912000 := by
      unfold TARGET_NUM DENOM
      norm_num
    rw [hval, div_lt_div_iff₀ hn3 (by norm_num)]
    linarith
  linarith

/-- Eventual strict finite-`n` upper bound `edgeDensity G < 179 / 500 = 0.358`
(for all `n ≥ 24000000000`). Combined with `hypercube_c6_asymptotic_exact_bound`, this yields
`π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`. -/
theorem hypercube_c6_eventually_lt :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (179 : ℝ) / 500 :=
  ⟨24000000000, fun _ hn _ _ hG => hypercube_c6_edge_density_lt_strict hn hG⟩

/-- Exact-constant `ε`-form asymptotic upper bound `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`. -/
theorem hypercube_c6_asymptotic_exact_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (TARGET_NUM : ℝ) / (DENOM : ℝ) + ε := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((228 : ℝ) / ε)
  refine ⟨M + 4, fun n hn G _ hG => ?_⟩
  have hle := hypercube_c6_edge_density_le_exact_const (by omega) hG
  have hnM : (M : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hgt : (228 : ℝ) / ε < (n : ℝ) - 3 := by linarith
  have htail : (228 : ℝ) / ((n : ℝ) - 3) < ε := by
    rw [div_lt_iff₀ hn3]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  linarith

/-- Standard `ε`-form asymptotic upper bound `π_e(C₆) ≤ 179 / 500 = 0.358`. -/
theorem hypercube_c6_asymptotic_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (179 : ℝ) / 500 + ε := by
  intro ε hε
  refine ⟨24000000000, fun n hn G _ hG => ?_⟩
  have hlt := hypercube_c6_edge_density_lt_strict hn hG
  linarith

end TruthMines.Results.HypercubeC6Turan
