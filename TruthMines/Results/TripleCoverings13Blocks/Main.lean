module

public import TruthMines.Results.TripleCoverings13Blocks.DagSoundness
public import TruthMines.Results.TripleCoverings13Blocks.AffineAttainment

/-!
# Thirteen-Block Triple-Covering Obstruction and Infinite Fourteen-Block Attainment

Combines the continuous Carathéodory support compression (`SupportCompression.lean`), the
seven-light six-heavy weight-profile reduction (`WeightProfile.lean`), the kernel-evaluated
refutation DAGs and their soundness theorem (`DagSoundness.lean`), and the fourteen-block
fiber-lifted affine plane coverings (`AffineAttainment.lean`) to establish:

1. **`fractional_13_block_obstruction`**: Every three-wise intersecting support family `S` on
   `Fin 13` with label capacities at most `K` (`0 < K`) has total weight strictly below
   `52 / 27 * K`.
2. **`density_13_block_bound`**: Every triple covering of `Fin v` by `b ≤ 13` blocks of size
   `k` (`3 ≤ k ≤ v`) satisfies `27 * v < 52 * k`.
3. **`coveringNumber3_eq_14`** and **`coveringNumber3_two_mul_sub_eq_14`**: For every
   `c ≥ 2` and `27 * c ≤ 2 * k`, `coveringNumber3 (2 * k - c) k = 14`.
4. **`coveringNumber3_79_41`**: `coveringNumber3 79 41 = 14` (`C(79, 41, 3) = 14`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

open Finset

/-- No three-wise intersecting support family on thirteen labels with per-label load at most `K`
(`0 < K`) can achieve total weight `(52 / 27) * K` or larger. -/
theorem fractional_13_block_obstruction
    {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ}
    (h3 : IsThreeWiseIntersecting S) (hfeas : IsFeasibleWeighting S w K) (hK : 0 < K) :
    ∑ s ∈ S, w s < (52 : ℝ) / 27 * K := by
  by_contra hnot
  have hge : (52 : ℝ) / 27 * K ≤ ∑ s ∈ S, w s := le_of_not_gt hnot
  rcases compress_to_13_positive_supports h3 hfeas hK hge with
    ⟨S_opt, w_opt, hcard, hnorm⟩
  rcases seven_light_six_heavy_reduction hnorm hcard with ⟨L, C, hprof⟩
  exact no_valid_seven_light_six_heavy_profile L C hprof

/-- Every triple covering of `Fin v` by `b ≤ 13` blocks of size `k` (`3 ≤ k ≤ v`) satisfies
`27 * v < 52 * k`. -/
theorem density_13_block_bound {v k b : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hb : b ≤ 13)
    {blocks : Fin b → Finset (Fin v)} (hcov : IsTripleCovering v k b blocks) :
    27 * v < 52 * k := by
  rcases tripleCovering_induces_feasibleWeighting hk hkv hb hcov with
    ⟨S, w, h3, hfeas, hsum⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlt := fractional_13_block_obstruction h3 hfeas hk_pos
  rw [hsum] at hlt
  have hmul : (27 : ℝ) * (v : ℝ) < (52 : ℝ) * (k : ℝ) := by linarith
  exact_mod_cast hmul

/-- Whenever `3 ≤ k`, `k ≤ v ≤ 2 * k - 2`, and `52 * k ≤ 27 * v`, at least fourteen blocks are
required to cover all triples of `Fin v`. -/
theorem coveringNumber3_ge_14 {v k : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hv : v ≤ 2 * k - 2) (hdens : 52 * k ≤ 27 * v) :
    14 ≤ coveringNumber3 v k := by
  apply le_coveringNumber3_of_forall_not
  · rcases exists_14_block_covering hk hkv hv with ⟨blocks, hcov⟩
    exact ⟨14, blocks, hcov⟩
  · intro b hb blocks hcov
    have hlt := density_13_block_bound hk hkv (by omega) hcov
    omega

/-- Exact fourteen-block covering number throughout the density window
`52 * k ≤ 27 * v` with `k ≤ v ≤ 2 * k - 2` (`3 ≤ k`). -/
theorem coveringNumber3_eq_14 {v k : ℕ}
    (hk : 3 ≤ k) (hkv : k ≤ v) (hv : v ≤ 2 * k - 2) (hdens : 52 * k ≤ 27 * v) :
    coveringNumber3 v k = 14 :=
  le_antisymm (coveringNumber3_le_14 hk hkv hv)
    (coveringNumber3_ge_14 hk hkv hv hdens)

/-- For all integers `c ≥ 2` and `k` satisfying `27 * c ≤ 2 * k`, the triple-covering number
`C(2k - c, k, 3)` (`coveringNumber3 (2 * k - c) k`) is equal to `14`. -/
theorem coveringNumber3_two_mul_sub_eq_14 {c k : ℕ}
    (hc : 2 ≤ c) (hck : 27 * c ≤ 2 * k) :
    coveringNumber3 (2 * k - c) k = 14 :=
  coveringNumber3_eq_14 (by omega) (by omega) (by omega) (by omega)

theorem fractional13BlockObstruction_aux : Claim.fractional13BlockObstruction :=
  fun _ _ _ h3 hfeas hK => fractional_13_block_obstruction h3 hfeas hK

theorem coveringNumber3_2kMinusC_eq_14_aux : Claim.coveringNumber3_2kMinusC_eq_14 :=
  fun _ _ hc hck => coveringNumber3_two_mul_sub_eq_14 hc hck

theorem coveringNumber3_79_41_aux : Claim.coveringNumber3_79_41 := by
  simpa [Claim.coveringNumber3_79_41] using coveringNumber3_two_mul_sub_eq_14 (c := 3) (k := 41) (by decide) (by decide)

end TruthMines.Results.TripleCoverings13Blocks
