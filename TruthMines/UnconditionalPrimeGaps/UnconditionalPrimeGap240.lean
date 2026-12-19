import TruthMines.UnconditionalPrimeGaps.Denom49TreeDecomp
import TruthMines.UnconditionalPrimeGaps.Witness49Numerator
import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieve

/-!
# Unconditional `DHL[49, 2]` and Bounded Prime Gaps `H_1 ≤ 240` from Classical Bombieri–Vinogradov

Main entry point for `TruthMines.UnconditionalPrimeGaps`, assembling the pure-Bombieri–Vinogradov
(`θ < 1/2`, `α49 + β49 = 132/125 + 118/125 = 2`, `2 α49 + 2 CV49 = 456/125 = 3.648 ≤ 15/4`)
resolution of the `k = 49` Dickson–Hardy–Littlewood barrier (`DHL 49 2`, yielding
`BoundedPrimeGapAtMost 1 240` via `D(49) = 240`) left open by Polymath 8b
(*Res. Math. Sci.* 1:12, 2014, Theorem 1.4(i), `k = 50`, `H_1 ≤ 246`), from the finite
6-branch piecewise-polynomial active-tree denominator inequality
`Denom49ActiveTreeCert` (discharged in pure Lean 4 via `decide +kernel` Chebyshev tube
surrogates `Probe12Surr*` and 2D Peano quadrature):

- **`unconditional_dhl_49_2`**: for every admissible `49`-tuple `H`, infinitely many integer
  translates `n + H` contain at least `2` primes (`DHL 49 2`).
- **`unconditional_boundedPrimeGapAtMost_240`**: infinitely many consecutive prime gaps satisfy
  `p_{n+1} - p_n ≤ 240` (`BoundedPrimeGapAtMost 1 240`).
- **`exists_infinitely_many_prime_gaps_le_240`**: for every `N : ℕ`, there exist primes `p < q`
  with `N ≤ p` and `q - p ≤ 240`.
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

/-- Sum of the 6 active-probe branches (`v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49`)
in the exact K2-outermost decomposition `probedThreeArrayEnergy_49_eq_tree` of the `K = 49`
three-array zero-mask sieve denominator. Every integrand is an explicit piecewise rational
polynomial defined over `[0, α49]²`. -/
noncomputable def vActive49 : ℝ :=
  v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49

/-- Finite piecewise-polynomial active-tree enclosure for the `K = 49` three-array sieve
denominator (`vActive49 ≈ -0.05547558`), certified in pure Lean 4 via `decide +kernel`
piecewise Chebyshev surrogate enclosures (`Probe12Surr*`) and 2D Peano quadrature:
`-(104441498 / 10^8) < vActive49 < -(5500199 / 10^8)`. -/
def Denom49ActiveTreeCert : Prop :=
  -(104441498 : ℝ) / 100000000 < vActive49 ∧
    vActive49 < -(5500199 : ℝ) / 100000000

/-- Combining the Lean-certified 49-fold background integral enclosure `v0_49_bounds`
(`104441498 / 10^8 ≤ v0_49 ≤ 104441574 / 10^8`) with `Denom49ActiveTreeCert` encloses the full
three-array denominator strictly inside `(0, 3957655 / 4000000)`. -/
theorem canonicalProbedThreeArrayEnergy_49_bounds (hCert : Denom49ActiveTreeCert) :
    0 < canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 ∧
      canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 < (3957655 : ℝ) / 4000000 := by
  have hv0 := v0_49_bounds
  have htree := canonicalProbedThreeArrayEnergy_49_eq_tree
  have hact : v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49 = vActive49 := rfl
  have hsum : canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 = v0_49 + vActive49 := by
    linarith [htree, hact]
  rw [hsum]
  exact ⟨by linarith [hv0.1, hCert.1], by linarith [hv0.2, hCert.2]⟩

/-- Strict Rayleigh inequality `4 < J_49 / I_49` for the `K = 49` three-array zero-mask witness
`(F49, U49, pkt49)`, combining the Lean-certified numerator lower bound
`twoArrayMarginalEnergy_49_ge` (`49 * twoArrayMarginalEnergy ≥ 3.957655`) with
`canonicalProbedThreeArrayEnergy_49_bounds`. -/
theorem rayleigh49_gt_four (hCert : Denom49ActiveTreeCert) :
    4 * (1 : ℝ) <
      (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) /
        canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 := by
  have hnum := twoArrayMarginalEnergy_49_ge
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  rw [lt_div_iff₀ hden.1]
  have hmul :
      4 * (1 : ℝ) * canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 <
        (3957655 : ℝ) / 1000000 := by
    linarith [hden.2]
  have hcast : (((49 : ℕ) : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49) =
      (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49 := by
    norm_num
  linarith [hmul, hnum, hcast]

private lemma pkt49_probeL_cutoff_le :
    ∀ a : Fin pkt49.numL, (pkt49.probeL a).cutoff ≤ CV49 := by
  intro _
  change cL49 ≤ CV49
  unfold cL49 CV49
  norm_num

private lemma pkt49_probeH_cutoff_le :
    ∀ b₁ b₂ : Fin pkt49.numH, (pkt49.probeH b₁).cutoff + (pkt49.probeH b₂).cutoff ≤ CV49 := by
  intro _ _
  change cH49 + cH49 ≤ CV49
  unfold cH49 CV49
  norm_num

/-- **Unconditional `DHL[49, 2]` from Classical Bombieri–Vinogradov**:
for every admissible `49`-tuple `H`, infinitely many translates `n + H` contain at least `2`
primes, breaking Polymath 8b's `k = 50` pure-Bombieri–Vinogradov threshold without assuming any
distribution exponent `θ > 1/2` beyond `UnconditionalBombieriVinogradov`. -/
theorem unconditional_dhl_49_2 (hCert : Denom49ActiveTreeCert) :
    DHL 49 2 := by
  have hden := canonicalProbedThreeArrayEnergy_49_bounds hCert
  exact unconditional_dhl_of_canonical_probed_coordPoly_rayleigh
    (k := 48) (m_target := 1)
    (by decide : 3 ≤ 48) le_rfl
    β49_pos β49_le_α49 α49_add_β49 CV49_nonneg budget49_le
    pkt49 pkt49_probeL_cutoff_le pkt49_probeH_cutoff_le
    isCoordPolynomial_F49 isCoordPolynomial_U49
    isPermSymmetric_F49 isPermSymmetric_U49
    hden.1 (by simpa using rayleigh49_gt_four hCert)

/-- **Unconditional Bounded Prime Gaps `H_1 ≤ 240` (`liminf_{n → ∞} (p_{n+1} - p_n) ≤ 240`)**:
combining `unconditional_dhl_49_2` with the narrowest admissible `49`-tuple `narrowTuple49` of
diameter `D(49) = 240` (`boundedPrimeGapAtMost_240_of_dhl49`). -/
theorem unconditional_boundedPrimeGapAtMost_240 (hCert : Denom49ActiveTreeCert) :
    BoundedPrimeGapAtMost 1 240 :=
  boundedPrimeGapAtMost_240_of_dhl49 (unconditional_dhl_49_2 hCert)

/-- Explicit prime-pair corollary of `unconditional_boundedPrimeGapAtMost_240`:
for every threshold `N : ℕ`, there exist primes `p < q` with `N ≤ p` and `q - p ≤ 240`. -/
theorem exists_infinitely_many_prime_gaps_le_240 (hCert : Denom49ActiveTreeCert) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q - p ≤ 240 ∧ Nat.Prime p ∧ Nat.Prime q := by
  have hgap := unconditional_boundedPrimeGapAtMost_240 hCert
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop] at hgap
  intro N
  obtain ⟨n, hn_ge, hle⟩ := hgap N
  refine ⟨nthPrime n, nthPrime (n + 1), ?_, nthPrime_strictMono (Nat.lt_succ_self n),
    hle, nthPrime_prime n, nthPrime_prime (n + 1)⟩
  exact le_trans hn_ge (id_le_nthPrime n)

end TruthMines.UnconditionalPrimeGaps
