# Circulant even cycle decompositions

This directory formalizes the complete resolution of the `r = 1` case of Conjecture 5 of Alex Diko and Ján Mazák, "Even cycle decompositions of small regular graphs" (`arXiv:2611.41240v1`, November 2026, Section 8), the universal exact single-square third-class support theorem (`B = 4`, optimal among all odd-order 4-regular graphs) across every connected 4-regular odd-order circulant `C_n(a, b)` with `n >= 7` (invertible and non-invertible alike), the resulting paired-connected `4r`-regular ecd-index theorem for all odd orders `n > 16(r - 1)` without generator coprimality, the sharpened `n > 16(r - 1)` invertible and prime-order `4r`-regular theorems, and the odd-order parity obstructions of Proposition 18.

## Source problem

An even cycle decomposition (ecd) of a graph `G` is an edge-disjoint partition of `G` into cycles of even length. A `k`-ecd groups those even cycles into `k` classes of pairwise vertex-disjoint cycles, and the ecd index `ecdIndex G` is the minimum `k` for which `G` admits a `k`-ecd (or `⊤` if `G` has no ecd).

In Section 8 of `arXiv:2611.41240v1`, Diko and Mazák prove the odd-order parity table (Proposition 18) and state Conjecture 5:

> For every `r >= 1`, every connected simple `4r`-regular circulant of odd order has ecd index `2r + 1`, with the exception of `K_5`, which has no ecd.

For `r = 1`, the paper established only the same-parity invertible case (Theorem 19, where a 4-cycle forms one colour class of support `4`) and the two families `C_n(1, 2)` and `C_n(1, 3)` (Theorem 20). For `r >= 2`, the paper proved a general rotation-merging lemma (Lemma 21), resolved `C_n(1, 2, 3, 4)` for odd `n >= 9` (Theorem 22), resolved `K_{4n+1}` via Alspach's theorem (Theorem 23), and deduced Corollary 24 for paired factors whose third-class support has size at most `6` when `n > 36(r - 1)`.

## Main results

All theorems below are proved with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`:

- `circulantFour_connected_iff_gcd_eq_one`: a simple 4-regular circulant `C_n(a, b)` with `0 < a < b` and `2 * b < n` is connected if and only if `Nat.gcd n (Nat.gcd a b) = 1`.
- `circulantFour_odd_complete_classification` (complete `r = 1` case of Conjecture 5): every connected simple 4-regular circulant `C_n(a, b)` of odd order is either `C_5(1, 2)` (isomorphic to `K_5`, with `ecdIndex = ⊤`) or has `7 <= n` and `ecdIndex (circulantFour n a b) = 3`.
- `circulantFour_odd_connected_hasThreeEcd_support_le_four` and `circulantFour_odd_connected_hasThreeEcd_support_eq_four` (resolving `CirculantFourUniversalBoundedSupport` with the sharp constant `B = 4`): every connected simple 4-regular circulant `C_n(a, b)` of odd order `n >= 7` admits a local 3-ecd colouring whose third colour class has vertex support of cardinality `4`, matching the universal lower bound `odd_order_four_regular_threeEcd_support_ge_four`.
- `circulant_four_r_paired_connected_ecdIndex` and `circulant_four_r_gen_list_connected_ecdIndex`: every simple `4r`-regular circulant of odd order `n >= 7` with `16 * (r - 1) < n` whose `2r` generators partition into `r` connected 4-regular circulant pairs has `ecdIndex = 2r + 1` (without requiring generators to be coprime to `n`).
- `circulant_four_r_invertible_sixteen_ecdIndex` and `circulant_four_r_prime_sixteen_ecdIndex` (sharpening `64 * (r - 1) < n` and Corollary 24's same-parity `36 * (r - 1) < n` threshold): every simple `4r`-regular circulant of odd order `n >= 7` with `16 * (r - 1) < n` and invertible generators (in particular, every simple `4r`-regular circulant of prime order `p >= 7` with `16 * (r - 1) < p`) has `ecdIndex = 2r + 1`.
- `circulant_odd_four_r_plus_two_not_hasEcd` and `circulant_odd_four_r_ecdIndex_ge` (Proposition 18): odd-order `(4r + 2)`-regular circulants have no ecd, and odd-order `4r`-regular circulants have `ecdIndex >= 2r + 1`.

## File inventory

- `Defs.lean`: defines `activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, isomorphism invariance, `IsKEcdColoring`, `isKEcdColoring_imp_hasKEcd`, `classSupport`, `odd_order_four_r_plus_two_not_hasEcd`, `odd_order_two_k_regular_ecdIndex_ge`, and `k5_ecdIndex_eq_top`.
- `PathColoring.lean`: defines `circulantGraph`, `circulantFourZ`, `circulantFour`, proves basic symmetries, regularity, `C_5(1, 2) ≃g K_5`, the step-bijection criterion `exists_isKEcdColoring_three_of_stepBijs`, and `circulantFourEquivTwistedTorus`.
- `Invertible.lean`: proves `circulantFour_invertible_hasThreeEcd_support_le_eight` and `circulantFour_invertible_hasThreeEcd`.
- `TwistedTorus.lean`: proves `circulantFour_noninvertible_hasThreeEcd` across all twisted-torus regimes.
- `TwistedTorusSingleSquare.lean`: constructs single-square (`support <= 4`, i.e. third colour class equal to one 4-cycle `{(0, 0), (1, 0), (0, 1), (1, 1)}`) 3-ecd colourings across all twisted-torus regimes (`d >= 3` odd, `L >= 3` odd, excluding `(d, L) = (1, 5)`) via an inductive `d -> d + 2` column-splicing lift and three base-`d = 3` constructions (untwisted `s = 0`, `s = L - 1` parity-switched column colouring, and `0 < s < L - 1` cycle-decomposition splicing), proving `circulantFour_noninvertible_hasThreeEcd_support_le_four`.
- `SingleSquareSupport.lean`: resolves the invertible opposite-parity regime with support `4` by combining `rectOneColoring` when `S < n / 2` with a 4-segment parity-alternating FSM colouring when `n / 2 < S < n - 1` (`S = n - 2` covered by `C_n(1, 2)`), proves the general lower bound `odd_order_four_regular_threeEcd_support_ge_four`, assembles `circulantFour_odd_connected_hasThreeEcd_support_eq_four`, and derives the `n > 16(r - 1)` `4r`-regular theorems.
- `PairPacking.lean`: proves `circulant_rotation_merging` and `circulant_four_r_paired_small_support_ecdIndex`.
- `MainTheorems.lean`: proves `circulantFour_connected_iff_gcd_eq_one` and exports the `r = 1` classification and Proposition 18 parity obstructions.
- `Questions.lean`: registers eight settled theorems (including `CirculantFourUniversalBoundedSupport`) and the open `r >= 2` conjecture `CirculantFourROddConjecture` for `#frontier`.

## Open questions recorded in `Questions.lean`

- `CirculantFourROddConjecture`: full Conjecture 5 of `arXiv:2611.41240v1` for all `r >= 2` and all connected simple `4r`-regular odd-order circulants (remaining open for small odd orders `n <= 16(r - 1)` and generator sets without a connected-pair partition avoiding `K_5` factors).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.CirculantEvenCycles.Questions
python3 tools/verify_lean.py --json TruthMines/CirculantEvenCycles/*.lean
python3 -B -m frontier
python3 tools/check_submission.py TruthMines/CirculantEvenCycles
```
