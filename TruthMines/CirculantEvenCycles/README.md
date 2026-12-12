# Circulant even cycle decompositions

This directory studies [Conjecture 5 of Alex Diko and Ján Mazák](https://arxiv.org/pdf/2611.41240#page=13) on even cycle decompositions of odd-order circulants. It settles the degree-four case. For degree `4r` with `r >= 2`, it gives the conjectured index `2r + 1` whenever all steps have additive order above `16(r - 1)` or at least half have order above `32(r - 1)`. The results include connected graphs for which every pairing of the steps has a disconnected factor.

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
- `circulant_four_r_invertible_sixteen_ecdIndex` and `circulant_four_r_prime_sixteen_ecdIndex` (sharpening `64 * (r - 1) < n` and Corollary 24's support-six `36 * (r - 1) < n` threshold): every simple `4r`-regular circulant of odd order `n >= 7` with `16 * (r - 1) < n` and invertible generators (in particular, every simple `4r`-regular circulant of prime order `p >= 7` with `16 * (r - 1) < p`) has `ecdIndex = 2r + 1`.
- `circulant_odd_four_r_plus_two_not_hasEcd` and `circulant_odd_four_r_ecdIndex_ge` (Proposition 18): odd-order `(4r + 2)`-regular circulants have no ecd, and odd-order `4r`-regular circulants have `ecdIndex >= 2r + 1`.

## Generators of large additive order

Let `r >= 2`, let `n` be odd, and choose `2r` distinct steps `0 < x < n/2`. Write `ord(x) = n / gcd(n,x)` for the additive order of a step modulo `n`. The following results do not require connectivity.

- `circulant_four_r_large_steps_ecdIndex` proves that the index is `2r + 1` if every `ord(x) > 16(r - 1)`, or if at least `r` of the steps have `ord(x) > 32(r - 1)`.
- `circulant_four_r_minFac_ecdIndex` gives the same conclusion for **all** choices of steps when the least prime divisor of `n` exceeds `16(r - 1)`.
- `circulant_four_r_paired_blocks_ecdIndex` gives a criterion for a specified pairing `(a_i,b_i)`. Put `d_i = gcd(n,a_i,b_i)`. It suffices to find `G` with `16G(r - 1) < n` such that either every `d_i` divides `G` and `G` divides `n`, or every `2d_i <= G`. Taking `G = 1` recovers the connected-pair criterion for these degrees.

### Why the pairing works

A factor with `d` components has coordinates `dx + j` with `0 <= j < d`. In each residue class `j`, copy the same colouring of the reduced connected factor of order `n/d`. Each of the four vertices in the third class then gives one block of `d` consecutive vertices. If all widths divide a common `G` dividing `n`, enlarge each block to its containing aligned block of width `G`. Pack the sets of at most four block indices modulo `n/G`, then lift the shifts. For unrelated widths `d,e`, two intervals forbid at most `d + e - 1` relative shifts. The two supports therefore forbid at most `16(d + e - 1)` shifts, enough for greedy packing under the second width condition.

Sort the steps by increasing `gcd(n,x)` and pair entries `r` positions apart. If two matched gcds coincide, all entries between them have that same gcd. Every pair meets this interval, so all pair widths divide the common value. Otherwise each pair width properly divides the larger gcd in its pair and is at most half the largest gcd. These two cases prove the first order condition. For the second, each pair has a member in the first half, so twice the largest gcd in that half works as `G`.

### Comparison with rotation merging

For odd `n = tq`, `t > 1`, and `q > 16(r - 1)`, the steps `1,t,2t,...,(2r - 1)t` give a connected graph of index `2r + 1` (`progressionSteps_ecdIndex`). Pair consecutive entries and use `G = t`. Every pairing has a disconnected factor because only one pair can use step `1`.

For `r >= 3` and `q <= 16t` in this family, even the support-size test in [Lemma 21](https://arxiv.org/pdf/2611.41240#page=16) fails for every ordering of paired factors and every choice of local 3-ecd colourings and designated classes (`progressionSteps_rotation_obstruction`). Two pairs avoid step `1`. Every class in either factor uses at least four vertices per residue modulo `t` (`circulantFour_multiple_support`). The product of those two support sizes is at least `16t² >= n`. The block construction still finds disjoint translates. The obstruction concerns the numerical test for this factorization scheme only.

## File inventory

- `Defs.lean`: defines `activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, isomorphism invariance, `IsKEcdColoring`, `isKEcdColoring_imp_hasKEcd`, `classSupport`, `odd_order_four_r_plus_two_not_hasEcd`, `odd_order_two_k_regular_ecdIndex_ge`, and `k5_ecdIndex_eq_top`.
- `PathColoring.lean`: defines `circulantGraph`, `circulantFourZ`, `circulantFour`, proves basic symmetries, regularity, `C_5(1, 2) ≃g K_5`, the step-bijection criterion `exists_isKEcdColoring_three_of_stepBijs`, and `circulantFourEquivTwistedTorus`.
- `Invertible.lean`: proves `circulantFour_invertible_hasThreeEcd_support_le_eight` and `circulantFour_invertible_hasThreeEcd`.
- `TwistedTorus.lean`: proves `circulantFour_noninvertible_hasThreeEcd` across all twisted-torus regimes.
- `TwistedTorusSingleSquare.lean`: constructs single-square (`support <= 4`, i.e. third colour class equal to one 4-cycle `{(0, 0), (1, 0), (0, 1), (1, 1)}`) 3-ecd colourings across all twisted-torus regimes (`d >= 3` odd, `L >= 3` odd, excluding `(d, L) = (1, 5)`) via an inductive `d -> d + 2` column-splicing lift and three base-`d = 3` constructions (untwisted `s = 0`, `s = L - 1` parity-switched column colouring, and `0 < s < L - 1` cycle-decomposition splicing), proving `circulantFour_noninvertible_hasThreeEcd_support_le_four`.
- `SingleSquareSupport.lean`: resolves the invertible opposite-parity regime with support `4` by combining `rectOneColoring` when `S < n / 2` with a 4-segment parity-alternating FSM colouring when `n / 2 < S < n - 1` (`S = n - 2` covered by `C_n(1, 2)`), proves the general lower bound `odd_order_four_regular_threeEcd_support_ge_four`, assembles `circulantFour_odd_connected_hasThreeEcd_support_eq_four`, and derives the `n > 16(r - 1)` `4r`-regular theorems.
- `PairPacking.lean` separates merging with given disjoint translates from the support-size bounds in `circulant_rotation_merging` and `circulant_four_r_paired_small_support_ecdIndex`.
- `ComponentBlocks.lean` constructs the component coordinates and copies a colouring.
- `BlockPacking.lean` packs aligned supports via common block indices or bounds on differences.
- `StepPairing.lean` proves the pairing criterion from the two additive order conditions.
- `LargeStepOrders.lean` combines these results to prove the exact index theorems.
- `DisconnectedPairs.lean` proves the progression family and the obstruction to the support-size test.
- `MainTheorems.lean`: proves `circulantFour_connected_iff_gcd_eq_one` and exports the `r = 1` classification and Proposition 18 parity obstructions.
- `Questions.lean`: registers eight settled theorems (including `CirculantFourUniversalBoundedSupport`) and the open `r >= 2` conjecture `CirculantFourROddConjecture` for `#frontier`.

## Open questions recorded in `Questions.lean`

`CirculantFourROddConjecture` is the full connected case for `r >= 2`. The equivalence `circulantFourROddConjecture_iff_short_steps` reduces it to sets with at least one step of order at most `16(r - 1)` and fewer than `r` steps of order above `32(r - 1)`. Some such sets are covered separately by the paired criterion.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.CirculantEvenCycles.Questions
python3 -B tools/verify_lean.py --compiled --json TruthMines/CirculantEvenCycles/*.lean
python3 -B -m frontier
python3 tools/check_submission.py TruthMines/CirculantEvenCycles
```
