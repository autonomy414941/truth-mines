# Circulant even cycle decompositions

This directory formalizes the complete resolution of the `r = 1` case of Conjecture 5 of Alex Diko and Ján Mazák, "Even cycle decompositions of small regular graphs" (`arXiv:2611.41240v1`, November 2026, Section 8), together with a universal bounded-support construction for invertible 4-regular odd-order circulants, the rotation-merging theorems for `4r`-regular invertible and prime-order circulants, and the odd-order parity obstructions of Proposition 18.

## Source problem

An even cycle decomposition (ecd) of a graph `G` is an edge-disjoint partition of `G` into cycles of even length. A `k`-ecd groups those even cycles into `k` classes of pairwise vertex-disjoint cycles, and the ecd index `ecdIndex G` is the minimum `k` for which `G` admits a `k`-ecd (or `⊤` if `G` has no ecd).

In Section 8 of `arXiv:2611.41240v1`, Diko and Mazák prove the odd-order parity table (Proposition 18) and state Conjecture 5:

> For every `r >= 1`, every connected simple `4r`-regular circulant of odd order has ecd index `2r + 1`, with the exception of `K_5`, which has no ecd.

For `r = 1`, the paper established only the same-parity invertible case (Theorem 19, where a 4-cycle can form one colour class) and the two families `C_n(1, 2)` and `C_n(1, 3)` (Theorem 20). For `r >= 2`, the paper proved a general rotation-merging lemma (Lemma 21), resolved `C_n(1, 2, 3, 4)` for odd `n >= 9` (Theorem 22), resolved `K_{4n+1}` via Alspach's theorem (Theorem 23), and deduced Corollary 24 for paired factors whose third-class support has size at most `6` when `n > 36(r - 1)`.

## Main results

All theorems below are proved with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`:

- `circulantFour_connected_iff_gcd_eq_one`: a simple 4-regular circulant `C_n(a, b)` with `0 < a < b` and `2 * b < n` is connected if and only if `Nat.gcd n (Nat.gcd a b) = 1`.
- `circulantFour_odd_complete_classification` (complete `r = 1` case of Conjecture 5): every connected simple 4-regular circulant `C_n(a, b)` of odd order is either `C_5(1, 2)` (isomorphic to `K_5`, with `ecdIndex = ⊤`) or has `7 <= n` and `ecdIndex (circulantFour n a b) = 3`.
- `circulantFour_odd_hasThreeEcd`, `circulantFour_odd_ecdIndex_eq_three`, and `circulantFour_odd_connected_ecdIndex_eq_three`: direct 3-ecd existence and exact ecd-index statements for odd `n >= 7`.
- `circulantFour_invertible_hasThreeEcd_support_le_eight` (in `Invertible.lean`, extending the 3-ecd and index-3 conclusion of Theorem 19 to all invertible pairs of either parity, with support bound `8` in general and `4` in the same-parity case via `rectOneColoring`): every connected simple 4-regular circulant `C_n(a, b)` of odd order `n >= 7` with `Coprime a n` and `Coprime b n` admits a 3-ecd colouring whose third colour class has vertex support of cardinality at most `8`.
- `circulant_four_r_invertible_large_ecdIndex`: every simple `4r`-regular circulant of odd order `n >= 7` with `64 * (r - 1) < n` and all `2r` generators coprime to `n` has `ecdIndex = 2r + 1`.
- `circulant_four_r_prime_large_ecdIndex`: every simple `4r`-regular circulant of prime order `p >= 7` with `64 * (r - 1) < p` has `ecdIndex = 2r + 1`.
- `circulant_odd_four_r_plus_two_not_hasEcd` and `circulant_odd_four_r_ecdIndex_ge` (Proposition 18): odd-order `(4r + 2)`-regular circulants have no ecd, and odd-order `4r`-regular circulants have `ecdIndex >= 2r + 1`.

## File inventory

- `Defs.lean`: defines `activeVerts`, `IsEvenCycle`, `HasEcd`, `HasKEcd`, `ecdIndex`, isomorphism invariance, the sufficiency direction of the local `k`-ecd colouring characterization (`IsKEcdColoring`, `isKEcdColoring_imp_hasKEcd`, Proposition 2), `classSupport`, the general odd-order obstructions (`odd_order_four_r_plus_two_not_hasEcd`, `odd_order_two_k_regular_ecdIndex_ge`, Proposition 4), and `k5_ecdIndex_eq_top`.
- `PathColoring.lean`: defines `circulantGraph`, `circulantFourZ`, `circulantFour`, proves basic symmetries, regularity, and `C_5(1, 2) ≃g K_5`, establishes the step-bijection local 4-tuple criterion (`ValidFourTuple`, `exists_isKEcdColoring_three_of_stepBijs`) for 4-regular circulants and twisted tori, and proves the twisted-torus isomorphism `circulantFourEquivTwistedTorus`.
- `Invertible.lean`: normalizes invertible pairs `C_n(a, b)` to `C_n(1, S)` and dispatches across three closed-form `O(1)` 3-ecd colourings (`rectOneColoring`, `rectTwoColoring`, `twoQuadsColoring`) to prove `circulantFour_invertible_hasThreeEcd_support_le_eight` and `circulantFour_invertible_hasThreeEcd`.
- `TwistedTorus.lean`: constructs closed-form 3-ecd colourings for all twisted-torus regimes (`s = L - 1`, `L = 5` with `s = 2`, coprime twist, untwisted grid `s = 0` with `d > L`, and composite twist) to prove `circulantFour_noninvertible_hasThreeEcd`.
- `PairPacking.lean`: proves the `ZMod n` disjoint-translate pigeonhole lemma, translation action on `classSupport`, the colouring form of general rotation merging (`circulant_rotation_merging`, Lemma 21), and the colouring form of paired small-support packing (`circulant_four_r_paired_small_support_ecdIndex`, `circulant_four_r_gen_list_ecdIndex`, `circulant_four_r_finset_ecdIndex`, generalizing Corollary 24).
- `MainTheorems.lean`: proves `circulantFour_connected_iff_gcd_eq_one` and exports the complete `r = 1` classification, Proposition 18 parity obstructions, and `4r`-regular invertible and prime-order theorems.
- `Questions.lean`: registers four settled questions and two open follow-up questions for `#frontier` and `#frontier_json`.

## Open questions recorded in `Questions.lean`

- `CirculantFourROddConjecture`: full Conjecture 5 of `arXiv:2611.41240v1` for all `r >= 2` and all connected simple `4r`-regular odd-order circulants.
- `CirculantFourUniversalBoundedSupport`: whether a universal constant `B` bounds the minimum third-class vertex support of a 3-ecd colouring across all connected simple 4-regular odd-order circulants `C_n(a, b)` with `n >= 7`, including non-invertible pairs.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.CirculantEvenCycles.Questions
python3 tools/verify_lean.py --json TruthMines/CirculantEvenCycles/*.lean
python3 -m mining
python3 tools/check_records.py
python3 experiments/circulant-even-cycles/verify_circulants.py
```
