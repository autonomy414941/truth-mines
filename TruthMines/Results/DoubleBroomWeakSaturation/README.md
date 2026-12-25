# Minimum Weakly Saturated Double Brooms

Formal Lean 4 disproof of Conjecture 10 (`\label{con:double-broom}`) from Roman Vasquez,
*Minimum Weakly Saturated Graphs and Bootstrap Percolation in General Host Graphs*
(`arXiv:2609.01851`), together with the complete if-and-only-if classification of all minimum
weakly saturated double brooms `B(leftLeaves, rightLeaves, spineLen)` for
`leftLeaves, rightLeaves, spineLen ≥ 1`.

## Main Results

Let `B(n, m, ℓ)` denote the double broom formed by joining the centers of an `n`-star and an
`m`-star by a path of `ℓ` edges (`doubleBroom n m ℓ`).

1. **Refutation of Vasquez's Conjecture 10** (`not_vasquez_doubleBroom_conjecture`,
   `not_vasquez_doubleBroom_conjecture_parametric`):
   Conjecture 10 asserts that every minimum weakly saturated double broom has odd backbone length
   `2k + 1`. In fact, every single-leaf even-backbone broom `B(1, m, 2k)` (`m ≥ 1`, `k ≥ 1`) —
   and symmetrically `B(n, 1, 2k)` — is **totally minimum weakly saturated**
   (`doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated`), and is not isomorphic to any
   odd-backbone double broom (`doubleBroom_even_not_iso_odd`). In particular, `B(1, 2, 2)` is a
   `6`-vertex non-path counterexample (`counterexample_nonPath_doubleBroom`).

2. **Complete Classification** (`doubleBroom_isMinimumWeaklySaturated_iff`):
   For all `n ≥ 1`, `m ≥ 1`, and `ℓ ≥ 1`, `B(n, m, ℓ)` is minimum weakly saturated if and only if
   one of the following holds:
   - `ℓ = 1` (double star) and `min(n, m) ≤ 2`,
   - `ℓ` is even (`ℓ ≥ 2`) and `min(n, m) = 1`, or
   - `ℓ` is odd and `ℓ ≥ 3`.

## Relation to prior literature

- **Vasquez (2026)**: Roman Vasquez, *Minimum Weakly Saturated Graphs and Bootstrap Percolation in
  General Host Graphs* (`arXiv:2609.01851`, September 2026), Section 2.1, Conjecture 10
  (`\label{con:double-broom}`), conjectured that every minimum weakly saturated double broom has odd
  backbone length. Our theorems refute this conjecture via the infinite family `B(1, m, 2k)`
  (`m, k ≥ 1`), including the `6`-vertex non-path counterexample `B(1, 2, 2)`.
- **Faudree–Gould–Jacobson (2013)**: Ralph J. Faudree, Ronald J. Gould, and Michael S. Jacobson,
  *Weak Saturation Numbers for Sparse Graphs*, *Discussiones Mathematicae Graph Theory* 33(4)
  (2013), 677–693 (DOI `10.7151/dmgt.1688`), Theorem 20, studies weak saturation numbers of double
  brooms parameterized by spine vertex count `s = ℓ + 1` and tree order `p = n + m + ℓ + 1` for
  large host orders `N ≥ 2p`. Their Theorem 20 overlaps with the large-`N` double-broom
  classification: part (3) already implies `wsat(N, B(1, 2, 2)) = 4` for `N ≥ 12`, and parts (1)
  and (4) overlap our odd-backbone and double-star regimes. Our Lean 4 formalization strengthens
  these results in three ways:
  1. It sharpens the host-order thresholds from `N ≥ 2p` to **total** minimum weak saturation
     (`N ≥ |V|`) for every single-leaf even-backbone broom `B(1, m, 2k)` (`m, k ≥ 1`), and to
     minimum weak saturation for all `N ≥ |V| + 1` for all odd-backbone brooms with `ℓ ≥ 3` and
     double stars with `min(n, m) ≤ 2` (which in general require at least one extra vertex, e.g.
     `B(2, 2, 1)` does not self-percolate at `N = 6`).
  2. It establishes impossibility across all host orders `N ≥ |V|` in the remaining regimes
     (`n, m ≥ 2` with even `ℓ ≥ 2`, and `n, m ≥ 3` with `ℓ = 1`).
  3. It exposes a published discrepancy in Faudree–Gould–Jacobson Theorem 20(2), which states
     `wsat(N, B(1, 2, 4)) = 7` for `N ≥ 16`, whereas our machine-checked theorem
     `doubleBroom_singleLeaf_even_isTotallyMinimumWeaklySaturated` proves
     `wsat(N, B(1, 2, 4)) = 6 = |E| - 1` for every `N ≥ 8` (including `N = 16`).

## Module Layout

- `Defs.lean`: weak `H`-saturation (`WeaklySaturated`), transitive percolation (`PercolatesTo`),
  the parallel-round lemma (`percolatesTo_of_forall_createsCopy`), `H`-closedness barriers
  (`not_weaklySaturated_of_le_closed`), minimum and totally minimum weak saturation, reduction to
  `embedWithIsolates H q`, and the double broom graph family `doubleBroom`.
- `Barriers.lean`: the even-backbone bipartition barrier (`not_isMinimumWeaklySaturated_evenBackbone`
  for `n, m ≥ 2` and even `ℓ ≥ 2`) and the double-star degree barrier
  (`not_isMinimumWeaklySaturated_doubleStar` for `n, m ≥ 3` and `ℓ = 1`).
- `ConstructivePercolation.lean`: explicit multi-stage percolation proofs for single-leaf brooms
  `B(1, m, ℓ)` (`m ≥ 1`, `ℓ ≥ 2`, all `q ≥ 0`), odd-backbone brooms `B(n, m, 2k + 1)` via
  `+2`-rotation on `ZMod (2k + 3)` (`n, m, k, q ≥ 1`), and small double stars `B(n, m, 1)`
  (`1 ≤ n ≤ 2`, `m, q ≥ 1`).
- `Main.lean`: combines the barriers and constructions into the disproof of Conjecture 10 and the
  complete classification theorem.
- `Statement.lean`: defines `WeaklySaturated`, `IsMinimumWeaklySaturated`, `IsTotallyMinimumWeaklySaturated`, `doubleBroom`, `vasquezDoubleBroomConjecture`, and all headline `Claim.*` propositions.
- `Solution.lean`: proves all public headline theorems matching `Claim.*` (via `Main.lean`).
