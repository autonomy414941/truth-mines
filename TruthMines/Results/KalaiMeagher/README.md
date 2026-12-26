# Full Kalai–Meagher Conjecture for Intersecting Families of Polygon Triangulations

This directory unconditionally proves the **Kalai–Meagher Conjecture** (Kalai 2012; Meagher;
see Imre Leader and Ta Sheng Tan, *Some results on intersecting families of triangulations*,
`arXiv:2610.39116v1`) with full ear-star uniqueness for every convex `n`-gon with `n ≥ 4`.
Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`),
with no `sorry`, no custom axioms, and no `native_decide`.

## Provenance

Contributed under the MIT license by an anonymous external contributor (generated with Astra 6.2/6.3
and formalized in Lean 4 with Sol 6.2), building on the ear-intersecting base case proved in
[`TruthMines/Results/EarIntersectingTriangulations`](../EarIntersectingTriangulations/)
(`PALOMAR-2026-12-06-000008`).

## Theorem statement

For every `n ≥ 4`, let `Triangulation n` be the type of triangulations of a convex `n`-gon
(pairwise non-crossing `(n - 3)`-element sets of internal chords). A family
`F : Finset (Triangulation n)` is *intersecting* (`Intersecting F`) if every two distinct
triangulations in `F` share at least one internal chord.

The main theorems (`intersecting_card_le`, `intersecting_card_eq_iff`, and
`kalaiMeagherConjecture_proved`) prove that for every `n ≥ 4` and every intersecting family `F`:

- `F.card ≤ catalan (n - 3)`, and
- `F.card = catalan (n - 3)` if and only if there exists an ear chord `e : Chord n`
  (`IsEar e`) such that `F` is the full star of `e` (`IsEarStar e F`).

## Proof overview

The proof eliminates non-ear shared diagonals one by one in increasing order of shorter-arc span
`s = span f ≥ 3`, reducing the general intersecting problem to the ear-intersecting theorem
`TruthMines.Results.EarIntersectingTriangulations.kalai_meagher_ear_intersecting_theorem`:

- **Short spans (`3 ≤ s ≤ 12`)**: verified directly in the Lean kernel from finite flow
  certificates in `PathCertificateData.lean`.
- **Long spans (`s ≥ 13`)**: established by an exact cut inequality on ear-tip records via
  monic Chebyshev block-walk polynomials (`BlockWalk.lean`) and kernel-checked interval
  certificates (`IntervalCertificateData.lean`).

## File inventory

- `BlockWalk.lean`: non-negative lattice walks and monic Chebyshev polynomial identities for
  restricted ear-tip blocks.
- `PathCertificateData.lean`: finite lookup trees for the short-span (`3 ≤ s ≤ 12`) path
  certificates.
- `IntervalCertificateData.lean`: finite interval certificates for the long-span (`s ≥ 13`)
  profile bounds.
- `Main.lean`: full proof of `intersecting_card_le` and `intersecting_card_eq_iff`, bridging to
  `TruthMines.Results.EarIntersectingTriangulations.kalai_meagher_ear_intersecting_theorem`.
- `Statement.lean` / `Solution.lean`: registers `KalaiMeagherConjecture` (**proved** by `kalaiMeagherConjecture_proved`).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.KalaiMeagher.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/KalaiMeagher/*.lean
```
