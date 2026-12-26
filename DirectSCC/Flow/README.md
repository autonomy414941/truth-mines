# Volume comparison for the flagship development

This is a research checkpoint for [the full weighted conjecture](../README.md) on the fork. The new proof applies to every smooth vacuum development in the frozen predicate. It establishes a geometric obstruction to producing extendible developments by a persistent isolated outflow. The generic inextendibility claim is still open.

## Checked statements

[Development.lean](Development.lean) uses the original `IsGloballyHyperbolicVacuumDevelopment4` from [Anchor](../../Anchor.lean). The Borel measure agrees with the metric volume density on every smooth chart. The time separation is the real value of the native supremum over causal chains.

Fix an event p and a closed target Q with time separation at least L > 0 from p and all internal time separations at most W ≥ 0. Suppose P has finite four-volume and contains every causal segment from p to Q. Then

    Vol(Q) ≤ (1 − (L / (L + W))⁴) Vol(P)
    L Vol(Q) ≤ 4 W Vol(P).

Thus if L ≥ b t and Vol(Q) ≥ c t with b,c,t positive, then b c t² ≤ 4 W Vol(P). Uniformly bounded W and subquadratic available volume are incompatible with such a sequence. The conclusion also applies when all the sets and the event vary. No symmetry, regularity of a cut time, or global completeness of timelike geodesics is required.

* [Regular](Regular.lean) rules out singular exponential differentials strictly inside maximizing timelike segments. A later normal chart gives an upper support by the length of a broken geodesic. The mixed Hessian test forces both a Jacobi field and its rate to vanish, so uniqueness finishes the proof.
* [Fan](Fan.lean) and [Density](Density.lean) give the vacuum Raychaudhuri estimate and the full Jacobian inequality, including the endpoint by continuity. The radial factor is kept in the four-dimensional determinant.
* [Rays](Rays.lean) and [Separated](Separated.lean) implement the maximizing directions, including attainment, and use equality at a junction to separate radial contractions.
* [Area](Area.lean), [Contraction](Contraction.lean), [Packing](Packing.lean) and [Shell](Shell.lean) use weighted area with possible multiplicity at the endpoint, exact change of variables strictly before it, and disjoint contractions at a geometric sequence of scales.

The [analytic draft](../../Research/Timelike/volume.tex) also treats normal flow from a hypersurface, estimates in asymptotically flat ends and a dichotomy for exit curves. These further statements and application of the comparison to a particular outflow slab have not been formalized. A fixed compact truncation in the usual Kerr exterior can receive incoming signals. Neither this mechanism nor compact pasts without a long-lived outflow are excluded.

## Reproduction

Use the repository toolchain from the fork branch `scc-direct-global-6d23`. From the root, build the external imports of Anchor and the Flow files, then run the checker.

    lake build $(awk '$1=="public" && $2=="import" {print $3} $1=="import" {print $2}' Anchor.lean DirectSCC/Flow/*.lean | grep -E '^(TruthMines|Mathlib)\.' | sort -u)
    lake env bash DirectSCC/flow-check.sh

The script checks the 36 proof files after the original statement and prints the axiom dependencies of nine results. The fork checkpoint is not a Result submission.
