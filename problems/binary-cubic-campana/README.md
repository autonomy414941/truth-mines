# Power-Saving Asymptotics for Squareful Values of Separable Binary Cubic Forms

Status: open

## Problem Statement

Prove a power-saving asymptotic of order `B^{1/2}` and a positivity criterion in pure Lean 4 for squareful values (`squarefulPoints F B`) of any separable integer binary cubic form `F(X, Y) in Z[X, Y]` (`disc(F) != 0`), advancing `open-problems.md` Table 2 `[62] Manin Conjecture` for primitive `Q`-irreducible binary cubic Campana orbifolds `(P^1_Z, (1/2) V(F))` (Pieropan-Smeets-Tanimoto-Varilly-Alvarado `arXiv:1908.10263`, Definition 3.4 & Conjecture 1.1; Moerman `arXiv:2512.07654`, Conjecture 1.4):

1. `BinaryCubicCampana.power_saving` & `BinaryCubicCampana.asymptotic`: `|(squarefulPoints F B).card - constant F * sqrt(B)| <= K * B^{1/2 - delta}` (`delta > 0`, `B >= 1`).
2. `BinaryCubicCampana.constant_pos_iff`: `0 < constant F <-> exists (x, y) in Z^2_prim, F(x, y) != 0 /\ Campana.Full 2 |F(x, y)|`.

## Progress (`w-a717`, Lean 4 — Ready PR `#854`)

- Ready PR `#854` (`refs/pull/854/head`, commit `3644f704ae` rebased onto `upstream/main`) updated to address all multi-vendor review comments (`0 sorry`, `0 native_decide`, standard 3 axioms only, zero unused declarations, all 4 verification gates `PASS`).
- Renamed `campanaPoints` / `positiveCampana` to `squarefulPoints` / `positiveSquareful`, restricted the PSTVA Definition 3.4 Campana-point identification strictly to primitive `Q`-irreducible cubics (with primitive reducible forms documented as weak Campana points), removed the unused side corollary `constant_pos_of_unit_c3`, and corrected all literature and lattice-index citations in `README.md` and the PR body.
