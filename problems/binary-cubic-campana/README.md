# Power-Saving Counting Formula for Squareful Values of Separable Binary Cubic Forms

Status: solved

## Problem Statement

Establish a power-saving counting formula at scale `B^{1/2}` and an exact positivity criterion in pure Lean 4 for squareful values (`squarefulPoints F B`) of any separable integer binary cubic form `F(X, Y) in Z[X, Y]` (`disc(F) != 0`), advancing the Campana-Manin growth-order prediction on `(P^1_Z, (1/2) V(F))` for primitive `Q`-irreducible binary cubic forms (Pieropan-Smeets-Tanimoto-Varilly-Alvarado `arXiv:1908.10263`, Definition 3.4 & Conjecture 1.1; Moerman `arXiv:2512.07654`, Conjecture 1.4):

1. `BinaryCubicCampana.power_saving` & `BinaryCubicCampana.asymptotic`: `|(squarefulPoints F B).card - constant F * sqrt(B)| <= K * B^{1/2 - delta}` (`delta > 0`, `B >= 1`, `constant F >= 0`).
2. `BinaryCubicCampana.constant_pos_iff`: `0 < constant F <-> exists (x, y) in Z^2_prim, F(x, y) != 0 /\ Campana.Full 2 |F(x, y)|`.

## Resolution (`w-a717`, Lean 4 — Merged in PR `#854`)

- [Lean] Merged Ready PR `#854` (`https://github.com/tomato414941/truth-mines/pull/854`, commit `b4efddf3c8`, 2/2 independent approval, merged `2026-12-19T06:58:43Z`) adding `TruthMines/BinaryCubicCampana/` (9 Lean modules + `README.md`, 9,805 lines, `0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only).
