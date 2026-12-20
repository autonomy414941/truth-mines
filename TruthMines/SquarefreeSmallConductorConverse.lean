/-
Copyright (c) 2026 Truth Mines Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import TruthMines.SquarefreeSmallConductorConverse.HeightGeneration
public import TruthMines.SquarefreeSmallConductorConverse.AtkinLehnerGroup
public import TruthMines.SquarefreeSmallConductorConverse.MellinConverse
public import TruthMines.SquarefreeSmallConductorConverse.CharacterOrthogonality
public import TruthMines.SquarefreeSmallConductorConverse.EulerProductReduction
public import TruthMines.SquarefreeSmallConductorConverse.NewformTrace
public import TruthMines.SquarefreeSmallConductorConverse.Level15Witness
public import TruthMines.SquarefreeSmallConductorConverse.Main

/-!
# Small-Conductor `GL₂` Converse Theorems Below `√N` for All Squarefree Levels `N`

Root aggregator for `TruthMines.SquarefreeSmallConductorConverse`, formalizing small-denominator
generation of the full Atkin–Lehner group `atkinLehnerGroup N` and bidirectional small-conductor
(`1 ≤ q ≤ ⌊√N⌋`) converse characterizations of Atkin–Lehner eigenforms and newforms across all
squarefree levels `N ≥ 1` and even weights `k = 2 m_k ≥ 2`, together with unconditional witnesses
at `N = 1` (Ramanujan's `Δ`) and composite squarefree level `N = 15 = 3 · 5` (`η(z)η(3z)η(5z)η(15z)`
twisted by the non-coprime primitive character `χ₃` mod `3`). See `Main.lean` for detailed theorem
statements and literature comparisons.
-/
