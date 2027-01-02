# Symbolic Dynamics: Sliding Block Codes, Subshifts of Finite Type, and Topological Entropy

## Overview

This concept extends Mathlib's `SymbolicDynamics.FullShift.Subshift A ℤ` (in
`Mathlib.Dynamics.SymbolicDynamics.Basic`) with machine-checked foundations for one-dimensional
two-sided symbolic dynamics over finite discrete alphabets, following Hedlund (1969) and
Lind & Marcus (*An Introduction to Symbolic Dynamics and Coding*, 2nd ed., 2021).

It covers three tightly connected pillars:

1. **Sliding block codes**: the Curtis–Hedlund–Lyndon theorem characterizing continuous
   shift-commuting maps between subshifts as sliding block codes.
2. **Subshifts of finite type (SFTs) and vertex shifts**: conjugacy of every SFT to a 1-step
   vertex shift of a `0`-`1` adjacency matrix, conjugacy invariance of SFTs, the periodic-point
   trace formula `|Per_n(X_A)| = tr(A^n)`, and the characterization of topological mixing via
   matrix primitivity.
3. **Topological entropy**: convergence of `(log |ℬ_n(X)|) / n` via Fekete's subadditive lemma,
   monotonicity under factor maps and conjugacy invariance, full-shift entropy `log |A|`,
   product-shift additivity `h(X × Y) = h(X) + h(Y)`, and vertex-shift word counts and entropy
   asymptotics via powers of the adjacency matrix.

## Claims

All ten claims are declared as transparent closed propositions under
`TruthMines.Dynamics.SymbolicDynamics.Claim.*` in `Statement.lean` and exported 1-to-1 as public
theorems in `Theorem.lean`.

| Claim | Theorem | Primary Source Locator |
|---|---|---|
| `Claim.curtis_hedlund_lyndon` | Continuous shift-commuting maps iff sliding block codes | Hedlund (1969), Theorem 3.4; Lind & Marcus (2021), Theorem 6.2.9 |
| `Claim.sft_conjugate_vertex_shift` | Every SFT is conjugate to a 1-step vertex shift of a `0`-`1` matrix | Lind & Marcus (2021), Theorem 2.3.2, §2.3 |
| `Claim.sft_conjugacy_invariant` | Topological conjugacy preserves being an SFT | Lind & Marcus (2021), Theorem 2.1.10 |
| `Claim.vertex_shift_periodic_points_eq_trace` | Vertex shift exists and period-`n` point count equals `Matrix.trace (A ^ n)` for `n ≥ 1` | Lind & Marcus (2021), Proposition 2.2.12 |
| `Claim.vertex_shift_mixing_iff_primitive` | Essential vertex shift is topologically mixing iff `A` is primitive | Lind & Marcus (2021), Proposition 4.5.10 |
| `Claim.topological_entropy_tendsto` | `(log (wordCount X n)) / n → topologicalEntropy X` via Fekete's lemma | Lind & Marcus (2021), Definition 4.1.1, Proposition 4.1.8 |
| `Claim.topological_entropy_factor_le` | Factors do not increase entropy; conjugate subshifts have equal entropy | Lind & Marcus (2021), Proposition 4.1.9 |
| `Claim.topological_entropy_full_shift` | `topologicalEntropy (fullShift A ℤ) = Real.log (Fintype.card A)` | Lind & Marcus (2021), Example 4.1.4 |
| `Claim.topological_entropy_prod` | Product subshift exists and `h(X × Y) = h(X) + h(Y)` | Lind & Marcus (2021), §4.1 |
| `Claim.vertex_shift_word_count_and_entropy` | `wordCount X (n + 1) = ∑ i, ∑ j, (A ^ n) i j` and entropy limit | Lind & Marcus (2021), §§2.2, 4.1–4.4 |

## Sources

- G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical
  Systems Theory **3** (1969), 320–375. DOI: `https://doi.org/10.1007/BF01691062` (Theorem 3.4).
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, 2nd ed., Cambridge
  University Press, 2021. DOI: `https://doi.org/10.1017/9781108899727` (Chapters 1–4 and 6:
  Theorems 2.1.10, 2.3.2, 6.2.9; Propositions 2.2.12, 4.1.8, 4.1.9, 4.5.10; Definition 4.1.1;
  Example 4.1.4; §4.1). Note that `topologicalEntropy` uses the natural logarithm `Real.log`,
  differing from Lind & Marcus's base-2 convention by the constant factor `Real.log 2`.

## Mathlib Reuse

- `Mathlib.Dynamics.SymbolicDynamics.Basic`: reuses `SymbolicDynamics.FullShift.Subshift`,
  `shift`, `fullShift`, `cylinder`, `isOpen_cylinder`, `Pattern`, `Pattern.occursInAt`,
  `Pattern.fromConfig`, `forbidden`, `Subshift.ofForbidden`, and
  `finite_setOfPred_pattern_support_eq` (`IsWord` avoids the `[Inhabited A]` requirement of
  `Pattern`/`LanguageOn`, so entropy and sliding block codes apply to arbitrary finite alphabets).
- `Mathlib.Analysis.Subadditive`: reuses `Subadditive`, `Subadditive.lim`, and
  `Subadditive.tendsto_lim` (Fekete's lemma).
- `Mathlib.LinearAlgebra.Matrix.Trace` and `Mathlib.Data.Matrix.Basic`: reuses `Matrix`, matrix
  powers `A ^ n`, and `Matrix.trace`.
- `Mathlib.Topology.Compactness.Compact` and `Mathlib.Topology.Homeomorph.Defs`: reuses Tychonoff
  compactness of finite product spaces and homeomorphisms (`≃ₜ`).
- `Mathlib.SetTheory.Cardinal.Finite`: reuses `Nat.card`, `Nat.card_congr`, `Nat.card_sigma`,
  `Nat.card_prod`, and `Nat.card_le_card_of_injective`.

## Files

- `Statement.lean`: transparent definitions and the ten closed `Claim.*` propositions.
- `Proof/CurtisHedlundLyndon.lean`: proof of `Claim.curtis_hedlund_lyndon` and shared topological
  and shift-commutation lemmas.
- `Proof/SubshiftOfFiniteType.lean`: matrix path-counting machinery and proofs of the four SFT and
  vertex-shift claims.
- `Proof/TopologicalEntropy.lean`: Fekete subadditive convergence and proofs of the five
  topological entropy claims.
- `Theorem.lean`: public gateway exporting the ten theorems matching `Claim.*`.

## License

MIT (`SPDX-License-Identifier: MIT`).
