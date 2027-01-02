# Symbolic Dynamics

Formalization of foundational symbolic dynamics over finite discrete alphabets in `ℤ`-indexed
full shifts, extending Mathlib's `SymbolicDynamics.FullShift.Subshift`.

## Overview

This concept formalizes three core pillars of one-dimensional symbolic dynamics:

1. **Curtis–Hedlund–Lyndon theorem** (`Proof/CurtisHedlundLyndon.lean`): characterizes continuous
   shift-commuting maps between subshifts over finite discrete alphabets as sliding block codes.
2. **Subshifts of finite type and vertex shifts** (`Proof/SubshiftOfFiniteType.lean`): proves that
   every SFT is topologically conjugate to a 1-step `0`-`1` vertex shift, that SFT is a conjugacy
   invariant, that period-`n` points of a `0`-`1` vertex shift are counted by `Matrix.trace (A ^ n)`
   (with an explicit existence witness), and that an essential `0`-`1` vertex shift is topologically
   mixing iff its adjacency matrix is primitive.
3. **Topological entropy** (`Proof/TopologicalEntropy.lean`): defines topological entropy via the
   Fekete infimum of `(Real.log |ℬ_n(X)|) / n`, proves subadditive convergence as `n → ∞`, and
   establishes monotonicity under factor maps and invariance under topological conjugacy.

### Edge-Shift vs. Vertex-Shift Formulation

Lind & Marcus state Theorem 2.3.2, Proposition 2.2.12, and Proposition 4.5.10 for directed graph
edge shifts (and matrix presentations). Every `0`-`1` adjacency matrix `A` on a finite vertex set
`V` defines a simple directed graph whose vertex shift `X_A` is canonically conjugate to its edge
shift via the 2-block recoding; conversely, every edge shift is a `0`-`1` vertex shift on its
line graph. The `0`-`1` vertex-shift statements here therefore carry the exact same mathematical
content without duplicating graph/edge-shift boilerplate.

## Claims (`Statement.lean` / `Theorem.lean`)

| Claim | Mathematical Content | Literature Locator |
|---|---|---|
| `Claim.curtis_hedlund_lyndon` | Continuous + shift-commuting ↔ sliding block code | Hedlund (1969), Theorem 3.4; Lind & Marcus (2021), Theorem 6.2.9 |
| `Claim.sft_conjugate_vertex_shift` | Every SFT is conjugate to a 1-step `0`-`1` vertex shift | Lind & Marcus (2021), Theorem 2.3.2 |
| `Claim.sft_conjugacy_invariant` | SFT is invariant under topological conjugacy | Lind & Marcus (2021), Theorem 2.1.10 |
| `Claim.vertex_shift_periodic_points_eq_trace` | Vertex shifts exist and `|Fix(σ^n)| = tr(A ^ n)` (`n ≥ 1`) | Lind & Marcus (2021), Proposition 2.2.12 |
| `Claim.vertex_shift_mixing_iff_primitive` | Essential `0`-`1` vertex shift is mixing ↔ `A` is primitive | Lind & Marcus (2021), Proposition 4.5.10 |
| `Claim.topological_entropy_tendsto` | `(Real.log |ℬ_n(X)|) / n → topologicalEntropy X` | Lind & Marcus (2021), Definition 4.1.1, Proposition 4.1.8 |
| `Claim.topological_entropy_factor_le` | `IsFactor X Y → h(Y) ≤ h(X)` and conjugacy invariance | Lind & Marcus (2021), Proposition 4.1.9 |

## Sources

- G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical
  Systems Theory **3** (1969), 320–375. DOI: `https://doi.org/10.1007/BF01691062` (Theorem 3.4).
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, 2nd ed., Cambridge
  University Press, 2021. DOI: `https://doi.org/10.1017/9781108899727` (Theorems 2.1.10, 2.3.2,
  6.2.9; Propositions 2.2.12, 4.1.8, 4.1.9, 4.5.10; Definition 4.1.1). Note that
  `topologicalEntropy` uses the natural logarithm `Real.log`, differing from Lind & Marcus's
  base-2 convention by the constant factor `Real.log 2`.

## Related Work

- Independent Lean 4 formalization of Curtis–Hedlund–Lyndon, higher-block SFT recoding, and
  combinatorial entropy/factor monotonicity appeared in `cslib-community/cslib-frontier#15147`.
  This concept is a standalone MIT formalization directly extending Mathlib's
  `SymbolicDynamics.FullShift.Subshift` with vertex-shift periodic-point trace counting and
  mixing-iff-primitivity alongside CHL, SFT conjugacy, and Fekete entropy.

## Mathlib Reuse

- `Mathlib.Dynamics.SymbolicDynamics.Basic`: reuses `SymbolicDynamics.FullShift.Subshift`,
  `shift`, `fullShift`, `cylinder`, `isOpen_cylinder`, `Pattern`, `Pattern.occursInAt`,
  `Pattern.fromConfig`, `forbidden`, `Subshift.ofForbidden`, and
  `finite_setOfPred_pattern_support_eq` (`IsWord` avoids the `[Inhabited A]` requirement of
  `Pattern`/`LanguageOn`, so entropy and sliding block codes apply to arbitrary finite alphabets).
- Relation to `Mathlib.Dynamics.TopologicalEntropy`: Mathlib defines topological entropy via
  Bowen–Dinaburg uniform covers and separated nets (`CoverEntropy`, `NetEntropy`); for compact
  subshifts over finite discrete alphabets with the product uniformity, that uniform-space
  entropy coincides with the combinatorial word-growth limit `topologicalEntropy` formalized here.
- `Mathlib.Analysis.Subadditive`: reuses `Subadditive`, `Subadditive.lim`, and
  `Subadditive.tendsto_lim` (Fekete's lemma).
- `Mathlib.LinearAlgebra.Matrix.Trace` and `Mathlib.Data.Matrix.Basic`: reuses `Matrix`, matrix
  powers `A ^ n`, and `Matrix.trace`.
- `Mathlib.Topology.Compactness.Compact` and `Mathlib.Topology.Homeomorph.Defs`: reuses Tychonoff
  compactness of finite product spaces and homeomorphisms (`≃ₜ`).
- `Mathlib.SetTheory.Cardinal.Finite`: reuses `Nat.card`, `Nat.card_congr`, `Nat.card_sigma`,
  and `Nat.card_le_card_of_injective`.

## Files

- `Statement.lean`: transparent definitions and the seven closed `Claim.*` propositions.
- `Proof/CurtisHedlundLyndon.lean`: proof of `Claim.curtis_hedlund_lyndon` and shared topological
  and shift-commutation lemmas.
- `Proof/SubshiftOfFiniteType.lean`: matrix path-counting machinery and proofs of the four SFT and
  vertex-shift claims.
- `Proof/TopologicalEntropy.lean`: Fekete subadditive convergence and proofs of the two
  topological entropy claims.
- `Theorem.lean`: public gateway exporting the seven theorems matching `Claim.*`.

## Verification

```sh
lake build TruthMines.Dynamics.SymbolicDynamics.Theorem
python3 tools/verify_lean.py --compiled --require-compiled   TruthMines/Dynamics/SymbolicDynamics/Statement.lean   TruthMines/Dynamics/SymbolicDynamics/Theorem.lean   TruthMines/Dynamics/SymbolicDynamics/Proof/*.lean
python3 tools/check_concepts.py
```

## License

MIT (`SPDX-License-Identifier: MIT`).
