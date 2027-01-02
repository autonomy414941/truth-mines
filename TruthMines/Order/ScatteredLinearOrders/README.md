# Scattered Linear Orders: Hausdorff's Structure and Condensation Theory

## Overview

A linear order `L` is **scattered** (`IsScattered L`) if it admits no order embedding from the
rational numbers `ℚ`. Felix Hausdorff's 1908 structure theory characterizes scattered linear orders
both internally via transfinite iterated finite condensation and structurally via the transfinite
Hausdorff hierarchy generated from empty and singleton linear orders under well-ordered and
reverse well-ordered lexicographic sums, and decomposes every linear order canonically as a dense
lexicographic sum of maximal scattered convex intervals.

## Primary Literature

- Felix Hausdorff (1908), *Grundzüge einer Theorie der geordneten Mengen*, *Mathematische Annalen*
  65 (4), 435–505 ([doi:10.1007/BF01451165](https://doi.org/10.1007/BF01451165)).
- Joseph G. Rosenstein (1982), *Linear Orderings*, Pure and Applied Mathematics Vol. 98, Academic
  Press, ISBN 978-0-12-597680-0: Proposition 2.17, Theorem 4.9, and Theorems 5.24 & 5.26.

## Mathlib Comparison and Edge-Case Conventions

- **Mathlib reuse vs. local definitions:** This concept directly reuses Mathlib v4.35.0's
  `LinearOrder`, `OrderEmbedding`, `OrderIso`, `OrderHom`, `OrderDual`, `WellFoundedLT`,
  `WellFoundedGT`, `DenselyOrdered`, `Set.Icc`, `Set.OrdConnected`, `Set.Finite`, `Ordinal`,
  `Ordinal.limitRecOn`, lexicographic sigma orders `Σₗ` (`Mathlib.Order.Sigma`), and
  `Order.embedding_from_countable_to_dense` (`Mathlib.Order.CountableDenseLinearOrder`). Because
  Mathlib v4.35.0 has no theory of scattered linear orders, Hausdorff rank, or condensations,
  `IsScattered`, `IsHausdorffClosed`, `InHausdorffHierarchy`, `HasHausdorffRank`,
  `FiniteCondStep`, `FiniteCondRel`, and `ScatteredEquiv` are defined transparently in
  `Statement.lean`.
- **Empty and singleton linear orders:** Any `Subsingleton L` (including empty linear orders) is
  vacuously scattered, lies in `InHausdorffHierarchy` with `HasHausdorffRank 0`, collapses at stage
  `0` of `FiniteCondRel`, and produces a `Subsingleton` (vacuously `DenselyOrdered`) quotient `Q`
  in `hausdorff_condensation_decomposition`.
- **Elementary closure lemmas:** Heredity under order embeddings, dual invariance, and
  well-ordered and reverse well-ordered scatteredness are proved as internal lemmas in
  `Proof/Basic.lean` to support the headline theorems rather than advertised as separate
  `Claim.*` declarations.

## Claims

All public claims are declared in `Statement.lean` under
`TruthMines.Order.ScatteredLinearOrders.Claim.*` and proved in `Theorem.lean`:

| Claim | Role | Mathematical content | Verified literature locator |
|---|---|---|---|
| `scattered_sigmaLex` | law | Lexicographic sums of scattered linear orders over a scattered index order are scattered | Hausdorff (1908); Rosenstein (1982), Proposition 2.17 |
| `hausdorff_structure_and_rank` | law | `IsScattered L ↔ InHausdorffHierarchy L` and `IsScattered L ↔ ∃ r : Ordinal, HasHausdorffRank r L` | Hausdorff (1908); Rosenstein (1982), Theorem 5.26 (and countable Theorem 5.24) |
| `scattered_iff_finite_condensation_collapses` | law | `IsScattered L ↔ ∃ α : Ordinal, Subsingleton (Quot (FiniteCondRel α))` | Hausdorff (1908); Rosenstein (1982), Ch. 5, Theorem 5.26 |
| `hausdorff_condensation_decomposition` | law | Canonical scattered condensation quotient `Q` (`DenselyOrdered`, `Subsingleton Q ↔ IsScattered L`), maximal scattered convex fibers, and `L ≃o Σₗ q : Q, {x // π x = q}` | Hausdorff (1908); Rosenstein (1982), Theorem 4.9 |
| `hausdorff_condensation_unique` | law | Uniqueness of the scattered condensation quotient up to a unique commuting `OrderIso` | Hausdorff (1908); Rosenstein (1982), Theorem 4.9 |

## Files

- `Statement.lean`: transparent definitions and the 5 public `Claim.*` propositions.
- `Proof/Basic.lean`: scatteredness closure laws (embeddings, duals, well-orders,
  lexicographic sums), general lexicographic fiber decomposition (`sigmaLexOrderIsoOfOrderHom`), and
  the canonical quotient `LinearOrder` of a convex equivalence relation (`IsConvexEquiv`, `ConvexQuot`).
- `Proof/Condensation.lean`: proof of Hausdorff's scattered condensation decomposition theorem and
  its universal uniqueness property.
- `Proof/FiniteCondensation.lean`: transfinite monotonicity and Hartogs-style stabilization of
  `FiniteCondRel`, suborder closure of `HasHausdorffRank`, transfinite induction placing every
  finite-condensation class in the Hausdorff rank hierarchy, and the three-way equivalence between
  scatteredness, finite-condensation collapse, `HasHausdorffRank`, and `InHausdorffHierarchy`.
- `Theorem.lean`: public gateway exporting the 5 theorems in exact 1-to-1 bijection with
  `Statement.lean`.

## Verification

```bash
lake build TruthMines.Order.ScatteredLinearOrders.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Order/ScatteredLinearOrders/Statement.lean \
  TruthMines/Order/ScatteredLinearOrders/Theorem.lean \
  TruthMines/Order/ScatteredLinearOrders/Proof/*.lean
python3 tools/check_concepts.py
```
