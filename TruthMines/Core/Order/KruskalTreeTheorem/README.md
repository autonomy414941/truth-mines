# Kruskal's Tree Theorem and Friedman's `TREE(k)` Finiteness

A reusable, universe-polymorphic Lean 4 formalization of Kruskal's Tree Theorem (Kruskal 1960; Nash-Williams 1963) and Harvey Friedman's finite miniaturization theorem establishing the finiteness and exact small values of `TREE(k)` (Simpson 1985; Smith 1985; Gallier 1991; Friedman 2000, 2006):

1. **Finite Rooted Labeled Trees & Homeomorphic Embeddings** (`LabeledTrees.lean`): inductive finite rooted ordered labeled trees `LTree α`, vertex count `LTree.size`, structural induction `LTree.ind`, label-occurrence and proper-subtree predicates, ordered homeomorphic embedding `TreeEmbed r` (Gallier 1991, Def. 4.4) built directly over Mathlib's `List.SublistForall₂`, unordered homeomorphic embedding `UnorderedTreeEmbed r` (Kruskal 1960; cf. Gallier 1991, Def. 4.14) proved equivalent to permutation + `List.SublistForall₂`, preorder/monotonicity/size-monotonicity laws, and the implication `TreeEmbed r → UnorderedTreeEmbed r`.
2. **Kruskal's Tree Theorem** (`KruskalTheorem.lean`): Nash-Williams's (1963) minimal-bad-sequence proof directly invoking Mathlib's minimal-bad-sequence framework (`Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq`) and Higman's Lemma (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`) on the immediate-child forest of a size-minimal bad sequence, yielding WQO for both ordered and unordered labeled trees, finite-label (`r := Eq`) trees, and unlabeled rooted trees.
3. **Friedman's Finite Miniaturization & `TREE(k)` Finiteness** (`FriedmanTreeFiniteness.lean`): finiteness of size-bounded `α`-labeled trees (`finite_ltree_size_le`), general WQO miniaturization (`wqo_finite_miniaturization`, derived directly from Mathlib's inverse-system König's Infinity Lemma `exists_seq_forall_proj_of_forall_finite` in `Mathlib.Order.KonigLemma`), Friedman's finite miniaturization of Kruskal's theorem (`friedman_tree_miniaturization`, `friedman_unordered_tree_miniaturization`), unconditional well-definedness and exact maximality characterization of `friedmanTreeBound k` (`TREE(k)`) and its ordered counterpart `friedmanOrderedTreeBound k`, and concrete exact values `TREE(0) = 0`, `TREE(1) = 1`, `TREE(2) = 3` (proved for both unordered and ordered trees).

## Main Theorems

- **Kruskal's Tree Theorem (Ordered & Unordered)** (`kruskal_tree_theorem`, `wellQuasiOrdered_treeEmbed`, `kruskal_tree_theorem_seq`, `kruskal_unordered_tree_theorem`, `wellQuasiOrdered_unorderedTreeEmbed` in `KruskalTheorem.lean`; Kruskal 1960, §2; Nash-Williams 1963, pp. 833–835; Gallier 1991, Theorem 4.5): if `r` is a well-quasi-order (reflexive, transitive, `Set.PartiallyWellOrderedOn Set.univ r`) on `α`, then both `TreeEmbed r` and `UnorderedTreeEmbed r` are well-quasi-orders on `LTree α`.
- **Finite-Label and Unlabeled Specializations** (`kruskal_tree_theorem_finite`, `kruskal_tree_theorem_unlabeled`, `kruskal_unordered_tree_theorem_finite`, `kruskal_unordered_tree_theorem_unlabeled` in `KruskalTheorem.lean`; Gallier 1991, Theorem 4.12): for any `[Finite α]` with `r := Eq`, and in particular for unlabeled rooted finite trees (`α = Unit`), `TreeEmbed Eq` and `UnorderedTreeEmbed Eq` are well-quasi-ordered.
- **Friedman's Finite Miniaturization of Kruskal's Theorem** (`friedman_tree_miniaturization`, `friedman_unordered_tree_miniaturization` in `FriedmanTreeFiniteness.lean`; Simpson 1985, Theorem 1.8; Gallier 1991, §5, Theorem 5.1, generalized from the linear bound `|t_m| ≤ k(m + 1)` to any bounding function `b : ℕ → ℕ`): for every `k : ℕ` and every size bound `b : ℕ → ℕ`, there exists `N : ℕ` such that every sequence of `N` `Fin k`-labeled finite trees with `(T i).size ≤ b i` contains `i < j` with `TreeEmbed Eq (T i) (T j)` (and hence `UnorderedTreeEmbed Eq (T i) (T j)`).
- **Finiteness, Maximality, and Exact Small Values of `TREE(k)`** (`friedmanTreeBound`, `exists_bad_treeSeq_of_le`, `not_exists_bad_treeSeq_of_gt`, `friedmanTreeBound_eq_iff`, `friedmanTreeBound_zero`, `friedmanTreeBound_one`, `friedmanTreeBound_two` and ordered counterparts in `FriedmanTreeFiniteness.lean`; Smith 1985; Gallier 1991, §5; Friedman 2000, 2006): specializing to `(T i).size ≤ i + 1` yields a well-defined exact maximum length `TREE(k) : ℕ` satisfying `TREE(0) = 0`, `TREE(1) = 1`, and `TREE(2) = 3` (identical for both unordered and ordered rooted trees).

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating `WellQuasiOrdered`, `Set.PartiallyWellOrderedOn`, Dickson's Lemma, Higman's Lemma, or König's Infinity Lemma, and without introducing global orphan `instance` declarations:

- `Mathlib.Order.WellFoundedSet`: `Set.PartiallyWellOrderedOn`, `Set.PartiallyWellOrderedOn.iff_not_exists_isMinBadSeq`, `Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq`, `Set.PartiallyWellOrderedOn.exists_monotone_subseq`, `Set.partiallyWellOrderedOn_univ_iff`, and **Higman's Lemma** `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`.
- `Mathlib.Order.WellQuasiOrder` (transitively via `WellFoundedSet`): `WellQuasiOrdered` and `Finite.wellQuasiOrdered`.
- `Mathlib.Order.KonigLemma`: **König's Infinity Lemma** for inverse systems (`exists_seq_forall_proj_of_forall_finite`), used directly for the compactness step (`konig_prefix_tree` / `wqo_finite_miniaturization`).
- `Mathlib.Data.List.Forall2`: `List.SublistForall₂` and `List.sublistForall₂_map_right_iff`.
- `Mathlib.Data.List.Perm.Basic` & `Mathlib.Algebra.BigOperators.Group.List.Basic`: `List.Perm`, `List.getElem_cons_eraseIdx_perm`, `List.Perm.map`, `List.Perm.sum_eq`.
- `Mathlib.Basic.Finite.Prod`, `Mathlib.Basic.Finite.Sigma`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.Set.Finite.Basic`: `Finite.of_injective`, `Set.toFinite`, and finite dependent function instances.

**Gap in Mathlib v4.35.0:** Mathlib has binary trees (`Mathlib.Data.Tree.Basic`, `BinaryTree`), WQO basics, Dickson's Lemma, Higman's Lemma (`WellFoundedSet.lean`), and König's Infinity Lemma (`KonigLemma.lean`), but does not contain finite arbitrary-branching labeled trees, homeomorphic tree embeddings, Kruskal's Tree Theorem, Friedman's finite miniaturization of Kruskal's Theorem, or the `TREE(k)` function and its exact base values.

## Modules

| Module | Contents |
|---|---|
| `LabeledTrees.lean` | `LTree`, `LTree.label`, `LTree.children`, `LTree.size`, `LTree.ind`, `LTree.HasLabel`, `LTree.ProperSubtree`, `TreeEmbed`, `treeEmbed_node_iff`, `TreeEmbed.{refl,trans,isPreorder,mono,size_le,eq_of_size_eq}`, `UnorderedTreeEmbed`, `unorderedTreeEmbed_node_iff`, `unorderedTreeEmbed_node_iff_perm`, `UnorderedTreeEmbed.{refl,trans,isPreorder,mono,size_le}`, `TreeEmbed.toUnordered`, `hasLabel_iff_treeEmbed_leaf`, `hasLabel_iff_unorderedTreeEmbed_leaf`. |
| `KruskalTheorem.lean` | `kruskal_tree_theorem`, `wellQuasiOrdered_treeEmbed`, `kruskal_tree_theorem_seq`, `kruskal_tree_theorem_finite`, `wellQuasiOrdered_treeEmbed_eq_of_finite`, `kruskal_tree_theorem_unlabeled`, `kruskal_unordered_tree_theorem`, `wellQuasiOrdered_unorderedTreeEmbed`, `kruskal_unordered_tree_theorem_finite`, `wellQuasiOrdered_unorderedTreeEmbed_eq_of_finite`, `kruskal_unordered_tree_theorem_unlabeled`. |
| `FriedmanTreeFiniteness.lean` | `finite_ltree_size_le`, `wqo_finite_miniaturization` (with prefix-tree wrapper `konig_prefix_tree` over `exists_seq_forall_proj_of_forall_finite`), `friedman_tree_miniaturization`, `friedman_unordered_tree_miniaturization`, `IsFriedmanBadSeq`, `friedmanBoundOfWQO`, `friedmanTreeBound`, `friedmanOrderedTreeBound`, `exists_bad_treeSeq_of_le`, `not_exists_bad_treeSeq_of_gt`, `friedmanTreeBound_eq_iff`, `friedmanTreeBound_le_ordered`, and exact values `friedmanTreeBound_{zero,one,two}` and `friedmanOrderedTreeBound_{zero,one,two}`. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `LTree`, `TreeEmbed`, `UnorderedTreeEmbed` | `LabeledTrees` | Kruskal (1960); Gallier (1991) Defs. 4.4, 4.14 | Finite rooted labeled trees and ordered/unordered homeomorphic embeddings. |
| `TreeEmbed.isPreorder`, `UnorderedTreeEmbed.isPreorder`, `TreeEmbed.toUnordered` | `LabeledTrees` | Nash-Williams (1963); Gallier (1991) §4 | Preorder structure on tree embeddings and inclusion of ordered into unordered embeddings. |
| `unorderedTreeEmbed_node_iff_perm` | `LabeledTrees` | Kruskal (1960) | Equivalence of injective child matching with permutation + `List.SublistForall₂`. |
| `kruskal_tree_theorem`, `wellQuasiOrdered_treeEmbed` | `KruskalTheorem` | Kruskal (1960) §2; Nash-Williams (1963); Gallier (1991) Thm. 4.5 | Ordered Kruskal's Tree Theorem via minimal bad sequences and Mathlib's Higman's Lemma. |
| `kruskal_unordered_tree_theorem` | `KruskalTheorem` | Kruskal (1960) §2 | Unordered Kruskal's Tree Theorem deduced from the ordered theorem. |
| `kruskal_tree_theorem_finite`, `kruskal_tree_theorem_unlabeled` | `KruskalTheorem` | Kruskal (1960); Gallier (1991) Thm. 4.12 | Finite-label (`r := Eq`) and unlabeled (`Unit`) specializations. |
| `finite_ltree_size_le`, `wqo_finite_miniaturization` | `FriedmanTreeFiniteness` | Simpson (1985) §1; Gallier (1991) §5 | Finiteness of size-bounded trees and general WQO compactness via `Mathlib.Order.KonigLemma`. |
| `friedman_tree_miniaturization`, `friedman_unordered_tree_miniaturization` | `FriedmanTreeFiniteness` | Simpson (1985) Thm. 1.8; Gallier (1991) Thm. 5.1 | Finite miniaturization of Kruskal's Tree Theorem for arbitrary size bounds `b : ℕ → ℕ`. |
| `friedmanTreeBound`, `exists_bad_treeSeq_of_le`, `not_exists_bad_treeSeq_of_gt` | `FriedmanTreeFiniteness` | Smith (1985); Gallier (1991) §5; Friedman (2000, 2006) | Unconditional definition and exact maximality of `TREE(k)` (and ordered variant `friedmanOrderedTreeBound`). |
| `friedmanTreeBound_zero`, `friedmanTreeBound_one`, `friedmanTreeBound_two` | `FriedmanTreeFiniteness` | Friedman (2006, FOM 272 & 273) | Concrete exact values `TREE(0) = 0`, `TREE(1) = 1`, `TREE(2) = 3` (for both unordered and ordered trees). |

## References

- J. B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*, Transactions of the American Mathematical Society 95 (1960), 210–225.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering finite trees*, Mathematical Proceedings of the Cambridge Philosophical Society 59 (1963), 833–835.
- S. G. Simpson, *Nonprovability of certain combinatorial properties of finite trees*, in *Harvey Friedman's Research on the Foundations of Mathematics* (L. A. Harrington et al., eds., Studies in Logic and the Foundations of Mathematics 117, North-Holland, 1985), 87–117.
- R. L. Smith, *The consistency strength of some finite forms of Higman's theorem and Kruskal's theorem*, in *Harvey Friedman's Research on the Foundations of Mathematics* (North-Holland, 1985), 119–136.
- J. H. Gallier, *What's so special about Kruskal's theorem and the ordinal Γ₀? A survey of some results in proof theory*, Annals of Pure and Applied Logic 53 (1991), 199–260.
- H. M. Friedman, *Enormous Integers in Real Life*, Ohio State University manuscript (2000), and Foundations of Mathematics (FOM) postings *272:Sigma01/optimal* (24 March 2006) and *273:Sigma01/optimal/size* (28 March 2006).

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
