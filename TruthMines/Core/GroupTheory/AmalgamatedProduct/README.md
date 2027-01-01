# Amalgamated Free Products: Solitar's Conjugacy Theorem, Serre's Torsion & Finite Subgroup Theorems, and the Bass–Serre Tree

## Overview

This package provides graduate-level combinatorial and geometric group theory for indexed amalgamated free products of groups, building directly on Mathlib's `Monoid.PushoutI`, `SimpleGraph.IsTree`, and standard `Quotient`/`Sigma`/`Sum` group actions.

All theorems are universe-polymorphic over an arbitrary index type `ι : Type*`, family of groups `G : ι → Type*`, amalgamated base group `H : Type*`, and injective homomorphisms `φ : ∀ i, H →* G i`.

## Mathlib v4.35.0 Reuse and Gap

Mathlib v4.35.0 (`Mathlib.GroupTheory.PushoutI`) already constructs the wide pushout `Monoid.PushoutI φ`, proves its universal property (`of`, `base`, `lift`, `homEquiv`, `induction_on`), constructs the van der Waerden normal-form bijection (`NormalWord.equiv`), and establishes `of_injective`, `base_injective`, `Reduced.exists_normalWord_prod_eq`, `Reduced.eq_empty_of_mem_range`, and `inf_of_range_eq_base_range`.

Mathlib does not yet formalize syllable-length invariance, cyclically reduced words, Solitar's conjugacy theorem, Serre's elementwise torsion theorem, torsion-free preservation, the center theorem for amalgamated free products, Serre's fixed-point theorem for finite groups acting on trees, the Bass–Serre tree of an amalgamated free product, or Serre's finite subgroup theorem. Every definition and theorem here builds directly on `Monoid.PushoutI` and `SimpleGraph.IsTree` without redefining amalgamated products, normal words, or trees.

## Literature References

- J.-P. Serre, *Trees*, Springer (1980), Ch. I, §1.3 Cor. 1 (element torsion), §4.1 Thm. 7 & §4.5 Thm. 9 (Bass–Serre tree of an amalgam / star of groups), and §4.3 (fixed-point theorem for finite groups acting on trees and finite subgroups of amalgamated products).
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer (1977), Ch. IV, §2, Thms. 2.6–2.8 (normal forms, torsion, and Solitar's conjugacy theorem).
- W. Magnus, A. Karrass, and D. Solitar, *Combinatorial Group Theory*, Interscience (1966), §4.2 Cor. 4.5 (center theorem) and §4.2 Thm. 4.6 (conjugacy theorem).

## Modules and Main Declarations

| Module | Main Declarations |
| --- | --- |
| `CyclicallyReduced.lean` | `syllableLength`, `syllableLength_eq_normalWord_length`, `syllableLength_ofCoprodI`, `syllableLength_eq_zero_iff`, `syllableLength_eq_one_iff`, `IsCyclicallyReduced`, `IsCyclicallyReducedElem`, `exists_conj_cyclicallyReduced`, `syllableLength_pow_of_cyclicallyReduced`, `not_isOfFinOrder_of_cyclicallyReduced`, `cyclicRotate`, `solitar_conjugacy_core`, `not_isConj_of_range_of_cyclicallyReduced`, `solitar_conjugacy_cyclicallyReduced_iff`, `length_eq_of_isConj_cyclicallyReduced`, `solitar_conjugacy_factor_not_conj_base`, `AmalgamConjStep`, `solitar_conjugacy_base_of`, `solitar_conjugacy_base_iff` |
| `TorsionAndCenter.lean` | `exists_isConj_base_or_of_of_isOfFinOrder`, `exists_isConj_of_isOfFinOrder`, `not_isOfFinOrder_of_torsionFree`, `not_isOfFinOrder_of_torsionFree_general`, `center_le_range_base`, `base_mem_center_iff`, `mem_center_iff` |
| `BassSerreTree.lean` | `treePath`, `exists_fixed_vertex_of_finite_action_on_tree`, `bassSerreProj`, `BassSerreVertex`, `bassSerreAdj`, `bassSerreGraph`, `bassSerre_smul_adj`, `bassSerre_no_edge_inversion`, `mem_stabilizer_inl_iff`, `mem_stabilizer_inr_iff`, `bassSerreGraph_connected`, `bassSerreGraph_isAcyclic`, `bassSerreGraph_isTree`, `exists_conj_le_of_range_of_finite`, `exists_map_conj_le_of_range_of_finite` |

## License

MIT (`SPDX-License-Identifier: MIT`). All external imports are standard Mathlib modules.
