# Matroid Intersection, Matroid Union, Matroid Partitioning, and Rado's Theorem

This package provides an unconditional Lean 4 formalization of the classical min-max theory of matroid intersection, matroid union, matroid partitioning (covering and base packing), and Rado's independent transversal theorem, built directly on Mathlib's `Matroid` API (`Matroid.Indep`, `Matroid.IsBase`, `Matroid.IsBasis`, `Matroid.eRk`, `Matroid.eRank`, `Matroid.closure`, `Matroid.sum'`, `Matroid.comapOn`, `Matroid.freeOn`, `IndepMatroid.ofFinitaryCardAugment`).

## Mathlib Reuse & Generality

- Zero matroid definitions are duplicated: every theorem is stated directly over Mathlib's `Matroid α` using `M.Indep`, `M.IsBase`, `M.eRk`, and `M.eRank`.
- Using Mathlib's `Indep.closure_sInter_eq_biInter_closure_of_forall_subset` and `Matroid.RankFinite`, weak duality, the triangular exchange lemma, shortest augmenting paths, and the dual certificate lemma require no finiteness hypotheses at all.
- Edmonds's Matroid Intersection, Matroid Union, Matroid Covering, and Matroid Base-Packing theorems hold for all finite-rank matroids (`[M.RankFinite]`, which automatically covers all finite matroids `[M.Finite]`), and Rado's Theorem holds for arbitrary (even infinite-rank) matroids `M : Matroid α` and any finite set family `S : ι → Set α` (`[Fintype ι]`).

## Modules

| Module | Contents |
|---|---|
| `ExchangeGraph.lean` | Auxiliary exchange digraph `D(M₁, M₂, I)` (`augmentableSet`, `exchangeArc`, `IsAugmentingPath`, `IsShortestAugmentingPath`), weak duality (`commonIndep_encard_le_eRk_add_eRk`), Krogdahl's single-matroid triangular exchange lemma (`indep_triangular_exchange`, `indep_triangular_exchange_insert`), shortest augmenting path theorem (`IsShortestAugmentingPath.augment`, `IsShortestAugmentingPath.ncard_symmDiff`), and the dual certificate lemma (`exists_dual_certificate_of_not_hasAugmentingPath`). |
| `Intersection.lean` | Augmenting-path optimality characterization (`hasAugmentingPath_of_encard_lt`, `isMaxCommonIndep_iff_not_hasAugmentingPath`), Edmonds's Matroid Intersection Theorem (`edmonds_matroid_intersection`, `edmonds_matroid_intersection_right`, `edmonds_matroid_intersection_ncard`), `iSup = iInf` and `sSup = sInf` min-max formulations (`iSup_commonIndep_encard_eq_iInf_eRk`, `sSup_commonIndep_encard_eq_sInf_eRk`, `sSup_commonIndep_ncard_eq_sInf_toNat`), and the common base existence criterion (`exists_common_isBase_iff`, `exists_common_isBase_of_eRank_eq_iff`). |
| `MatroidUnion.lean` | Rank formulas for `Matroid.comapOn` (`eRk_comapOn`) and `Matroid.sum'` (`eRk_sum'`), construction of the Matroid Union `matroidUnion M : Matroid α` (`UnionIndep`, `unionIndep_aug`, `matroidUnion`, `matroidUnion_ground`, `matroidUnion_indep_iff`), and Edmonds's Matroid Union Rank Formula (`eRk_matroidUnion_le`, `exists_eRk_matroidUnion_eq`, `eRk_matroidUnion_eq_iInf`, `eRk_matroidUnion_eq_sInf`, `exists_toNat_eRk_matroidUnion_eq`). |
| `PartitionAndRado.lean` | Edmonds's Matroid Covering Theorem (`exists_covering_indep_iff`, `exists_covering_indep_iff_ncard`), Edmonds's Matroid Base-Packing Theorem (`exists_disjoint_bases_iff`, `exists_disjoint_bases_iff_ncard`), and Rado's Theorem on Independent Transversals (`rado_independent_transversal`, `rado_independent_transversal_nat`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `commonIndep_encard_le_eRk_add_eRk` | `ExchangeGraph` | Oxley §11.3; Schrijver Thm. 41.1 | Weak duality `I.encard ≤ M₁.eRk A + M₂.eRk (M₁.E \ A)`. |
| `indep_triangular_exchange` | `ExchangeGraph` | Krogdahl (1975); Schrijver Thm. 39.13 | Single-matroid triangular exchange lemma preserving independence and closure. |
| `IsShortestAugmentingPath.augment` | `ExchangeGraph` | Schrijver Ch. 41, Thm. 41.1 | Augmenting along a shortest path yields a common independent set of size `I.encard + 1`. |
| `exists_dual_certificate_of_not_hasAugmentingPath` | `ExchangeGraph` | Schrijver Ch. 41, Thm. 41.1 | Absence of an augmenting path produces `A ⊆ M₁.E` attaining `I.encard = M₁.eRk A + M₂.eRk (M₁.E \ A)`. |
| `edmonds_matroid_intersection`, `iSup_commonIndep_encard_eq_iInf_eRk`, `sSup_commonIndep_ncard_eq_sInf_toNat` | `Intersection` | Edmonds (1970); Oxley §11.3; Schrijver Thm. 41.1 | Edmonds's Matroid Intersection Theorem (existence and `iSup = iInf` / `sSup = sInf` forms). |
| `exists_common_isBase_iff` | `Intersection` | Edmonds (1970); Schrijver Cor. 41.1a | Necessary and sufficient rank condition for two matroids to share a common base. |
| `matroidUnion`, `exists_eRk_matroidUnion_eq`, `eRk_matroidUnion_eq_iInf` | `MatroidUnion` | Edmonds (1965); Oxley Thm. 11.3.1; Schrijver Thm. 42.1, Cor. 42.1a | Construction of the matroid union and Edmonds's Matroid Union Rank Formula. |
| `exists_covering_indep_iff`, `exists_covering_indep_iff_ncard` | `PartitionAndRado` | Edmonds (1965); Oxley §11.3; Schrijver Ch. 42 (Cors. 42.1a–b) | Edmonds's Matroid Covering Theorem (`k` independent sets cover `M.E`). |
| `exists_disjoint_bases_iff`, `exists_disjoint_bases_iff_ncard` | `PartitionAndRado` | Edmonds (1965); Oxley §11.3; Schrijver Ch. 42 (Cors. 42.1a–b) | Edmonds's Matroid Base-Packing Theorem (`k` pairwise disjoint bases). |
| `rado_independent_transversal`, `rado_independent_transversal_nat` | `PartitionAndRado` | Rado (1942); Oxley Thm. 11.2.2; Schrijver §41.1 | Rado's Theorem on Independent Transversals for arbitrary matroids and finite set families. |

## References

- R. Rado, *A theorem on independence relations*, Quart. J. Math. Oxford Ser. 13 (1942), 83–89.
- J. Edmonds, *Minimum partition of a matroid into independent subsets*, J. Res. Nat. Bur. Standards Sect. B 69B (1965), 67–72.
- J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial Structures and Their Applications, Gordon and Breach (1970), 69–87.
- S. Krogdahl, *A combinatorial base for some optimal matroid structural algorithms*, Technical Report STAN-CS-74-472, Stanford University (1975).
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011), Chapter 11 (Theorem 11.2.2, Theorem 11.3.1, §11.3).
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer (2003), Chapters 39, 41, and 42 (Theorems 39.13, 41.1, 42.1; Corollaries 41.1a, 42.1a–b).
