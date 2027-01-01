# Martin's Axiom and Consequences

`TruthMines.Core.SetTheory.MartinAxiom` formalizes **Martin's Axiom** `MA(κ)`, its forcing-poset
foundations, its topological Baire-category equivalence, and its classical consequences for Baire
category, Lebesgue measure, cardinal arithmetic, and Suslin's Hypothesis.

## Overview

The package is organized into three modules:

1. **`ForcingPosetAndMA.lean`** — Forcing preorders and partial orders (`Compatible`,
   `Incompatible`, `IsForcingAntichain`, `IsCCC`, `IsDense`, `IsGeneric`), the Rasiowa–Sikorski
   lemma (`rasiowa_sikorski_mem`, `rasiowa_sikorski`), Martin's Axiom `MartinAxiom κ`, basic
   properties (`martinAxiom_aleph0`, `martinAxiom_mono`, pointed/preorder transfer, and `MartinAxiom.downLift` transferring `MA(lift κ)` at universe `u` down to universe `0`),
   the closure-subposet reduction to posets of cardinality `≤ κ` (`exists_ccc_subposet_card_le`,
   `martinAxiom_iff_card_le`), failure of `MA(2^{ℵ₀})` via Cohen forcing `FinPartialFun ℕ Bool`
   (`not_martinAxiom_continuum`, `MartinAxiom.lt_continuum`), strengthening criteria (`IsLinked`,
   `IsCentered`, `IsSigmaLinked`, `IsSigmaCentered`, `IsKnaster`, binary and finite products),
   and ccc / Knaster preservation for finite-support products (`FinSuppProd`) and finite
   partial-function forcing `Fn(I, J)` (`isKnaster_finSuppProd`, `isCCC_finSuppProd`,
   `isKnaster_finPartialFun`, `isCCC_finPartialFun`) proved via Shanin's Δ-system lemma.
2. **`BaireAndMeasure.lean`** — CCC topological spaces (`IsCCCTopSpace`, `NonemptyOpen`,
   `isCCC_nonemptyOpen_iff`, `isCCCTopSpace_of_separable`, `isCCCTopSpace_of_secondCountable`),
   the topological / Baire-category characterization of `MA(κ)` (`martinAxiom_iff_compact_t2_ccc`:
   `MA(κ)` holds iff no nonempty compact Hausdorff ccc space is a union of `≤ κ` nowhere dense
   sets, via the Stone space `StoneSpec (RegCut P)` of the Boolean algebra
   `RegCut P := Heyting.Regular (LowerSet P)` of regular cuts), Baire-category additivity in second-countable spaces
   and second-countable Baire spaces (`isMeagre_sUnion_of_isNowhereDense_of_secondCountable`,
   `isMeagre_sUnion_of_secondCountable`, `dense_compl_sUnion_of_isMeagre_of_baire`, plus
   `dense_compl_sUnion_of_isMeagre_of_compact_t2`), and measure-zero union additivity for
   outer-regular Borel measures on second-countable spaces (`OpenMeasureLT`, `isCCC_openMeasureLT`,
   `measure_sUnion_eq_zero_of_outerRegular`), specialized to Lebesgue measure `volume` on `ℝ`
   (`volume_sUnion_eq_zero_real`).
3. **`SuslinAndCombinatorics.lean`** — Almost-disjoint families (`IsAlmostDisjoint`,
   `exists_almostDisjoint_continuum`), Martin–Solovay almost-disjoint coding
   (`almostDisjoint_coding`), Martin–Solovay cardinal arithmetic (`cardinal_pow_eq_continuum`:
   under `MA(κ)` for infinite `κ`, `2 ^ κ = 2 ^ ℵ₀`), set-theoretic trees, heights, levels,
   `ω₁`-trees, Aronszajn trees, and Suslin trees (`IsTree`, `treeHeight`, `treeLevel`,
   `IsOmegaOneTree`, `IsAronszajnTree`, `IsSuslinTree`, `isSuslinTree_iff_uncountable`,
   `isCCC_orderDual_iff_of_isTree`), and Suslin's Hypothesis from `MA(ℵ₁)`
   (`no_suslinTree_of_martinAxiom_aleph_one`: `MA(ℵ₁)` implies there is no Suslin tree).

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 and pure-MIT `TruthMines/Core/` without
duplicating existing infrastructure or declaring global orphan instances:

- **Order filters, ideals, coinitial/cofinal sets, Heyting regular elements, countable preimages, and Rasiowa–Sikorski**
  (`Mathlib.Order.PFilter`, `Mathlib.Order.Ideal`, `Mathlib.Order.Bounds.Defs`,
  `Mathlib.Order.Antisymmetrization`, `Mathlib.Order.Antichain`, `Mathlib.Order.Preorder.Chain`,
  `Mathlib.Order.UpperLower.CompleteLattice`, `Mathlib.Order.UpperLower.Principal`,
  `Mathlib.Order.Heyting.Regular`, `Mathlib.Data.Set.Countable`): directly reuses `Order.PFilter`
  as forcing filters, `IsAntichain` for forcing antichains
  (`IsForcingAntichain A := IsAntichain Compatible A`) and tree antichains, `IsChain` for tree
  chains, `IsCoinitial` (`IsDense D := IsCoinitial D`) and `IsCofinal` on `Pᵒᵈ` for dense sets,
  `Order.idealOfCofinals` for `rasiowa_sikorski_mem` and `martinAxiom_aleph0`,
  `Antisymmetrization` to lift `MA(κ)` from partial orders to arbitrary ccc preorders,
  `Set.countable_of_injective_of_countable_image` for countable antichain/slice transfers, and
  `Heyting.Regular (LowerSet P)` for the `BooleanAlgebra` of regular cuts `RegCut P`.
- **Stone duality and Stone clopen basis**
  (`TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality`,
  `TruthMines.Core.Order.BooleanCompleteness.RegularOpenCompletion`): directly imports pure-MIT
  `StoneSpec`, `stoneRepIso` (with its `CompactSpace` and `T2Space` instances), and
  `exists_mem_stoneRepIso_subset_of_isOpen` to realize the Stone space of the Boolean algebra
  `RegCut P` of regular cuts in `martinAxiom_iff_compact_t2_ccc` without duplicating Stone-space
  or clopen-basis constructions.
- **Δ-System Lemma** (`TruthMines.Core.SetTheory.PartitionCalculus.DeltaSystem`): directly
  imports pure-MIT `delta_system_lemma_uncountable` to establish Knaster's property and the ccc
  for `FinSuppProd` and `FinPartialFun`.
- **Topology, Baire category, and compactness** (`Mathlib.Topology.Baire.Lemmas`,
  `Mathlib.Topology.Baire.LocallyCompactRegular`, `Mathlib.Topology.Bases`,
  `Mathlib.Topology.Compactness.Compact`, `Mathlib.Topology.Separation.Regular`): directly reuses
  `IsNowhereDense`, `IsMeagre`, `residual`, `BaireSpace`, `CompactSpace`, `T2Space`,
  `SecondCountableTopology`, `TopologicalSpace.SeparableSpace`,
  `Set.PairwiseDisjoint.countable_of_isOpen`, `TopologicalSpace.exists_countable_basis`,
  `TopologicalSpace.isOpen_sUnion_countable`, `closed_nhds_basis`, and
  `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`.
- **Measure theory** (`Mathlib.MeasureTheory.Measure.Lebesgue.Basic`,
  `Mathlib.MeasureTheory.Measure.Regular`, `Mathlib.MeasureTheory.Measure.Continuity`):
  directly reuses `MeasureTheory.Measure`, `Measure.OuterRegular`, `Set.exists_isOpen_lt_of_lt`,
  `tendsto_measure_iUnion_atTop`, and Lebesgue measure `volume` on `ℝ`.
- **Cardinals and ordinals** (`Mathlib.SetTheory.Cardinal.{Aleph,Arithmetic,Continuum,Ordinal,Regular}`,
  `Mathlib.SetTheory.Cardinal.Cofinality.Ordinal`, `Mathlib.SetTheory.Ordinal.Basic`):
  directly reuses `Cardinal.aleph`, `Cardinal.isRegular_aleph_one`, `Ordinal.type`,
  `Ordinal.typein`, `Ordinal.typein_surj`, `Ordinal.card_type`, `Cardinal.lt_ord`, and
  `Ordinal.iSup_add_one_lt_of_lt_cof`.

Mathlib v4.35.0 and `TruthMines/Core/` do not contain Martin's Axiom, ccc forcing posets or
Knaster's property, the Stone-space / Baire-category equivalence of `MA(κ)`, `≤ κ`-additivity of
meagre or Lebesgue-null ideals under `MA(κ)`, almost-disjoint coding and `2 ^ κ = 2 ^ ℵ₀`, or
set-theoretic trees, Aronszajn/Suslin trees, and Suslin's Hypothesis from `MA(ℵ₁)`.

## Modules and Main Declarations

| Module | Main declarations | Standard references |
|---|---|---|
| `ForcingPosetAndMA.lean` | `Compatible`, `Incompatible`, `IsForcingAntichain`, `IsCCC`, `IsDense`, `IsGeneric`, `rasiowa_sikorski_mem`, `rasiowa_sikorski`, `MartinAxiom`, `martinAxiom_aleph0`, `martinAxiom_mono`, `MartinAxiom.exists_generic_mem`, `MartinAxiom.exists_generic_preorder_mem`, `MartinAxiom.downLift`, `exists_ccc_subposet_card_le`, `martinAxiom_iff_card_le`, `FinPartialFun`, `not_martinAxiom_continuum`, `MartinAxiom.lt_continuum`, `IsLinked`, `IsCentered`, `IsSigmaLinked`, `IsSigmaCentered`, `IsKnaster`, `IsKnaster.prod`, `isKnaster_pi_finset`, `FinSuppProd`, `isKnaster_finSuppProd`, `isCCC_finSuppProd`, `isKnaster_finPartialFun`, `isCCC_finPartialFun` | Kunen, Ch. II, Defs. 2.2–2.5, Example 5, Lemma 2.6, Lemma 3.1, Ex. 20 & Ch. VII, Def. 5.1, Lemma 5.4; Jech, Ch. 14, Lemma 14.4, Ch. 15, Defs. 15.10, 15.13, Lemma 15.14, Thm. 15.15, Cor. 15.16, & Ch. 16, Def. 16.11, Lemma 16.12, Ex. 16.10 |
| `BaireAndMeasure.lean` | `IsCCCTopSpace`, `NonemptyOpen`, `isCCC_nonemptyOpen_iff`, `isCCCTopSpace_of_separable`, `isCCCTopSpace_of_secondCountable`, `dense_compl_sUnion_of_isNowhereDense_of_compact_t2`, `sUnion_ne_univ_of_isNowhereDense_of_compact_t2`, `dense_compl_sUnion_of_isMeagre_of_compact_t2`, `forcingPerp`, `lowerSet_coe_compl`, `isRegular_lowerSet_iff`, `RegCut`, `isCCCTopSpace_stoneSpec_regCut`, `nonempty_stoneSpec_regCut`, `martinAxiom_iff_compact_t2_ccc`, `isMeagre_sUnion_of_isNowhereDense_of_secondCountable`, `isMeagre_sUnion_of_secondCountable`, `dense_compl_sUnion_of_isMeagre_of_baire`, `OpenMeasureLT`, `isCCC_openMeasureLT`, `measure_sUnion_eq_zero_of_outerRegular`, `volume_sUnion_eq_zero_real` | Kunen, Ch. II, Def. 1.7, Lemma 1.8, Thms. 2.20, 2.21, 2.22, 3.4, Ex. 13; Jech, Ch. 16, Thm. 16.23; Fremlin (1984) |
| `SuslinAndCombinatorics.lean` | `IsAlmostDisjoint`, `exists_almostDisjoint_continuum`, `almostDisjoint_coding`, `cardinal_pow_eq_continuum`, `IsTree`, `treeHeight`, `treeLevel`, `treeHeight_strictMono`, `isAntichain_treeLevel`, `exists_lt_treeHeight_eq`, `IsOmegaOneTree`, `IsAronszajnTree`, `IsSuslinTree`, `isSuslinTree_iff_uncountable`, `isForcingAntichain_orderDual_iff_of_isTree`, `isCCC_orderDual_iff_of_isTree`, `no_suslinTree_of_martinAxiom_aleph_one` | Martin–Solovay (1970); Kunen, Ch. II, Def. 1.1, Thm. 1.3, Lemma 2.17, Thm. 2.18 & §5 (Defs. 5.1, 5.2, 5.4, 5.5, 5.8, Lemmas 5.6, 5.14); Jech, Ch. 9 (Defs. 9.15, 9.20, Lemma 9.21) & Ch. 16 (Thms. 16.16, 16.20) |

## References

- D. A. Martin and R. M. Solovay, *Internal Cohen Extensions*, Annals of Mathematical Logic **2**
  (1970), 143–178.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, 1980
  (Chapter II, Sections 1–3 and 5: Definitions 1.1, 1.7, Theorem 1.3, Lemma 1.8, Definitions
  2.2–2.5, §2 Example 5, Lemma 2.6, Lemma 2.17, Theorems 2.18, 2.20, 2.21, 2.22, Lemma 3.1,
  Theorem 3.4, Definitions 5.1, 5.2, 5.4, 5.5, 5.8, Lemmas 5.6, 5.14, Exercises 13, 20; and
  Chapter VII, Section 5: Definition 5.1, Lemma 5.4).
- T. Jech, *Set Theory*, 3rd Millennium Edition, Springer, 2003 (Chapter 9: Definitions 9.15,
  9.20, Lemma 9.21; Chapter 14: Lemma 14.4; Chapter 15: Definitions 15.10, 15.13, Lemma 15.14,
  Theorem 15.15, Corollary 15.16; Chapter 16: Definition 16.11, Lemma 16.12, Theorems 16.16,
  16.20, 16.23, Exercise 16.10).
- D. H. Fremlin, *Consequences of Martin's Axiom*, Cambridge Tracts in Mathematics **84**,
  Cambridge University Press, 1984.

## License

All Lean files in this directory carry `/- SPDX-License-Identifier: MIT -/` and are pure MIT files
with zero Apache-2.0 `TruthMines/Core/` imports: all external imports are standard Mathlib
modules or pure-MIT `TruthMines/Core/` modules (`TruthMines.Core.SetTheory.PartitionCalculus.DeltaSystem`,
`TruthMines.Core.Order.PriestleyStoneDuality.StoneDuality`, and
`TruthMines.Core.Order.BooleanCompleteness.RegularOpenCompletion`).
