# Priestley Duality, Functorial Birkhoff Duality, and Stone Duality

A reusable, universe-polymorphic Lean 4 formalization of the classical topological dualities for bounded distributive lattices, finite bounded distributive lattices, and Boolean algebras:

1. **Prime Pairs, `Bool`-Valued Homomorphisms, and Separation Corollaries** (`PrimeIdeal.lean`), bridging Mathlib's `Mathlib.Order.PrimeSeparator` (`DistribLattice.prime_ideal_of_disjoint_filter_ideal`) to `Order.Ideal.PrimePair` and `BoundedLatticeHom L Bool`,
2. **Priestley's Representation Theorem, Categorical Priestley Duality (`BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`), and Functorial Birkhoff Duality (`FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`)** (`PriestleyDuality.lean`),
3. **Stone's Representation Theorem & Categorical Stone Duality (`BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`)** (`StoneDuality.lean`).

## Main Theorems

- **Prime-Pair / `Bool`-Homomorphism Bijections & Separation** (`primePairEquivBoolHom`, `primeIdealEquivBoolHom`, `primeFilterEquivBoolHom`, `exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint`, `exists_primePair_of_not_le`, `exists_boolHom_of_not_le`, `exists_boolHom_ne_of_ne` in `PrimeIdeal.lean`): canonical bijections between prime ideal/filter pairs (resp. prime ideals, prime filters) of a bounded lattice `L` and `BoundedLatticeHom L Bool`, together with separation corollaries derived directly from Mathlib's `DistribLattice.prime_ideal_of_disjoint_filter_ideal`.
- **Priestley Spectrum & Representation Theorem** (`PriestleySpec`, `priestleyRepIso` in `PriestleyDuality.lean`): for any bounded distributive lattice `L : Type u`, `PriestleySpec L` (points are `BoundedLatticeHom L Bool` with pointwise order and the subspace topology induced from `L → Bool`) is a compact Hausdorff `PriestleySpace`, and `priestleyRepIso : L ≃o ClopenUpperSet (PriestleySpec L)` is a canonical order-isomorphism.
- **Priestley Space Reconstruction & Categorical Priestley Duality** (`PriestleyCat`, `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleySpaceIso`, `priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` in `PriestleyDuality.lean`): every compact Priestley space `X` is canonically homeomorphic and order-isomorphic to `PriestleySpec (ClopenUpperSet X)`, yielding the full contravariant equivalence `BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` between Mathlib's `BddDistLat` and the category `PriestleyCat` of compact Priestley spaces with `ContinuousOrderHom` morphisms.
- **Functorial Birkhoff Duality** (`birkhoffRepIso`, `birkhoffSpaceIso`, `birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}` in `PriestleyDuality.lean`): extends Mathlib's object-level `Mathlib.Order.Birkhoff` to full categorical equivalence between `FinBddDistLat.{u}ᵒᵖ` and `FinPartOrd.{u}` via `PriestleySpec` and `LowerSet`, derived directly from the Priestley reconstruction using the discrete topology on finite posets.
- **Stone's Representation Theorem & Categorical Stone Duality** (`StoneSpec`, `stoneRepIso`, `stoneRepBoolAlgIso`, `stoneSpaceHomeo`, `stoneSpaceIso`, `stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` in `StoneDuality.lean`): specializes `PriestleySpec` to any Boolean algebra `B`, proves the pointwise order on `StoneSpec B` is discrete (`stoneSpec_le_iff_eq`) so clopen upper sets coincide with `Clopens (StoneSpec B)`, embeds `Profinite` into `PriestleySpace` via a thin discrete-order wrapper `DiscreteOrder` (avoiding global orphan instances and duplicating zero compactness/FIP arguments), and establishes the full categorical equivalence `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` directly between Mathlib's `BoolAlg` and `Profinite`.

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating order-theoretic, topological, or categorical infrastructure and without introducing any global orphan instances on Mathlib types:

- `Mathlib.Order.PrimeSeparator` (`DistribLattice.prime_ideal_of_disjoint_filter_ideal`, the Birkhoff–Stone prime ideal separator), `Mathlib.Order.PrimeIdeal`, `Mathlib.Order.Ideal`, `Mathlib.Order.PFilter` (`Order.Ideal`, `Order.PFilter`, `Order.Ideal.IsPrime`, `Order.PFilter.IsPrime`, `Order.Ideal.PrimePair`).
- `Mathlib.Order.Hom.BoundedLattice` (`BoundedLatticeHom`, `map_compl'`), `Mathlib.Order.UpperLower.CompleteLattice` (`LowerSet`).
- `Mathlib.Topology.Order.Priestley` (`PriestleySpace`, `exists_isClopen_upper_of_not_le`, `exists_isClopen_upper_or_lower_of_ne`, `PriestleySpace.toTotallySeparatedSpace`), `Mathlib.Topology.Order.Hom.Basic` (`ContinuousOrderHom`), `Mathlib.Topology.Connected.Separation` (`TotallySeparatedSpace.t2Space`).
- `Mathlib.Topology.Sets.Closeds` (`TopologicalSpace.Clopens` with its `BooleanAlgebra` instance), `Mathlib.Topology.Sets.Order` (`ClopenUpperSet`, with a `scoped instance` for `DistribLattice` inside `TruthMines.Core.Order.PriestleyStoneDuality`).
- `Mathlib.Topology.Separation.Regular` (`totallyDisconnectedSpace_iff_totallySeparatedSpace`), `Mathlib.Topology.Connected.TotallyDisconnected` (`exists_isClopen_of_totally_separated`), `Mathlib.Topology.Compactness.Compact` (`Pi.compactSpace`, `IsCompact.elim_finite_subcover`), `Mathlib.Topology.Homeomorph.Lemmas` (`Continuous.homeoOfEquivCompactToT2`).
- `Mathlib.Order.Category.BddDistLat` (`BddDistLat`), `Mathlib.Order.Category.BoolAlg` (`BoolAlg`), `Mathlib.Order.Category.FinBddDistLat` (`FinBddDistLat`), `Mathlib.Order.Category.FinPartOrd` (`FinPartOrd`), `Mathlib.Topology.Category.Profinite.Basic` (`Profinite`, `CompHausLike.isoOfHomeo`), `Mathlib.CategoryTheory.Equivalence` (`CategoryTheory.Equivalence.mk`).

Mathlib v4.35.0 already provides `DistribLattice.prime_ideal_of_disjoint_filter_ideal` (`Mathlib.Order.PrimeSeparator`), maximal-ideal existence (`Order.Ideal.IsProper.exists_le_maximal`), the objects (`Order.Ideal.PrimePair`, `PriestleySpace`, `ClopenUpperSet`, `Clopens`, `BddDistLat`, `BoolAlg`, `FinBddDistLat`, `FinPartOrd`, `Profinite`), and object-level finite Birkhoff representation (`Mathlib.Order.Birkhoff`), but does not contain the `PrimePair`–`BoundedLatticeHom L Bool` equivalences, Priestley's Representation Theorem, Categorical Priestley Duality, Functorial Birkhoff Duality, Stone's Representation Theorem, or Categorical Stone Duality. (Outside Mathlib and `TruthMines`, an external Lean formalization project `StoneDualityInLean` by Sam van Gool et al. also develops Stone duality; this package provides a self-contained, MIT-licensed formalization integrated directly with Mathlib v4.35.0's `BddDistLat`, `FinBddDistLat`, `FinPartOrd`, `BoolAlg`, and `Profinite` categories.) `TruthMines/Core/Order/` previously contained no Lean modules.

## Modules

| Module | Contents |
|---|---|
| `PrimeIdeal.lean` | Canonical equivalences `primePairEquivBoolHom`, `primeIdealEquivBoolHom`, `primeFilterEquivBoolHom`; `Order.Ideal.PrimePair` and `BoundedLatticeHom L Bool` separation corollaries (`exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint`, `exists_primePair_of_not_le`, `exists_boolHom_of_not_le`, `exists_boolHom_ne_of_ne`) derived from `Mathlib.Order.PrimeSeparator`. |
| `PriestleyDuality.lean` | Scoped `DistribLattice` instance on `ClopenUpperSet`; `PriestleySpec L` with its compact Hausdorff `PriestleySpace` structure; `priestleyRepIso`; the category `PriestleyCat` with `priestleySpecFunctor` and `clopenUpperFunctor`; `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleySpaceIso`; full categorical Priestley duality `priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`; and functorial Birkhoff duality `birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`. |
| `StoneDuality.lean` | `StoneSpec B` (`abbrev` of `PriestleySpec B`) with discrete partial order (`stoneSpec_le_iff_eq`) and `clopenUpperEquivClopens`; Stone's Representation Theorem (`stoneRepIso`, `stoneRepBoolAlgIso`); discrete-order wrapper `DiscreteOrder` making any profinite space a `PriestleySpace`; Stone space reconstruction (`stoneSpaceHomeo`, `stoneSpaceIso`); `stoneSpecFunctor` and `clopensFunctor`; and full categorical Stone duality `stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `primePairEquivBoolHom`, `primeIdealEquivBoolHom`, `primeFilterEquivBoolHom` | `PrimeIdeal` | Davey & Priestley Ch. 10 | Canonical bijections between prime pairs/ideals/filters of `L` and `BoundedLatticeHom L Bool`. |
| `exists_primePair_of_disjoint`, `exists_boolHom_of_disjoint`, `exists_boolHom_of_not_le` | `PrimeIdeal` | Stone (1936); Birkhoff (1937); Davey & Priestley Ch. 10 | Prime-pair and `BoundedLatticeHom L Bool` separation corollaries of `DistribLattice.prime_ideal_of_disjoint_filter_ideal`. |
| `PriestleySpec`, `priestleyRepIso` | `PriestleyDuality` | Priestley (1970); Davey & Priestley Ch. 11 | Compact Hausdorff Priestley spectrum and Priestley's Representation Theorem `L ≃o ClopenUpperSet (PriestleySpec L)`. |
| `PriestleyCat`, `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleyDuality` | `PriestleyDuality` | Priestley (1970, 1972); Davey & Priestley Ch. 11 | Categorical Priestley Duality `BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`. |
| `birkhoffRepIso`, `birkhoffSpaceIso`, `birkhoffDuality` | `PriestleyDuality` | Birkhoff (1937); Davey & Priestley Ch. 5 & Ch. 11 | Functorial Birkhoff Duality `FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`. |
| `StoneSpec`, `stoneRepIso`, `stoneRepBoolAlgIso` | `StoneDuality` | Stone (1936); Johnstone Ch. II §4.4 | Stone's Representation Theorem `B ≃o Clopens (StoneSpec B)` and bundled `BoolAlg` isomorphism. |
| `stoneSpaceHomeo`, `stoneDuality` | `StoneDuality` | Stone (1936); Johnstone Ch. II §4.4 | Categorical Stone Duality `BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`. |

## References

- M. H. Stone, *The Theory of Representations for Boolean Algebras*, Transactions of the American Mathematical Society 40 (1936), 37–111.
- G. Birkhoff, *Rings of Sets*, Duke Mathematical Journal 3 (1937), 443–454.
- H. A. Priestley, *Representation of distributive lattices by means of ordered Stone spaces*, Bulletin of the London Mathematical Society 2 (1970), 186–190.
- H. A. Priestley, *Ordered topological spaces and the representation of distributive lattices*, Proceedings of the London Mathematical Society (3) 24 (1972), 507–530.
- P. T. Johnstone, *Stone Spaces* (Cambridge Studies in Advanced Mathematics 3, Cambridge University Press, 1982), Ch. I §2.3 and Ch. II §4.4.
- B. A. Davey & H. A. Priestley, *Introduction to Lattices and Order* (2nd ed., Cambridge University Press, 2002), Ch. 5 and Ch. 10–11.
- S. van Gool et al., `StoneDualityInLean` (<https://samvang.github.io/StoneDualityInLean/blueprint/sect0002.html>).

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
