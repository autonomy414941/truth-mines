# Continuous Lattices, the Hofmann–Mislove Theorem, and Scott's Injective T₀-Space Theorem

A reusable, universe-polymorphic Lean 4 formalization of the foundational order-theoretic and topological theory of continuous lattices and domain theory (Gierz–Hofmann–Keimel–Lawson–Mislove–Scott, *Continuous Lattices and Domains*, CUP 2003, Chapters I–II; Scott 1972; Hofmann & Mislove 1981):

1. **Way-Below Relation and Continuous Lattices** (`WayBelowAndContinuous.lean`): the way-below relation `x ≪ y`, its exact bridge to Mathlib's `IsCompactElement`, the Way-Below Interpolation Theorem, meet-continuity of continuous lattices, closure under Scott-continuous retracts, and characterization of `≪` and continuity in arbitrary Cartesian products.
2. **Scott Topology Basis Theorem and the Hofmann–Mislove Theorem** (`ScottBasisAndHofmannMislove.lean`): exact bridge between `ScottContinuous` and continuity on `WithScott`, the Scott Topology Basis Theorem (`{wayAboveSet x}` forms a basis, local compactness, and sobriety of `WithScott L`), and the Hofmann–Mislove order isomorphism `CompactSaturated X ≃o (ScottOpenFilter X)ᵒᵈ` for every `QuasiSober` space `X`.
3. **Scott's Injective `T₀`-Space Theorem** (`InjectiveT0Spaces.lean`): complete biconditional characterization of injective `T₀`-spaces as precisely the continuous lattices equipped with their Scott topology, proved via explicit neighborhood-infimum-supremum continuous extensions in the forward direction and continuous retraction from Sierpiński powers `Opens X → Prop` in the converse direction.

## Main Theorems

- **Way-Below Interpolation Theorem** (`wayBelow_interpolation` in `WayBelowAndContinuous.lean`, Gierz et al., Theorem I-1.9): in any continuous lattice `L`, `WayBelow x z` implies `∃ y, WayBelow x y ∧ WayBelow y z`.
- **Meet-Continuity of Continuous Lattices** (`meetContinuous_of_isContinuousLattice` in `WayBelowAndContinuous.lean`, Gierz et al., Proposition I-1.8 / Theorem I-2.3): in any continuous lattice `L`, `x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d` for every nonempty directed `D ⊆ L`.
- **Retract & Product Closure** (`isContinuousLattice_of_scottRetract`, `wayBelow_pi_iff`, `isContinuousLattice_pi` in `WayBelowAndContinuous.lean`, Gierz et al., Proposition I-1.12): continuous lattices are closed under Scott-continuous retracts and arbitrary Cartesian products, with `g ≪ f` in `∀ i, L i` iff `∀ i, g i ≪ f i` and `{i | g i ≠ ⊥}` is finite.
- **Scott Topology Basis Theorem** (`isOpen_scott_wayAbove`, `isTopologicalBasis_wayAbove`, `locallyCompactSpace_withScott`, `quasiSober_withScott` in `ScottBasisAndHofmannMislove.lean`, Gierz et al., Proposition II-1.12 & Theorem II-1.14): for every continuous lattice `L`, the way-above sets `{wayAboveSet x | x : L}` form a topological basis for `WithScott L`, and `WithScott L` is both locally compact and `QuasiSober`.
- **Hofmann–Mislove Theorem** (`hofmannMislove_compact`, `hofmannMislove_saturated`, `hofmannMislove_filter_eq`, `hofmannMislove_inter_eq`, `hofmannMisloveOrderIso` in `ScottBasisAndHofmannMislove.lean`, Hofmann & Mislove 1981; Gierz et al., Theorem II-1.20): for every `QuasiSober` topological space `X`, the maps `K ↦ {U : Opens X | K ⊆ U}` and `ℱ ↦ ⋂ U ∈ ℱ, (U : Set X)` establish an order isomorphism `CompactSaturated X ≃o (ScottOpenFilter X)ᵒᵈ` between compact saturated subsets of `X` and the order dual of Scott-open filters on `Opens X`.
- **Scott's Injective `T₀`-Space Theorem** (`isInjectiveT0_withScott`, `pi_prop_topology_eq_scott`, `exists_continuousLattice_of_isInjectiveT0`, `topology_eq_scott_of_isInjectiveT0`, `isInjectiveT0_iff_exists_continuousLattice_scott` in `InjectiveT0Spaces.lean`, Scott 1972; Gierz et al., Theorem II-3.8): a topological space `X : Type u` is an injective `T₀`-space if and only if it carries a complete continuous lattice structure whose Scott topology coincides with the topology of `X` (and its underlying partial order is necessarily the specialization order of `X`).

## Mathlib v4.35.0 Reuse and Gap Notes

This package builds directly on Mathlib v4.35.0 without duplicating existing order-theoretic or topological infrastructure and without introducing any global orphan `instance` declarations on Mathlib types (properties of `WithScott L` such as `t0Space_withScott`, `locallyCompactSpace_withScott`, and `quasiSober_withScott` are proved as theorems):

- `Mathlib.Order.CompactlyGenerated.Basic` (`IsCompactElement`, `IsCompactlyGenerated`, `isCompactElement_iff_le_of_directed_sSup_le`, `isLUB_setOfPred_le_and_isCompactElement`).
- `Mathlib.Order.ScottContinuity` (`ScottContinuous`, `ScottContinuousOn`, `scottContinuousOn_univ`).
- `Mathlib.Order.DirSupClosed` (`DirSupInacc`, `DirSupInaccOn`, `DirSupClosed`).
- `Mathlib.Topology.Order.ScottTopology` (`Topology.scott`, `Topology.IsScott`, `Topology.WithScott`, `Topology.IsScott.scottContinuousOn_iff_continuous`, `Topology.IsScott.closure_singleton`, `Topology.IsScott.withScottHomeomorph`).
- `Mathlib.Topology.Sober` (`QuasiSober`, `IsGenericPoint`).
- `Mathlib.Topology.Specialization` (`Specialization`, `specializationPreorder`, `specializationOrder`).
- `Mathlib.Topology.Sets.Opens` (`TopologicalSpace.Opens`, `Opens.coe_sSup`).
- `Mathlib.Topology.ContinuousMap.T0Sierpinski` (`TopologicalSpace.productOfMemOpens`, `TopologicalSpace.productOfMemOpens_isInducing`, `sierpinskiSpace`).

Mathlib v4.35.0 defines `IsCompactElement`, `IsCompactlyGenerated`, `ScottContinuous`, `Topology.scott`, `Topology.WithScott`, `QuasiSober`, and `productOfMemOpens`, but does not contain the way-below relation, continuous lattices, way-below interpolation, meet-continuity of continuous lattices, the Scott topology basis theorem, sobriety/local compactness of continuous lattices, the Hofmann–Mislove theorem, or Scott's injective `T₀`-space theorem.

## Modules

| Module | Contents |
|---|---|
| `WayBelowAndContinuous.lean` | `WayBelow`, `wayBelowSet`, `wayAboveSet`, core algebraic laws, `wayBelow_self_iff_isCompactElement`, `IsContinuousLattice`, `isContinuousLattice_of_isCompactlyGenerated`, `wayBelow_interpolation`, `meetContinuous_of_isContinuousLattice`, `isContinuousLattice_of_scottRetract`, `wayBelow_pi_iff`, and `isContinuousLattice_pi`. |
| `ScottBasisAndHofmannMislove.lean` | `scottContinuous_iff_continuous`, `continuous_withScott_iff_scottContinuous`, `t0Space_withScott`, `isOpen_scott_wayAbove`, `isTopologicalBasis_wayAbove`, `isCompact_scott_Ici`, `locallyCompactSpace_withScott`, `quasiSober_withScott`, `IsSaturated`, `CompactSaturated`, `ScottOpenFilter`, `hofmannMislove_mem_of_inter_subset`, `hofmannMislove_filter_eq`, `hofmannMislove_compact`, `hofmannMislove_saturated`, `hofmannMislove_inter_eq`, and `hofmannMisloveOrderIso`. |
| `InjectiveT0Spaces.lean` | `IsInjectiveT0`, `IsInjectiveT0.of_homeomorph`, `isInjectiveT0_withScott`, `pi_prop_topology_eq_scott`, `exists_continuousLattice_of_isInjectiveT0`, `topology_eq_scott_of_isInjectiveT0`, and `isInjectiveT0_iff_exists_continuousLattice_scott`. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `WayBelow`, `wayBelow_self_iff_isCompactElement` | `WayBelowAndContinuous` | Gierz et al. Def. I-1.1, I-4.1 | Way-below relation `x ≪ y` and equivalence `x ≪ x ↔ IsCompactElement x`. |
| `IsContinuousLattice`, `isContinuousLattice_of_isCompactlyGenerated` | `WayBelowAndContinuous` | Gierz et al. Def. I-1.6 | Continuous complete lattices and inclusion of algebraic lattices. |
| `wayBelow_interpolation` | `WayBelowAndContinuous` | Gierz et al. Thm. I-1.9 | Way-Below Interpolation Theorem in continuous lattices. |
| `meetContinuous_of_isContinuousLattice` | `WayBelowAndContinuous` | Gierz et al. Prop. I-1.8, Thm. I-2.3 | Binary infima distribute over nonempty directed suprema. |
| `isContinuousLattice_of_scottRetract`, `wayBelow_pi_iff`, `isContinuousLattice_pi` | `WayBelowAndContinuous` | Gierz et al. Prop. I-1.12 | Closure under Scott-continuous retracts and arbitrary products. |
| `isOpen_scott_wayAbove`, `isTopologicalBasis_wayAbove`, `locallyCompactSpace_withScott`, `quasiSober_withScott` | `ScottBasisAndHofmannMislove` | Gierz et al. Prop. II-1.12, Thm. II-1.14 | Scott Topology Basis Theorem, local compactness, and sobriety of `WithScott L`. |
| `IsSaturated`, `CompactSaturated`, `ScottOpenFilter` | `ScottBasisAndHofmannMislove` | Gierz et al. Prop. O-5.3, Def. II-1.19 | Saturated sets, compact saturated sets, and Scott-open filters on `Opens X`. |
| `hofmannMislove_compact`, `hofmannMislove_filter_eq`, `hofmannMisloveOrderIso` | `ScottBasisAndHofmannMislove` | Hofmann & Mislove (1981); Gierz et al. Thm. II-1.20 | Hofmann–Mislove order isomorphism `CompactSaturated X ≃o (ScottOpenFilter X)ᵒᵈ` on every `QuasiSober` space. |
| `IsInjectiveT0`, `isInjectiveT0_withScott` | `InjectiveT0Spaces` | Scott (1972); Gierz et al. Def. II-3.1, Thm. II-3.8 | Injective `T₀`-spaces and injectivity of `WithScott L` for every continuous lattice `L`. |
| `pi_prop_topology_eq_scott` | `InjectiveT0Spaces` | Gierz et al. Ch. II | Product topology on `ι → Prop` (Sierpiński power) equals the Scott topology. |
| `exists_continuousLattice_of_isInjectiveT0`, `topology_eq_scott_of_isInjectiveT0`, `isInjectiveT0_iff_exists_continuousLattice_scott` | `InjectiveT0Spaces` | Scott (1972); Gierz et al. Thm. II-3.8 | Converse and full biconditional characterization of injective `T₀`-spaces as continuous lattices with the Scott topology. |

## References

- D. S. Scott, *Continuous Lattices*, in *Toposes, Algebraic Geometry and Logic* (Lecture Notes in Mathematics 274, Springer, 1972), 97–136.
- K. H. Hofmann & M. W. Mislove, *Local compactness and continuous lattices*, in *Continuous Lattices* (Lecture Notes in Mathematics 871, Springer, 1981), 209–248.
- K. Keimel & J. Paseka, *A direct proof of the Hofmann–Mislove theorem*, Proceedings of the American Mathematical Society 120 (1994), 301–303.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove & D. S. Scott, *Continuous Lattices and Domains* (Encyclopedia of Mathematics and its Applications 93, Cambridge University Press, 2003), Chapters I–II.

## License

All files in this directory are licensed under the MIT License (`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports (all external imports are standard Mathlib modules).
