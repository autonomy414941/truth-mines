/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# Topological Metrization via $\sigma$-Locally Finite Bases, $\sigma$-Discrete Bases, and Local Metrizability

Definitions and theorem statements for discrete set families, $\sigma$-locally finite and
$\sigma$-discrete topological bases, open-cover $\sigma$-discrete refinements, and the classical
metrization characterizations of Nagata (1950), Smirnov (1951), and Bing (1951).
-/

set_option autoImplicit false

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

universe u v

namespace TruthMines.Topology.Metrization

/-- A family of sets `f : ι → Set X` is *discrete* if every point of `X` has a neighborhood
meeting at most one member of the family. -/
def IsDiscreteFamily {ι : Type v} {X : Type u} [TopologicalSpace X] (f : ι → Set X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ({i : ι | (f i ∩ U).Nonempty}).Subsingleton

/-- A topological space has a *$\sigma$-locally finite basis* if it has a topological basis
expressible as a countable union of locally finite families. -/
def HasSigmaLocallyFiniteBasis (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, LocallyFinite (fun s : B n => (s : Set X))) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, B n)

/-- A topological space has a *$\sigma$-discrete basis* if it has a topological basis
expressible as a countable union of discrete families. -/
def HasSigmaDiscreteBasis (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, IsDiscreteFamily (fun s : B n => (s : Set X))) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, B n)

/-- A topological space is *locally metrizable* if every point has an open neighborhood that is
metrizable in the subspace topology. -/
def LocallyMetrizableSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, IsOpen U ∧ TopologicalSpace.MetrizableSpace U

/-- **Normality, $F_\sigma$ open sets, Urysohn positivity characterization, and pseudometrizability
from $\sigma$-locally finite bases** (Munkres §40, Lemma 40.1 & Theorem 40.3; Engelking §§1.5, 4.4).
1. Every discrete family is locally finite, and passing to `Set.range f` preserves discreteness;
   every $\sigma$-discrete basis is a $\sigma$-locally finite basis.
2. In any regular space with a $\sigma$-locally finite basis, every open set `U` is a countable
   union of open sets with closures inside `U` (hence $F_\sigma$), the space is `NormalSpace`, and
   `PseudoMetrizableSpace` holds.
3. In any normal space, every open $F_\sigma$ set is `{x | 0 < f x}` for a continuous `f : X → [0, 1]`. -/
def Claim.regular_sigmaLocallyFinite_normality_and_pseudometrization : Prop :=
  (∀ {ι : Type v} {X : Type u} [TopologicalSpace X] {f : ι → Set X},
    IsDiscreteFamily f → LocallyFinite f ∧ IsDiscreteFamily (fun s : Set.range f => (s : Set X))) ∧
  (∀ {X : Type u} [TopologicalSpace X],
    HasSigmaDiscreteBasis X → HasSigmaLocallyFiniteBasis X) ∧
  (∀ {X : Type u} [TopologicalSpace X] [RegularSpace X],
    HasSigmaLocallyFiniteBasis X →
      (∀ {U : Set X}, IsOpen U →
        (∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, closure (V n) ⊆ U) ∧ U = ⋃ n, V n) ∧
        (∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n)) ∧
      NormalSpace X ∧
      TopologicalSpace.PseudoMetrizableSpace X) ∧
  (∀ {X : Type u} [TopologicalSpace X] [NormalSpace X] {U : Set X},
    IsOpen U → (∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n) →
      ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, 0 < f x ↔ x ∈ U))

/-- **$\sigma$-Discrete open refinement of pseudometric covers and $\sigma$-discrete bases**
(Bing 1951; Stone 1948; Engelking Theorem 4.4.1).
Every open cover `U : ι → Set X` of a pseudometric space `X` admits a $\sigma$-discrete open
refinement `V : ℕ → ι → Set X`, and consequently every pseudometrizable space (and every metrizable
space) admits a $\sigma$-discrete (hence $\sigma$-locally finite) basis. -/
def Claim.pseudoMetric_sigmaDiscrete_refinement_and_basis : Prop :=
  (∀ {X : Type u} {ι : Type v} [PseudoMetricSpace X]
    (U : ι → Set X), (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
      ∃ V : ℕ → ι → Set X,
        (∀ n i, IsOpen (V n i)) ∧
        (∀ n i, V n i ⊆ U i) ∧
        (∀ n, IsDiscreteFamily (V n)) ∧
        (⋃ n, ⋃ i, V n i) = univ) ∧
  (∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X],
    HasSigmaDiscreteBasis X) ∧
  (∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X],
    HasSigmaDiscreteBasis X ∧ HasSigmaLocallyFiniteBasis X)

/-- **Nagata–Smirnov Metrization Theorem** (Nagata 1950; Smirnov 1951; Engelking Theorem 4.4.7):
a topological space `X` is metrizable if and only if it is regular, $T_1$, and admits a
$\sigma$-locally finite basis. -/
def Claim.sigmaLocallyFinite_metrization_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    TopologicalSpace.MetrizableSpace X ↔
      RegularSpace X ∧ T1Space X ∧ HasSigmaLocallyFiniteBasis X

/-- **Bing Metrization Theorem** (Bing 1951; Engelking Theorem 4.4.8):
a topological space `X` is metrizable if and only if it is regular, $T_1$, and admits a
$\sigma$-discrete basis. -/
def Claim.sigmaDiscrete_metrization_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    TopologicalSpace.MetrizableSpace X ↔
      RegularSpace X ∧ T1Space X ∧ HasSigmaDiscreteBasis X

/-- **Smirnov's Local Metrization Theorem** (Smirnov 1951; Munkres Theorem 42.1; Engelking Theorem 4.4.19):
a topological space `X` is metrizable if and only if it is paracompact, Hausdorff ($T_2$), and
locally metrizable. -/
def Claim.paracompact_locallyMetrizable_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    TopologicalSpace.MetrizableSpace X ↔
      ParacompactSpace X ∧ T2Space X ∧ LocallyMetrizableSpace X

end TruthMines.Topology.Metrization
