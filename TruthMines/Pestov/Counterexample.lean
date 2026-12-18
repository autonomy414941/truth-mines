module

public import TruthMines.Pestov.Isomorphism
public import TruthMines.Pestov.Minimal
public import TruthMines.Pestov.Nonprecompact
public import TruthMines.Pestov.Stabilizer

/-! # A counterexample to Pestov's conjecture

Pestov, “Some universal constructions in abstract topological
dynamics”, Conjecture 11.5 and Corollary 11.3. See also Bartošová
and Zucker, “Fraïssé structures and a conjecture of Furstenberg”,
Conjecture 1.1.

The automorphism group of the binary canopy tree has a compact
open leaf stabilizer and an infinite leaf orbit. Its child orderings
form a single minimal flow whose enveloping ambit is already greatest.
The canonical map remains an isomorphism when the ordering flow is
replaced by the universal minimal flow.

The statement below constructs witnesses for both universal objects.
The theorem `canonical_iso` applies to arbitrary choices of them.
The map is a homeomorphism of pointed right flows, with `on_orbit`
specifying its values on the original group. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

universe v

/-- The nonprecompact group, a greatest ambit, a universal minimal
flow, and the unique canonical morphism, which is a homeomorphism. -/
theorem pestov_counterexample :
    IsTopologicalGroup Tree ∧ T2Space Tree ∧ LocallyCompactSpace Tree ∧
    SecondCountableTopology Tree ∧ ¬ DiscreteTopology Tree ∧ ¬ Precompact Tree ∧
    CompactSpace ordering.Envelope ∧ T2Space ordering.Envelope ∧
    Action.Greatest.{v} ordering.envelopeAction (ordering.embed 1) ∧
    ∃ M : Set ordering.Envelope, CompactSpace ↥M ∧ T2Space ↥M ∧
      ∃ b : Action Tree ↥M, Action.UniversalMinimal.{v} b ∧
        ∃ e : ordering.Envelope ≃ₜ b.Envelope,
          Canonical ordering.envelopeAction (ordering.embed 1) b e ∧
          ∀ F : ordering.Envelope → b.Envelope,
            Canonical ordering.envelopeAction (ordering.embed 1) b F → F = e := by
  let a := ordering.envelopeAction
  obtain ⟨M, hM, h, hm⟩ := a.minimal_subflow (ordering.embed 1)
  let _ : CompactSpace ↥M := isCompact_iff_compactSpace.mp hM.isCompact
  have hb := a.universal_subflow ordering_greatest.{0} hM hm
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, not_discrete,
    not_precompact, inferInstance, inferInstance, ordering_greatest, M,
    inferInstance, inferInstance, a.restrict M h,
    a.universal_subflow ordering_greatest.{v} hM hm, canonical_iso ordering_greatest hb⟩

end TruthMines.Pestov
