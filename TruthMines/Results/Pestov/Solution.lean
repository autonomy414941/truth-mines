module

public import TruthMines.Results.Pestov.Statement
import TruthMines.Results.Pestov.Isomorphism
import TruthMines.Results.Pestov.Minimal
import TruthMines.Results.Pestov.Nonprecompact
import TruthMines.Results.Pestov.Stabilizer

/-!
# Solutions for a Counterexample to Pestov's Conjecture
-/

noncomputable section

open scoped Classical
open Finset Set Filter Topology

namespace TruthMines.Results.Pestov

public theorem canonical_iso.{a, b} : Claim.canonical_iso.{a, b} := by
  intro X Y _ _ _ _ _ _ act₁ s ha act₂ hb
  exact canonical_iso_aux ha hb

public theorem pestov_counterexample.{a} : Claim.pestov_counterexample.{a} := by
  let act := ordering.envelopeAction
  obtain ⟨M, hM, h, hm⟩ := act.minimal_subflow (ordering.embed 1)
  let _ : CompactSpace ↥M := isCompact_iff_compactSpace.mp hM.isCompact
  have hb := act.universal_subflow ordering_greatest.{0} hM hm
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, not_discrete,
    not_precompact, inferInstance, inferInstance, ordering_greatest, M,
    inferInstance, inferInstance, act.restrict M h,
    act.universal_subflow ordering_greatest.{a} hM hm, canonical_iso_aux ordering_greatest hb⟩

end TruthMines.Results.Pestov
