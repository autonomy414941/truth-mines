-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine interface definitions with their proofs and adapt imports.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff

/-!
## Depth lower bounds during pulse propagation

Basic interface objects:

* `Depth.Supports`: holdings supply depth lower bounds.
* `Params.seedBase`: depth to be assumed on the input.
* `Params.seedDep`: resulting depth at all the main nodes.
-/

@[expose] public noncomputable section
namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open TruthMines.Core.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

/-- Cell holdings are reflected in a depth model. -/
def Probes.Depth.Supports {E : Type} (d : Probes.Depth q E) (V : View Plane E) : Prop :=
  ∀ {K : Cell} {x}, V.center.HoldsOn K x → d.Has (d.ι x) K.support

namespace Resonance.Params

variable (p : Params q)

/-- Probe-depth target for the pulse input. -/
def seedBase (P : Plane) : ℝ :=
  if 1 + p.eta / 4 ≤ P 0 ∧ P 0 ≤ q - p.eta / 4 then p.c * p.psi (P 0)
  else 0

/-- Probe-depth target at every node of degree `i`. -/
def seedDep (i : ℕ) (P : Plane) : ℝ :=
  if 1 + p.eta / 2 ≤ P 0 / i ∧ P 0 / i ≤ q - p.eta / 2 then p.c * i * p.psi (P 0 / i)
  else 0

end Resonance.Params
end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

end

/-!
# Depth support from holdings
-/

public section
namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Probes

open TruthMines.Core.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}

/-- Holdings over a cell supply depth given by its support function,
after any probe stack. -/
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Probes
