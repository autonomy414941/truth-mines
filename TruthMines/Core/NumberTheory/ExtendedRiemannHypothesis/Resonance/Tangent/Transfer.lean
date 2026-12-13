-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine interface definitions with their proofs and adapt imports.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ProbeSpec
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Boost
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Derived
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Support
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-!
## Depth transfer (statement)

The depth model abstracts the radial-probe calculus, `Supports` the
availability of depth from cell holdings. `Seeded` is the output of
probe propagation (t:good). See `boostDep` for the explicit region
and profile, as in (t:boost).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance

open TruthMines.Core.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

/-- Whenever all main nodes have the seed depth as provided by
propagation, the difference between a pulse output and the scrambled
input reaches the boosted depth. -/
def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance

end

/-!
# Depth transfer (t:transfer)

We conclude by unpacking the input bounds in units of c and applying
the localization result.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance

open TruthMines.Core.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

namespace Tangent

variable {q : ℕ} {p : Params q} {E : Type} {V : View Plane E} {D : Depth q E}
  {n : ℕ} {s : Setup p V n (ZMod q)}

private theorem cell_depth (hsup : D.Supports V) {U : Cell} {x : Sig n E (ZMod q)}
    (hx : Held V U x) : Deep p (lift D x) U.support :=
  fun j => (hsup (hx j)).mono fun P =>
    mul_le_of_le_one_left (U.support_nonneg P) (by pulse_bound p)

private theorem context (hsup : D.Supports V) (hseed : s.Seeded D) : Context s D := by
  refine ⟨fun hx => cell_depth hsup hx, ?_⟩
  intro i h x hx hi hh
  have hband : Deep p (lift D x) (fun P => p.seedDep i P / p.c) :=
    fun j => (hseed hx hi hh j).mono fun _ => (mul_div_cancel₀ _ p.c_pos.ne').le
  refine ⟨hx.pos, hi, _, (cell_depth hsup hx.held).sup hband, ?_, ?_⟩
  · intro P
    apply le_max_of_le_left
    rw [mul_max_of_nonneg _ _ p.W_pos.le, mul_zero]
    exact max_le (p.Kcom.support_nonneg P) (p.Kcom_lower P)
  · intro P hp
    apply le_max_of_le_right
    rw [Params.seedDep, ite_eq_left ⟨hp.1, hp.2⟩, mul_assoc, mul_div_cancel_left₀ _ p.c_pos.ne']

end Tangent

/-- **Depth transfer** for the filtered pulse in a depth model. -/
public theorem depthTransfer : DepthTransfer := by
  intro q hq p E V n s D o ho hsup hseed
  exact (Tangent.context hsup hseed).boost ho

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance
