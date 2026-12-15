-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine interface definitions with their proofs and adapt imports.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Endpoint
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs

/-!
## Postcondition of a job: peel
-/

@[expose] public section
open NumberField TruthMines.Core.NumberTheory.Transcendence.Tensor

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- Peel postcondition: in any context having the stated holdings of the pads (we will use the
context after adding low residue copies), the output of the job is known to the target profile.
This is for residue-class values at any depth. -/
def Peel (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime p.q)] (red : 𝓞 K →+* ZMod (p.q ^ N)) (U : View Plane E),
    T.center ≤ U.center →
    (∀ i, U.center.Holds !₂[p.V, 0] (j.pad i)) →
    U.Knows p.q (red ∘ r) (fun P => max (P 0) 0)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

end

/-!
## Postcondition of a job: tag

In an algebraic tag test the job computes, in the output sector of the packet, the product bit *
anchor, scaled by `γ ^ d` (`d` is the number of scaled slots). This is contingent on a
single one of the low signals passing tag one in the window band. In directions outside the
sector it is zero. All these assertions are modulo passing tag `m`; and we only care about
momenta with horizontal coordinate near one.
-/

@[expose] public section
open NumberField TruthMines.Core.NumberTheory.Transcendence.Tensor

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] [NumberField K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- Tag postcondition for an output signal `r`. -/
def Tag (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (k : Type) [Field k] (A : SpectralAlgebra k p.m) (t : CoreTest K A E),
    t.Available T → t.red γ ≠ 0 →
    ∀ i : Fin p.B,
      (∀ P : Momentum, ↑(p.a / 4 : ℝ) ≤ P.s → P.s ≤ ↑(4 * p.b : ℝ) →
        A.Pass 1 (t.eval (j.low i)) P) →
      (∀ P, j.Iw.Endpoint P →
        A.Pass p.m (t.eval (fun e => γ ^ p.d * (j.bit e * j.y e) - r e)) P) ∧
      (∀ P : Momentum, P.ClockHoriz → ¬ j.Iw.Endpoint P →
        A.Pass p.m (t.eval r) P)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

end

/-!
# Job theorem (interface)

The central interface internal to Clock. Over a given number field there is a fixed lower bound
on a slack parameter `B` sufficient for constructing a job. The job is the main unit of the
construction and processes one bit from one packet in one lane.

The construction incurs a small birth error: see `Params.tol`. The conclusion includes two
properties which must hold for one and the same construction: a computation in any algebraic
tag test (`Tag`) and a knowledge statement (`Peel`). And these properties must persist in the
sense of `Birth.Can`.
-/

@[expose] public section
open NumberField TruthMines.Core.NumberTheory.Transcendence.Tensor

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth
variable {K : Type} [Field K] [NumberField K]

/-- Full job postcondition. -/
structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r

variable (K)

/-- One-instance job theorem. -/
def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)

/-- Job theorem. -/
def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Clock
