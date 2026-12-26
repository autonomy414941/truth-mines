module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Optical
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Finite connection energy in a chart attached to a null face

The condition on Γ is the ordinary transformation law for the connection
in the second chart. We evaluate it on arbitrary vectors and use the
coordinate norm in that chart in *all three* slots. It does not bound Γ
in the original chart, even on average, or the Jacobian matrix of the transition.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace TruthMines.Results.WeakNullPatchEnergy

abbrev Chart := OpenPartialHomeomorph Event Event

namespace Chart

/-- The first target coordinate is time. -/
def time (Y : Chart) (p : Event) : ℝ := (Y p).1
def J (Y : Chart) (p : Event) := fderiv ℝ Y p
def dt (Y : Chart) (p Z : Event) : ℝ := (J Y p Z).1
def vertical (Y : Chart) (p : Event) : Event :=
  fderiv ℝ Y.symm (Y p) (1, 0, 0)

/-- Smooth change of coordinates in the interior, with a continuous
injective attachment on the closed box. No derivative is taken at v = 0.
The values of Y on the top face are values of its underlying total function. -/
structure Attached (Y : Chart) : Prop where
  source : slab ⊆ Y.source
  smooth : ∀ p ∈ slab, ContDiffAt ℝ ∞ Y p
  inverse : ∀ p ∈ slab, ContDiffAt ℝ ∞ Y.symm (Y p)
  continuous : ContinuousOn Y capped
  injective : InjOn Y capped

/-- Uniform volume comparison, a timelike chart vertical and spacelike
time slices. The last two cone bounds are the usual compact uniform bounds
for the components of a null vector using either a time covector or a
timelike observer. The signs specify the orientation. -/
structure UniformAt (g : Optical) (Y : Chart) (K : ℝ) (p : Event) : Prop where
  lower : 1 / K ≤ |(J Y p).det|
  upper : |(J Y p).det| ≤ K
  metricBound : ∀ Z W, |g.metric p Z W| ≤ K * ‖J Y p Z‖ * ‖J Y p W‖
  timelike : g.metric p (vertical Y p) (vertical Y p) < 0
  futureU : 0 < (vertical Y p).2.2
  futureV : 0 < (vertical Y p).1
  timeU : 0 < dt Y p U
  timeL : 0 < dt Y p (g.L p)
  space : ∀ Z, dt Y p Z = 0 → ‖J Y p Z‖ ^ 2 ≤ K * g.metric p Z Z
  cone : ∀ Z, g.metric p Z Z = 0 → ‖J Y p Z‖ ≤ K * |dt Y p Z|
  observer : ∀ Z, g.metric p Z Z = 0 →
    ‖J Y p Z‖ ≤ K * |g.metric p (vertical Y p) Z|

/-- Pointwise bound for the Christoffel bilinear map in target coordinates.
The arguments there are J X and J Z. This expression uses only interior
derivatives. -/
def ConnectionAt (g : Optical) (Y : Chart) (G : ℝ) (p : Event) : Prop :=
  ∀ X Z, ‖J Y p (g.Γ p X Z) - fderiv ℝ (J Y) p X Z‖ ≤
    G * ‖J Y p X‖ * ‖J Y p Z‖

def finiteConnection (g : Optical) (Y : Chart) : Prop :=
  Attached Y ∧ ∃ (K : ℝ) (G : Event → ℝ), 1 ≤ K ∧
    (∀ p ∈ slab, UniformAt g Y K p) ∧ ContinuousOn G slab ∧
    (∀ p ∈ slab, 0 ≤ G p ∧ ConnectionAt g Y (G p) p) ∧
    IntegrableOn (fun p => G p ^ 2) slab

end Chart

end TruthMines.Results.WeakNullPatchEnergy
