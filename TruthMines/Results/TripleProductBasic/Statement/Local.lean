/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Indices
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.ShellVolumes

/-!
# Local field, angular and additive measures

At a finite place use a conductor-zero scaling of the arithmetic
character. The additive measure gives the integer ring volume one.
The angular measure gives its unit group volume one. The valuation
step for the ambient norm need not equal the residue cardinality.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev LocalField := (Place.fin v).Completion
abbrev Angular := ↥(Place.subgroup (Place.fin v))
abbrev Triple := B → LocalField v
abbrev Angles := B → Angular v

scoped instance : CompactSpace (Angular v) :=
  isCompact_iff_compactSpace.mp ((Place.fin v).isCompact_subgroup (by simp))

def angles : Measure (Angular v) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Angular v))

def angularHaar : Measure (Angles v) := Measure.pi fun _ => angles v
def tensorHaar : Measure (Triple v) := Measure.pi fun _ => unitAdditiveHaar v

def q : ℂ := v.asIdeal.absNorm
def rootQ : ℝ := Real.sqrt v.asIdeal.absNorm

def power (n : ℤ) : LocalField v := ((v.uniformizer ^ n : (LocalField v)ˣ) : LocalField v)
def entry (n : ℤ) (u : Angular v) : LocalField v := power v n * u.val.val

abbrev Scale := {a : (LocalField v)ˣ // (Place.fin v).dualBall = Metric.closedBall 0 ‖a.val‖}

def phase (a : Scale v) : AddChar (LocalField v) ℂ :=
  (Place.fin v).psi.mulShift a.val.val

def fiber (x : Base) (w : Angles v) : Triple v :=
  fun i => entry v (x.κ i) (w i)

def joint (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v) : LocalField v :=
  d + ∑ i, fiber v x w i * y i

/-- A scalar in the row frame of (3.5.3), after dividing the
original section by the Plücker density |c₁c₂c₃|^(1/2). -/
abbrev Section := Base → Angles v → Triple v → LocalField v → ℂ

end TruthMines.Results.TripleProductBasic
