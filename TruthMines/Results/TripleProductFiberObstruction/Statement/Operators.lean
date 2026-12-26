/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.LocalFactors
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The operator algebra in contracted Plancherel coordinates

Use the ordered version of the component
  (σx ⊞ σ(r/x), ν₁ ⊞ ν₂),
where σ is the quadratic induction of the selected residue character.
The scalar multiplicity variables live in an arbitrary L² space. They may
include the Mellin character, the auxiliary twisting circle, other blocks
and all variables of the ordinary vector space Fourier transform.

The coordinates are contractions against W on the input sheet and its
Whittaker dual on the opposite sheet. Getz–Gu–Hsu, arXiv:2608.09446v2,
(9.0.4), thus gives a pullback by contragredient inversion, a change of
scalar variables and the given product of three gamma factors. The signs
from double dualization (Lemma 4.2 there) are scalar central actions.

The permitted algebra includes arbitrary operations on scalar multiplicities
with the entire central and gamma data, in addition to the Hankel operation.
A kernel reading other representation data is outside this algebra.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory

/-- r and the two auxiliary unramified parameters. -/
abbrev Side := Circle × Circle × Circle

/-- The moving coordinate x followed by r, ν₁, ν₂. -/
abbrev Label := Circle × Side

/-- The measure class on the ordered inducing torus. -/
def reference : Measure Label :=
  (Measure.haar : Measure Circle).prod (Measure.haar : Measure Side)

def twists (p : Label) : Twists := inducing p.1 p.2.1

/-- The variables available for choice of scalar operators, including
all base-character tests in both orientations at every complex argument. -/
structure Information where
  side : Side
  central : Tame → ℂ
  twists : Bool → BaseChar → ℂ → ℂ

def info (D : InducingData) (p : Label) : Information where
  side := p.2
  central g := LinearMap.det ((first D.root (twists p)).ρ g)
  twists := gamma D (twists p)

variable {Y : Type} [MeasurableSpace Y]

abbrev Multiplicity (ν : Measure Y) := Lp ℂ 2 ν

abbrev Sections (μ : Measure Label) (ν : Measure Y) := Lp (Multiplicity ν) 2 μ

end TruthMines.Results.TripleProductFiberObstruction
