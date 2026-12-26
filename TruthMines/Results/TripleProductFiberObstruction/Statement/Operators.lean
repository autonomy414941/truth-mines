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

open MeasureTheory Filter
open scoped Topology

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

abbrev Operator (μ : Measure Label) (ν : Measure Y) :=
  Sections μ ν →L[ℂ] Sections μ ν

/-- Possible generators. In the second operation the actual auxiliary
lines ν₁, ν₂, possibly both shifted by the same auxiliary character, can
even be replaced by any two base characters selected in scalar coordinates.
The map τ allows inversion of the Mellin character and changes of frame.
The identities of L² sections are imposed only almost everywhere. -/
inductive Generator (D : InducingData) (μ : Measure Label) (ν : Measure Y) :
    Operator μ ν → Prop
  | scalar (T : Operator μ ν) (B : Information → Multiplicity ν →L[ℂ] Multiplicity ν)
      (act : ∀ f, ∀ᵐ p ∂μ, T f p = B (info D p) (f p)) :
      Generator D μ ν T
  | hankel (T : Operator μ ν) (a b ξ : Side → Y → BaseChar)
      (τ : Y → Y) (nonsingular : QuasiMeasurePreserving τ ν ν)
      (act : ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν,
        T f p y = hankelMultiplier D (twists p) (a p.2 y) (b p.2 y) (ξ p.2 y) *
          f p⁻¹ (τ y)) :
      Generator D μ ν T

/-- Norm closure of the orbit under the unital algebra, including the
action on this input of the weak operator closure (the orbit is linear).
The norm and algebra are on the full direct integral. -/
def closedOrbit (D : InducingData) {μ : Measure Label} {ν : Measure Y} (v : Sections μ ν) :
    Set (Sections μ ν) :=
  closure ((fun T : Operator μ ν => T v) '' (Algebra.adjoin ℂ {T | Generator D μ ν T} : Set _))

/-- A continuous shell coefficient recovered by local testing. In the zeta
integral application vₙ are contracted compact truncations. The test includes
inverse Mellin transform, taking a Fourier coefficient in the auxiliary twist
and pairing with a compactly supported function in the remaining variables.
There is no pointwise evaluation of arbitrary L² classes at singular labels. -/
def Observation {μ : Measure Label} {ν : Measure Y} (v : Sections μ ν) (h : C(Label, ℂ)) : Prop :=
  ∃ (u : ℕ → Sections μ ν) (test : Side → Multiplicity ν →L[ℂ] ℂ),
    Tendsto u atTop (𝓝 v) ∧ ∀ᵐ p ∂μ, Tendsto (fun n => test p.2 (u n p)) atTop (𝓝 (h p))

/-- A normalized input in contracted coordinates. For example use a
mirabolic cutoff and a last-root additive average to keep all determinants
appearing in the unramified twists in the unit group. -/
def Matched {μ : Measure Label} {ν : Measure Y} (v : Sections μ ν) : Prop :=
  ∃ f : Side → Multiplicity ν, ∀ᵐ p ∂μ, v p = f p.2

end TruthMines.Results.TripleProductFiberObstruction
