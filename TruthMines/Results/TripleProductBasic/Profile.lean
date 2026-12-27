/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Band
public import TruthMines.Results.TripleProductBasic.Anchors
public import TruthMines.Results.TripleProductBasic.Statement.Integral

/-!
# Physical summands

The initial levels couple the three lower-row variables to the
last coordinate. On a ray it suffices to enlarge the additive boxes.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical

@[expose] public def box (J : Orders) : Set (Triple v) :=
  Set.univ.pi fun i => (lattice v (J i) : Set (LocalField v))

public lemma mem_box (J : Orders) (y : Triple v) :
    y ∈ box v J ↔ ∀ i, ‖y i‖ ≤ v.step ^ J i := by
  simp [box,mem_lattice_iff]

public lemma box_measurable (J : Orders) : MeasurableSet (box v J) :=
  MeasurableSet.univ_pi fun _ => lattice_measurable v _

namespace Raw

variable (r : Raw)

@[expose] public def modulator (A : Weights) : ℂ :=
  parity r.2 * ∏ i, (A.standard i ^ r.1.k i * A.rankin i ^ r.1.l i)

@[expose] public def amplitude (A : Weights) : ℂ :=
  r.modulator A * (rootQ v : ℂ) ^ r.shift *
    ∏ i, q v ^ ((r.point.a i : ℤ) + 2 * r.point.b i - r.J i)

@[expose] public def level : ℤ := r.1.n - (r.shift : ℤ)

@[expose] public def shapeFunction (w : Angles v) (y : Triple v) (d : LocalField v) : ℂ :=
  if r.early then band v r.level (joint v r.point w y d) else disk v 0 d

@[expose] public def profile (A : Weights) (w : Angles v) (y : Triple v)
    (d : LocalField v) : ℂ :=
  if y ∈ box v r.J then r.amplitude v A * r.shapeFunction v w y d else 0

end Raw

end TruthMines.Results.TripleProductBasic
