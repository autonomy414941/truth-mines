/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Chart
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Compact lifts and the actual determinant coefficients

Use normalized Haar on a compact open lift near (1,1). In (6.2.1)
of arXiv:2608.09446v2, right Haar on the mirabolic modulo its upper
unipotent is d×x for p = diag(x,1). Combine |det p|⁻³ᐟ² with
|det h|⁻¹ᐟ² from (6.2.2) and (6.2.4). The inverse Mellin weight
is |t|⁻¹. We extract the shell L before summing over determinants.

Normalize the lift also by the volume of the mirabolic window. All
normalizations are independent of the representations.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Matrix
open TruthMines.Results.SelfDualConverseSharpness
open scoped NNReal Matrix.Norms.Operator

scoped instance unitsSecond : SecondCountableTopology Kˣ :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

scoped instance groupSecond (n : ℕ) : SecondCountableTopology (G n) := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) K) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → K))
  exact Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

scoped instance disconnected (n : ℕ) : TotallyDisconnectedSpace (G n) := by
  constructor
  intro s _ h x hx y hy
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (h.image (fun g => g.val i j) (Units.continuous_val.matrix_elem i j).continuousOn
    ).subsingleton ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

abbrev Lift := G 4 × G 2

structure Test where
  R : ℝ≥0
  radius : 1 ≤ R
  patch : Set Lift
  compact : IsCompact patch
  openSet : IsOpen patch
  origin : 1 ∈ patch

def detY (h : G 2) (x : Kˣ) : Kˣ := x * GeneralLinearGroup.det h

def weight (h : G 2) (x t : Kˣ) : ℂ :=
  (‖(t : K)‖ * ‖(x : K)‖ * Real.sqrt ‖(detY h x : K)‖ : ℝ)⁻¹

/-- Forward shell in the standard frame. The lift is pushed to the
homogeneous space by integration along the two stabilizers. This lets
one integrate on the group before choosing quotient representatives. -/
def forward (D : InducingData) (W : Probes D) (T : Test) (p : Label) (L : ℤ) (t : Kˣ) : ℂ :=
  ((Measure.haar.real T.patch * Measure.haar.real (window T.R) : ℝ) : ℂ)⁻¹ *
    ∫ x, ∫ z in T.patch,
        if ordInt ground (detY z.2 x) = L then
          weight z.2 x t * kernel D W T.R T.R p z.1 z.2 x t else 0
      ∂Measure.haar ∂Measure.haar

end TruthMines.Results.TripleProductFiberObstruction.Chart
