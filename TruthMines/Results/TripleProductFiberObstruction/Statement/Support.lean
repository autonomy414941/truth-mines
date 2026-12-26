/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.CompactInput

/-!
# Support away from the rank strata on a fixed determinant shell

A group lift can be taken compact over compact subsets of the open
homogeneous space. It need not be compact on an entire determinant
shell. The bottom row of y and the first two columns of g⁻¹ can lose
rank in the affine closure. The tests below bound them away from these
two boundary strata. The variables remaining after the first block
are denoted by U.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology

abbrev Vec (n : ℕ) := Fin n → K

/-- The two quantities are unchanged by left upper unipotent translation
of y and left translation of g by the (2,2) unipotent radical, respectively. -/
def away₂ (c : ℝ) (y : G 2) : Prop :=
  ∃ i j, c ≤ ‖y⁻¹.val i 0 * y.val 1 j‖

def minor (P : G 4) (i j : Fin 4) : K :=
  P⁻¹.val i 0 * P⁻¹.val j 1 - P⁻¹.val j 0 * P⁻¹.val i 1

def away₄ (c : ℝ) (P : G 4) : Prop :=
  ∃ i j k, c ≤ ‖minor P i j * P.val 2 k ^ 2‖

/-- A lift of a section to GL₄ × GL₂. For the second factor lift
from the quotient by the upper unitriangular group. The weights of
the lift may include the averaging functions along the stabilizers.

On compact sets of the remaining variables require compact support
away from the two rank boundaries, separately on each determinant
shell. P = diag(y,1,t⁻¹)g. The first minor in P⁻¹ is the corresponding
minor in g⁻¹ divided by det y. The third row of P is the third row
of g. Neither expression depends on t. -/
structure SectionLift (U : Type) [TopologicalSpace U] where
  val : C(Lift × U, ℂ)
  support : ∀ (C : Set (Kˣ × U)), IsCompact C → ∀ (L : ℤ) (c : ℝ), 0 < c →
    ∃ V : Set Lift, IsCompact V ∧ ∀ (z : Lift) (t : Kˣ) (u : U),
      (t,u) ∈ C → TruthMines.Results.SelfDualConverseSharpness.ordInt ground
        (GeneralLinearGroup.det z.2) = L → val (z,u) ≠ 0 →
      away₂ c z.2 → away₄ c (argument z.2 t * z.1) → z ∈ V

end TruthMines.Results.TripleProductFiberObstruction.Chart
