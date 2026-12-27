module

public import TruthMines.Results.RingSpinMoments.PolarQuartic
public import TruthMines.Results.RingSpinMoments.PolarVector
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Cancellation of the constant and linear radial terms together with
the quadratic coefficient needed for asymptotic flatness. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


variable {r : RingData} (q : Profiles r)

def radialNumerator (i j : R) : Pol :=
  vx q i * vx q j * G r (y q) - vy q i * vy q j * G r (x q)

lemma radial_numerator (i j : R) :
    Taylor2 (radialNumerator q i j) 0 0
      (-2*(i+j)*D q*U1 q*G r (U q)) := by
  have h : D q * Gp r (U q) * A0 q = 2*G r (U q)*A1 q := grad_eq q
  unfold radialNumerator
  convert (((vx_jet q i).mul (vx_jet q j)).mul (GY q)).sub
    (((vy_jet q i).mul (vy_jet q j)).mul (GX q)) using 1
  · ring
  · linear_combination 2 * A0 q * h
  · have he : A0 q * D1 q - A1 q * U1 q = -(D q * U1 q) := by
      unfold A0 A1
      ring
    linear_combination 2*(i+j)*U1 q * h - 2*(i+j)*G r (U q)*he

end Chart

end TruthMines.Results.RingSpinMoments
