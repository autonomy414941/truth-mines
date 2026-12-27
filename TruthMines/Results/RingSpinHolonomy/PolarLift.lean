module

public import TruthMines.Results.RingSpinHolonomy.PolarCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Spin representation of both mixed coordinate curvature operators. -/
@[expose] public noncomputable section
open Matrix TruthMines.Core.Geometry.Lorentzian.Coordinate
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinHolonomy

namespace Polar

variable (p : Polar)

def conformalPair : Pair := (2 * (p.pq + p.qp), -2*p.cross)
def ric : ℝ := p.pp - 3 * p.cp - 2 * (p.pq + p.qp)

theorem data_eq (rates : Pair) :
    p.data rates = (rates, p.ric, p.conformalPair) := by
  obtain ⟨d,a,b,c,e⟩ := p.axis_components
  simp only [data, ricci, Fin.sum_univ_four, a, b, c, d, e, p.first_mixed.2.1,
    ric, conformalPair]
  ring_nf

private theorem volume : plane₁ * mixed = adjacent ∧ plane₁ * flipLift = -other := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [other, plane₁, plane₂, Matrix.neg_apply, diagonal_mul, mul_diagonal] <;>
    simp [mixed, flipLift, adjacent]

theorem spin_first : p.spin 0 2 = spin02 p.conformalPair := by
  obtain ⟨a,b,c,d,e,f⟩ := p.first_mixed
  simp only [spin, spinAction, spin02, conformalPair, a,b,c,d,e,f]
  module

theorem spin_next : p.spin 1 2 = plane₁ * spin02 p.conformalPair := by
  obtain ⟨a,b,c,d,e,f⟩ := p.second_mixed
  simp only [spin, spinAction, spin02, conformalPair, a,b,c,d,e,f,
    mul_sub, Matrix.mul_smul, volume.1, volume.2]
  module

theorem reduce {n : ℕ} (r : Pair) (v : Extra n × Extra n) (A : Law n) :
    p.modified r v A 0 2 = curvature A ((r,p.ric,p.conformalPair),v) ∧
    p.modified r v A 1 2 = curvature12 A ((r,p.ric,p.conformalPair),v) := by
  simp [modified, p.spin_first, p.spin_next, data_eq, curvature, curvature12]

end Polar

end TruthMines.Results.RingSpinHolonomy
