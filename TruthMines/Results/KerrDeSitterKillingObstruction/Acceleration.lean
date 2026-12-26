module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Inverse
public import TruthMines.Results.KerrDeSitterKillingObstruction.Partial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a turning point the acceleration is the scaled derivative of the metric contraction with the velocity held fixed. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

namespace Parameters
variable {b : Parameters} {l u : ℝ} {p v : V} {k : Fin 4}

private theorem off (b : Parameters) (hk : k = 0 ∨ k = 1) {j : Fin 4} (hj : j ≠ k) :
    (fun q => b.metric q j k) = fun _ => (0 : ℝ) := by
  funext y
  rcases hk with h | h <;> subst k <;> fin_cases j <;> simp_all [metric]

private theorem sparse (b : Parameters) (p : V) (hk : k = 0 ∨ k = 1)
    {j : Fin 4} (hj : j ≠ k) : b.inverse p k j = 0 := by
  rcases hk with h | h <;> subst k <;> fin_cases j <;> simp_all [inverse]

private theorem coeff (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (hk : k = 0 ∨ k = 1) (hv : v k = 0) (i j : Fin 4) :
    christoffel partialCoord b.metric p k i j * v i * v j =
      -(b.inverse p k k / 2) * (partialCoord k (fun q => b.metric q i j) p * v i * v j) := by
  by_cases hi : i = k
  · simp [hi,hv]
  by_cases hj : j = k
  · simp [hj,hv]
  rw [christoffel,h.inv hr hx,Finset.sum_eq_single k]
  · rw [off b hk hj,off b hk hi]
    have z (a) : partialCoord a (fun _ => 0) p = 0 := by simp [partialCoord,partialAlong]
    rw [z,z]
    ring
  · intro j _ ne
    rw [sparse b p hk ne,zero_mul]
  · simp

/-- The full double Christoffel sum, not an equation of motion assumed
for a special family of rays. -/
theorem Exterior.turn (h : b.Exterior l u) (hr : p 0 ∈ Ioo l u)
    (hx : p 1 ∈ Ioo (-1) 1) (hk : k = 0 ∨ k = 1) (hv : v k = 0) :
    acceleration b p v k = b.inverse p k k / 2 *
      deriv (fun t => pair (b.metric (axis p k t)) v v) (p k) := by
  unfold acceleration
  rw [(h.quad_rate hr hx k v).deriv]
  simp_rw [coeff h hr hx hk hv]
  simp only [Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,neg_neg]

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
