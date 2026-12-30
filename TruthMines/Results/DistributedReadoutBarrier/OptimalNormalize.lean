module
public import TruthMines.Results.DistributedReadoutBarrier.OptimalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! One common scalar shift suffices to split the two examples into normalized effects. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

private def extra (n : ℕ) (A x G : ℝ) (y : ℕ → ℝ) :=
  A*x*(1-x^2)*(y 0 ^ 2 + y n ^ 2) + (1-x)*G*sums n y

private theorem split (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    let m := mass n A x G a b y
    pathCost n A x G a b y + A*(1-x)*m =
      (A*m - hops n A x G a b y) + extra n A x G y := by
  have hm : A*mass n A x G a b y =
      A*(a^2+b^2+x^2*(y 0 ^ 2 + y n ^ 2)) + G*sums n y := by
    rw [mass,mul_add,← mul_assoc A (G/A),mul_div_cancel₀ _ h.Apos.ne']
  have he : (∑ i ∈ range n, (y (i+1) - y i)^2) =
      sums n y - 2*∑ i ∈ range n, y i * y (i+1) := by
    rw [sums,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  dsimp only
  rw [mul_right_comm A (1-x),hm,pathCost,he,hops,extra]
  ring

private theorem extra_bounds (h : Balanced n A B x θ φ ψ G)
    (hB : A*(1-x^2) ≤ 2*B*x) (y : ℕ → ℝ) :
    0 ≤ extra n A x G y ∧
    extra n A x G y ≤ 2*B*(x^2*(y 0 ^ 2 + y n ^ 2)+(G/A)*sums n y) := by
  have ha := h.Apos
  have hb := h.Bpos
  have hx := h.xpos
  have h1 := h.xlt
  have h2 : 0 ≤ 1-x^2 := by nlinarith
  have h3 := sums_pos n y
  have h4 := h.gpos
  have h5 := sub_nonneg.mpr h1.le
  have hc : A*(1-x) ≤ 2*B := by
    nlinarith only [hB,mul_nonneg ha.le (show 0 ≤ x-x^2 by nlinarith),
      mul_nonneg hb.le h5]
  unfold extra
  constructor
  · positivity
  rw [mul_add (2*B)]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_right hB
      (by positivity : 0 ≤ x*(y 0 ^ 2 + y n ^ 2))]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right hc h3]

public theorem two_effects (h : Balanced n A B x θ φ ψ G)
    (hB : A*(1-x^2) ≤ 2*B*x) : normalized n A B x G := by
  intro a b y
  have hb := abs_le.mp (hop_bound h a b y)
  have hs := split h a b y
  have he := extra_bounds h hB y
  have hm : 2*B*mass n A x G a b y =
      2*B*(a^2+b^2)+2*B*(x^2*(y 0 ^ 2 + y n ^ 2)+(G/A)*sums n y) := by
    unfold mass
    ring
  have h1 := mul_nonneg h.Bpos.le (sq_nonneg (a-b))
  have h2 := mul_nonneg h.Bpos.le (sq_nonneg (a+b))
  dsimp only [yes,no]
  refine ⟨by linarith only [hb],by linarith only [hb],?_,?_,?_,?_⟩ <;>
    linarith only [hs,he,hm,h1,h2]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
