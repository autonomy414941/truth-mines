module
public import TruthMines.Results.DistributedReadoutBarrier.OptimalCosine
public import TruthMines.Results.DistributedReadoutBarrier.OptimalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A sign change gives the claimed exact shift of the two lowest energies. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

private theorem expanded (θ : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    (∑ i ∈ range n, remainder θ (y i) (y (i+1))) =
      (∑ i ∈ range n, (y (i+1) - y i)^2) - (1-cos θ)*sums n y := by
  simp only [remainder,sum_sub_distrib,sums,← mul_sum]

public theorem shifted (h : Balanced n A B x θ φ ψ G) (a b : ℝ) (y : ℕ → ℝ) :
    no n A B x G a b y - A*(1-cos θ)*mass n A x G a b y =
      total n A B x θ φ ψ G a b y := by
  have hm : A*mass n A x G a b y =
      A*(a^2+b^2+x^2*(y 0 ^ 2 + y n ^ 2)) + G*sums n y := by
    rw [mass,mul_add,← mul_assoc A (G/A),mul_div_cancel₀ _ h.Apos.ne']
  rw [no,pathCost,mul_right_comm A (1-cos θ),hm,total,expanded,remainder,remainder,remainder,
    h.outer]
  have he := congrArg (fun c : ℝ => c*(a^2+b^2)) h.closing
  linarith only [he]

public theorem realized (h : Balanced n A B x θ φ ψ G) : realizes n A B x θ G := by
  have ha := h.Apos
  have hb := h.Bpos
  have hx := h.xpos
  have hg := h.gpos
  refine ⟨fun a b y => ⟨mass_zero h a b y, hop_bound h a b y,sign_bound h a b y,?_,?_⟩,?_,?_⟩
  · unfold yes pathCost
    positivity
  · rw [← sub_nonneg,shifted h]
    exact total_pos h a b y
  · refine ⟨1,1,fun _ => 1,?_,?_⟩
    · exact (by norm_num : (0:ℝ) < 1^2 + 1^2).trans_le (mass_end h _ _ _)
    · simp [yes,pathCost]
  · refine ⟨1,cos (point θ φ n + φ),fun i => cos (point θ φ i),?_,?_⟩
    · exact (by positivity : (0:ℝ) < 1^2 + cos (point θ φ n+φ)^2).trans_le (mass_end h _ _ _)
    · rw [← sub_eq_zero,shifted h]
      exact total_zero h

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
