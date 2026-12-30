module
public import TruthMines.Results.DistributedReadoutBarrier.OptimalArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The cosine profile makes every edge inequality tight. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

open Band

private def mode (t : ℝ) := potential 1 t (cos t)

private theorem trace_eq (u t : ℝ) :
    remainder t (cos u) (cos (u+t)) = sin t * (mode (u+t)-mode u) := by
  simpa only [mode,remainder,one_mul] using (flux_equal u t 1).symm

private theorem inside_eq (n : ℕ) (θ φ : ℝ) :
    ∑ i ∈ range n, remainder θ (cos (point θ φ i)) (cos (point θ φ (i+1))) =
      sin θ * (mode (point θ φ n) - mode φ) := by
  have he (i : ℕ) : remainder θ (cos (point θ φ i)) (cos (point θ φ (i+1))) =
      sin θ * (mode (point θ φ (i+1)) - mode (point θ φ i)) := by
    rw [point_succ,trace_eq]
  simp only [he]
  rw [← mul_sum,sum_range_sub (fun i => mode (point θ φ i)),point_zero]

public theorem total_zero (h : Balanced n A B x θ φ ψ G) :
    total n A B x θ φ ψ G 1 (cos (point θ φ n + φ)) (fun i => cos (point θ φ i)) = 0 := by
  have h1 := trace_eq 0 φ
  rw [cos_zero,zero_add] at h1
  have h2 := trace_eq (point θ φ n) φ
  have h3 := trace_eq (point θ φ n+φ) ψ
  rw [point_end h,cos_pi] at h3
  have h0 : mode 0 = 0 := potential_zero _ _ _ sin_zero
  have hπ : mode π = 0 := potential_zero _ _ _ sin_pi
  rw [total,inside_eq,point_zero,h1,h2,h3,← mul_assoc G,← mul_assoc B,h.inner,h.current,h0,hπ]
  ring

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
