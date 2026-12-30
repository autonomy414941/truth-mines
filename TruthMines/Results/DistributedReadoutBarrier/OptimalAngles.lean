module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Optimal
public import TruthMines.Results.DistributedReadoutBarrier.TwistEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Angular data for the extremal chain, including the total increment around the loop. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {n : ℕ} {A B x θ φ ψ G : ℝ}

public theorem Balanced.gpos (h : Balanced n A B x θ φ ψ G) : 0 < G := by
  have h1 := sin_pos_of_pos_of_lt_pi h.theta.1 h.theta.2
  have h2 := sin_pos_of_pos_of_lt_pi h.phi.1 h.phi.2
  exact pos_of_mul_pos_left (h.inner.symm ▸ mul_pos (mul_pos h.Apos h.xpos) h2) h1.le

public theorem Balanced.admissible (h : Balanced n A B x θ φ ψ G) :
    angles (n+2) A B x θ φ ψ := by
  refine ⟨by omega,h.Apos.le,h.Bpos.le,h.xpos.le,h.xlt.le,?_,h.outer,h.closing.le⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right] using h.total

@[expose] public def point (θ φ : ℝ) (i : ℕ) := φ + i*θ

public theorem point_zero (θ φ : ℝ) : point θ φ 0 = φ := by simp [point]

public theorem point_succ (θ φ : ℝ) (i : ℕ) : point θ φ (i+1) = point θ φ i + θ := by
  simp [point,add_mul,add_assoc]

public theorem point_end (h : Balanced n A B x θ φ ψ G) :
    point θ φ n + φ + ψ = π := by
  unfold point
  linarith only [h.total]

public theorem point_in (h : Balanced n A B x θ φ ψ G) {i : ℕ} (hi : i ≤ n) :
    0 < sin (point θ φ i) := by
  have h1 := h.phi.1
  have h2 := h.theta.1
  have h3 := h.psi.1
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  apply sin_pos_of_pos_of_lt_pi
  · unfold point
    positivity
  · unfold point
    linarith only [h1,h3,h.total,mul_le_mul_of_nonneg_right hi' h2.le]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
