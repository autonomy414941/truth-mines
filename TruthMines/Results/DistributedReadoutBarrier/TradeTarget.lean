module
public import TruthMines.Results.DistributedReadoutBarrier.TradeInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! At the quadratic endpoint the two outer angles and the closing angle already sum to pi. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Trade

open Real Corner

variable {n : ℕ} {A B x y s p q : ℝ}

@[expose] public def angleSum (n : ℕ) (A B x s : ℝ) :=
  n * arccos (1-s) + 2*arccos (1-x*s) + arccos (1-A*(1-x^2)*s/B)

public theorem start (n : ℕ) (A B x : ℝ) : angleSum n A B x 0 = 0 := by
  simp [angleSum]

private theorem end_identity (r : Roots A B p q) :
    1-A*(1-q^2)*q/B = 1-2*(1-q^2)^2 := by
  have hq := r.gq
  unfold g at hq
  have hb := r.bp
  field_simp
  linarith only [congrArg (fun z : ℝ => z*(1-q^2)) hq]

public theorem target (n : ℕ) (r : Roots A B p q) : π ≤ angleSum n A B q q := by
  let b := arccos (1-q^2)
  have hb : b < π/2 := arccos_lt_pi_div_two.mpr (by nlinarith only [r.q0,r.q1])
  have hb' : 0 ≤ b := arccos_nonneg _
  have hc : cos b = 1-q^2 :=
    cos_arccos (by nlinarith only [r.q0,r.q1]) (by nlinarith only [sq_nonneg q])
  have he : 1-A*(1-q^2)*q/B = cos (π-2*b) := by
    rw [end_identity r,cos_pi_sub,cos_two_mul,hc]
    ring
  rw [angleSum,he,arccos_cos (by linarith) (by linarith),← sq]
  unfold b
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (arccos_nonneg (1-q))]

public theorem constant_angle (n : ℕ) (r : Roots A B p p) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ p ∧ angleSum n A B p s = π ∧
      2*B*(1-p^2) = A*(2*p^3+(1-2*p^2)*s) := by
  have hc : Continuous (angleSum n A B p) := by unfold angleSum; fun_prop
  have ht : π ∈ Set.Icc (angleSum n A B p 0) (angleSum n A B p p) :=
    ⟨(start _ _ _ _).trans_le pi_pos.le,target n r⟩
  obtain ⟨s,hs,ha⟩ := intermediate_value_Icc r.p0.le hc.continuousOn ht
  refine ⟨s,hs.1,hs.2,ha,?_⟩
  have h1 := r.fp
  have h2 := r.gq
  unfold f at h1
  unfold g at h2
  have he : A*(1-2*p^2) = 0 := by
    apply mul_left_cancel₀ r.p0.ne'
    linarith only [h1,h2]
  linarith only [h1, congrArg (fun z : ℝ => z*s) he]

end Trade

end
end TruthMines.Results.DistributedReadoutBarrier
