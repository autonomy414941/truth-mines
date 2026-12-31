module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Encoded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Sectorwise erasure and the trace identity force a gap in the operator expansion. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace ShareCode

variable {p d : ℕ} {C : ShareCode p} {A : Op (Fin C.held)} {E : C.Legs}

public theorem product_trace (C : ShareCode p) (A : Op (Fin C.held)) (E : C.Legs) :
    (C.tensor A E).trace = A.trace * ∏ i, (E i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensor, Matrix.of_apply, Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum, Fintype.prod_sum]

public theorem traceless_tensor (hE : C.traceless E) (h : 0 < (C.whereActive E).card)
    (A : Op (Fin C.held)) : (C.tensor A E).trace = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  have he : E i ≠ 1 := (mem_filter.mp hi).2
  rw [product_trace, prod_eq_zero (mem_univ i) ((hE i).resolve_left he), mul_zero]

public theorem low_equal (hc : C.corrects d) (h : (C.whereActive E).card < d) (b : Bool) :
    C.response A E (!b) = C.response A E b := by
  unfold response
  apply sum_congr rfl
  intro t _
  obtain ⟨c,hc'⟩ := hc.2.2 A E h t
  rw [hc', hc', ite_eq_left rfl, ite_eq_left rfl]

public theorem other_sign (hc : C.corrects d) (hE : C.traceless E)
    (h : 0 < (C.whereActive E).card) (b : Bool) :
    C.response A E (!b) = - C.response A E b := by
  have hz : Matrix.trace (C.compressed A E) = 0 := by
    rw [compressed, Matrix.trace_mul_cycle, hc.2.1, Matrix.one_mul, traceless_tensor hE h]
  have he : C.response A E true + C.response A E false = 0 := by
    rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_bool] at hz
    exact hz
  apply eq_neg_of_add_eq_zero_left
  cases b
  · exact he
  · rwa [add_comm]

end ShareCode

public theorem modes_verified : Claim.decoder_modes := by
  intro p d C hc A E hE b
  refine ⟨fun hl => ShareCode.low_equal hc hl b,fun he => ShareCode.other_sign hc hE he b,?_⟩
  intro he hl
  have e1 := ShareCode.low_equal (A := A) hc hl b
  have e2 := ShareCode.other_sign (A := A) hc hE he b
  rw [e1] at e2
  have hz : (2:ℂ)*C.response A E b = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp e2
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end
end TruthMines.Results.DistributedReadoutBarrier
