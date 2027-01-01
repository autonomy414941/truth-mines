/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SweepProjectionEnergy
import Mathlib.Tactic

/-! # The bounded-neighbor estimate for the refined projection sweep

Indices enumerate the individual projections in update order. Each
nonneighbor commutes with the given projection. The two finite
neighbor-cardinality bounds are explicit, and may be obtained from
a symmetric interaction graph. No physical schedule is presumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
namespace TruthMines.Results.YangMills4DMassGap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem neighbor_defect_growth (p q:H→L[ℂ]H)(hp:IsStarProjection p)
    (x:H):
    ‖q x-p (q x)‖≤‖x-p x‖+‖x-q x‖:=by
  let d:H→L[ℂ]H:=1-p
  have H: d (q x)=d x+d (q x-x):=by rw [map_sub];abel
  change ‖d (q x)‖≤‖d x‖+‖x-q x‖
  rw [H]
  calc
    _≤‖d x‖+‖d (q x-x)‖:=norm_add_le _ _
    _≤‖d x‖+‖q x-x‖:=add_le_add le_rfl (projection_norm_le hp.one_sub _)
    _=_:=by rw [norm_sub_rev (q x)]

private theorem nonneighbor_defect_contract (p q:H→L[ℂ]H)(hq:IsStarProjection q)
    (hc:Commute p q)(x:H):‖q x-p (q x)‖≤‖x-p x‖:=by
  have h:=congrArg (fun A:H→L[ℂ] H=>A x) hc.eq
  simp only [mul_apply_eq_comp] at h
  rw [h,←map_sub]
  exact projection_norm_le hq _

/-- After each indexed projection has been applied, its final defect
is bounded by the total step losses at its noncommuting neighbors. -/
theorem sweep_final_defect_le_neighbors (P:ℕ→H→L[ℂ]H)
    (adj:ℕ→ℕ→Prop)[DecidableRel adj] (N:ℕ)
    (hP:∀j<N,IsStarProjection (P j))
    (hcomm:∀e<N,∀j<N,¬adj e j→Commute (P e) (P j))(f:H)
    {e:ℕ}(he:e<N):
    ‖projectionSweep P N f-P e (projectionSweep P N f)‖≤
      ∑j∈range N,if adj e j then sweepStepLoss P f j else 0:=by
  induction N with
  | zero=>omega
  | succ N ih=>
    by_cases heN:e=N
    · subst e
      rw [projectionSweep_succ]
      have hId:P N*P N=P N:=(hP N (Nat.lt_succ_self N)).isIdempotentElem
      have Happly:=congrArg (fun A:H→L[ℂ]H=>A (projectionSweep P N f)) hId
      simp only [mul_apply_eq_comp] at Happly
      rw [Happly,sub_self,norm_zero]
      exact sum_nonneg (fun j hj=>by split <;> first | exact norm_nonneg _ | exact le_rfl)
    · have he':e<N:=by omega
      have hi:=ih (fun j hj=>hP j (by omega))
        (fun e' he' j hj h=>hcomm e' (by omega) j (by omega) h) he'
      rw [sum_range_succ,projectionSweep_succ]
      by_cases hadj:adj e N
      · rw [ite_eq_left hadj]
        calc
          _≤‖projectionSweep P N f-P e (projectionSweep P N f)‖+
            ‖projectionSweep P N f-P N (projectionSweep P N f)‖:=
              neighbor_defect_growth _ _ (hP e he) _
          _≤_:=by
            unfold sweepStepLoss
            rw [projectionSweep_succ]
            exact add_le_add hi le_rfl
      · rw [ite_eq_right hadj,add_zero]
        exact (nonneighbor_defect_contract _ _ (hP N (Nat.lt_succ_self N))
          (hcomm e he N (Nat.lt_succ_self N) hadj) _).trans hi

/-- Squaring and summing the defects gives the square of the maximum
neighbor degree. This is the individual-link estimate in the paper,
not an estimate in terms of the number of links. -/
theorem sweep_final_energy_le_degree_sq (P:ℕ→H→L[ℂ]H)
    (adj:ℕ→ℕ→Prop)[DecidableRel adj] (N g:ℕ)
    (hP:∀j<N,IsStarProjection (P j))
    (hcomm:∀e<N,∀j<N,¬adj e j→Commute (P e) (P j))
    (hrow:∀e<N,((range N).filter (adj e)).card≤g)
    (hcol:∀j<N,((range N).filter (fun e=>adj e j)).card≤g)
    (f:H):
    (∑e∈range N,‖projectionSweep P N f-P e (projectionSweep P N f)‖^2)≤
      (g:ℝ)^2*sweepLoss P N f:=by
  let a:=sweepStepLoss P f
  have hr(e:ℕ)(he:e<N):
      ‖projectionSweep P N f-P e (projectionSweep P N f)‖^2≤
      (g:ℝ)*(∑j∈range N,if adj e j then (a j)^2 else 0):=by
    have H:=sweep_final_defect_le_neighbors P adj N hP hcomm f he
    rw [←sum_filter] at H
    have HC:=sum_mul_sq_le_sq_mul_sq ((range N).filter (adj e)) (fun _=>1:ℕ→ℝ) a
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at HC
    rw [←sum_filter]
    calc
      _≤(∑j∈(range N).filter (adj e),a j)^2:=pow_le_pow_left₀ (norm_nonneg _) H 2
      _≤_:=HC.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrow e he)
        (sum_nonneg fun _ _=>sq_nonneg _))
  have hCol(j:ℕ)(hj:j<N):
      (∑e∈range N,if adj e j then (a j)^2 else 0)≤(g:ℝ)*(a j)^2:=by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol j hj) (sq_nonneg _)
  calc
    _≤∑e∈range N,(g:ℝ)*(∑j∈range N,if adj e j then (a j)^2 else 0):=
      sum_le_sum fun e he=>hr e (mem_range.mp he)
    _=(g:ℝ)*(∑j∈range N,∑e∈range N,if adj e j then (a j)^2 else 0):=by
      rw [←mul_sum,sum_comm]
    _≤(g:ℝ)*(∑j∈range N,(g:ℝ)*(a j)^2):=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj=>hCol j (mem_range.mp hj)) (by positivity)
    _=_:=by rw [←mul_sum,←mul_assoc,←pow_two,sweep_loss_eq_sum P N hP]

end TruthMines.Results.YangMills4DMassGap
