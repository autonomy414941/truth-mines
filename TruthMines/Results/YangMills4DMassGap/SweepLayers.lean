/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SweepNeighborEnergy
import Mathlib.Tactic

/-! # Refinement of the projection sweep into commuting color layers

Each layer is the genuine product of a consecutive block of mutually
commuting individual link projections. The block offsets partition the
whole ordered list, so its refined sweep is exactly the layer sweep.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
namespace TruthMines.Results.YangMills4DMassGap

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem commute_projectionSweep (P:ℕ→H→L[ℂ]H)(q:H→L[ℂ]H)
    (n:ℕ)(hc:∀j<n,Commute q (P j)):
    Commute q (projectionSweep P n):=by
  induction n with
  | zero=>exact Commute.one_right q
  | succ n ih=>exact (hc n (Nat.lt_succ_self n)).mul_right (ih fun j hj=>hc j (by omega))

theorem commuting_projectionSweep_isStarProjection (P:ℕ→H→L[ℂ]H)(n:ℕ)
    (hp:∀j<n,IsStarProjection (P j))(hc:∀i<n,∀j<n,Commute (P i) (P j)):
    IsStarProjection (projectionSweep P n):=by
  induction n with
  | zero=>exact IsStarProjection.one _
  | succ n ih=>
    exact (hp n (Nat.lt_succ_self n)).mul
      (ih (fun j hj=>hp j (by omega)) (fun i hi j hj=>hc i (by omega) j (by omega)))
      (commute_projectionSweep P (P n) n (fun j hj=>hc n (Nat.lt_succ_self n) j (by omega)))

theorem commuting_projectionSweep_defect_le (P:ℕ→H→L[ℂ]H)(n:ℕ)
    (hp:∀j<n,IsStarProjection (P j))(hc:∀i<n,∀j<n,Commute (P i) (P j))(f:H):
    ‖f-projectionSweep P n f‖^2≤∑j∈range n,‖f-P j f‖^2:=by
  have hP:=commuting_projectionSweep_isStarProjection P n hp hc
  have hS:=projection_defect_sq hP f
  have hEq:‖f-projectionSweep P n f‖^2=sweepLoss P n f:=by unfold sweepLoss;linarith
  rw [hEq,sweep_loss_eq_sum P n hp]
  refine sum_le_sum fun j hj=>?_
  have hcj:=commute_projectionSweep P (P j) j
    (fun i hi=>hc j (mem_range.mp hj) i (hi.trans (mem_range.mp hj)))
  have hcomm:=congrArg (fun A:H→L[ℂ]H=>A f) hcj.eq
  simp only [mul_apply_eq_comp] at hcomm
  have hProj:=commuting_projectionSweep_isStarProjection P j
    (fun i hi=>hp i (hi.trans (mem_range.mp hj)))
    (fun i hi k hk=>hc i (hi.trans (mem_range.mp hj)) k (hk.trans (mem_range.mp hj)))
  unfold sweepStepLoss
  rw [projectionSweep_succ,hcomm,←map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (projection_norm_le hProj _) 2

def sweepOffset (size:ℕ→ℕ):ℕ→ℕ
  | 0=>0
  | n+1=>sweepOffset size n+size n

@[simp] theorem sweepOffset_zero (size:ℕ→ℕ):sweepOffset size 0=0:=rfl

@[simp] theorem sweepOffset_succ (size:ℕ→ℕ)(j:ℕ):
    sweepOffset size (j+1)=sweepOffset size j+size j:=rfl

def sweepLayer (P:ℕ→H→L[ℂ]H)(size:ℕ→ℕ)(j:ℕ):H→L[ℂ]H:=
  projectionSweep (fun k=>P (sweepOffset size j+k)) (size j)

omit [CompleteSpace H] in
private theorem projectionSweep_append (P:ℕ→H→L[ℂ]H)(m n:ℕ):
    projectionSweep P (m+n)=projectionSweep (fun k=>P (m+k)) n*projectionSweep P m:=by
  induction n with
  | zero=>simp [projectionSweep]
  | succ n ih=>
    change P (m+n)*projectionSweep P (m+n)=
      (P (m+n)*projectionSweep (fun k=>P (m+k)) n)*projectionSweep P m
    rw [ih,mul_assoc]

omit [CompleteSpace H] in
theorem projectionSweep_layers_eq_refined
    (P:ℕ→H→L[ℂ]H)(size:ℕ→ℕ)(n:ℕ):
    projectionSweep (sweepLayer P size) n=projectionSweep P (sweepOffset size n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change sweepLayer P size n*projectionSweep (sweepLayer P size) n=
      projectionSweep P (sweepOffset size n+size n)
    rw [ih,projectionSweep_append]
    rfl

theorem sweepLayer_isStarProjection (P:ℕ→H→L[ℂ]H)(size:ℕ→ℕ)(j:ℕ)
    (hp:∀k<size j,IsStarProjection (P (sweepOffset size j+k)))
    (hc:∀i<size j,∀k<size j,Commute (P (sweepOffset size j+i)) (P (sweepOffset size j+k))):
    IsStarProjection (sweepLayer P size j):=
  commuting_projectionSweep_isStarProjection _ _ hp hc

private theorem sweepOffset_add_bound (size:ℕ→ℕ)(n:ℕ):
    ∀j<n,∀k<size j,sweepOffset size j+k<sweepOffset size n:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    intro j hj k hk
    rw [sweepOffset_succ]
    by_cases he:j=n
    · subst j;omega
    · have H:=ih j (by omega) k hk
      omega

private theorem sum_layer_partition (size:ℕ→ℕ)(n:ℕ)(a:ℕ→ℝ):
    (∑j∈range n,∑k∈range (size j),a (sweepOffset size j+k))=
      ∑k∈range (sweepOffset size n),a k:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,ih,sweepOffset_succ,sum_range_add]

/-- The color defect energy is bounded by the individual-link defect
energy, for genuine commuting blocks of the same sweep. -/
theorem sweep_layer_energy_le_refined (P:ℕ→H→L[ℂ]H)(size:ℕ→ℕ)(n:ℕ)
    (hp:∀j<sweepOffset size n,IsStarProjection (P j))
    (hc:∀j<n,∀i<size j,∀k<size j,
      Commute (P (sweepOffset size j+i)) (P (sweepOffset size j+k)))(f:H):
    (∑j∈range n,‖f-sweepLayer P size j f‖^2)≤
      ∑k∈range (sweepOffset size n),‖f-P k f‖^2:=by
  rw [←sum_layer_partition size n (fun k=>‖f-P k f‖^2)]
  refine sum_le_sum fun j hj=>?_
  exact commuting_projectionSweep_defect_le _ _ (fun k hk=>
    hp _ (sweepOffset_add_bound size n j (mem_range.mp hj) k hk))
    (hc j (mem_range.mp hj)) f

theorem sweep_layers_starProjections (P:ℕ→H→L[ℂ]H)(size:ℕ→ℕ)(n:ℕ)
    (hp:∀j<sweepOffset size n,IsStarProjection (P j))
    (hc:∀j<n,∀i<size j,∀k<size j,
      Commute (P (sweepOffset size j+i)) (P (sweepOffset size j+k))):
    ∀j<n,IsStarProjection (sweepLayer P size j):=by
  intro j hj
  exact sweepLayer_isStarProjection P size j
    (fun k hk=>hp _ (sweepOffset_add_bound size n j hj k hk)) (hc j hj)

end TruthMines.Results.YangMills4DMassGap
