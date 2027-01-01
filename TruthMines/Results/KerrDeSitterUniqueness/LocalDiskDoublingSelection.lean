/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Interior doubling selection

The usual doubling selection of section 5.1 can equivalently be proved
by maximizing the product of the continuous nonnegative size and the
distance to the boundary of a slightly smaller closed ball. The selected
radius is exactly k/M(y), not a dyadic proxy radius.
-/

@[expose] public section
set_option autoImplicit false
open Metric Set
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Continuous nonnegative size on a Euclidean ball admits an interior
doubling center, with the full specified ball of radius k/M(y). -/
theorem doubling_selection {n : ℕ} {M : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {R k : ℝ}
    (hk : 0<k) (hR : 0<R) (hM : ContinuousOn M (ball x R))
    (hnon : ∀ z∈ball x R,0≤M z) (hlarge : 2*k<M x*R) :
    ∃ y∈ball x R, M x≤M y ∧ 0<M y ∧
      closedBall y (k/M y)⊆ball x R ∧
      ∀ z∈closedBall y (k/M y),M z≤2*M y := by
  have hx : x∈ball x R := mem_ball_self hR
  have hm : 0<M x := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h hR.le
    linarith
  obtain ⟨d,hd,hdr⟩ := exists_between ((div_lt_iff₀ hm).2 (by linarith : 2*k<R*M x))
  have hd0 : 0<d := (div_pos (by linarith : 0<2*k) hm).trans hd
  have hdm : 2*k<d*M x := (div_lt_iff₀ hm).1 hd
  have hsub : closedBall x d⊆ball x R := fun z hz=>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hdr)
  let F (z : EuclideanSpace ℝ (Fin n)) := M z*(d-dist z x)
  have hF : ContinuousOn F (closedBall x d) :=
    (hM.mono hsub).mul (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn)
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x d).exists_isMaxOn
    ⟨x,mem_closedBall_self hd0.le⟩ hF
  have hyB := hsub hy
  have hmaxx := hmax (mem_closedBall_self hd0.le)
  change M x*(d-dist x x)≤M y*(d-dist y x) at hmaxx
  rw [dist_self,sub_zero] at hmaxx
  have hym := hnon y hyB
  have hmd : M x≤M y := by
    have hh : M y*(d-dist y x)≤M y*d :=
      mul_le_mul_of_nonneg_left (sub_le_self _ dist_nonneg) hym
    exact (mul_le_mul_iff_left₀ hd0).mp (hmaxx.trans hh)
  have hymp := hm.trans_le hmd
  have hprod : 2*k<M y*(d-dist y x) := by linarith
  have hslack : 2*(k/M y)<d-dist y x := by
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ hymp).2 (by linarith)
  have hrad : 0<k/M y := div_pos hk hymp
  refine ⟨y,hyB,hmd,hymp,?_,?_⟩
  · intro z hz
    have hz' := mem_closedBall.mp hz
    have ht := dist_triangle z y x
    apply mem_ball.mpr
    linarith
  · intro z hz
    have hz' := mem_closedBall.mp hz
    have ht := dist_triangle z y x
    have hs : (d-dist y x)/2≤d-dist z x := by linarith
    have hs0 : 0<d-dist y x := by
      by_contra! h
      have hh := mul_nonpos_of_nonneg_of_nonpos hymp.le h
      linarith
    have hzK : z∈closedBall x d := mem_closedBall.mpr (by linarith)
    have hnm := hnon z (hsub hzK)
    have h := hmax hzK
    change M z*(d-dist z x)≤M y*(d-dist y x) at h
    have hb := (mul_le_mul_of_nonneg_left hs hnm).trans h
    apply (mul_le_mul_iff_right₀ hs0).mp
    linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
