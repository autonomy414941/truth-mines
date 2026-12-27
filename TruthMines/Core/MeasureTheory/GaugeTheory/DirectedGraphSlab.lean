module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Linarith

/-!
# An invariant line for a directed slab

A single large real mode is separated from the complement by a graph
transform. Both off-diagonal blocks count against the same squared
perturbation allowance. No adjoint relation between them is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab

open scoped NNReal

/-- The actual slab in a splitting off one real direction. -/
structure Block (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : ℝ
  u : E →L[ℝ] ℝ
  v : E
  D : E →L[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Block

variable (K : Block E)

def eigen (x : E) : ℝ := K.p + K.u x

def rest (x : E) : E →L[ℝ] E := K.D - K.u.smulRight x

theorem rest_apply (x y : E) : K.rest x y = K.D y - K.u y • x := rfl

private def diff (x : E) : E := K.v + K.D x - K.u x • x

private theorem norm_diff (x : E) (hx : ‖x‖ ≤ 1) :
    ‖K.diff x‖ ≤ ‖K.v‖ + (‖K.D‖ + ‖K.u‖) * ‖x‖ := by
  have h : ‖K.u x‖ * ‖x‖ ≤ ‖K.u‖ * ‖x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (K.u.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (K.D.le_opNorm x))) h).trans
    (by rw [add_mul, add_assoc])

private theorem norm_diff_sub (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖K.diff x - K.diff y‖ ≤ (‖K.D‖ + 2 * ‖K.u‖) * ‖x-y‖ := by
  have h : K.diff x - K.diff y =
      K.D (x-y) - K.u (x-y) • x - K.u y • (x-y) := by
    simp only [diff, map_sub, sub_smul, smul_sub]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  apply le_trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_smul, norm_smul]
  have h₁ := (mul_le_of_le_one_right (norm_nonneg (K.u (x-y))) hx).trans (K.u.le_opNorm _)
  have h₂ := mul_le_mul_of_nonneg_right
    ((K.u.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)) (norm_nonneg (x-y))
  linarith only [h₁, h₂, K.D.le_opNorm (x-y)]

/-- The scalar and the two operator blocks need only the indicated
bounds. In particular the diagonal scalar need not be an eigenvalue. -/
theorem graph [CompleteSpace E] (hp : 0 < K.p)
    (hs : ‖K.v‖ + (‖K.D‖ + ‖K.u‖) ≤ K.p)
    (hc : ‖K.D‖ + 2 * ‖K.u‖ < K.p) :
    ∃ x : E, K.v + K.D x = K.eigen x • x ∧
      (K.p - ‖K.D‖ - ‖K.u‖) * ‖x‖ ≤ ‖K.v‖ := by
  let S := Metric.closedBall (0 : E) 1
  let f : E → E := fun x => K.p⁻¹ • K.diff x
  have norm_f (x : E) : ‖f x‖ = K.p⁻¹ * ‖K.diff x‖ := by
    simp only [f, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp]
  have mem (x : E) : x ∈ S ↔ ‖x‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have hsf : Set.MapsTo f S S := by
    intro x hx
    rw [mem, norm_f, inv_mul_le_iff₀ hp, mul_one]
    refine (K.norm_diff x ((mem x).mp hx)).trans (le_trans ?_ hs)
    exact add_le_add le_rfl (mul_le_of_le_one_right
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) ((mem x).mp hx))
  let r : ℝ≥0 := ⟨K.p⁻¹ * (‖K.D‖ + 2 * ‖K.u‖), by positivity⟩
  have ctr : ContractingWith r (hsf.restrict f S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · change K.p⁻¹ * (‖K.D‖ + 2 * ‖K.u‖) < (1:ℝ)
      rwa [inv_mul_lt_iff₀ hp, mul_one]
    · change dist (f x) (f y) ≤ K.p⁻¹ * (‖K.D‖ + 2 * ‖K.u‖) * dist (x:E) (y:E)
      rw [dist_eq_norm, dist_eq_norm, show f x - f y = K.p⁻¹ • (K.diff x - K.diff y)
        by rw [smul_sub], norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (K.norm_diff_sub _ _ ((mem x).mp x.property) ((mem y).mp y.property)) (inv_nonneg.mpr hp.le)
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hsf ctr ((mem 0).mpr (by simp)) (edist_ne_top _ _)
  have eq : K.p • x = K.diff x := by
    calc
      K.p • x = K.p • f x := congrArg (K.p • ·) hfix.symm
      _ = _ := smul_inv_smul₀ hp.ne' _
  refine ⟨x, ?_, ?_⟩
  · rw [eigen, add_smul, eq, diff, sub_add_cancel]
  · have h := K.norm_diff _ ((mem x).mp hx)
    rw [← eq, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
    linarith only [h]

end Block

end TruthMines.Core.MeasureTheory.GaugeTheory.DirectedSlab
