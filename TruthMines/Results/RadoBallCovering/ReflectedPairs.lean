module

public import TruthMines.Results.RadoBallCovering.Defs
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A directed volume bound for pairs of intersecting balls

For a point `p` in a ball of center `x` and radius `r`, use the ball of radius
`√(27/4) * r` centered halfway from `x` towards the reflection of `p` in `x`.
If the original balls meet, one of these auxiliary balls contains the point
from the other ball. The two radii can be different.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.RadoBallCovering

open MeasureTheory Set

/-- Dilation for the reflected pairs construction. -/
def reflectedDilation : ℝ := Real.sqrt (27 / 4)

theorem reflectedDilation_pos : 0 < reflectedDilation :=
  Real.sqrt_pos.mpr (by norm_num)

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection about the center followed by contraction by one half. -/
def reflectedCenter (x p : E) : E := x - (1 / 2 : ℝ) • (p - x)

/-- A sum of squares identity. Here `a` is the difference of the two centers
and `u`, `v` are the offsets of the two chosen points. -/
private theorem reflected_identity (a u v : E) :
    ‖a + u + (1 / 2 : ℝ) • v‖ ^ 2 + ‖-a + v + (1 / 2 : ℝ) • u‖ ^ 2 +
      ‖u - v - (1 / 2 : ℝ) • a‖ ^ 2 =
    9 / 4 * (‖a‖ ^ 2 + ‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a u, real_inner_comm a v, real_inner_comm u v]
  ring

/-- Every pair of points in intersecting balls is covered in at least one direction. -/
theorem reflected_pair {x y p q : E} {r s : ℝ}
    (hp : p ∈ Metric.closedBall x r) (hq : q ∈ Metric.closedBall y s)
    (hxy : ¬Disjoint (Metric.closedBall x r) (Metric.closedBall y s)) :
    q ∈ Metric.closedBall (reflectedCenter x p) (reflectedDilation * r) ∨
    p ∈ Metric.closedBall (reflectedCenter y q) (reflectedDilation * s) := by
  obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.mp hxy
  have ha : dist x y ≤ r + s := (dist_triangle x z y).trans
    (add_le_add (by rw [dist_comm]; exact Metric.mem_closedBall.mp hzx)
      (Metric.mem_closedBall.mp hzy))
  have hu := Metric.mem_closedBall.mp hp
  have hv := Metric.mem_closedBall.mp hq
  have hr := dist_nonneg.trans hu
  have hs := dist_nonneg.trans hv
  have bound : dist p (reflectedCenter y q) ^ 2 + dist q (reflectedCenter x p) ^ 2 ≤
      27 / 4 * (r ^ 2 + s ^ 2) := by
    have hu' := pow_le_pow_left₀ dist_nonneg hu 2
    have hv' := pow_le_pow_left₀ dist_nonneg hv 2
    have ha' := pow_le_pow_left₀ dist_nonneg ha 2
    simp only [dist_eq_norm] at hu' hv' ha' ⊢
    rw [show p - reflectedCenter y q = x - y + (p - x) + (1 / 2 : ℝ) • (q - y) by
          unfold reflectedCenter; abel,
        show q - reflectedCenter x p = -(x - y) + (q - y) + (1 / 2 : ℝ) • (p - x) by
          unfold reflectedCenter; abel]
    linarith only [reflected_identity (x - y) (p - x) (q - y), hu', hv', ha', sq_nonneg (r - s),
      sq_nonneg ‖p - x - (q - y) - (1 / 2 : ℝ) • (x - y)‖]
  by_contra! h
  have h₁ := (sq_lt_sq₀ (mul_nonneg reflectedDilation_pos.le hr) dist_nonneg).mpr
    (lt_of_not_ge (mt Metric.mem_closedBall.mpr h.1))
  have h₂ := (sq_lt_sq₀ (mul_nonneg reflectedDilation_pos.le hs) dist_nonneg).mpr
    (lt_of_not_ge (mt Metric.mem_closedBall.mpr h.2))
  have hR : reflectedDilation ^ 2 = 27 / 4 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, hR] at h₁ h₂
  linarith

end Geometry

section Volume

variable {d : ℕ}

local notation "Space" => EuclideanSpace ℝ (Fin d)

/-- Directed pairs with the first point in a designated part of the original ball. -/
def reflectedPairs (x : Space) (r : ℝ) (P : Set Space) : Set (Space × Space) :=
  {z | z.1 ∈ P ∧ z.2 ∈ Metric.closedBall (reflectedCenter x z.1) (reflectedDilation * r)}

theorem measurableSet_reflectedPairs (x : Space) (r : ℝ) {P : Set Space} (hP : MeasurableSet P) :
    MeasurableSet (reflectedPairs x r P) := by
  have hc : Continuous (fun z : Space × Space => dist z.2 (reflectedCenter x z.1)) := by
    unfold reflectedCenter
    fun_prop
  exact (hP.preimage measurable_fst).inter
    (isClosed_le hc (continuous_const (y := reflectedDilation * r))).measurableSet

/-- Each vertical section above `P` has the same volume, independently of the offset. -/
theorem volume_reflectedPairs [NeZero d] (x : Space) {r : ℝ} (hr : 0 ≤ r)
    {P : Set Space} (hP : MeasurableSet P) :
    (volume.prod volume) (reflectedPairs x r P) =
      volume P * (ENNReal.ofReal (reflectedDilation ^ d) * volume (Metric.closedBall x r)) := by
  rw [Measure.prod_apply (measurableSet_reflectedPairs x r hP)]
  have hs : ∀ p : Space, volume (Prod.mk p ⁻¹' reflectedPairs x r P) =
      P.indicator (fun _ => ENNReal.ofReal (reflectedDilation ^ d) *
        volume (Metric.closedBall x r)) p := by
    intro p
    by_cases hp : p ∈ P
    · have he : Prod.mk p ⁻¹' reflectedPairs x r P =
          Metric.closedBall (reflectedCenter x p) (reflectedDilation * r) := by
        ext q
        simp [reflectedPairs, hp]
      rw [he, indicator_of_mem hp, volume_closedBall_eq_pow_mul _
        (mul_nonneg reflectedDilation_pos.le hr), volume_closedBall_eq_pow_mul _ hr,
        mul_pow, ENNReal.ofReal_mul (pow_nonneg reflectedDilation_pos.le _), mul_assoc]
    · have he : Prod.mk p ⁻¹' reflectedPairs x r P = ∅ := by
        ext q
        simp [reflectedPairs, hp]
      rw [he, measure_empty, indicator_of_notMem hp]
  simp_rw [hs]
  rw [lintegral_indicator hP, setLIntegral_const, mul_comm]

end Volume

end TruthMines.Results.RadoBallCovering
