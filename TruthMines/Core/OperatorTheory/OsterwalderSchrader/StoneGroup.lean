module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneCalculus
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending the regularized real-time phase to a global unitary group

An isometry on the dense resolvent image extends uniquely. No direct sum of cyclic
spaces, choice of eigenvectors, or spectral gap is required.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex continuous calculus applied to the regularized real-time phase. -/
def weighted (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1) (t : ℝ) : H →L[ℂ] H :=
  calculus R hR hn (phase t)

section
variable (R : H →L[ℂ] H) (hR : R.IsPositive) (hn : ‖R‖ ≤ 1)

theorem weighted_norm (t : ℝ) (x : H) : ‖weighted R hR hn t x‖ = ‖R x‖ := by
  let Φ := calculus R hR hn
  have e : star (weighted R hR hn t) * weighted R hR hn t = star R * R := by
    change star (Φ (phase t)) * Φ (phase t) = _
    rw [← map_star, ← map_mul, phase_square, map_mul]
    simp [Φ, hR.isSelfAdjoint.star_eq]
  rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right,
    ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_right]
  exact congrArg (fun A : H →L[ℂ] H => Real.sqrt (inner ℂ x (A x)).re) e

theorem weighted_commute (t : ℝ) : Commute (weighted R hR hn t) R := by
  change calculus R hR hn (phase t) * R = R * calculus R hR hn (phase t)
  conv_lhs => rhs; rw [← calculus_coord R hR hn]
  conv_rhs => lhs; rw [← calculus_coord R hR hn]
  rw [← map_mul, ← map_mul, mul_comm]

theorem weighted_add (t u : ℝ) :
    weighted R hR hn t * weighted R hR hn u = R * weighted R hR hn (t+u) := by
  unfold weighted
  rw [← map_mul, phase_add, map_mul, calculus_coord]

/-- At zero time the regularized phase is the resolvent, not the identity. -/
@[simp] theorem weighted_zero : weighted R hR hn 0 = R := by simp [weighted]

theorem continuous_weighted : Continuous (weighted R hR hn) :=
  (continuous_calculus R hR hn).comp phase.continuous

/-- The whole (not necessarily onto) extension is initially known to be an isometry. -/
def extended (hd : DenseRange R) (t : ℝ) : H →ₗᵢ[ℂ] H :=
  (weighted R hR hn t).toLinearMap.extendOfIsometry (e := R.toLinearMap) hd (weighted_norm R hR hn t)

@[simp] theorem extended_resolvent (hd : DenseRange R) (t : ℝ) (x : H) :
    extended R hR hn hd t (R x) = weighted R hR hn t x :=
  LinearMap.extendOfIsometry_eq _ hd _ x

theorem resolvent_extended (hd : DenseRange R) (t : ℝ) (x : H) :
    R (extended R hR hn hd t x) = weighted R hR hn t x := by
  refine hd.induction_on x (p := fun y => R (extended R hR hn hd t y) = weighted R hR hn t y)
    (isClosed_eq (R.continuous.comp (extended R hR hn hd t).continuous) (weighted R hR hn t).continuous) ?_
  intro a
  rw [extended_resolvent]
  exact (congrArg (fun A : H →L[ℂ] H => A a) (weighted_commute R hR hn t).eq).symm

theorem extended_zero (hd : DenseRange R) (hi : Function.Injective R) (x : H) :
    extended R hR hn hd 0 x = x := by
  apply hi
  rw [resolvent_extended, weighted_zero]

theorem extended_add (hd : DenseRange R) (hi : Function.Injective R) (t u : ℝ) (x : H) :
    extended R hR hn hd (t+u) x = extended R hR hn hd t (extended R hR hn hd u x) := by
  apply hi
  apply hi
  simp only [resolvent_extended]
  have comm := congrArg (fun A : H →L[ℂ] H => A (extended R hR hn hd u x)) (weighted_commute R hR hn t).eq
  have prod := congrArg (fun A : H →L[ℂ] H => A x) (weighted_add R hR hn t u)
  change weighted R hR hn t (R (extended R hR hn hd u x)) = R (weighted R hR hn t (extended R hR hn hd u x)) at comm
  rw [resolvent_extended] at comm
  exact prod.symm.trans comm

/-- Every orbit, not just a resolvent vector, is strongly continuous. -/
theorem continuous_extended (hd : DenseRange R) (x : H) :
    Continuous (fun t => extended R hR hn hd t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp hd x (ε / 3) (by positivity)
  have hc : Continuous (fun s => weighted R hR hn s a) :=
    (ContinuousLinearMap.apply ℂ H a).continuous.comp (continuous_weighted R hR hn)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) (ε / 3) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  let V := extended R hR hn hd
  change dist (V s x) (V t x) < ε
  have tri := dist_triangle4 (V s x) (V s (R a)) (V t (R a)) (V t x)
  rw [(V s).isometry.dist_eq, (V t).isometry.dist_eq, dist_comm (R a) x] at tri
  change dist (V s x) (V t x) ≤ _ + dist (extended R hR hn hd s (R a)) (extended R hR hn hd t (R a)) + _ at tri
  simp only [extended_resolvent] at tri
  have middle := h hs
  linarith

/-- The inverse of real-time t is real-time −t. -/
def unitaryEvolution (hd : DenseRange R) (hi : Function.Injective R) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective (extended R hR hn hd t) (by
    intro y
    refine ⟨extended R hR hn hd (-t) y, ?_⟩
    rw [← extended_add R hR hn hd hi, add_neg_cancel, extended_zero R hR hn hd hi])

end

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
