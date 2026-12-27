module

public import TruthMines.Results.VacuumHarmonicContinuation.MiddleCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fourth jet on every slice in terms of the fifth -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s r B T' A k C : ℝ}
  {x y : Vec3} {f : ℝ → ℝ}

theorem cut_cauchy {F G : V → ℝ} (hf : onBall t F) (hg : onBall t G) :
    cut t (fun p => F p * G p) ≤ Real.sqrt (cut t (fun p => F p^2)) *
      Real.sqrt (cut t (fun p => G p^2)) := by
  have he := (body (2*t)).cauchy (f := fun x => F (point t x)) (g := fun x => G (point t x))
    (by change ContinuousOn _ (ballAt (2*t)); rw [ball_width]; exact hf)
    (by change ContinuousOn _ (ballAt (2*t)); rw [ball_width]; exact hg)
  simp only [CompactIntegral.ltwo,body_eq,ball_width] at he
  exact he

theorem prefix_time (ha : Capacity g R T' A) (ht : t ∈ Icc (-R) T') :
    t ∈ times R := ⟨ht.1,ht.2.trans_lt ha.term.2⟩

theorem prefix_point (ha : Capacity g R T' A) (ht : t ∈ Icc (-R) T') (hx : x ∈ ball t) :
    point t x ∈ strip R T' := ⟨point_outer (prefix_time ha ht) hx,ht.2⟩

theorem Bounds.middle_pair (h : Bounds g R C) (b : Patch g U R Λ) (ht : t ∈ times R) :
    cut t (middlePair g) ≤ C * Real.sqrt (spent g 5 6 t) := by
  have hi := cut_cauchy (b.on_ball ht (mag_cont b.geo 3))
    (((depth_ball ht).pow 3).mul (b.on_ball ht (mag_cont b.geo 5)))
  have he : (fun p => (depth p^3 * mag g 5 p)^2) =
      (fun p => depth p^6 * mag g 5 p^2) := by funext p; ring
  rw [he] at hi
  refine hi.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
    ⟨h.pos.le,(h.next _ ht).trans ?_⟩) (Real.sqrt_nonneg _))
  exact le_self_pow₀ h.big (by decide)

theorem Bounds.middle_energy (h : Bounds g R C) (b : Patch g U R Λ)
    (ha : Capacity g R T' A) (ht : t ∈ Icc (-R) T') :
    spent g 4 3 t ≤ Λ^6 * (middleK Λ C * (A^2*C) +
      middleL Λ * (C * Real.sqrt (spent g 5 6 t))) := by
  have hv := prefix_time ha ht
  have h₃ := b.on_ball hv (mag_cont b.geo 3)
  have h₄ := b.on_ball hv (mag_cont b.geo 4)
  have hd := (depth_ball hv).pow 3
  have hm : onBall t (middlePair g) := h₃.mul (hd.mul (b.on_ball hv (mag_cont b.geo 5)))
  have hu := h.middle_pair b hv
  have hn := (b.middle_cancel hv).cmul (Λ^3*(4*energyK Λ^2))
  have hf := (((h₃.pow 2).cmul (A^2)).cmul (middleK Λ C))
  have hg := hm.cmul (middleL Λ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.next _ hv)
      (sq_nonneg A)) (middleK_nn h.pos)) (mul_le_mul_of_nonneg_left hu (middleL_nn b.pos)))
    (by positivity))
  unfold squareCost
  rw [← cut_mul,← cut_mul,← cut_mul (f := middlePair g),← cut_add hf hg,← cut_mul]
  refine hn.drop (hd.mul (h₄.pow 2)) ((hf.add hg).cmul _) ?_
  intro x hx
  have hp := prefix_point ha ht (Metric.ball_subset_closedBall hx)
  exact b.middle_point hp.1 (h.weighted ha hp (depth_pos hv.2 hx))

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
