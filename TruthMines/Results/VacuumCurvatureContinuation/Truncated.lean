module

public import TruthMines.Results.VacuumCurvatureContinuation.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The truncated radial family remains strictly inside the old cone -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {R Λ M r t b : ℝ} {v : Space} {f : Family g E}

theorem start_inside (hf : box R (b/2) ⊆ f.D) (hb : b ∈ Ioo (-R) 0) :
    center b ∈ pass f (core R (b/2)) := by
  have hc : center b ∈ deeper R (b/2) := by
    rw [center_eq]
    refine ⟨hb.1,?_,?_⟩ <;> simp <;> linarith [hb.2]
  have he : orig (center b) = center b := by simp [orig_event,center_eq]
  have hh : (initial (center b),shot (center b)) ∈ core R (b/2) := by
    rw [initial,he,shot_center]
    exact ⟨⟨hc,Metric.mem_ball_self zero_lt_one⟩,Metric.mem_ball_self zero_lt_one⟩
  intro s _
  rw [Family.stationary (hf (core_box R (by linarith [hb.2] : b/2 < 0) hh)) (shot_center b)]
  exact hh

theorem push_inside (a : Small R Λ M r) (c : Control g E R Λ M) (l : Facing g E R Λ)
    (hb : b < 0) (hv : ‖v‖ ≤ 1+r) (hf : box R (b/2) ⊆ f.D)
    (ht : t ∈ Ico (-r) b)
    (hh : ∀ x ∈ Icc t b, launch g E b v x ∈ pass f (box R (b/2))) :
    launch g E b v t ∈ pass f (core R (b/2)) := by
  have hu := a.bound c ht.1 ht.2.le hb hv
  have h := pass_holds hf (hh t (left_mem_Icc.mpr ht.2.le))
  intro s hs
  have hd := h.drift_pos c hs
  rw [launch_origin,center_eq] at hd
  have hm := c.positive
  have he := (time_le _).trans (hd.trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  change |f.arc s b v t 0 - t| ≤ 2*M*(6*M*r) at he
  have h0 : -R < f.arc s b v t 0 := by linarith [a.stay,ht.1,(abs_le.mp he).1]
  have hh₁ : f.arc s b v t ∈ deeper R (b/2) :=
    barrier ht.2 h0 (fun x hx => (hh x hx s hs).1.1)
      (f.arc_rate c (a.span ht.1 ht.2.le hb) ht.2.le hb.le s v)
      (velocity_inward a c l ht.1 ht.2.le hb hv hs h)
  refine ⟨⟨hh₁,?_⟩,?_⟩
  · rw [Metric.mem_ball,dist_eq_norm]
    exact ((h.drift_matrix c hs).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))).trans_lt a.frame
  rw [Metric.mem_ball,dist_zero_right]
  exact hu.trans_lt a.size_lt

structure Safe (f : Family g E) (R : ℝ) (u : V) : Prop extends Holds f R u where
  interior_pos : ∀ s ∈ Icc (0:ℝ) 1, f.pos (s,u) ∈ interior (cone R)

theorem truncated (a : Small R Λ M r) (c : Control g E R Λ M) (l : Facing g E R Λ)
    (ht : -r ≤ t) (htb : t ≤ b) (hb : b < 0) (hv : ‖v‖ ≤ 1+r) :
    ∃ f : Family g E, Safe f R (launch g E b v t) := by
  have hb' : b/2 < 0 := by linarith
  obtain ⟨f,hf⟩ := family c.data hb'
  have hsub : pass f (core R (b/2)) ⊆ pass f (box R (b/2)) :=
    fun _ h s hs => core_box R hb' (h s hs)
  have hh := backwards (a := -r) (b := b) (y := launch g E b v)
    (pass_open f (core_open R _)) (pass_closed f (box_closed R hb')) hsub
    (fun _ h => (launch_rate c (a.span h.1 h.2 hb) h.2 hb.le v).continuousAt)
    (by rw [launch_last]; exact start_inside hf (a.span (ht.trans htb) le_rfl hb))
    (fun _ hx => push_inside a c l hb hv hf hx) t ⟨ht,htb⟩
  exact ⟨f,pass_holds hf (hsub hh),fun s hs => deeper_interior R hb' (hh s hs).1.1⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
