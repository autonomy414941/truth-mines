module

public import TruthMines.Results.StationaryPrehorizonClosure.Graph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Constancy of the gradient coefficient on a prehorizon

The parameter is frozen at the value determined by the normal derivative.
We only differentiate the last component of the first-order system.
The transverse coefficient c is nonzero, even on a degenerate leaf.
-/

def gravity (g : Sym2Field4) (p : Vec4) := -Xd g 3 p / c g p

variable {g : Sym2Field4} {U : Set Vec4} {p q : Vec4} {w : Plane} {f : Plane → ℝ}

theorem OnLeaf.action_pair {F : Vec4 → ℝ} (hl : OnLeaf g U q f w)
    (hF : DifferentiableAt ℝ F (liftPt q f w)) :
    act (reL g) F (liftPt q f w) = along ex (F ∘ liftPt q f) w +
        shift g (liftPt q f w) * along ey (F ∘ liftPt q f) w ∧
    act (imL g) F (liftPt q f w) =
        scale g (liftPt q f w) * along ey (F ∘ liftPt q f) w := by
  obtain ⟨hf, _, _, h1, h2⟩ := hl
  unfold act
  rw [Stationary.dot_reL, Stationary.dot_imL, chain_x hF hf, chain_y hF hf,
    sub_eq_zero.mp h1, sub_eq_zero.mp h2]
  exact ⟨rfl,rfl⟩

theorem gravity_mul (hr : Regular g U p) :
    gravity g p * c g p = -Xd g 3 p := div_mul_cancel₀ _ hr.trans.ne'

namespace Stationary
variable (h : Stationary g U)
include h

theorem smoothGravity (hr : Regular g U p) : ContDiffAt ℝ ∞ (gravity g) p :=
  (h.smoothPart hr.mem 3 0).neg.div (h.smoothα hr.mem 3) hr.trans.ne'

theorem zero_on_null (hr : Regular g U p)
    (hx : X g p = 0) (hu : u g 1 p = 0) (hv : u g 2 p = 0)
    (hc : curvature g p = 0) : state g (gravity g p) p = 0 := by
  have hP : P g (gravity g p) 2 p = 0 := by
    change Xd g 3 p + gravity g p * c g p = 0
    rw [gravity_mul hr, add_neg_cancel]
  have hs : twistScreen g p = 0 := by
    rw [h.curvature_eq hr, neg_eq_zero, div_eq_zero_iff] at hc
    exact hc.resolve_right hr.trans.ne'
  have hv' : tw g 3 p = 0 := by
    have hh := h.tw_vertical hr
    simp only [hs, hu, hv, hx, mul_zero, zero_mul, sub_zero, add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (h.density_pos hr.mem).ne'
  apply (pack_zero_iff _ _ _).mpr
  refine ⟨hx, ?_, ?_⟩
  · intro i
    have he := horizontal_P hr (gravity g p) i
    rw [hP, mul_zero, add_zero] at he
    rw [he]
    fin_cases i
    · exact hu
    · exact hv
    · exact he.symm.trans hP
  · intro i
    have he := h.tw_screen hr i.succ
    simp only [hx, hu, hv, horiz, hv', mul_zero, zero_mul, add_zero, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (h.density_pos hr.mem).ne'

theorem zero_on_leaf (hl : ∀ᶠ u in 𝓝 w, OnLeaf g U q f u) :
    state g (gravity g (liftPt q f w)) (liftPt q f w) = 0 := by
  obtain ⟨hf, hr, hx, h1, h2⟩ := hl.self_of_nhds
  have hX : ∀ᶠ y in 𝓝 w, (X g ∘ liftPt q f) y = 0 :=
    hl.mono fun _ hy => hy.2.2.1
  have hd : DifferentiableAt ℝ (X g) (liftPt q f w) :=
    (h.smoothα hr.mem 0).differentiableAt (by simp)
  have hh := along_zero hX ex
  have hh' := along_zero hX ey
  rw [chain_x hd hf, sub_eq_zero.mp h1] at hh
  rw [chain_y hd hf, sub_eq_zero.mp h2] at hh'
  refine h.zero_on_null hr hx hh hh' ?_
  have he := h.curl_defect hr hf
  have ha : ∀ᶠ y in 𝓝 w, defectX g q f y = 0 := hl.mono fun _ hy => hy.2.2.2.1
  have hb : ∀ᶠ y in 𝓝 w, defectY g q f y = 0 := hl.mono fun _ hy => hy.2.2.2.2
  simpa [diskCurl, along_zero ha, along_zero hb, h1, h2] using he.symm

theorem last_deriv (hl : ∀ᶠ y in 𝓝 w, OnLeaf g U q f y) :
    fderiv ℝ (P g (gravity g (liftPt q f w)) 2 ∘ liftPt q f) w = 0 := by
  let p := liftPt q f w
  let k := gravity g p
  have hs := hl.self_of_nhds
  have hr := hs.2.1
  have hp := hr.mem
  have hz := h.system_zero_of_zero hr (h.zero_on_leaf hl)
  have hd (i : Plane) : along i (W g 2 ∘ liftPt q f) w = 0 := by
    apply along_zero
    filter_upwards [hl.eventually_nhds] with y hy
    exact ((pack_zero_iff _ _ _).mp (h.zero_on_leaf hy)).2.2 2
  obtain ⟨hw,hw'⟩ := hs.action_pair ((h.smoothW hp 2).differentiableAt (by simp))
  obtain ⟨hp1,hp2⟩ := hs.action_pair ((h.smoothP hp k 2).differentiableAt (by simp))
  have ha := h.system_im hp k 2
  have hb := h.system_re hp k 2
  rw [hz, map_zero, hw, hp2, hd, hd, mul_zero, add_zero, zero_add] at ha
  have hy := (mul_eq_zero.mp ha.symm).resolve_left hr.scale_pos.ne'
  rw [hz, map_zero, hp1, hw', hy, hd, mul_zero, mul_zero, add_zero, sub_zero] at hb
  apply ContinuousLinearMap.ext
  intro v
  change along v (P g k 2 ∘ liftPt q f) w = 0
  rw [decomp, hy, ← hb, smul_zero, smul_zero, zero_add]


theorem zero_dgravity (hl : ∀ᶠ y in 𝓝 w, OnLeaf g U q f y) :
    DifferentiableAt ℝ (gravity g ∘ liftPt q f) w ∧
    fderiv ℝ (gravity g ∘ liftPt q f) w = 0 := by
  let k := gravity g (liftPt q f w)
  let a := gravity g ∘ liftPt q f
  let b := c g ∘ liftPt q f
  have hg := hl.self_of_nhds
  have hr := hg.2.1
  have hp := smooth_liftPt q hg.1
  have ha : DifferentiableAt ℝ a w :=
    ((h.smoothGravity hr).comp w hp).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b w :=
    ((h.smoothα hr.mem 3).comp w hp).differentiableAt (by simp)
  have he : P g k 2 ∘ liftPt q f =ᶠ[𝓝 w] fun y => (k - a y) * b y := by
    filter_upwards [hl] with y hy
    have hm : a y * b y = -Xd g 3 (liftPt q f y) := gravity_mul hy.2.1
    change Xd g 3 (liftPt q f y) + k * b y = _
    rw [sub_mul, hm]
    ring
  have hz : fderiv ℝ (P g k 2 ∘ liftPt q f) w = 0 := h.last_deriv hl
  have h0 : k - a w = 0 := sub_self _
  rw [he.fderiv_eq, fderiv_fun_mul (ha.const_sub k) hb, h0, zero_smul, zero_add,
    fderiv_const_sub, smul_eq_zero] at hz
  exact ⟨ha, neg_eq_zero.mp (hz.resolve_left hr.trans.ne')⟩

theorem const_on_leaf (hl : Leaf g U q f) :
    ∀ᶠ w in 𝓝 (0 : Plane), gravity g (liftPt q f w) = gravity g q := by
  have he := hl.2.eventually_nhds.mono fun _ hy => h.zero_dgravity hy
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp he
  have hd : DifferentiableOn ℝ (gravity g ∘ liftPt q f) (Metric.ball 0 r) :=
    fun _ hv => (hs hv).1.differentiableWithinAt
  have h0 : liftPt q f 0 = q := by simp [liftPt, hl.1, pt_zero]
  filter_upwards [Metric.ball_mem_nhds 0 hr] with w hw
  have hh := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (0 : Plane) r).isPreconnected hd
    (fun _ hy => (hs hy).2) hw (Metric.mem_ball_self hr)
  simpa only [Function.comp_apply, h0] using hh

theorem frozen_zero (hl : Leaf g U q f) :
    ∀ᶠ w in 𝓝 (0 : Plane), state g (gravity g q) (liftPt q f w) = 0 := by
  filter_upwards [hl.2.eventually_nhds, h.const_on_leaf hl] with w hw hconst
  rw [← hconst]
  exact h.zero_on_leaf hw

theorem seed {Z : Height} (hZ : IsLift (A g 1) (A g 2) p Z) (hr : Regular g U p) :
    ∀ᶠ q in 𝓝 p, PrehorizonAt g U q →
      (∀ᶠ w in 𝓝 (0 : Plane), state g (gravity g q) (diskPoint Z (q,w)) = 0 ∧
        defectX g q (heightAt Z q) w = 0 ∧ defectY g q (heightAt Z q) w = 0) := by
  filter_upwards [hZ.agrees, h.regular_nhds hr] with q hq hq'
  intro hp
  obtain ⟨f, hf⟩ := h.leaf_of_prehorizon hq' hp
  have he := hq f hf.horizontal
  filter_upwards [he.eventuallyEq_nhds, h.frozen_zero hf, hf.2] with w hw hz hl
  have hp' : liftPt q (heightAt Z q) w = liftPt q f w := by unfold liftPt; rw [hw.eq_of_nhds]
  change state _ _ (liftPt q (heightAt Z q) w) = 0 ∧ _
  unfold defectX defectY
  rw [hp', along_eq hw, along_eq hw]
  exact ⟨hz, hl.2.2.2⟩

end Stationary

end TruthMines.Results.StationaryPrehorizonClosure
