module

public import TruthMines.Results.NullFaceAttachment.OpticalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Jacobian and null observer control throughout the chart overlap -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical
attribute [local instance] Chart.formSpace Chart.formGroup

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p : Event}
include d

lemma det_control :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ p ∈ Y.source, 1/L ≤ |(J Y p).det| ∧ |(J Y p).det| ≤ L := by
  let c := d.C
  let a := 3 * (4*c+c*(1+c)^2)
  let K := max (max (3*c) a) (c+c*c)
  have hc : 0 < c := d.pos
  have h1 : 3*c ≤ K := le_max_of_le_left (le_max_left _ _)
  have h2 : a ≤ K := le_max_of_le_left (le_max_right _ _)
  have h3 : c+c*c ≤ K := le_max_right _ _
  have h4 : c ≤ K := (le_add_of_nonneg_right (by positivity)).trans h3
  obtain ⟨L,hL,hh⟩ := jacobian_bound K
  refine ⟨L,hL,fun p hp => hh (m (Y p)) (J Y p) ?_ ?_⟩
  · exact ⟨(d.tgt.major d.pos (d.guard hp)).trans h1,fun V =>
      (d.tgt.lower d.pos (d.guard hp) V).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))⟩
  · let B := pull (m (Y p)) (J Y p)
    have he (X W : Event) : B X W = g.metric p X W := (d.hit.isometry p hp X W).symm
    have hu (X W : Event) : B X W = B W X := d.tgt.symm _ _ _
    have hi := d.hit.source hp
    have hj : ‖B‖ ≤ a := from_diagonal (by positivity) hu
      (fun X => by rw [he];exact d.opt.diag d.pos hi X)
    exact ⟨hj.trans h2,fun V => (d.opt.inverse d.one hi he V).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩

lemma reflected (hp : p ∈ Y.source) (Z : Event) (h : g.metric p Z Z = 0) :
    ‖J Y p Z‖^2 ≤ -2*d.C*dt Y p Z*g.metric p (vertical Y p) Z := by
  have ht := d.tgt.reflect (d.guard hp) (J Y p Z)
  rw [reflect_eq,map_sub,map_smul,smul_eq_mul,
    d.tgt.symm _ _ (axis 1),← d.J_vertical hp,← d.hit.isometry _ hp,
    ← d.hit.isometry _ hp,h] at ht
  unfold dt
  linarith only [ht]

lemma observer (hp : p ∈ Y.source) (Z : Event) (h : g.metric p Z Z = 0) :
    ‖J Y p Z‖ ≤ 2*d.C * |g.metric p (vertical Y p) Z| := by
  have hc := d.pos
  let T := g.metric p (vertical Y p) Z
  have hb := (d.reflected hp Z h).trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_two,abs_of_pos hc] at hb
  rcases (norm_nonneg (J Y p Z)).eq_or_lt with he|he
  · rw [← he];positivity
  have ht : |dt Y p Z| ≤ ‖J Y p Z‖ := abs_v _
  apply le_of_mul_le_mul_right _ he
  linarith only [hb,mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 2*d.C * |g.metric p (vertical Y p) Z| by positivity)]

lemma timeL (hp : p ∈ Y.source) : 0 < dt Y p (g.L p) := by
  have ht := d.reflected hp (g.L p) (metric_LL _ _)
  rw [metric_L] at ht
  have hu := d.upos hp
  have hc := d.pos
  have ha := d.apos (d.hit.source hp)
  have hn : J Y p (g.L p) ≠ 0 := by
    intro hz
    have h := d.hit.isometry _ hp (vertical Y p) (g.L p)
    rw [metric_L,hz,map_zero] at h
    exact (mul_neg_of_neg_of_pos (by linarith) hu).ne h
  by_contra! hh
  have ha' : -2*g.a p*(vertical Y p).2.2 < 0 := mul_neg_of_neg_of_pos (by linarith) hu
  exact (sq_pos_of_pos (norm_pos_iff.mpr hn)).not_ge
    (ht.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) hh) ha'.le))

end Crossing

end TruthMines.Results.NullFaceAttachment
