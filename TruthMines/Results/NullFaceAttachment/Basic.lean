module

public import TruthMines.Results.NullFaceAttachment.Statement.Geometry
public import TruthMines.Results.WeakNullPatchEnergy.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The mixed projection and its differential -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical

def mixed (Y : Chart) (p : Event) : Event := (p.1, p.2.1, time Y p)

lemma norm_iff (p : Event) {r : ℝ} :
    ‖p‖ ≤ r ↔ |p.1| ≤ r ∧ ‖p.2.1‖ ≤ r ∧ |p.2.2| ≤ r := by
  simp only [Prod.norm_def p, Prod.norm_def p.2, max_le_iff, Real.norm_eq_abs]

lemma norm_lt (p : Event) {r : ℝ} :
    ‖p‖ < r ↔ |p.1| < r ∧ ‖p.2.1‖ < r ∧ |p.2.2| < r := by
  simp only [Prod.norm_def p, Prod.norm_def p.2, max_lt_iff, Real.norm_eq_abs]

lemma interior_iff (p : Event) : p ∈ interiorBox ↔ ‖p‖ < 1 ∧ p.1 < 0 := by
  simp only [interiorBox, mem_ofPred, norm_lt, abs_lt]
  grind

lemma interior_open : IsOpen interiorBox := by
  rw [show interiorBox = ball 0 1 ∩ {p : Event | p.1 < 0} by
      ext p; simp [interior_iff]]
  exact isOpen_ball.inter (isOpen_lt continuous_fst continuous_const)

lemma side_interior {r : ℝ} (hr : r < 1) : side r ⊆ interiorBox :=
  fun p hp => (interior_iff p).mpr ⟨hp.1.trans_lt hr, hp.2⟩

lemma mem_closedSide {r : ℝ} {p : Event} (h : p ∈ side r) : p ∈ closedSide r :=
  ⟨h.1,h.2.le⟩

lemma closed_compact (r : ℝ) : IsCompact (closedSide r) := by
  rw [show closedSide r = closedBall 0 r ∩ {p : Event | p.1 ≤ 0} by
      ext p; simp [closedSide]]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_fst continuous_const)

@[simp] lemma axis_norm (t : ℝ) : ‖axis t‖ = |t| := by
  simp [axis, Prod.norm_def]

lemma coord_u {p : Event} (hp : p ∈ interiorBox) : |p.2.2| < 1 := hp.2.2.2

/-- Data in the two charts. -/
structure Crossing (g : Optical) (Y : Chart) (m : Event → Form) where
  C : ℝ
  one : 1 ≤ C
  opt : OpticalBounds g C
  osc : longitudinal g
  tgt : Target m C
  hit : Overlap g Y m
  future : ∀ p ∈ Y.source, 0 < Chart.dt Y p U

namespace Overlap

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Overlap g Y m)
  {p y : Event}
include d

lemma J_inverse (hy : y ∈ Y.target) (Z : Event) :
    J Y (Y.symm y) (J Y.symm y Z) = Z := by
  have h := ((d.smooth _ (Y.map_target hy)).differentiableAt (by simp)).hasFDerivAt.comp y
    ((d.inverse _ hy).differentiableAt (by simp)).hasFDerivAt
  have he : (Y ∘ Y.symm) =ᶠ[𝓝 y] id := Y.eventually_right_inverse hy
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_id y).congr_of_eventuallyEq he)) Z

lemma J_vertical (hp : p ∈ Y.source) : J Y p (vertical Y p) = axis 1 := by
  have h := d.J_inverse (Y.map_source hp) (axis 1)
  rw [Y.left_inv hp] at h
  exact h

end Overlap

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m)
  {p y : Event}
include d

lemma pos : 0 < d.C := zero_lt_one.trans_le d.one
lemma apos (hp : p ∈ interiorBox) : 0 < g.a p :=
  (one_div_pos.mpr d.pos).trans_le (d.opt.lapse _ hp).1

lemma guard (hp : p ∈ Y.source) : Y p ∈ ball (0 : Event) 1 :=
  d.hit.target (Y.map_source hp)

lemma smooth (hp : p ∈ Y.source) : ContDiffAt ℝ ∞ Y p := d.hit.smooth p hp

lemma mixed_diff (hp : p ∈ Y.source) : ContDiffAt ℝ ∞ (mixed Y) p :=
  contDiffAt_fst.prodMk ((contDiffAt_snd.fst).prodMk (d.smooth hp).fst)

lemma mixed_deriv (hp : p ∈ Y.source) (Z : Event) :
    fderiv ℝ (mixed Y) p Z = (Z.1, Z.2.1, dt Y p Z) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (x := p))
  have hy := ((d.smooth hp).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun ((h.fst.prodMk (h.snd.fst.prodMk hy.fst)).fderiv) Z

lemma mixed_inj (hp : p ∈ Y.source) : Injective (fderiv ℝ (mixed Y) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro Z hz
  rw [d.mixed_deriv hp] at hz
  have hv : Z.1 = 0 := congrArg Prod.fst hz
  have hx : Z.2.1 = 0 := congrArg (fun t : Event => t.2.1) hz
  have ht : dt Y p Z = 0 := congrArg (fun t : Event => t.2.2) hz
  have he : Z = Z.2.2 • U := by ext <;> simp [U,hv,hx]
  have ha : Z.2.2 * dt Y p U = 0 := by
    change (Z.2.2 • J Y p U).1 = 0
    rw [← map_smul, ← he]; exact ht
  exact he.trans (by rw [(mul_eq_zero.mp ha).resolve_right (d.future _ hp).ne', zero_smul])

end Crossing

end TruthMines.Results.NullFaceAttachment
