module

public import TruthMines.Results.WeakNullPatchEnergy.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Basic optical identities and rectangular neighborhoods -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {Y : Chart} {p : Event} {C H K r : ℝ}

@[simp] lemma norm_ex : ‖ex‖ = 1 := by simp [ex, Prod.norm_def]
@[simp] lemma norm_ey : ‖ey‖ = 1 := by simp [ey, Prod.norm_def]
@[simp] lemma norm_U : ‖U‖ = 1 := by simp [U, Prod.norm_def]
@[simp] lemma norm_ang (x : Plane) : ‖ang x‖ = ‖x‖ := by
  simp [ang, Prod.norm_def, le_max_iff]
lemma axis_unit {e : Plane} (he : e ∈ ({ex, ey} : Set Plane)) : ‖e‖ = 1 := by
  rcases Set.mem_insert_iff.mp he with h | h
  · exact h.symm ▸ norm_ex
  · exact (Set.mem_singleton_iff.mp h).symm ▸ norm_ey

lemma abs_v (Z : Event) : |Z.1| ≤ ‖Z‖ := norm_fst_le Z
lemma abs_u (Z : Event) : |Z.2.2| ≤ ‖Z‖ := (norm_snd_le Z.2).trans (norm_snd_le Z)
lemma norm_x (Z : Event) : ‖Z.2.1‖ ≤ ‖Z‖ := (norm_fst_le _).trans (norm_snd_le _)

lemma disc_compact (d : ℝ) : IsCompact (disc d) := isCompact_closedBall _ _
lemma seg_compact (d : ℝ) : IsCompact (seg d) := isCompact_Icc
lemma capped_compact : IsCompact capped :=
  isCompact_Icc.prod ((disc_compact _).prod (seg_compact _))

lemma seg_iff {u : ℝ} : u ∈ seg r ↔ |u| ≤ r := abs_le.symm
lemma disc_iff {x : Plane} : x ∈ disc r ↔ ‖x‖ ≤ r := by
  simp [disc]
lemma seg_mono {s : ℝ} (h : r ≤ s) : seg r ⊆ seg s :=
  Icc_subset_Icc (neg_le_neg h) h
lemma disc_mono {s : ℝ} (h : r ≤ s) : disc r ⊆ disc s := closedBall_subset_closedBall h

def box (d : ℝ) : Set Event := Ico (-d) 0 ×ˢ disc d ×ˢ seg d
lemma box_mono {s : ℝ} (h : r ≤ s) : box r ⊆ box s :=
  Set.prod_mono (Ico_subset_Ico (neg_le_neg h) le_rfl)
    (Set.prod_mono (disc_mono h) (seg_mono h))

lemma slab_capped : slab ⊆ capped := Set.prod_mono Ico_subset_Icc_self Subset.rfl
lemma box_slab (hr : r ≤ 1) : box r ⊆ slab := box_mono hr
lemma measurableSet_box (d : ℝ) : MeasurableSet (box d) :=
  measurableSet_Ico.prod ((disc_compact _).measurableSet.prod (seg_compact _).measurableSet)
lemma measurableSet_slab : MeasurableSet slab := measurableSet_box 1
lemma slab_finite : volume slab < ⊤ :=
  (measure_mono slab_capped).trans_lt capped_compact.measure_lt_top

lemma Optical.BoundedAt.apos (hg : g.BoundedAt C H p) (hc : 1 ≤ C) : 0 < g.a p :=
  (one_div_pos.mpr (zero_lt_one.trans_le hc)).trans_le hg.lower
lemma Optical.BoundedAt.one_le_ca (hg : g.BoundedAt C H p) (hc : 1 ≤ C) : 1 ≤ C * g.a p := by
  rw [mul_comm]
  exact (div_le_iff₀ (zero_lt_one.trans_le hc)).mp hg.lower

@[simp] lemma metric_U (g : Optical) (p Z : Event) :
    g.metric p Z U = -2 * g.a p * Z.1 := by
  simp [metric, screen, U]

@[simp] lemma metric_L (g : Optical) (p Z : Event) :
    g.metric p Z (g.L p) = -2 * g.a p * Z.2.2 := by
  simp [metric, L, screen]

@[simp] lemma metric_UU (g : Optical) (p : Event) : g.metric p U U = 0 := by
  simp [U, metric, screen]

@[simp] lemma metric_LL (g : Optical) (p : Event) :
    g.metric p (g.L p) (g.L p) = 0 := by simp [L, metric, screen]

lemma split_event (g : Optical) (p Z : Event) :
    Z = Z.2.2 • U + Z.1 • g.L p + ang (g.screen p Z) := by
  ext <;> simp [U, L, ang, screen]

lemma Optical.RegularAt.q_smooth (h : g.RegularAt p) (i j : Plane) :
    ContDiffAt ℝ ∞ (fun z => g.Q z i j) p := by
  exact ((h.christ.clm_apply contDiffAt_const).clm_apply contDiffAt_const).snd.snd

lemma Optical.RegularAt.size_cont (h : g.RegularAt p) : ContinuousAt g.size p :=
  (((h.q_smooth ex ex).continuousAt.abs.add (h.q_smooth ex ey).continuousAt.abs).add
    (h.q_smooth ey ey).continuousAt.abs)

lemma size_nonneg (g : Optical) (p : Event) : 0 ≤ g.size p := by
  unfold size
  positivity

lemma Optical.RegularAt.q_symm (h : g.RegularAt p) (i j : Plane) :
    g.Q p i j = g.Q p j i := by
  simp only [Q, h.torsion (ang i) (ang j)]

lemma Chart.Attached.J_smooth (h : Attached Y) (hp : p ∈ slab) :
    ContDiffAt ℝ ∞ (J Y) p :=
  (h.smooth _ hp).fderiv_right (by simp)
lemma Chart.Attached.time_smooth (h : Attached Y) (hp : p ∈ slab) :
    ContDiffAt ℝ ∞ (time Y) p := (h.smooth _ hp).fst
lemma Chart.Attached.vertical_smooth (h : Attached Y) (hp : p ∈ slab) :
    ContDiffAt ℝ ∞ (vertical Y) p :=
  (((h.inverse _ hp).fderiv_right (m := ∞) (by simp)).comp p (h.smooth _ hp)).clm_apply
    contDiffAt_const

lemma Chart.Attached.time_deriv (h : Attached Y) (hp : p ∈ slab) (Z : Event) :
    fderiv ℝ (time Y) p Z = dt Y p Z := by
  have he := ((h.smooth _ hp).differentiableAt (by simp)).hasFDerivAt.fst
  exact DFunLike.congr_fun he.fderiv Z

lemma Chart.Attached.vertical_id (h : Attached Y) (hp : p ∈ slab) :
    J Y p (vertical Y p) = (1, 0, 0) := by
  have h0 : (Y ∘ Y.symm) =ᶠ[𝓝 (Y p)] id :=
    Y.eventually_right_inverse (Y.map_source (h.source hp))
  have h1 := h0.fderiv_eq (𝕜 := ℝ)
  have hy : DifferentiableAt ℝ Y (Y.symm (Y p)) := by
    rw [Y.left_inv (h.source hp)]
    exact (h.smooth _ hp).differentiableAt (by simp)
  rw [fderiv_comp _ hy ((h.inverse _ hp).differentiableAt (by simp)), fderiv_id,
    Y.left_inv (h.source hp)] at h1
  exact DFunLike.congr_fun h1 (1, 0, 0)
end TruthMines.Results.WeakNullPatchEnergy

