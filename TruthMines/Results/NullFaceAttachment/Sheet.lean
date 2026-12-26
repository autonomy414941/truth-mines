module

public import TruthMines.Results.NullFaceAttachment.Continue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A single sheet of the inverse on a uniform half-box -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

/-- A consistent inverse sheet over the mixed variables near v = 0.
The center condition singles it out at the actual crossing. -/
structure Sheet (F : Floor d) where
  r : ℝ
  hr : r ∈ Ioo (0:ℝ) (1/4)
  q : Event → Event
  cont : ContinuousOn q (side r)
  safe : MapsTo q (side r) F.safe
  inv : ∀ b ∈ side r, mixed Y (q b) = b
  center : ∀ᶠ t in 𝓝[<] (0:ℝ), q (mixed Y (ray Y 0 t)) = ray Y 0 t

lemma Start.has_sheet (S : Start F) : Nonempty (Sheet F) := by
  have hloc := d.mixed_local.mono (show F.room ⊆ Y.source from fun _ hp => hp.1)
  obtain ⟨q,hq,he⟩ := family F.room_open hloc (fun _ hb => S.continue_lift hb)
  have hq' (u : Event) (hu : u ∈ S.region) : q u ∈ F.safe ∧ mixed Y (q u) = u := by
    obtain ⟨w,hw,hw'⟩ := he _ hu
    rw [hw']
    exact ⟨S.safe_lift hw zero_le_one,
      (hw.eqn 1 (right_mem_Icc.mpr zero_le_one)).trans (path_end _ _)⟩
  have ha : q S.A = S.p := by
    obtain ⟨w,hw,hw'⟩ := he _ (S.central_mem S.at_start)
    have hh : EqOn w (fun _ => S.p) (Icc 0 1) := by
      refine same_lift F.room_open hloc isPreconnected_Icc hw.cont continuousOn_const
        hw.loc (fun _ _ => S.safe.1) ?_ (left_mem_Icc.mpr zero_le_one) hw.start
      exact fun t ht => (hw.eqn t ht).trans (path_const _ _)
    exact hw'.trans (hh (right_mem_Icc.mpr zero_le_one))
  have hc : ContinuousOn (ray Y 0) (Ico S.a 0) := fun _ ht =>
    (d.hit.ray_deriv (S.centered ht)).continuousAt.continuousWithinAt
  have hb : MapsTo (ray Y 0) (Ico S.a 0) Y.source := fun _ ht => ray_src (S.centered ht)
  have hv : ContinuousOn (mixed Y ∘ ray Y 0) (Ico S.a 0) :=
    d.mixed_local.continuousOn.comp hc hb
  have hp : MapsTo (mixed Y ∘ ray Y 0) (Ico S.a 0) S.region :=
    fun _ ht => S.central_mem ht
  have hu : EqOn (q ∘ mixed Y ∘ ray Y 0) (ray Y 0) (Ico S.a 0) :=
    same_lift Y.open_source d.mixed_local isPreconnected_Ico (hq.comp hv hp) hc
      (fun _ ht => (hq' _ (hp ht)).1.1.1) hb (fun _ ht => (hq' _ (hp ht)).2) S.at_start ha
  obtain ⟨r,hr,hsub⟩ := S.inside
  have hi : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ico S.a 0 :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨S.a,S.ha.2,subset_rfl⟩
  exact ⟨⟨r,hr,q,hq.mono hsub,fun _ ht => (hq' _ (hsub ht)).1,
    fun _ ht => (hq' _ (hsub ht)).2, hi.mono fun _ ht => hu ht⟩⟩

namespace Sheet

variable (S : Sheet F) {b : Event}

def Z (b : Event) : Event := Y (S.q b)
def u (b : Event) : ℝ := (S.q b).2.2

lemma src (hb : b ∈ side S.r) : S.q b ∈ Y.source := (S.safe hb).1.1
lemma opt (hb : b ∈ side S.r) : S.q b ∈ interiorBox := d.hit.source (S.src hb)
lemma size (hb : b ∈ side S.r) : ‖S.q b‖ < 1/2 := (S.safe hb).1.2.1
lemma guarded (hb : b ∈ side S.r) : ‖S.Z b‖ < F.r := (S.safe hb).1.2.2
lemma v_eq (hb : b ∈ side S.r) : (S.q b).1 = b.1 := by
  have h := congrArg Prod.fst (S.inv b hb); exact h
lemma x_eq (hb : b ∈ side S.r) : (S.q b).2.1 = b.2.1 := by
  have h := congrArg (fun p : Event => p.2.1) (S.inv b hb); exact h
lemma t_eq (hb : b ∈ side S.r) : (S.Z b).1 = b.2.2 :=
  congrArg (fun p : Event => p.2.2) (S.inv b hb)

lemma q_eq (hb : b ∈ side S.r) : S.q b = (b.1,b.2.1,S.u b) :=
  Prod.ext (S.v_eq hb) (Prod.ext (S.x_eq hb) rfl)

lemma Z_eq (hb : b ∈ side S.r) : S.Z b = (b.2.2,(S.Z b).2) :=
  Prod.ext (S.t_eq hb) rfl

lemma line_bottom (hb : b ∈ side S.r) : line Y (S.Z b).2 F.b b.2.2 := by
  have h := (S.safe hb).2
  exact (S.t_eq hb) ▸ (show line Y (S.Z b).2 F.b (S.Z b).1 from h)

lemma return_top (hb : b ∈ side S.r) : ray Y (S.Z b).2 b.2.2 = S.q b := by
  unfold ray
  rw [← S.Z_eq hb]
  exact Y.left_inv (S.src hb)

lemma bottom_lt (hb : b ∈ side S.r) : F.b < b.2.2 :=
  (F.b_lt (S.safe hb).1).trans_eq (S.t_eq hb)

lemma smooth {x : Event} (hx : ‖x‖ < S.r) (hv : x.1 < 0) : ContDiffAt ℝ ∞ S.q x := by
  have hs : side S.r ∈ 𝓝 x := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx),
      continuousAt_fst.eventually (gt_mem_nhds hv)] with z hz hv'
    exact ⟨hz.le,hv'⟩
  exact d.mixed_smooth (S.cont.continuousAt hs) (S.src ⟨hx.le,hv⟩) (mem_of_superset hs S.inv)

end Sheet

end TruthMines.Results.NullFaceAttachment
