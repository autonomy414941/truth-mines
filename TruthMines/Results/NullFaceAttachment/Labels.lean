module

public import TruthMines.Results.NullFaceAttachment.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Continuous spatial labels and their position outside the overlap -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

def Zbar : Event → Event := extendFrom (side S.r) S.Z

lemma neBot (hb : b ∈ closedSide S.r) : (𝓝[side S.r] b).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (dense_side S.hr.1 hb)

lemma labels (hb : b ∈ closedSide S.r) :
    Tendsto S.Z (𝓝[side S.r] b) (𝓝 (S.Zbar b)) := by
  have := S.neBot hb
  have hc : Cauchy (𝓝[side S.r] b) := (cauchy_nhds.mono nhdsWithin_le_nhds)
  exact tendsto_extendFrom ⟨_, (hc.map_of_le S.uniform (le_principal_iff.mpr self_mem_nhdsWithin)).le_nhds_lim⟩

lemma labels_cont : ContinuousOn S.Zbar (closedSide S.r) :=
  continuousOn_extendFrom (dense_side S.hr.1) (fun _ hb => ⟨_,S.labels hb⟩)

lemma labels_eq (hb : b ∈ side S.r) : S.Zbar b = S.Z b :=
  extendFrom_eq (subset_closure hb) (S.uniform.continuousOn b hb)

lemma labels_time (hb : b ∈ closedSide S.r) : (S.Zbar b).1 = b.2.2 := by
  have := S.neBot hb
  have h : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (S.labels hb).fst_nhds
    (h.snd_nhds.snd_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hp => (S.t_eq hp).symm))

lemma labels_size (hb : b ∈ closedSide S.r) : ‖S.Zbar b‖ ≤ F.r := by
  have := S.neBot hb
  exact le_of_tendsto (S.labels hb).norm
    (eventually_mem_nhdsWithin.mono fun _ hp => (S.guarded hp).le)

lemma before (hb : b ∈ closedSide S.r) : F.b < b.2.2 := by
  rw [← S.labels_time hb]
  exact F.neg.trans_le (abs_le.mp ((abs_v _).trans (S.labels_size hb))).1

lemma labels_out (hb : b ∈ closedSide S.r) (hv : b.1 = 0) : S.Zbar b ∉ Y.target := by
  intro h
  have := S.neBot hb
  have hx := ((Y.symm.continuousAt h).tendsto.comp (S.labels hb)).fst_nhds
  have h' : Tendsto id (𝓝[side S.r] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he : (Y.symm (S.Zbar b)).1 = b.1 := by
    refine tendsto_nhds_unique hx (h'.fst_nhds.congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with p hp
    change p.1 = (Y.symm (Y (S.q p))).1
    rw [Y.left_inv (S.src hp),S.v_eq hp]
  exact (d.hit.source (Y.map_target h)).2.1.ne (he.trans hv)

lemma central :
    Tendsto (fun t => mixed Y (ray Y 0 t)) (𝓝[<] 0) (𝓝[side S.r] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨d.central_limit,?_⟩
  have hr := d.central_limit.norm.eventually_lt_const
    (show ‖(0:Event)‖ < S.r by simpa using S.hr.1)
  filter_upwards [hr,d.hit.exit.1] with t ht he
  exact ⟨ht.le,(d.hit.source (ray_src he)).2.1⟩

lemma zmem : (0:Event) ∈ closedSide S.r := ⟨by simpa using S.hr.1.le,le_rfl⟩

lemma labels_zero : S.Zbar 0 = 0 := by
  have ht : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto axis (𝓝[<] (0:ℝ)) (𝓝 0) := ht.prodMk_nhds tendsto_const_nhds
  refine tendsto_nhds_unique ((S.labels S.zmem).comp S.central) (hv.congr' ?_)
  filter_upwards [S.center,d.hit.exit.1] with t he ht
  change axis t = Y (S.q (mixed Y (ray Y 0 t)))
  rw [he,ray_image (show (t,(0:Space)) ∈ Y.target from ht)]
  rfl

end Sheet

end TruthMines.Results.NullFaceAttachment
