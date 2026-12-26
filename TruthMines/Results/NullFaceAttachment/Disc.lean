module

public import TruthMines.Results.NullFaceAttachment.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A fixed earlier disc and compact control on straight segments -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form}

/-- One earlier disc. Its negative v margin is only used after the
straight lifts have been constructed. -/
structure Floor (d : Crossing g Y m) where
  b : ℝ
  r : ℝ
  v₀ : ℝ
  vr : v₀ < 0
  bnd : -1 < b
  neg : b < -r
  pos : 0 < r
  disc : ∀ z : Space, ‖z‖ < r → (b,z) ∈ Y.target ∧ ‖ray Y z b‖ < 1/8 ∧
    (ray Y z b).1 < v₀ ∧ -3*d.K * (ray Y z b).1 < 1/16
  center : ∀ t ∈ Ico b 0, axis t ∈ Y.target

lemma Crossing.has_floor (d : Crossing g Y m) : Nonempty (Floor d) := by
  have h := d.hit.exit.2
  have h1 := h.norm.eventually_lt_const (show ‖(0:Event)‖ < 1/8 by norm_num)
  have h2 := (h.fst_nhds.const_mul (-3*d.K)).eventually_lt_const
    (show -3*d.K * (0 : Event).1 < 1/16 by norm_num)
  have h3 : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨b,hb,ha⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (((d.hit.exit.1.and h1).and h2).and (h3.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)))
  have ht := ha (left_mem_Ico.mpr hb)
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,hb'⟩ := ht
  obtain ⟨v,hv,hv'⟩ := exists_between (d.hit.source (ray_src hy)).2.1
  have hz : Tendsto (fun z : Space => (b,z)) (𝓝 0) (𝓝 (axis b)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hz' := (Y.symm.continuousAt hy).tendsto.comp hz
  have hl := (hz.eventually (Y.open_target.eventually_mem hy)).and
    ((hz'.norm.eventually_lt_const hn).and
    ((hz'.fst_nhds.eventually_lt_const hv).and ((hz'.fst_nhds.const_mul _).eventually_lt_const hm)))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hl
  change b < 0 at hb
  let r := min δ (-b/2)
  have hr : 0 < r := lt_min hδ (by linarith)
  refine ⟨⟨b,r,v,hv',hb',by linarith [show r ≤ -b/2 from min_le_right _ _],hr,?_,
    fun t htb => (ha htb).1.1.1⟩⟩
  intro z h
  exact hδ' (mem_ball_zero_iff.mpr (h.trans_le (min_le_left _ _)))

namespace Floor

variable {d : Crossing g Y m} (F : Floor d)

lemma r_small : F.r < 1 := by linarith [F.neg,F.bnd]
lemma b_neg : F.b < 0 := by linarith [F.neg,F.pos]

def room : Set Event := {p ∈ Y.source | ‖p‖ < 1/2 ∧ ‖Y p‖ < F.r}

def safe : Set Event := {p ∈ F.room | line Y (Y p).2 F.b (Y p).1}

variable {p : Event}

lemma b_lt (h : p ∈ F.room) : F.b < (Y p).1 :=
  F.neg.trans (abs_lt.mp ((abs_v (Y p)).trans_lt h.2.2)).1

lemma z_lt (h : p ∈ F.room) : ‖(Y p).2‖ < F.r :=
  (norm_snd_le (Y p)).trans_lt h.2.2

lemma straight (h : p ∈ F.room) {t : ℝ} (ht : t ∈ Icc F.b (Y p).1) :
    (t, (Y p).2) ∈ ball (0 : Event) 1 := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  exact ⟨abs_lt.mpr ⟨F.bnd.trans_le ht.1, ht.2.trans_lt ((abs_lt.mp
    ((abs_v (Y p)).trans_lt h.2.2)).2.trans F.r_small)⟩, (F.z_lt h).trans F.r_small⟩

lemma room_open : IsOpen F.room := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  filter_upwards [Y.open_source.mem_nhds hp.1, continuousAt_id.norm.eventually
    (gt_mem_nhds hp.2.1), (Y.continuousAt hp.1).norm.eventually (gt_mem_nhds hp.2.2)]
  exact fun _ hx h1 h2 => ⟨hx,h1,h2⟩

lemma safe_open : IsOpen F.safe := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h := hp.2.near (F.b_lt hp.1).le
  filter_upwards [F.room_open.mem_nhds hp.1,(Y.continuousAt hp.1.1).eventually h]
  exact fun _ hq h' => ⟨hq,h'⟩

lemma ends (h : p ∈ F.safe) : ray Y (Y p).2 (Y p).1 = p := Y.left_inv h.1.1

lemma guard_segment (h : p ∈ F.safe) {t : ℝ} (ht : t ∈ Icc F.b (Y p).1) :
    ‖ray Y (Y p).2 t‖ ≤ 1/2 ∧ (ray Y (Y p).2 t).1 ≤ p.1 ∧
    -(1/8) < (ray Y (Y p).2 t).2.2 := by
  let z := (Y p).2
  obtain ⟨_,hn,_,hs⟩ := F.disc z (F.z_lt h.1)
  have hv := d.rates (h.2.mono le_rfl ht.2) ht.1
  have hu := d.rates (h.2.mono ht.1 le_rfl) ht.2
  rw [F.ends h] at hu
  have hx := (d.rates_short (h.2.mono le_rfl ht.2) ht.1).2
  have htop := (d.hit.source (h.2.src ht)).2.1
  have hb := mul_neg_of_pos_of_neg (show 0 < 3*d.K by linarith [d.K_pos]) htop
  have ha : ‖(ray Y z t).2.1 - (ray Y z F.b).2.1‖ < 1/4 := by
    nlinarith only [hs,hx,hb]
  have ord := norm_lt _ |>.mp hn
  have hl : -(1/8) < (ray Y z t).2.2 := (abs_lt.mp ord.2.2).1.trans_le hv.u
  refine ⟨(norm_iff _).mpr ⟨abs_le.mpr ⟨?_,?_⟩,?_,abs_le.mpr ⟨?_,?_⟩⟩,hu.v,hl⟩
  · linarith only [hv.v, (abs_lt.mp ord.1).1]
  · linarith only [htop]
  · linarith only [ha,ord.2.1,norm_le_norm_sub_add (ray Y z t).2.1 (ray Y z F.b).2.1]
  · linarith only [hl]
  · exact hu.u.trans ((abs_le.mp ((abs_u p).trans h.1.2.1.le)).2)

lemma lower (h : p ∈ F.safe) : -(1/8) < p.2.2 := by
  have hl := (F.guard_segment h (right_mem_Icc.mpr (F.b_lt h.1).le)).2.2
  rwa [F.ends h] at hl

end Floor

end TruthMines.Results.NullFaceAttachment
