module

public import TruthMines.Results.NullFaceAttachment.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # No lift can escape through a lateral face -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

namespace Start

variable (S : Start F) {b : Event} {t : ℝ} {q : ℝ → Event}

lemma safe_lift (h : Lift (mixed Y) F.room S.p (path S.A b) t q)
    (ht : 0 ≤ t) : q t ∈ F.safe := by
  have h0 : (q '' Icc 0 t ∩ F.safe).Nonempty :=
    ⟨S.p,⟨0,left_mem_Icc.mpr ht,h.start⟩,S.safe⟩
  exact F.stays (isPreconnected_Icc.image _ h.cont) h.loc.image_subset h0
    (mem_image_of_mem _ (right_mem_Icc.mpr ht))

lemma upper {x : Event} (hb : b ∈ S.region) (hv : S.p.1 < b.1)
    (h : Straight d.K Y S.A b S.p x) : x.2.2 < 1/4 := by
  have h1 := h.grow.trans hb.2.2.2
  change (b.1 - S.p.1) * (x.2.2-S.p.2.2) ≤ (b.1-S.p.1)/8 at h1
  have hu : x.2.2-S.p.2.2 ≤ 1/8 := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
    linarith only [h1]
  linarith only [hu, (abs_lt.mp ((abs_u S.p).trans_lt S.size)).2]

lemma target_guard {x : Event} (hb : b ∈ S.region) (hx : x ∈ F.safe)
    (h : Straight d.K Y S.A b S.p x) : ‖Y x‖ ≤ F.r/2 := by
  have hi : S.p.2.2-x.2.2 < 1/4 := by
    linarith only [F.lower hx,(abs_lt.mp ((abs_u S.p).trans_lt S.size)).2]
  have hv := sub_nonneg.mpr hb.2.1
  have htop := hb.2.2.1
  have he : d.K * action S.A b - (b.1 - S.A.1) * (x.2.2-S.p.2.2) ≤ 3*‖S.p‖ := by
    change d.K * action S.A b - (b.1 - S.p.1) * (x.2.2-S.p.2.2) ≤ _
    linarith only [hb.2.2.2,mul_le_mul_of_nonneg_left hi.le hv,
      htop,(abs_le.mp (abs_v S.p)).1,norm_nonneg S.p]
  have hh : ‖Y x - Y S.p‖^2 < (F.r/4)^2 := by
    have hm : 3*d.K*‖S.p‖ < (F.r/4)^2 := (S.small _ S.at_start).2.2.2.2
    exact h.dist.trans_lt ((mul_le_mul_of_nonneg_left he d.K_pos.le).trans_lt
      (by linarith only [hm]))
  have hr : ‖Y x - Y S.p‖ ≤ F.r/4 := le_of_sq_le_sq hh.le (by linarith [F.pos])
  linarith only [hr, S.Ysmall,norm_le_norm_sub_add (Y x) (Y S.p)]

lemma belongs {x : Event} (hb : b ∈ S.region) (hv : S.p.1 < b.1)
    (hx : x ∈ F.safe) (he : mixed Y x = path S.A b t)
    (ht : t ∈ Icc (0:ℝ) 1) (h : Straight d.K Y S.A b S.p x) :
    x ∈ pieces Y (clip (1/4) b.1) (F.r/2) := by
  have hl := S.location hb ht
  rw [← he] at hl
  refine ⟨⟨(norm_iff x).mpr ⟨?_,hl.2.2.le,abs_le.mpr
    ⟨by linarith [F.lower hx],(S.upper hb hv h).le⟩⟩, hl.2.1⟩,hx.1.1, S.target_guard hb hx h⟩
  have ha : S.p.1 ≤ x.1 := hl.1
  have hq : x.1 ≤ b.1 := hl.2.1
  exact abs_le.mpr ⟨by linarith [(abs_lt.mp ((abs_v S.p).trans_lt S.size)).1],
    by linarith [hb.2.2.1]⟩

lemma continue_lift (hb : b ∈ S.region) :
    ∃ q, Lift (mixed Y) F.room S.p (path S.A b) 1 q := by
  rcases hb.2.1.eq_or_lt with he | hv
  · rw [S.equal_start hb he.symm]
    exact ⟨fun _ => S.p, rfl, continuousOn_const, fun _ _ => S.safe.1,
      fun t _ => (path_const S.A t).symm⟩
  have hh : F.room ⊆ Y.source := fun _ hp => hp.1
  have hl := d.mixed_local.mono hh
  have hr : F.r/2 < 1 := by linarith [F.r_small]
  have hc := d.pieces_compact (clip_compact (1/4) b.1)
    (clip_sub (by norm_num) hb.2.2.1) hr
  apply lift_unit F.room_open hl (path_cont _ _) S.safe.1 (path_start S.A b).symm hc
  · intro x hx
    exact ⟨hx.2.1, hx.1.1.trans_lt (by norm_num),hx.2.2.trans_lt (half_lt_self F.pos)⟩
  intro s hs q hq
  exact S.belongs hb hv (S.safe_lift hq hs.1) (hq.eqn _ (right_mem_Icc.mpr hs.1)) hs
    (d.straight hh hq hs)

end Start

end TruthMines.Results.NullFaceAttachment
