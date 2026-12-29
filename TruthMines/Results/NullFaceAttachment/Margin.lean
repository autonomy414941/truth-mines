module

public import TruthMines.Results.NullFaceAttachment.Origin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # A uniform half-box of mixed endpoints -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

lemma Crossing.central_limit (d : Crossing g Y m) :
    Tendsto (fun t => mixed Y (ray Y 0 t)) (𝓝[<] 0) (𝓝 0) := by
  have hv : Tendsto (fun t => ray Y 0 t) (𝓝[<] 0) (𝓝 0) := d.hit.exit.2
  have ht : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply (hv.fst_nhds.prodMk_nhds (hv.snd_nhds.fst_nhds.prodMk_nhds ht)).congr'
  filter_upwards [d.hit.exit.1] with t ht'
  unfold mixed time
  rw [ray_image (show (t,(0:Space)) ∈ Y.target from ht')]
  rfl

namespace Start

variable (S : Start F)

lemma at_origin : d.K * action S.A 0 ≤ (0-S.p.1)/16 := by
  have h := d.central_limit
  have h' := ((action_cont S.A).continuousAt.tendsto.comp h).const_mul d.K
  have hc : ∀ᶠ t in 𝓝[<] (0:ℝ), t ∈ Ico S.a 0 :=
    mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨S.a,S.ha.2,subset_rfl⟩
  exact le_of_tendsto_of_tendsto h' ((h.fst_nhds.sub_const S.p.1).div_const 16)
    (hc.mono fun t ht => S.central_action ht)

lemma inside : ∃ r ∈ Ioo (0:ℝ) (1/4), side r ⊆ S.region := by
  have hl : d.K * action S.A (0:Event) < ((0:Event).1-S.p.1)/8 := by
    simp only [Prod.fst_zero]
    linarith [S.at_origin,S.vneg]
  have hc : Continuous (fun b : Event => (b.1-S.p.1)/8) :=
    (continuous_fst.sub continuous_const).div_const _
  have ho := isOpen_lt (continuous_const.mul (action_cont S.A)) hc (f :=
    fun b => d.K * action S.A b)
  obtain ⟨s,hs,he⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter (isOpen_lt (continuous_const (y := S.p.1)) continuous_fst)).mem_nhds
      (show (0:Event) ∈ _ from ⟨hl,S.vneg⟩))
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hs (show (0:ℝ)<1/4 by norm_num))
  refine ⟨r,⟨hr,hr'.trans_le (min_le_right _ _)⟩,?_⟩
  intro p hp
  have h := he (mem_ball_zero_iff.mpr (hp.1.trans_lt (hr'.trans_le (min_le_left _ _))))
  exact ⟨hp.1.trans_lt (hr'.trans_le (min_le_right _ _)), h.2.le,hp.2,h.1.le⟩

lemma equal_start {b : Event} (hb : b ∈ S.region) (he : b.1 = S.p.1) : b = S.A := by
  have h := hb.2.2.2
  rw [he,sub_self,zero_div] at h
  have h0 := nonpos_of_mul_nonpos_right h d.K_pos
  unfold action at h0
  have hx : b.2.1 = S.A.2.1 := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith only [h0,sq_nonneg (b.1-S.A.1),sq_nonneg (b.2.2-S.A.2.2)]
  have ht : b.2.2 = S.A.2.2 := by
    nlinarith only [h0,sq_nonneg (b.1-S.A.1),sq_nonneg ‖b.2.1-S.A.2.1‖]
  exact Prod.ext he (Prod.ext hx ht)

lemma location {b : Event} (hb : b ∈ S.region) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    S.p.1 ≤ (path S.A b t).1 ∧ (path S.A b t).1 ≤ b.1 ∧
    ‖(path S.A b t).2.1‖ < 1/4 := by
  refine ⟨?_,?_,(norm_x _).trans_lt (path_mem_ball
    (S.Asmall.trans (by norm_num)) hb.1 ht)⟩
  · change S.A.1 ≤ _
    rw [(path_coordinates _ _ _).1]
    exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hb.2.1))
  rw [(path_coordinates _ _ _).1]
  have ha : S.A.1 ≤ b.1 := hb.2.1
  linarith only [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr ha)]

end Start

end TruthMines.Results.NullFaceAttachment
