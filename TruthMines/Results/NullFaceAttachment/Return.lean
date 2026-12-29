module

public import TruthMines.Results.NullFaceAttachment.RayLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The limiting vertical belongs to the original inverse sheet -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

/-- A point of the vertical from which the rest of the lift cannot
reach a lateral face of the mixed box. -/
def band : Set Event := {p | -S.r < p.1 ∧ ‖p.2.1‖ < 3*S.r/4 ∧
    3*d.K*(0-p.1) < (S.r/4)^2}

lemma band_open : IsOpen S.band :=
  (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_snd.fst.norm
    continuous_const).inter (isOpen_lt (continuous_const.mul (continuous_const.sub continuous_fst)) continuous_const))

lemma band_path (ha : a ∈ side S.r) (hs : s ∈ Icc F.b a.2.2)
    (ht : -S.r < s) (hx : S.down s a ∈ S.band) :
    MapsTo (mixed Y ∘ ray Y (S.Z a).2) (Icc s a.2.2) (side S.r) := by
  intro t ht'
  have hi := S.line_bottom ha
  have he : (t,(S.Z a).2) ∈ Y.target := hi t ⟨hs.1.trans ht'.1,ht'.2⟩
  have hv := (d.hit.source (ray_src he)).2.1
  have hr := hi.mono hs.1 ht'.2
  have hu := (d.rates hr ht'.1).v
  have hw := (d.rates_short hr ht'.1).2
  have hp := d.K_pos
  have hq := S.hr.1
  have hu' : -S.r < (ray Y (S.Z a).2 t).1 := hx.1.trans_le hu
  have hsq : ‖(ray Y (S.Z a).2 t).2.1 - (S.down s a).2.1‖^2 < (S.r/4)^2 :=
    hw.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub hv.le le_rfl) (by positivity)) hx.2.2)
  have hd := lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ S.r/4 by positivity) hsq
  refine ⟨(norm_iff _).mpr ⟨abs_le.mpr ⟨hu'.le,hv.le.trans hq.le⟩,?_,?_⟩,hv⟩
  · exact (norm_le_norm_sub_add (ray Y (S.Z a).2 t).2.1 (S.down s a).2.1).trans (by linarith only [hd,hx.2.1])
  · unfold mixed time
    rw [comp_apply,ray_image he]
    exact abs_le.mpr ⟨ht.le.trans ht'.1,ht'.2.trans (abs_le.mp ((abs_u a).trans ha.1)).2⟩

lemma band_return (ha : a ∈ side S.r) (hs : s ∈ Icc F.b a.2.2)
    (ht : -S.r < s) (hx : S.down s a ∈ S.band) :
    S.q (mixed Y (S.down s a)) = S.down s a := by
  let I := Icc s a.2.2
  let w := ray Y (S.Z a).2
  have hi := (S.line_bottom ha).mono hs.1 le_rfl
  have hw : MapsTo w I Y.source := fun _ hh => hi.src hh
  have hc : ContinuousOn w I := fun _ hu =>
    (d.hit.ray_deriv (hi _ hu)).continuousAt.continuousWithinAt
  have hj := S.band_path ha hs ht hx
  have hl := d.mixed_local.continuousOn.comp hc hw
  have he : EqOn (S.q ∘ mixed Y ∘ w) w I := by
    refine same_lift Y.open_source d.mixed_local isPreconnected_Icc (S.cont.comp hl hj) hc
      (fun _ hy => S.src (hj hy)) hw (fun _ hy => S.inv _ (hj hy))
      (right_mem_Icc.mpr hs.2) ?_
    change S.q (mixed Y (ray Y (S.Z a).2 a.2.2)) = ray Y (S.Z a).2 a.2.2
    rw [S.return_top ha,S.inv _ ha]
  exact he (left_mem_Icc.mpr hs.2)

lemma shrink (hb : b ∈ closedSide (S.r/2)) : ‖b‖ < S.r :=
  hb.1.trans_lt (by linarith [S.hr.1])

lemma wider (hb : b ∈ closedSide (S.r/2)) : b ∈ closedSide S.r :=
  ⟨(S.shrink hb).le,hb.2⟩

lemma W_return (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0) :
    ∀ᶠ s in 𝓝[<] b.2.2, mixed Y (S.W b s) ∈ side S.r ∧
      S.q (mixed Y (S.W b s)) = S.W b s := by
  have h := S.wider hb
  have hh := S.hr.1
  have ha : S.apex b ∈ S.band := by
    have hx : ‖b.2.1‖ ≤ S.r/2 := (norm_x b).trans hb.1
    exact ⟨neg_lt_zero.mpr hh,by change ‖b.2.1‖ < _; linarith,
      by change 3*d.K*(0-0) < _;rw [sub_zero,mul_zero];positivity⟩
  have ht := (abs_lt.mp ((abs_u b).trans_lt (S.shrink hb))).1
  filter_upwards [S.tail_mem h,(S.W_limit h hv).eventually (S.band_open.eventually_mem ha),
    Ioo_mem_nhdsLT ht,(S.W_mixed h hv).norm.eventually_lt_const (S.shrink hb)]
    with s hs ha' ht' hn
  have hw : mixed Y (S.W b s) ∈ side S.r := ⟨hn.le,(S.W_opt h hs).2.1⟩
  refine ⟨hw,?_⟩
  have := S.neBot h
  have hseg := S.segment_limit h hs
  have hmix := (d.mixed_local.continuousAt (ray_src (S.earlier h hs))).tendsto.comp hseg
  have hcond := (S.eventual_earlier hs).and (hseg.eventually (S.band_open.eventually_mem ha'))
  have he : Tendsto (mixed Y ∘ S.down s) (𝓝[side S.r] b) (𝓝[side S.r] (mixed Y (S.W b s))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hmix,hcond.mono fun p hp =>
      S.band_path hp.1.1 hp.1.2 ht'.1 hp.2 (left_mem_Icc.mpr hp.1.2.2)⟩
  exact tendsto_nhds_unique ((S.cont _ hw).tendsto.comp he) (hseg.congr'
    (hcond.mono fun _ hp => (S.band_return hp.1.1 hp.1.2 ht'.1 hp.2).symm))

end Sheet

end TruthMines.Results.NullFaceAttachment
