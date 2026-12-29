module

public import TruthMines.Results.NullFaceAttachment.Straight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Choosing an initial point for the mixed straight lines -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}

/-- Start late enough to control both the source and target lateral faces. -/
structure Start (F : Floor d) where
  a : ℝ
  ha : a ∈ Ico F.b 0
  small : ∀ t ∈ Ico a 0, ‖ray Y 0 t‖ < 1/8 ∧ |t| < 1/8 ∧
    |t| < F.r/4 ∧ 6*d.K^2*‖ray Y 0 t‖ < 1/16 ∧
    3*d.K*‖ray Y 0 t‖ < (F.r/4)^2

lemma Floor.has_start (F : Floor d) : Nonempty (Start F) := by
  have hf : Tendsto (fun t => ray Y 0 t) (𝓝[<] 0) (𝓝 0) := d.hit.exit.2
  have ht : Tendsto id (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr := F.pos
  have hs := (hf.norm.eventually_lt_const (show ‖(0:Event)‖ < 1/8 by norm_num)).and
    ((ht.abs.eventually_lt_const (show |(0:ℝ)| < 1/8 by norm_num)).and
    ((ht.abs.eventually_lt_const (show |(0:ℝ)| < F.r/4 by rw [abs_zero]; positivity)).and
    (((hf.norm.const_mul (6*d.K^2)).eventually_lt_const (show
      6*d.K^2*‖(0:Event)‖ < 1/16 by norm_num)).and
    ((hf.norm.const_mul (3*d.K)).eventually_lt_const (show
      3*d.K*‖(0:Event)‖ < (F.r/4)^2 by rw [norm_zero,mul_zero]; positivity)))))
  obtain ⟨a,ha,hu⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (hs.and (ht.eventually_const_lt F.b_neg))
  exact ⟨⟨a,⟨(hu (left_mem_Ico.mpr ha)).2.le,ha⟩,fun t h => (hu h).1⟩⟩

lemma mixed_norm {p : Event} {r : ℝ} (h : ‖p‖ < r) (ht : |(Y p).1| < r) :
    ‖mixed Y p‖ < r :=
  (norm_lt _).mpr ⟨(abs_v p).trans_lt h,(norm_x p).trans_lt h,ht⟩

namespace Start

variable (S : Start F)

def p : Event := ray Y 0 S.a
def A : Event := mixed Y S.p

lemma at_start : S.a ∈ Ico S.a 0 := left_mem_Ico.mpr S.ha.2
lemma in_line {s t : ℝ} (hs : S.a ≤ s) (ht : t < 0) : line Y 0 s t :=
  fun v hv => F.center v ⟨S.ha.1.trans (hs.trans hv.1),hv.2.trans_lt ht⟩

lemma centered {t : ℝ} (ht : t ∈ Ico S.a 0) : (t,(0:Space)) ∈ Y.target :=
  F.center t ⟨S.ha.1.trans ht.1,ht.2⟩

lemma start_src : S.p ∈ Y.source := ray_src (S.centered S.at_start)
lemma image : Y S.p = axis S.a := ray_image (S.centered S.at_start)
lemma vneg : S.p.1 < 0 := (d.hit.source S.start_src).2.1
lemma size : ‖S.p‖ < 1/8 := (S.small _ S.at_start).1
lemma Asmall : ‖S.A‖ < 1/8 := mixed_norm S.size
  (by rw [S.image]; exact (S.small _ S.at_start).2.1)
lemma Ysmall : ‖Y S.p‖ < F.r/4 := by
  rw [S.image,axis_norm]
  exact (S.small _ S.at_start).2.2.1

lemma safe : S.p ∈ F.safe := by
  have h := F.pos
  exact F.central_safe S.ha ⟨S.start_src,by change ‖S.p‖ < 1/2; linarith [S.size],
    by change ‖Y S.p‖ < F.r; linarith [S.Ysmall]⟩

/-- The endpoint set includes the entire remaining central curve and
a full mixed half-box at its limit. -/
def region : Set Event :=
  {b | ‖b‖ < 1/4 ∧ S.p.1 ≤ b.1 ∧ b.1 < 0 ∧ d.K * action S.A b ≤ (b.1-S.p.1)/8}

lemma central_action {t : ℝ} (ht : t ∈ Ico S.a 0) :
    d.K * action S.A (mixed Y (ray Y 0 t)) ≤ ((ray Y 0 t).1-S.p.1)/16 := by
  let q := ray Y 0 t
  have h : Rates d.K S.p q (t-S.a) := d.rates (S.in_line le_rfl ht.2) ht.1
  have hi := S.small _ S.at_start
  have hj := S.small _ ht
  have hp : 6*d.K^2*‖S.p‖ < 1/16 := hi.2.2.2.1
  have hq : 6*d.K^2*‖q‖ < 1/16 := hj.2.2.2.1
  have hv := sub_nonneg.mpr h.v
  have hk := d.K_pos
  have hkk : d.K ≤ d.K^2 := by nlinarith [d.K_one]
  have dv : q.1 - S.p.1 ≤ ‖S.p‖ := by
    linarith [(abs_le.mp (abs_v S.p)).1,show q.1 < 0 from
      (d.hit.source (ray_src (S.centered ht))).2.1]
  have du : q.2.2 - S.p.2.2 ≤ ‖q‖ + ‖S.p‖ := by
    linarith [(abs_le.mp (abs_u S.p)).1,(abs_le.mp (abs_u q)).2]
  have hx : d.K * ((q.1-S.p.1)^2 + ‖q.2.1-S.p.2.1‖^2 + (t-S.a)^2) ≤
      (q.1-S.p.1) * (4*d.K^2*‖S.p‖ + 2*d.K^2*‖q‖) := by
    linarith only [mul_le_mul_of_nonneg_left h.time hk.le,
      mul_le_mul_of_nonneg_left h.angle hk.le, mul_le_mul_of_nonneg_right hkk
        (sq_nonneg (q.1-S.p.1)), mul_le_mul_of_nonneg_left du
          (show 0 ≤ d.K^2 * (q.1-S.p.1) by positivity),
      mul_le_mul_of_nonneg_left dv (show 0 ≤ d.K^2 * (q.1-S.p.1) by positivity)]
  have hm : 4*d.K^2*‖S.p‖ + 2*d.K^2*‖q‖ ≤ 1/16 := by linarith only [hp,hq]
  unfold action A mixed time
  rw [S.image,ray_image (S.centered ht)]
  exact hx.trans ((mul_le_mul_of_nonneg_left hm hv).trans_eq (by ring))

lemma central_mem {t : ℝ} (ht : t ∈ Ico S.a 0) : mixed Y (ray Y 0 t) ∈ S.region := by
  have hr := S.small _ ht
  have h : Rates d.K S.p (ray Y 0 t) (t-S.a) := d.rates (S.in_line le_rfl ht.2) ht.1
  have hh : |(Y (ray Y 0 t)).1| < 1/4 := by
    rw [ray_image (S.centered ht)]
    change |t| < 1/4; linarith [hr.2.1]
  refine ⟨mixed_norm (by linarith [hr.1]) hh,
    h.v,(d.hit.source (ray_src (S.centered ht))).2.1,(S.central_action ht).trans ?_⟩
  change ((ray Y 0 t).1-S.p.1)/16 ≤ ((ray Y 0 t).1-S.p.1)/8
  linarith [h.v]

end Start

end TruthMines.Results.NullFaceAttachment
