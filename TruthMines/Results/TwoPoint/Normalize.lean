module

public import TruthMines.Results.TwoPoint.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Changing coordinates at a density point of a set of directions -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint


open Projection

def normalize (a b : ℝ) : Plane →L[ℝ] Plane where
  toFun p := (b*p.1, p.2 - a*p.1)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring
  cont := by fun_prop

variable {a b : ℝ} {S E : Set Plane}

theorem normalize_bij (a : ℝ) (hb : 0 < b) : Function.Bijective (normalize a b) := by
  constructor
  · intro p q h
    obtain ⟨h₁,h₂⟩ : b * p.1 = b * q.1 ∧ p.2 - a*p.1 = q.2 - a*q.1 := Prod.mk.inj h
    have hh := mul_left_cancel₀ hb.ne' h₁
    rw [hh] at h₂
    exact Prod.ext hh (sub_left_inj.mp h₂)
  · intro q
    exact ⟨(q.1/b, q.2 + a*(q.1/b)),Prod.ext (mul_div_cancel₀ _ hb.ne')
      (add_sub_cancel_right _ _)⟩

theorem normalize_level (a b t : ℝ) (p : Plane) :
    level t (normalize a b p) = level (b*t+a) p := by
  change p.2 - a*p.1 - t*(b*p.1) = p.2 - (b*t+a)*p.1
  ring

theorem normalize_proj (a b u v : ℝ) (p : Plane) :
    proj u v (normalize a b p) = proj (u*b-v*a) v p := by
  change u*(b*p.1) + v*(p.2-a*p.1) = (u*b-v*a)*p.1 + v*p.2
  ring

theorem IsTwoPoint.normalize_image (hs : IsTwoPoint S) (a : ℝ) (hb : 0 < b) :
    IsTwoPoint (normalize a b '' S) := by
  have hn (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : u*b-v*a ≠ 0 ∨ v ≠ 0 := by
    by_cases hz : v = 0
    · simp [hz,mul_ne_zero (h.resolve_right (not_not.mpr hz)) hb.ne']
    · exact .inr hz
  constructor
  · rintro u v h _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ _ ⟨w,hw,rfl⟩ h₁ h₂
    simp only [normalize_proj] at h₁ h₂
    rcases hs.1 _ _ (hn u v h) p hp q hq w hw h₁ h₂ with e|e|e <;> simp [e]
  · intro u v h c
    obtain ⟨p,hp,q,hq,hne,h₁,h₂⟩ := hs.2 _ _ (hn u v h) c
    exact ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,
      (normalize_bij a hb).1.ne hne,(normalize_proj _ _ _ _ _).trans h₁,
      (normalize_proj _ _ _ _ _).trans h₂⟩

theorem normalize_sigma (a : ℝ) (hb : 0 < b) [SigmaFinite (length.restrict E)] :
    SigmaFinite (length.restrict (normalize a b '' E)) := by
  let μ := length.restrict E
  obtain ⟨hi,hs⟩ := normalize_bij a hb
  refine ⟨⟨⟨fun i => normalize a b '' spanningSets μ i, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro i
    have hm := (measurableSet_spanningSets μ i).image_of_measurable_injOn
      (normalize a b).continuous.measurable hi.injOn
    rw [Measure.restrict_apply hm, ← image_inter hi]
    have hh := measure_spanningSets_lt_top μ i
    unfold μ at hh
    rw [Measure.restrict_apply (measurableSet_spanningSets _ _)] at hh
    have h := (normalize a b).lipschitzWith.hausdorffMeasure_image_le zero_le_one
      (spanningSets μ i ∩ E)
    rw [ENNReal.rpow_one] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hh)
  · rw [← image_iUnion, iUnion_spanningSets, image_univ, hs.range_eq]

theorem normalized_coverage (a b : ℝ) (t : ℝ)
    (ht : volume (level (b*t+a) '' (S \ E)) = 0) :
    volume (level t '' ((normalize a b '' S) \ (normalize a b '' E))) = 0 := by
  refine measure_mono_null ?_ ht
  rintro _ ⟨_,⟨⟨p,hp,rfl⟩,hne⟩,rfl⟩
  exact ⟨p,⟨hp,fun he => hne (mem_image_of_mem _ he)⟩,(normalize_level a b t p).symm⟩


/-- Outer measure suffices. Passing to the measurable hull preserves the
outer measure in every interval, even if the slopes were not known Borel. -/
theorem thick_interval {A : Set ℝ} (hA : volume A ≠ 0) :
    ∃ a b : ℝ, 0 < b ∧ ENNReal.ofReal (7/4*b) ≤ volume (A ∩ closedBall a b) := by
  let G := toMeasurable volume A
  have hm : MeasurableSet G := measurableSet_toMeasurable _ _
  have hn : volume G ≠ 0 := by rwa [show volume G = volume A from measure_toMeasurable _]
  obtain ⟨a,ha⟩ : ∃ a, denseAt G a := by
    by_contra! hh
    apply hn
    rw [show G = {x | ¬ x ∉ G} by ext; simp, ← ae_iff]
    filter_upwards [ae_dense hm] with a ha
    exact fun h => hh a (ha h)
  obtain ⟨i,hi⟩ := (ha.small (by norm_num : (0:ℝ) < 1/2)).exists
  have hw := width_pos i
  refine ⟨a,2*width i,by positivity,?_⟩
  rw [← Measure.measure_toMeasurable_inter_of_sfinite isClosed_closedBall.measurableSet]
  by_contra! ht
  have hh := ENNReal.add_lt_add ht hi
  change volume (G ∩ closedBall a (2*width i)) + volume (Gᶜ ∩ closedBall a (2*width i)) < _ at hh
  rw [inter_comm G,inter_comm Gᶜ, ← Set.sdiff_eq,measure_inter_add_sdiff _ hm,Real.volume_closedBall,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (7:ℝ)/4*(2*width i) + 1/2*width i = 2*(2*width i) by ring] at hh
  exact lt_irrefl _ hh

theorem normalize_thick {A : Set ℝ} (hA : volume A ≠ 0) :
    ∃ a b : ℝ, 0 < b ∧ ENNReal.ofReal (7/4) ≤ volume.restrict (Icc (-1:ℝ) 1)
      {t | b*t+a ∈ A} := by
  obtain ⟨a,b,hb,h⟩ := thick_interval hA
  refine ⟨a,b,hb,?_⟩
  have he : {t : ℝ | b*t+a ∈ A} ∩ Icc (-1:ℝ) 1 =
      (fun t => b*t) ⁻¹' ((fun u => u + a) ⁻¹' (A ∩ closedBall a b)) := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_closedBall, Real.dist_eq,
      add_sub_cancel_right, abs_mul, abs_of_pos hb]
    have hh : b*|t| ≤ b ↔ |t| ≤ 1 := by
      simpa only [mul_one] using (show b*|t| ≤ b*1 ↔ |t| ≤ 1 from mul_le_mul_iff_right₀ hb)
    rw [hh,abs_le,mem_Icc]
  rw [Measure.restrict_apply' measurableSet_Icc,he,Real.volume_preimage_mul_left hb.ne',
    measure_preimage_add_right,abs_of_pos (inv_pos.mpr hb)]
  apply le_trans _ (mul_le_mul_right h _)
  rw [← ENNReal.ofReal_mul (by positivity),show b⁻¹*(7/4*b) = 7/4 by field_simp]

end TruthMines.Results.TwoPoint
