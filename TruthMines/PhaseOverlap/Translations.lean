module

public import TruthMines.PhaseOverlap.Overlap

/-!
# Sharpness for arbitrary labels

Let one measurable set slide across a second set by translation. On the
overlap every density majorant must at least pay the pointwise shortfall.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap.Translations

def fixed (p : ℝ × ℝ) := p.2
def moving (p : ℝ × ℝ) := p.1 + p.2

lemma fixed_measurable : Measurable fixed := measurable_snd
lemma moving_measurable : Measurable moving := measurable_fst.add measurable_snd

lemma transverse (p : ℝ × ℝ) : Transverse volume (gap fixed moving p) 1 := by
  intro s _
  have he : {g | gap fixed moving p g < s} =
      (fun g => g + p.2) ⁻¹' ball p.1 s := by
    ext g
    simp only [gap, fixed, moving, mem_ofPred_eq, mem_preimage, mem_ball, dist_comm p.1]
  rw [he, measure_preimage_add_right, Real.volume_ball, one_mul, width]

def common (A B : Set ℝ) (g : ℝ) := A ∩ (fun t => t - g) ⁻¹' B

lemma measurable_common {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (g : ℝ) : MeasurableSet (common A B g) :=
  ha.inter ((measurable_id.sub measurable_const) hb)

private lemma moving_eq {B : Set ℝ} (hb : MeasurableSet B) (g : ℝ) :
    (volume.restrict B).map (slice moving g) =
      volume.restrict ((fun t => t - g) ⁻¹' B) := by
  let T := (fun t => t - g) ⁻¹' B
  have ht : MeasurableSet T := (measurable_id.sub measurable_const) hb
  have he : (fun y => g + y) ⁻¹' T = B := by ext; simp [T]
  calc
    _ = (volume.map (fun y => g + y)).restrict T := by
      rw [Measure.restrict_map (show Measurable (fun y : ℝ => g + y) from
        measurable_const.add measurable_id) ht, he]
      rfl
    _ = _ := by rw [map_add_left_eq_self]

private lemma moving_charge_le (B : Set ℝ) (r : Label ℝ) (g : ℝ) :
    ((volume.restrict B).withDensity r).map (slice moving g) ≤
      volume.withDensity (fun t => r (t - g)) := by
  rw [← restrict_withDensity' B]
  refine (Measure.map_mono Measure.restrict_le_self (measurable_slice moving_measurable g)).trans ?_
  apply Measure.le_iff.mpr
  intro S hs
  have hm : Measurable (fun t => r (t - g)) := r.meas.comp (measurable_id.sub measurable_const)
  have he := setLIntegral_map (μ := volume) hs hm (measurable_slice moving_measurable g)
  change (∫⁻ t in S, r (t - g) ∂volume.map (fun y => g + y)) =
    ∫⁻ y in (slice moving g) ⁻¹' S, r (g + y - g) at he
  simp only [map_add_left_eq_self, add_sub_cancel_left] at he
  rw [Measure.map_apply (measurable_slice moving_measurable g) hs,
    withDensity_apply _ ((measurable_slice moving_measurable g) hs), withDensity_apply _ hs, he]

variable {A B : Set ℝ} {l r : Label ℝ} {g : ℝ} {H : ℝ → ℝ≥0∞}

def Majorant (A B : Set ℝ) (l r : Label ℝ) (g : ℝ) (H : ℝ → ℝ≥0∞) :=
  (volume.restrict A).map (slice fixed g) ⊓ (volume.restrict B).map (slice moving g) ≤
    charge (volume.restrict A) (volume.restrict B) l r (slice fixed g) (slice moving g) +
      volume.withDensity H

lemma shortfall_le (ha : MeasurableSet A) (hb : MeasurableSet B) (h : Majorant A B l r g H) :
    ∀ᵐ t ∂volume.restrict (common A B g), shortfall l r (t, t - g) ≤ H t := by
  let D (t : ℝ) := l t + r (t - g)
  have hm : Measurable D := l.meas.add (r.meas.comp (measurable_id.sub measurable_const))
  have hl : volume.restrict (common A B g) ≤ volume.withDensity (D + H) := by
    refine le_trans (le_inf ?_ ?_) (h.trans ?_)
    · change _ ≤ (volume.restrict A).map id
      rw [Measure.map_id]
      exact Measure.restrict_mono_set _ inter_subset_left
    · rw [moving_eq hb]
      exact Measure.restrict_mono_set _ inter_subset_right
    rw [withDensity_add_left hm, charge]
    have hD : D = l.val + (fun t => r (t - g)) := rfl
    rw [hD, withDensity_add_left l.meas]
    refine add_le_add (add_le_add ?_ (moving_charge_le B r g)) le_rfl
    change ((volume.restrict A).withDensity l).map id ≤ _
    rw [Measure.map_id, ← restrict_withDensity ha]
    exact Measure.restrict_le_self
  have hh : (1 : ℝ → ℝ≥0∞) ≤ᵐ[volume.restrict (common A B g)] D + H := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_one
    intro S hs _
    rw [← withDensity_apply _ hs, withDensity_one, ← withDensity_apply _ hs,
      ← restrict_withDensity (measurable_common ha hb g)]
    exact (by rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
              simpa [inter_assoc, Measure.restrict_apply (hs.inter (measurable_common ha hb g))] using
                hl (S ∩ common A B g))
  filter_upwards [hh] with t ht
  exact tsub_le_iff_left.mpr ht

end TruthMines.PhaseOverlap.Translations
