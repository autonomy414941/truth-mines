module

public import TruthMines.PhaseOverlap.Translations
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Exact minimum for translations

For any two sets of finite length, translation attains the upper bound
with kernel one. This remains true for every pair of labels.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap.Translations

variable {A B : Set ℝ} (l r : Label ℝ)

private lemma lower (ha : MeasurableSet A) (hb : MeasurableSet B)
    {H : ℝ × ℝ → ℝ≥0∞}
    (h : ∀ᵐ g ∂volume, Majorant A B l r g (fun t => H (g, t))) :
    energy (volume.restrict A) (volume.restrict B) l r (fun _ => 1) ≤
      ∫⁻ g, ∫⁻ t, H (g, t) ^ 2 := by
  let F := (A ×ˢ B).indicator (fun p => shortfall l r p ^ 2)
  have hm : Measurable F :=
    ((measurable_shortfall l r).pow_const (2 : ℕ)).indicator (ha.prod hb)
  have ht : Measurable (Function.uncurry (fun g t => F (t, t - g))) :=
    hm.comp (measurable_snd.prodMk (measurable_snd.sub measurable_fst))
  have he : (∫⁻ g : ℝ, ∫⁻ t : ℝ, F (t, t - g)) =
      energy (volume.restrict A) (volume.restrict B) l r (fun _ => 1) := by
    simp only [energy, mul_one, Measure.prod_restrict]
    rw [lintegral_lintegral_swap ht.aemeasurable, ← lintegral_indicator (ha.prod hb),
      lintegral_prod _ hm.aemeasurable]
    exact lintegral_congr_ae (ae_of_all _ fun t =>
      lintegral_sub_left_eq_self (fun y => F (t, y)) t)
  rw [← he]
  apply lintegral_mono_ae
  filter_upwards [h] with g hg
  have he' (t : ℝ) : F (t, t - g) =
      (common A B g).indicator (fun x => shortfall l r (x, x - g) ^ 2) t := by
    by_cases ht : t ∈ common A B g
    · exact (indicator_of_mem (show (t, t-g) ∈ A ×ˢ B from ht) _).trans
        (indicator_of_mem ht (fun x => shortfall l r (x, x - g) ^ 2)).symm
    exact (indicator_of_notMem (show (t, t-g) ∉ A ×ˢ B from ht) _).trans
      (indicator_of_notMem ht _).symm
  simp_rw [he']
  rw [lintegral_indicator (measurable_common ha hb g)]
  refine le_trans ?_ (setLIntegral_le_lintegral (common A B g) _)
  apply lintegral_mono_ae
  filter_upwards [shortfall_le ha hb hg] with t ht
  exact pow_le_pow_left₀ zero_le ht 2

def costs (A B : Set ℝ) :=
  {u : ℝ≥0∞ | ∃ H : ℝ × ℝ → ℝ≥0∞, Measurable H ∧
    (∀ᵐ g ∂volume, Majorant A B l r g (fun t => H (g, t))) ∧
    (∫⁻ g, ∫⁻ t, H (g, t) ^ 2) = u}

theorem sharp (ha : MeasurableSet A) (hb : MeasurableSet B)
    (fa : volume A < ∞) (fb : volume B < ∞) :
    IsLeast (costs l r A B) (energy (volume.restrict A) (volume.restrict B) l r
      (fun _ => 1)) := by
  let μ := (volume : Measure ℝ).restrict A
  let ν := (volume : Measure ℝ).restrict B
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using fa⟩
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using fb⟩
  have hf : energy μ ν l r (fun _ => 1) < ∞ := by
    refine lt_of_le_of_lt (b := ∫⁻ _p, 1 ∂μ.prod ν) (lintegral_mono ?_) ?_
    · intro p
      simp only [shortfall, mul_one]
      exact pow_le_one₀ zero_le tsub_le_self
    simp [measure_lt_top]
  obtain ⟨H, hm, hu, h⟩ := overlap l r fixed_measurable moving_measurable
    (ae_of_all _ transverse) hf
  refine ⟨⟨H, hm, h, le_antisymm hu (lower l r ha hb h)⟩, ?_⟩
  rintro _ ⟨G, _, hg, rfl⟩
  exact lower l r ha hb hg

/-- Nonzero equality example at unit scale. -/
theorem sharp_unit :
    IsLeast (costs 0 0 (Icc 0 1) (Icc 0 1)) 1 := by
  have hv : volume (Icc (0 : ℝ) 1) = 1 := by simp
  have hf := hv.trans_lt ENNReal.one_lt_top
  have h := sharp 0 0 measurableSet_Icc measurableSet_Icc hf hf
  have he : energy (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1))
      0 0 (fun _ => 1) = 1 := by
    simp only [energy, shortfall, zero_apply, add_zero, tsub_zero, one_pow, mul_one,
      lintegral_const, Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod, hv]
  rwa [he] at h

end TruthMines.PhaseOverlap.Translations
