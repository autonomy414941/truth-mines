module

public import TruthMines.Results.PhaseOverlap.Tests

/-!
# A lower bound from pairs of nearby observations

A density majorising an observed measure must cover its pairs at every
small scale. Fatou's lemma then gives a converse to the overlap bound
for two copies of the same input.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

private def strip (s : ℝ) : Set (ℝ × ℝ) := {z | dist z.1 z.2 < s}

private lemma measurable_strip (s : ℝ) : MeasurableSet (strip s) :=
  measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const

private lemma strip_pair {α : Measure ℝ} {H : ℝ → ℝ≥0∞}
    (hm : Measurable H) (ha : α ≤ volume.withDensity H) (s : ℝ) :
    α.prod α (strip s) ≤ width s * ∫⁻ t, H t ^ 2 := by
  have hs := measurable_strip s
  refine ((Measure.prod_mono ha ha) _).trans ?_
  rw [prod_withDensity hm hm, withDensity_apply _ hs]
  have hx : Measurable (fun z : ℝ × ℝ => H z.1 ^ 2) :=
    (hm.comp measurable_fst).pow_const _
  have h₁ : (∫⁻ z in strip s, H z.1 ^ 2 ∂(volume.prod volume)) = width s * ∫⁻ t, H t ^ 2 := by
    have e (x : ℝ) : Prod.mk x ⁻¹' strip s = ball x s := by
      ext y
      simp [strip, dist_comm x y]
    rw [← withDensity_apply _ hs, ← prod_withDensity_left (hm.pow_const (2 : ℕ)),
      Measure.prod_apply hs]
    simp_rw [e, Real.volume_ball]
    simp [width, withDensity_apply]
  have h₂ : (∫⁻ z in strip s, H z.2 ^ 2 ∂(volume.prod volume)) = width s * ∫⁻ t, H t ^ 2 := by
    have e (y : ℝ) : (fun x => (x,y)) ⁻¹' strip s = ball y s := rfl
    rw [← withDensity_apply _ hs, ← prod_withDensity_right (hm.pow_const (2 : ℕ)),
      Measure.prod_apply_symm hs]
    simp_rw [e, Real.volume_ball]
    simp [width, withDensity_apply]
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  rw [← lintegral_const_mul' 2 _ (by norm_num)]
  refine (lintegral_mono (fun z => young (H (z : ℝ × ℝ).1) (H z.2))).trans_eq ?_
  rw [lintegral_add_left hx, h₁, h₂, two_mul]

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {μ : Measure X}
    [IsFiniteMeasure μ] {γ : Measure Ω} [SFinite γ] {P : Ω × X → ℝ}
    {H : Ω × ℝ → ℝ≥0∞}

private lemma close_measurable (hP : Measurable P) (s : ℝ) :
    MeasurableSet {z : (X × X) × Ω | gap P P z.1 z.2 < s} :=
  measurableSet_lt ((hP.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).dist
    (hP.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))) measurable_const

private lemma close_bound (hP : Measurable P) (hm : Measurable H)
    (ha : ∀ᵐ g ∂γ, μ.map (slice P g) ≤ volume.withDensity (fun t => H (g,t)))
    {s : ℝ} (hs : 0 < s) :
    (∫⁻ z, γ {g | gap P P z g < s} / width s ∂μ.prod μ) ≤
      ∫⁻ g, ∫⁻ t, H (g,t)^2 ∂volume ∂γ := by
  have h₀ := (width_pos hs).ne'
  have ht := width_ne_top s
  have he := (Measure.prod_apply (μ := μ.prod μ) (ν := γ) (close_measurable hP s)).symm.trans
    (Measure.prod_apply_symm (close_measurable hP s))
  change (∫⁻ z, γ {g | gap P P z g < s} ∂μ.prod μ) = _ at he
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr h₀), he,
    ← div_eq_mul_inv, ENNReal.div_le_iff h₀ ht, mul_comm,
    ← lintegral_const_mul' _ _ ht]
  apply lintegral_mono_ae
  filter_upwards [ha] with g hg
  have hp : Measurable (slice P g) := hP.comp measurable_prodMk_left
  have h := strip_pair (H := fun t => H (g,t)) (hm.comp measurable_prodMk_left) hg s
  rw [Measure.map_prod_map _ _ hp hp, Measure.map_apply (hp.prodMap hp) (measurable_strip _)] at h
  exact h

theorem pair_lower (hP : Measurable P) (hm : Measurable H)
    (ha : ∀ᵐ g ∂γ, μ.map (slice P g) ≤ volume.withDensity (fun t => H (g,t)))
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) {K : X × X → ℝ≥0∞}
    (hk : ∀ z, K z ≤ liminf (fun n => γ {g | gap P P z g < s n} / width (s n)) atTop) :
    (∫⁻ z, K z ∂μ.prod μ) ≤ ∫⁻ g, ∫⁻ t, H (g,t)^2 ∂volume ∂γ := by
  have hu (n : ℕ) : Measurable fun z => γ {g | gap P P z g < s n} / width (s n) :=
    (measurable_measure_prodMk_left (close_measurable hP (s n))).div measurable_const
  refine (lintegral_mono hk).trans ((lintegral_liminf_le hu).trans ?_)
  exact liminf_le_of_le (h := fun _ h => h.exists.elim fun n hn =>
    hn.trans (close_bound hP hm ha (hs n)))

end TruthMines.PhaseOverlap
