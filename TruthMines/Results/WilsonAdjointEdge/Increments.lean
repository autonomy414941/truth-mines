module
public import TruthMines.Results.WilsonAdjointEdge.Polarization

/-! Volume, mass and increment comparisons for the reflected function. -/

open MeasureTheory
open scoped ENNReal

namespace TruthMines.Results.WilsonAdjointEdge.Mirror

@[expose] public section
noncomputable section

variable (p : Mirror)

theorem measurable_polar {f : X → ℝ} (hf : Measurable f) : Measurable (p.polar f) := by
  have hs : Continuous p.side := by unfold side; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const hs.measurable)
    (hf.max (hf.comp p.preserves.measurable)) (hf.min (hf.comp p.preserves.measurable))

theorem pair_lintegral {f : X → ℝ} (hf : Measurable f) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (p.polar f x) = ∫⁻ x, F (f x) := by
  have aux (g : X → ℝ) (hg : Measurable g) :
      (∫⁻ x, F (g x) + F (g (p.flip x))) = 2 * ∫⁻ x, F (g x) := by
    have hm : Measurable (fun x => F (g x)) := hF.comp hg
    rw [lintegral_add_left hm, two_mul, p.preserves.lintegral_comp hm]
  suffices he : 2 * (∫⁻ x, F (p.polar f x)) = 2 * ∫⁻ x, F (f x) by
    exact le_antisymm ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp he.le)
      ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp he.ge)
  rw [← aux _ (p.measurable_polar hf), ← aux _ hf]
  exact lintegral_congr fun x => p.polar_pair f _ x F rfl

theorem volume_polar {f : X → ℝ} (hf : Measurable f) :
    volume {x | 0 < p.polar f x} = volume {x | 0 < f x} := by
  let F : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi 0) (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator measurableSet_Ioi
  have aux (g : X → ℝ) (hg : Measurable g) :
      ∫⁻ x, F (g x) = volume {x | 0 < g x} := by
    have he : (fun x => F (g x)) = Set.indicator {x | 0 < g x} (fun _ => (1 : ℝ≥0∞)) := by
      ext x
      simp [F, Set.indicator]
    rw [he, lintegral_indicator (measurableSet_lt measurable_const hg)]
    simp
  rw [← aux _ (p.measurable_polar hf), ← aux _ hf]
  exact p.pair_lintegral hf hF

def inc (t : ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ z : X × X, ENNReal.ofReal (stepCost t f z.1 z.2) ∂volume.prod volume

private theorem step_nonneg (t : ℝ) (f : X → ℝ) (x y : X) :
    0 ≤ stepCost t f x y := by
  unfold stepCost
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem four_inc (t : ℝ) {f : X → ℝ} (hf : Measurable f) :
    (∫⁻ z : X × X, ENNReal.ofReal (p.pairCost t f z.1 z.2) ∂volume.prod volume) =
    2 * (2 * inc t f) := by
  let g : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal (stepCost t f z.1 z.2)
  have hg : Measurable g := by
    unfold g stepCost
    exact (Measurable.ite (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
      (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2) measurable_const).ennreal_ofReal
  let i := MeasurePreserving.id (volume : Measure X)
  have a := p.preserves.prod i
  have b := i.prod p.preserves
  have c := p.preserves.prod p.preserves
  simp only [pairCost, ENNReal.ofReal_add (add_nonneg (step_nonneg _ _ _ _) (step_nonneg _ _ _ _))
    (add_nonneg (step_nonneg _ _ _ _) (step_nonneg _ _ _ _)),
    ENNReal.ofReal_add (step_nonneg _ _ _ _) (step_nonneg _ _ _ _)]
  change (∫⁻ z, g z + g (Prod.map p.flip id z) +
    (g (Prod.map id p.flip z) + g (Prod.map p.flip p.flip z)) ∂volume.prod volume) = _
  have h1 : Measurable (fun z => g z + g (Prod.map p.flip id z)) :=
    hg.add (hg.comp a.measurable)
  have h2 : Measurable (fun z => g (Prod.map id p.flip z)) := hg.comp b.measurable
  rw [lintegral_add_left h1, lintegral_add_left hg, lintegral_add_left h2,
    a.lintegral_comp hg, b.lintegral_comp hg, c.lintegral_comp hg, two_mul, two_mul]
  rfl

theorem inc_polar (t : ℝ) {f : X → ℝ} (hf : Measurable f) :
    inc t (p.polar f) ≤ inc t f := by
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  apply (ENNReal.mul_le_mul_iff_right (a := 2) (by simp) (by simp)).mp
  rw [← p.four_inc t (p.measurable_polar hf), ← p.four_inc t hf]
  exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (p.polar_cost t f z.1 z.2)

end
end
end TruthMines.Results.WilsonAdjointEdge.Mirror
