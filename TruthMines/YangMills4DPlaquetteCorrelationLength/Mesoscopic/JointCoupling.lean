module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Contractions

/-!
# Simultaneous weak-coupling approximation in growing windows

A Euclidean contraction may reduce the list before testing. The
second-moment term only involves the outputs. This permits a tradeoff
between the number of inputs and the size of the free fluctuations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core

variable {N : ℕ} {L b : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] {β : ℝ}
    {ι : Type} [Fintype ι] {p : ι → BoxPlaquette b}

/-- The canonical Maxwell expectation uses the window itself for the
Gaussian index. The definition is independent of the torus and β. -/
def maxwellTest (N : ℕ) (p : ι → BoxPlaquette b) (F : (ι → ℝ) → ℝ) : ℝ :=
  ∫ z, F (gaussianEnergies (N ^ 2 - 1) (fun i => maxwellFactor b (p i)) z)
    ∂stdNormalPi (BoxPlaquette b × Fin (N ^ 2 - 1))

private theorem Window.gaussian_law (W : Window N L β p)
    {F : (ι → ℝ) → ℝ} (hF : Continuous F) :
    (∫ ω, F (gaussianEnergies (N ^ 2 - 1) W.v (W.Z ω)) ∂W.P) = maxwellTest N p F := by
  let A := fun i => maxwellFactor b (p i)
  have h := gaussianEnergies_law (N ^ 2 - 1) W.v A fun i j =>
    (W.gram i j).trans (maxwellFactor_gram _ _).symm
  have hl : W.P.map (gaussianEnergies (N ^ 2 - 1) W.v ∘ W.Z) =
      (stdNormalPi _).map (gaussianEnergies (N ^ 2 - 1) A) := by
    rw [← Measure.map_map (continuous_gaussianEnergies _ _).measurable W.mp.measurable,
      W.mp.map_eq, h]
  have h1 := integral_map (μ := W.P) ((continuous_gaussianEnergies _ W.v).measurable.comp
    W.mp.measurable).aemeasurable hF.aestronglyMeasurable
  rw [hl, integral_map (continuous_gaussianEnergies _ A).aemeasurable
    hF.aestronglyMeasurable] at h1
  exact h1.symm

omit [Fintype ι] in
private theorem Window.free_integrable (W : Window N L β p) (i : ι) :
    Integrable (fun ω => (W.free ω i) ^ 2) W.P := by
  rw [show (fun ω => (W.free ω i) ^ 2) = fun ω => W.free ω i * W.free ω i
    from funext fun ω => sq _]
  exact W.mp.integrable_comp_of_integrable
    (integrable_gaussianHalfNormSq_mul _ (W.v i) (W.v i))

private theorem Window.test_bound (W : Window N L β p)
    {C : ℝ} (hi : ∀ i, Integrable (fun ω => (W.actual ω i - W.free ω i) ^ 2) W.P)
    (hw : ∑ i, W.squareCost i ≤ (Fintype.card ι : ℝ) * (C * rate β ^ 2))
    {κ : Type} [Fintype κ] {T : (ι → ℝ) → κ → ℝ} (hT : Contraction T)
    {F : (κ → ℝ) → ℝ} (hF : QuadraticTest F) {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    |wilsonExpectation N L β (fun U => F (T (windowEnergy β p U))) - maxwellTest N p (F ∘ T)| ≤
      (∑ j, s * (1 + maxwellTest N p (fun y => T y j ^ 2))) +
        (Fintype.card ι : ℝ) * (C * rate β ^ 2) / s := by
  have hc := hF.continuous.comp hT.continuous
  obtain ⟨hd, hsum⟩ := hT.discrepancy W.actual_meas W.free_meas hi
  have h := integral_test_le hF (hT.continuous.measurable.comp W.actual_meas)
    (hT.continuous.measurable.comp W.free_meas)
    (hT.square W.free_meas W.free_integrable) hd hs h1
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at h
  have hl (j : κ) : (∫ ω, T (W.free ω) j ^ 2 ∂W.P) = maxwellTest N p (fun y => T y j ^ 2) :=
    W.gaussian_law (F := fun y => T y j ^ 2) (((continuous_apply j).comp hT.continuous).pow 2)
  simp only [Function.comp_apply] at h
  simp_rw [hl] at h
  rw [← W.gaussian_law hc]
  have hx : wilsonExpectation N L β (fun U => F (T (windowEnergy β p U))) =
      ∫ ω, F (T (W.actual ω)) ∂W.P := (W.law (F ∘ T) hc).symm
  rw [hx]
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hsum.trans hw) hs.le))

/-- Quantitative joint approximation on a torus. All-even tori and
sufficiently large general tori use the same constants. -/
theorem joint_finite (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∃ m : ℕ,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ((∀ i, Even (L i)) ∨ (∀ i, m ≤ L i)) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b)
        {κ : Type} [Fintype κ] {T : (ι → ℝ) → κ → ℝ}, Contraction T →
      ∀ {F : (κ → ℝ) → ℝ}, QuadraticTest F → ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        |wilsonExpectation N L β (fun U => F (T (windowEnergy β p U))) - maxwellTest N p (F ∘ T)| ≤
          (∑ j, s * (1 + maxwellTest N p (fun y => T y j ^ 2))) +
            (Fintype.card ι : ℝ) * (C * rate β ^ 2) / s := by
  obtain ⟨C, hc, hj⟩ := joint_square hN
  refine ⟨C, hc, ?_⟩
  filter_upwards [hj] with β hβ
  obtain ⟨m, hm⟩ := hβ
  refine ⟨m, ?_⟩
  intro L inst hL hp b hb ι instι p κ instκ T hT F hF s hs h1
  obtain ⟨W, hi, hw⟩ := hm L hL hp hb p
  exact W.test_bound hi hw hT hF hs h1

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
