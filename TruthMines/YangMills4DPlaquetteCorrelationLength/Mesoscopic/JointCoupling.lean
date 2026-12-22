module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.MeanSquare
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TestComparison

/-!
# Simultaneous weak-coupling approximation in growing windows

The tests include unbounded unit Lipschitz functions in the sum metric
and the two-coordinate product. The law is specified by an explicit
Gaussian integral independent of the volume and coupling.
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
private theorem Window.free_second (W : Window N L β p) (i : ι) :
    Integrable (fun ω => (W.free ω i) ^ 2) W.P ∧
    (∫ ω, (W.free ω i) ^ 2 ∂W.P) ≤ (((N ^ 2 - 1 : ℕ) : ℝ) + 1) ^ 2 := by
  let D := N ^ 2 - 1
  have hi := integrable_gaussianHalfNormSq_mul D (W.v i) (W.v i)
  simp only [Window.free, gaussianEnergies, fun t : ℝ => sq t]
  refine ⟨W.mp.integrable_comp_of_integrable hi, ?_⟩
  rw [transported_integral W.mp hi]
  have hw := cov_gaussianHalfNormSq_eq_wick D (W.v i) (W.v i)
  rw [integral_gaussianHalfNormSq, W.gram, maxwell_entry_diag] at hw
  simp_rw [fun t : ℝ => sq t, W.gram, maxwell_entry_diag] at hw
  change _ ≤ ((D : ℝ) + 1) * (D + 1)
  nlinarith only [hw, Nat.cast_nonneg (α := ℝ) D, sq_nonneg (D : ℝ)]

private theorem Window.test_bound (W : Window N L β p)
    {s C : ℝ} (hs : 0 < s) (h1 : s ≤ 1)
    (hi : ∀ i, Integrable (fun ω => (W.actual ω i - W.free ω i) ^ 2) W.P)
    (hw : ∑ i, W.squareCost i ≤ (Fintype.card ι : ℝ) * (C * s ^ 2))
    {F : (ι → ℝ) → ℝ} (hF : QuadraticTest F) :
    |wilsonExpectation N L β (fun U => F (windowEnergy β p U)) - maxwellTest N p F| ≤
      (Fintype.card ι : ℝ) * ((1 + (((N ^ 2 - 1 : ℕ) : ℝ) + 1) ^ 2 + C) * s) := by
  rw [← W.law F hF.continuous, ← W.gaussian_law hF.continuous]
  refine (integral_test_le hF W.actual_meas W.free_meas (fun i => (W.free_second i).1)
    hi hs h1).trans ?_
  let M := (((N ^ 2 - 1 : ℕ) : ℝ) + 1) ^ 2
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun i =>
    s * (1 + M) + W.squareCost i / s) fun i _ =>
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (W.free_second i).2) hs.le) le_rfl).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  have hdiv : (∑ i, W.squareCost i) / s ≤ (Fintype.card ι : ℝ) * (C * s) := by
    rw [div_le_iff₀ hs, mul_assoc, mul_assoc, ← sq]
    exact hw
  refine (add_le_add le_rfl hdiv).trans_eq ?_
  unfold M
  ring

/-- Quantitative joint approximation for every quadratic test in a
periodic window. All-even tori and sufficiently large general tori
use the same constants. -/
theorem joint_finite (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop, ∃ m : ℕ,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ((∀ i, Even (L i)) ∨ (∀ i, m ≤ L i)) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b) {F : (ι → ℝ) → ℝ}, QuadraticTest F →
        |wilsonExpectation N L β (fun U => F (windowEnergy β p U)) - maxwellTest N p F| ≤
          (Fintype.card ι : ℝ) * (C * rate β) := by
  obtain ⟨C, hc, hj⟩ := joint_square hN
  refine ⟨1 + (((N ^ 2 - 1 : ℕ) : ℝ) + 1) ^ 2 + C, by positivity, ?_⟩
  filter_upwards [hj, eventually_gt_atTop (Real.exp 1),
    rate_tendsto.eventually (Iic_mem_nhds zero_lt_one)] with β hβ he h1
  obtain ⟨m, hm⟩ := hβ
  refine ⟨m, ?_⟩
  intro L inst hL hp b hb ι instι p F hF
  obtain ⟨W, hi, hw⟩ := hm L hL hp hb p
  exact W.test_bound (rate_positive he) h1 hi hw hF

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
