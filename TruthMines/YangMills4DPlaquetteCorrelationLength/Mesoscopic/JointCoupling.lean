module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GaussianLaw
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Window

/-!
# Simultaneous approximation of plaquette energies in a growing window

Every real test with Lipschitz constant one for the sum metric has expectation
error at most the number of observations times a vanishing rate. No bound on
the test or restriction on the relative orientations is imposed.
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

/-- The test class for the Wasserstein-1 comparison with sum cost. -/
def SumLipschitz (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, |F x - F y| ≤ ∑ i, |x i - y i|

theorem SumLipschitz.continuous {F : (ι → ℝ) → ℝ} (h : SumLipschitz F) :
    Continuous F := by
  apply LipschitzWith.continuous (K := (Fintype.card ι : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  refine (h x y).trans ?_
  have hl : ∀ i : ι, |x i - y i| ≤ dist x y := by
    intro i
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)

private theorem integral_test_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ι → ℝ}
    {F : (ι → ℝ) → ℝ} (h : SumLipschitz F)
    (hx : ∀ i, Integrable (fun ω => X ω i) P)
    (hy : ∀ i, Integrable (fun ω => Y ω i) P) :
    |(∫ ω, F (X ω) ∂P) - (∫ ω, F (Y ω) ∂P)| ≤
      ∑ i, ∫ ω, |X ω i - Y ω i| ∂P := by
  have htest (Z : Ω → ι → ℝ) (hz : ∀ i, Integrable (fun ω => Z ω i) P) :
      Integrable (fun ω => F (Z ω)) P := by
    have hm : AEMeasurable Z P := aemeasurable_pi_iff.mpr fun i => (hz i).aemeasurable
    refine ((integrable_const |F 0|).add
      (integrable_finsetSum Finset.univ fun i _ => (hz i).abs)).mono'
        (h.continuous.measurable.comp_aemeasurable hm).aestronglyMeasurable ?_
    filter_upwards with ω
    have hl := h (Z ω) 0
    simp only [Pi.zero_apply, sub_zero] at hl
    simp only [Real.norm_eq_abs, Pi.add_apply]
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hl).1, (abs_le.mp hl).2, le_abs_self (F 0),
      neg_le_abs (F 0)]
  have hd (i : ι) : Integrable (fun ω => |X ω i - Y ω i|) P := ((hx i).sub (hy i)).abs
  rw [← integral_sub (htest X hx) (htest Y hy), ← integral_finsetSum Finset.univ fun i _ => hd i]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_finsetSum Finset.univ fun i _ => hd i) (Eventually.of_forall fun ω => h _ _)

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

private theorem Window.test_bound (W : Window N L β p) (hN : 1 ≤ N)
    {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : t ≤ s)
    (hcost : ∑ i, W.cost i ≤ (Fintype.card ι : ℝ) * (t * s))
    {F : (ι → ℝ) → ℝ} (hF : SumLipschitz F) :
    |wilsonExpectation N L β (fun U => F (windowEnergy β p U)) - maxwellTest N p F| ≤
      (Fintype.card ι : ℝ) * ((((N ^ 2 - 1 : ℕ) : ℝ) + 1) * s) := by
  let D := N ^ 2 - 1
  let X := fun ω i => energy (W.u i ω)
  let Y := fun ω => gaussianEnergies D W.v (W.Z ω)
  have hx (i : ι) : Integrable (fun ω => X ω i) W.P := by
    unfold X energy
    apply Integrable.const_mul
    refine Integrable.of_bound (measurable_hsNormSq_of_entries
      (W.u_meas i)).aestronglyMeasurable (4 * N * β) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
    exact W.u_bound _ _
  have hy (i : ι) : Integrable (fun ω => Y ω i) W.P :=
    W.mp.integrable_comp_of_integrable (integrable_gaussianHalfNormSq D (W.v i))
  rw [← W.law F hF.continuous, ← W.gaussian_law hF.continuous]
  have hl (i : ι) : (∫ ω, |X ω i - Y ω i| ∂W.P) ≤ s * D + W.cost i / s :=
    energy_l1 hN W.mp (continuous_suLinearPlaquetteMap N) (hsNormSq_suLinearPlaquetteMap hN)
      (W.u_meas i) (W.u_bound i) (W.row_norm i) hs hs1
  refine (integral_test_le (X := X) (Y := Y) hF hx hy).trans
    ((Finset.sum_le_sum (fun i _ => hl i)).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div]
  have hdiv : (∑ i, W.cost i) / s ≤ (Fintype.card ι : ℝ) * t := by
    rw [div_le_iff₀ hs, mul_assoc]
    exact hcost
  unfold D
  linarith only [hdiv, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- Quantitative joint weak-coupling approximation in growing four-dimensional
windows on periodic tori of arbitrary parity. -/
theorem joint_finite (hN : 2 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (L : Fin 4 → ℕ) [∀ i, NeZero (L i)], (∀ i, 8 * tileScale β + 8 ≤ L i) →
      ∀ {b : Fin 4 → ℕ}, (∀ i, 2 * b i ≤ tileScale β) →
      ∀ {ι : Type} [Fintype ι] (p : ι → BoxPlaquette b) {F : (ι → ℝ) → ℝ}, SumLipschitz F →
        |wilsonExpectation N L β (fun U => F (windowEnergy β p U)) - maxwellTest N p F| ≤
          (Fintype.card ι : ℝ) * (C * rate β) := by
  obtain ⟨R, hR, hj⟩ := joint_curvature hN
  have hRp : 0 < R := zero_lt_one.trans_le hR
  refine ⟨(((N ^ 2 - 1 : ℕ) : ℝ) + 1) * R, by positivity, ?_⟩
  filter_upwards [hj] with β hβ
  obtain ⟨he, _, hs, h⟩ := hβ
  intro L inst hL b hb ι instι p F hF
  obtain ⟨W, hw⟩ := h L hL hb p
  have hp := rate_positive he
  have ht := (scale_le_rate he).trans (le_mul_of_one_le_left hp.le hR)
  have hs' : R * rate β ≤ 1 := by linarith only [hs]
  rw [mul_assoc _ R]
  exact W.test_bound (by omega) (mul_pos hRp hp) hs' ht hw hF

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
