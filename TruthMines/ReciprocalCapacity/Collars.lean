module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# A geometric capacity for critical potentials

The cost of a closed set is the sum of the masses of its dyadic
neighbourhoods. The criterion asks for closed sets of finite cost with
arbitrarily small complement in the reference measure.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

def radius (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_le_one (n : ℕ) : radius n ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

def factor (d n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n) ^ d

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Expected number of dyadic neighbourhoods of the set containing the point. -/
def cost (μ : Measure X) (F : Set X) : ℝ≥0∞ :=
  ∑' n : ℕ, μ (thickening (radius n) F)

/-- A criterion involving only neighbourhood masses and exceptional volumes. -/
def Capacity (μ σ : Measure X) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Set X, IsClosed F ∧ σ Fᶜ < ε ∧ cost μ F < ∞

/-- The dyadic potential at the dimension of the reference measure. -/
def potential (d : ℕ) (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∑' n : ℕ, factor d n * μ (ball x (radius n))

/-- Uniform volume bounds only at the radii used in the proof. -/
structure Regular (d : ℕ) (σ : Measure X) (c C : ℝ≥0∞) : Prop where
  pos : 0 < c
  finite : C < ∞
  lower : ∀ x n, c + c ≤ factor d n * σ (ball x (radius n))
  upper : ∀ x n, factor d n * σ (ball x (4 * radius n)) ≤ C

private def window (r : ℝ) (x y : X) : ℝ≥0∞ :=
  (ball x r).indicator 1 y

private lemma measurable_window (r : ℝ) :
    Measurable (Function.uncurry (window (X := X) r)) := by
  have he : Function.uncurry (window (X := X) r) =
      {p : X × X | dist p.2 p.1 < r}.indicator 1 := by
    ext ⟨x,y⟩
    simp [window, Set.indicator, mem_ball]
  rw [he]
  exact measurable_one.indicator (measurableSet_lt
    (measurable_snd.dist measurable_fst) measurable_const)

omit [SecondCountableTopology X] in
private lemma integral_window (μ : Measure X) (r : ℝ) (x : X) :
    ∫⁻ y, window r x y ∂μ = μ (ball x r) :=
  lintegral_indicator_one measurableSet_ball

lemma measurable_ball_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ (ball x r)) := by
  simp_rw [← integral_window]
  exact (measurable_window r).lintegral_prod_right

lemma measurable_potential (μ : Measure X) [SFinite μ] (d : ℕ) :
    Measurable (potential d μ) :=
  Measurable.tsum (fun n => measurable_const.mul (measurable_ball_mass μ (radius n)))

lemma mass_swap (μ σ : Measure X) [SFinite μ] [SFinite σ] (r : ℝ) :
    ∫⁻ x, μ (ball x r) ∂σ = ∫⁻ x, σ (ball x r) ∂μ := by
  have hs : ∀ x y : X, window r x y = window r y x := by
    intro x y
    simp [window, Set.indicator, mem_ball, dist_comm]
  simp_rw [← integral_window]
  rw [lintegral_lintegral_swap (measurable_window r).aemeasurable]
  exact lintegral_congr fun y => lintegral_congr fun x => hs x y

lemma integral_potential (μ σ : Measure X) [SFinite μ] [SFinite σ] (d : ℕ) :
    ∫⁻ x, potential d μ x ∂σ =
      ∑' n, ∫⁻ y, factor d n * σ (ball y (radius n)) ∂μ := by
  unfold potential
  rw [lintegral_tsum (f := fun n x => factor d n * μ (ball x (radius n))) (fun n =>
    (measurable_const.mul (measurable_ball_mass μ (radius n))).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_const_mul _ (measurable_ball_mass μ _), mass_swap,
    lintegral_const_mul _ (measurable_ball_mass σ _)]

variable {μ σ : Measure X} [SFinite μ] [SFinite σ] {d : ℕ} {c C : ℝ≥0∞}

theorem integral_le_cost (h : Regular d σ c C) (μ : Measure X) [SFinite μ] (F : Set X) :
    ∫⁻ x in F, potential d μ x ∂σ ≤ C * cost μ F := by
  rw [integral_potential, cost, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← lintegral_indicator_one (μ := μ) isOpen_thickening.measurableSet,
    ← lintegral_const_mul _ (measurable_one.indicator isOpen_thickening.measurableSet)]
  refine lintegral_mono fun x => ?_
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hx : x ∈ thickening (radius n) F
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    apply le_trans _ (h.upper x n)
    exact mul_le_mul_right (measure_mono <| inter_subset_left.trans
      (ball_subset_ball (by have := radius_pos n; linarith))) _
  · rw [indicator_of_notMem hx, mul_zero]
    have he : ball x (radius n) ∩ F = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy => hx ?_
      exact mem_thickening_iff.mpr ⟨y,hy.2, by rw [dist_comm]; exact hy.1⟩
    simp [he]

end TruthMines.ReciprocalCapacity
