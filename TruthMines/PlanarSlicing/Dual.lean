module

public import TruthMines.PlanarSlicing.Uniform

/-!
# Quadratic transport and sliced quadratic transport

Use Kantorovich duality on two compact spaces, the closed unit disk
and the closed interval. The tests in the supremum are all pairs of
continuous real functions satisfying the quadratic cost inequality.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

abbrev Disk := ↥(closedBall (0 : ℂ) 1)

abbrev Segment := ↥(Icc (-1 : ℝ) 1)

lemma disk_bound (x : Disk) : ‖(x:ℂ)‖ ≤ 1 := by
  simpa only [mem_closedBall, dist_zero_right] using x.property

lemma disk_diam (x y : Disk) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq]
  exact (dist_le_norm_add_norm ..).trans (by linarith [disk_bound x, disk_bound y])

lemma segment_diam (x y : Segment) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]

/-- Clipping only extends the parameter off the unit circle. -/
def project (z : ℂ) (x : Disk) : Segment :=
  ⟨min 1 (max (-1) ⟪(x:ℂ),z⟫), le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

lemma project_unit {z : ℂ} (hz : ‖z‖ = 1) (x : Disk) : (project z x : ℝ) = ⟪(x:ℂ),z⟫ := by
  have hb : |⟪(x:ℂ),z⟫| ≤ 1 := (abs_real_inner_le_norm (x:ℂ) z).trans (by
    rw [hz, mul_one]; exact disk_bound x)
  simp only [project, max_eq_right (abs_le.mp hb).1, min_eq_right (abs_le.mp hb).2]

lemma project_continuous : Continuous (Function.uncurry project) := by
  unfold Function.uncurry project
  fun_prop

lemma disk_int {μ : Measure Disk} [IsFiniteMeasure μ] {f : Disk → ℝ} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma disk_average {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] (μ : Measure Disk) [IsFiniteMeasure μ] {f : T → Disk → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous fun t => ∫ x, f t x ∂μ := by
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ)

structure Potentials (A : Type*) [MetricSpace A] where
  left : C(A, ℝ)
  right : C(A, ℝ)
  feasible : ∀ x y, left x + right y ≤ dist x y ^ 2

instance {A : Type*} [MetricSpace A] : Inhabited (Potentials A) :=
  ⟨0, 0, by intro x y; simp⟩

variable {A : Type*} [MetricSpace A]

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def payoff (X : Disk → A) (p : Potentials A) :=
  (∫ x, p.left (X x) ∂μ) + ∫ y, p.right (X y) ∂ν

/-- Squared two-Wasserstein distance between the images by X. -/
def cost (X : Disk → A) := ⨆ p, payoff μ ν X p

lemma payoff_le {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2)
    (p : Potentials A) : payoff μ ν X p ≤ 4 := by
  have hi : Integrable (fun x => p.left (X x)) μ := disk_int (p.left.continuous.comp hc)
  have hj : Integrable (fun y => p.right (X y)) ν := disk_int (p.right.continuous.comp hc)
  have h (x y : Disk) : p.left (X x) + p.right (X y) ≤ 4 :=
    (p.feasible ..).trans ((pow_le_pow_left₀ dist_nonneg (hd x y) 2).trans (by norm_num))
  have h' (x : Disk) : p.left (X x) ≤ 4 - ∫ y, p.right (X y) ∂ν := by
    have H := integral_mono hj (integrable_const (4 - p.left (X x)))
      (fun y => by dsimp; linarith [h x y])
    simp only [integral_const, probReal_univ, one_smul] at H
    linarith
  have H := integral_mono hi (integrable_const _) h'
  simp only [integral_const, probReal_univ, one_smul] at H
  exact add_le_of_le_sub_right H

lemma payoff_bdd {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    BddAbove (range (payoff μ ν X)) := ⟨4, forall_mem_range.mpr (payoff_le μ ν hc hd)⟩

lemma cost_nonneg {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    0 ≤ cost μ ν X := by
  have h := le_ciSup (payoff_bdd μ ν hc hd) (default : Potentials A)
  exact le_trans (show 0 ≤ payoff μ ν X (default : Potentials A) by simp [payoff, default]) h

/-- Full squared distance in the plane. -/
def full := cost μ ν id

/-- Squared distance between projections on one line. -/
def projected (z : ℂ) := cost μ ν (project z)

/-- The average of squared line distances, i.e. the square of SW₂. -/
def sliced := ∫ z, projected μ ν z ∂directions

lemma projected_bdd (z : ℂ) : BddAbove (range (payoff μ ν (project z))) :=
  payoff_bdd μ ν (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..)

lemma projected_nonneg (z : ℂ) : 0 ≤ projected μ ν z :=
  cost_nonneg μ ν (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..)

lemma projected_le (z : ℂ) : projected μ ν z ≤ 4 :=
  ciSup_le fun p => payoff_le μ ν
    (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..) p

lemma measurable_projected : Measurable (projected μ ν) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun p z => payoff μ ν (project z) p) (projected_bdd μ ν)
  intro p
  apply Continuous.lowerSemicontinuous
  exact (disk_average μ (f := fun z x => p.left (project z x))
    (p.left.continuous.comp project_continuous)).add
    (disk_average ν (f := fun z x => p.right (project z x))
      (p.right.continuous.comp project_continuous))

lemma projected_int : Integrable (projected μ ν) directions :=
  Integrable.of_bound (measurable_projected μ ν).aestronglyMeasurable 4
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (projected_nonneg ..)]
      exact projected_le ..)

lemma sliced_nonneg : 0 ≤ sliced μ ν := integral_nonneg (projected_nonneg μ ν)

end TruthMines.PlanarSlicing
