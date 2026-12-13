module

public import TruthMines.PlanarSlicing.Uniform

/-!
# Transport and sliced transport

Use Kantorovich duality on two compact spaces, the closed unit disk
and the closed interval. The tests in the supremum are all pairs of
continuous real functions satisfying the cost inequality. The full
distance uses the quadratic cost. On projections we also allow other
continuous nonnegative costs of the displacement.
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

structure Charge where
  fee : ℝ → ℝ
  continuous : ContinuousOn fee (Icc 0 2)
  nonneg : ∀ d, 0 ≤ d → 0 ≤ fee d
  bound : ℝ
  le : ∀ d, 0 ≤ d → d ≤ 2 → fee d ≤ bound

def quadratic : Charge where
  fee d := d^2
  continuous := by fun_prop
  nonneg _ _ := sq_nonneg _
  bound := 4
  le _ hd h2 := (pow_le_pow_left₀ hd h2 2).trans (by norm_num)

structure Potentials (A : Type*) [MetricSpace A] (c : Charge := quadratic) where
  left : C(A, ℝ)
  right : C(A, ℝ)
  feasible : ∀ x y, left x + right y ≤ c.fee (dist x y)

instance {A : Type*} [MetricSpace A] {c : Charge} : Inhabited (Potentials A c) :=
  ⟨0, 0, by intro x y; simpa using c.nonneg (dist x y) dist_nonneg⟩

variable {A : Type*} [MetricSpace A]

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def payoff {c : Charge} (X : Disk → A) (p : Potentials A c) :=
  (∫ x, p.left (X x) ∂μ) + ∫ y, p.right (X y) ∂ν

/-- Cost of transport between the images by X. -/
def cost (X : Disk → A) (c : Charge := quadratic) := ⨆ p : Potentials A c, payoff μ ν X p

lemma payoff_le {c : Charge} {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2)
    (p : Potentials A c) : payoff μ ν X p ≤ c.bound := by
  have hi : Integrable (fun x => p.left (X x)) μ := disk_int (p.left.continuous.comp hc)
  have hj : Integrable (fun y => p.right (X y)) ν := disk_int (p.right.continuous.comp hc)
  have h (x y : Disk) : p.left (X x) + p.right (X y) ≤ c.bound :=
    (p.feasible ..).trans (c.le _ dist_nonneg (hd x y))
  have h' (x : Disk) : p.left (X x) ≤ c.bound - ∫ y, p.right (X y) ∂ν := by
    have H := integral_mono hj (integrable_const (c.bound - p.left (X x)))
      (fun y => by dsimp; linarith [h x y])
    simp only [integral_const, probReal_univ, one_smul] at H
    linarith
  have H := integral_mono hi (integrable_const _) h'
  simp only [integral_const, probReal_univ, one_smul] at H
  exact add_le_of_le_sub_right H

lemma payoff_bdd {c : Charge} {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    BddAbove (range (payoff μ ν (c := c) X)) := ⟨c.bound, forall_mem_range.mpr (payoff_le μ ν hc hd)⟩

lemma cost_nonneg {c : Charge} {X : Disk → A} (hc : Continuous X) (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    0 ≤ cost μ ν X c := by
  have h := le_ciSup (payoff_bdd μ ν hc hd) (default : Potentials A c)
  exact le_trans (show 0 ≤ payoff μ ν X (default : Potentials A c) by simp [payoff, default]) h

/-- Full squared distance in the plane. -/
def full := cost μ ν id

/-- Cost of transport for the projections onto one line. -/
def projectionCost (c : Charge) (z : ℂ) := cost μ ν (project z) c

/-- Average projected transport cost. -/
def slicedCost (c : Charge) := ∫ z, projectionCost μ ν c z ∂directions

section
variable (c : Charge)

lemma projectionCost_bdd (z : ℂ) : BddAbove (range (payoff μ ν (c := c) (project z))) :=
  payoff_bdd μ ν (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..)

lemma projectionCost_nonneg (z : ℂ) : 0 ≤ projectionCost μ ν c z :=
  cost_nonneg μ ν (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..)

lemma projectionCost_le (z : ℂ) : projectionCost μ ν c z ≤ c.bound :=
  ciSup_le fun p => payoff_le μ ν
    (project_continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ _ => segment_diam ..) p

lemma measurable_projectionCost : Measurable (projectionCost μ ν c) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun p z => payoff μ ν (project z) p)
    (projectionCost_bdd μ ν c)
  intro p
  apply Continuous.lowerSemicontinuous
  exact (disk_average μ (f := fun z x => p.left (project z x))
    (p.left.continuous.comp project_continuous)).add
    (disk_average ν (f := fun z x => p.right (project z x))
      (p.right.continuous.comp project_continuous))

lemma projectionCost_int : Integrable (projectionCost μ ν c) directions :=
  Integrable.of_bound (measurable_projectionCost μ ν c).aestronglyMeasurable c.bound
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (projectionCost_nonneg ..)]
      exact projectionCost_le ..)

lemma slicedCost_nonneg : 0 ≤ slicedCost μ ν c := integral_nonneg (projectionCost_nonneg μ ν c)

end

/-- Squared distance between projections on one line. -/
def projected := projectionCost μ ν quadratic

/-- The average of squared line distances, i.e. the square of SW₂. -/
def sliced := slicedCost μ ν quadratic

lemma projected_bdd (z : ℂ) : BddAbove (range (payoff μ ν (c := quadratic) (project z))) :=
  projectionCost_bdd μ ν quadratic z

lemma projected_nonneg (z : ℂ) : 0 ≤ projected μ ν z := projectionCost_nonneg μ ν quadratic z

lemma projected_le (z : ℂ) : projected μ ν z ≤ 4 := projectionCost_le μ ν quadratic z

lemma measurable_projected : Measurable (projected μ ν) := measurable_projectionCost μ ν quadratic

lemma projected_int : Integrable (projected μ ν) directions := projectionCost_int μ ν quadratic

lemma sliced_nonneg : 0 ≤ sliced μ ν := slicedCost_nonneg μ ν quadratic

end TruthMines.PlanarSlicing
