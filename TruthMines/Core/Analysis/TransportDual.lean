module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kantorovich dual costs on compact spaces of diameter at most two

The source measures can be on a different compact space from the
target, in which case both are pushed forward by the same map.
-/

@[expose] public section

open Set Metric MeasureTheory Real

noncomputable section

namespace TruthMines.Core.Analysis.TransportDual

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

variable {B : Type*} [MetricSpace B] [MeasurableSpace B] (μ ν : Measure B)

def payoff {c : Charge} (X : B → A) (p : Potentials A c) :=
  (∫ x, p.left (X x) ∂μ) + ∫ y, p.right (X y) ∂ν

/-- Cost of transport between the images by X. -/
def cost (X : B → A) (c : Charge := quadratic) := ⨆ p : Potentials A c, payoff μ ν X p

variable [CompactSpace B] [BorelSpace B] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma compact_int {ρ : Measure B} [IsFiniteMeasure ρ] {f : B → ℝ} (hf : Continuous f) :
    Integrable f ρ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma payoff_le {c : Charge} {X : B → A} (hc : Continuous X)
    (hd : ∀ x y, dist (X x) (X y) ≤ 2)
    (p : Potentials A c) : payoff μ ν X p ≤ c.bound := by
  have hi : Integrable (fun x => p.left (X x)) μ := compact_int (p.left.continuous.comp hc)
  have hj : Integrable (fun y => p.right (X y)) ν := compact_int (p.right.continuous.comp hc)
  have h (x y : B) : p.left (X x) + p.right (X y) ≤ c.bound :=
    (p.feasible ..).trans (c.le _ dist_nonneg (hd x y))
  have h' (x : B) : p.left (X x) ≤ c.bound - ∫ y, p.right (X y) ∂ν := by
    have H := integral_mono hj (integrable_const (c.bound - p.left (X x)))
      (fun y => by dsimp; linarith [h x y])
    simp only [integral_const, probReal_univ, one_smul] at H
    linarith
  have H := integral_mono hi (integrable_const _) h'
  simp only [integral_const, probReal_univ, one_smul] at H
  exact add_le_of_le_sub_right H

lemma payoff_bdd {c : Charge} {X : B → A} (hc : Continuous X)
    (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    BddAbove (range (payoff μ ν (c := c) X)) := ⟨c.bound, forall_mem_range.mpr (payoff_le μ ν hc hd)⟩

lemma cost_nonneg {c : Charge} {X : B → A} (hc : Continuous X)
    (hd : ∀ x y, dist (X x) (X y) ≤ 2) :
    0 ≤ cost μ ν X c := by
  have h := le_ciSup (payoff_bdd μ ν hc hd) (default : Potentials A c)
  exact le_trans (show 0 ≤ payoff μ ν X (default : Potentials A c) by simp [payoff, default]) h

theorem cost_le {c : Charge} {X : B → A} (hc : Continuous X)
    (hd : ∀ x y, dist (X x) (X y) ≤ 2) : cost μ ν X c ≤ c.bound :=
  ciSup_le fun p => payoff_le μ ν hc hd p

theorem measurable_cost {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    [LocallyCompactSpace T] [MeasurableSpace T] [BorelSpace T] (c : Charge)
    {X : T → B → A} (hc : Continuous (Function.uncurry X))
    (hd : ∀ t x y, dist (X t x) (X t y) ≤ 2) :
    Measurable (fun t => cost μ ν (X t) c) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun p t => payoff μ ν (X t) p)
    (fun t => payoff_bdd μ ν (hc.comp (continuous_const.prodMk continuous_id)) (hd t))
  intro p
  apply Continuous.lowerSemicontinuous
  unfold payoff
  apply Continuous.add
  · simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun t x => p.left (X t x)) (p.left.continuous.comp hc) isCompact_univ)
  · simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun t x => p.right (X t x)) (p.right.continuous.comp hc) isCompact_univ)

end TruthMines.Core.Analysis.TransportDual
