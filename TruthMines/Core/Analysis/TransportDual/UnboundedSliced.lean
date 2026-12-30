/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.TransportDual.Sliced
public import TruthMines.Core.MeasureTheory.WeakMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Sliced first distances for unbounded Euclidean measures
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.MeasureTheory.WeakMoment
open scoped RealInnerProductSpace

section DistanceDefs

variable {d : ℕ}

structure Probe (d : ℕ) where
  f : Space d → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ dist x y

variable (μ ν : Measure (Space d)) (V : Submodule ℝ (Space d))

def mean (p : Probe d) (g : Orth d) := ∫ x, p.f (project V g x) ∂μ

/-- Kantorovich–Rubinstein dual form with the additive constant fixed at zero. -/
def direction (g : Orth d) := ⨆ p, mean μ V p g - mean ν V p g

/-- Haar average, with the usual Euclidean distance on every target. -/
def average := ∫ g, direction μ ν V g ∂orthHaar d

end DistanceDefs

/-- The tail coefficient bounds each marginal. -/
def Tails {d : ℕ} (μ : Measure (Space d)) (q M : ℝ) : Prop :=
  Weak μ (fun x => ‖x‖) q M

section DistanceBounds

variable {d : ℕ}

instance : Inhabited (Probe d) := ⟨fun _ => 0,rfl,by simp [dist_nonneg]⟩

@[fun_prop] lemma Probe.cont (p : Probe d) : Continuous p.f := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using p.lip x y

lemma Probe.bound (p : Probe d) (x : Space d) : ‖p.f x‖ ≤ ‖x‖ := by
  simpa [p.zero,Real.norm_eq_abs] using p.lip x 0

@[fun_prop] lemma project_cont {X : Type*} [TopologicalSpace X] {g : X → Orth d} {u : X → Space d}
    (V : Submodule ℝ (Space d)) (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun t => project V (g t) (u t)) :=
  Vᗮ.starProjection.continuous.comp (continuous_orthApply.comp (hg.prodMk hu))

variable (μ ν : Measure (Space d)) (V : Submodule ℝ (Space d))

def First := Integrable (fun x => ‖x‖) μ

variable {μ ν}

lemma First.probe (h : First μ) (p : Probe d) (g : Orth d) :
    Integrable (fun x => p.f (project V g x)) μ :=
  Integrable.mono' h (by fun_prop)
    (ae_of_all _ fun x => (p.bound _).trans (project_bound ..))

lemma First.mean_cont (h : First μ) (p : Probe d) : Continuous (mean μ V p) := by
  have : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) := by
    change FirstCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  have : FirstCountableTopology (Orth d) := by
    change FirstCountableTopology ((↑(Matrix.orthogonalGroup (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ)))
    infer_instance
  unfold mean
  exact continuous_of_dominated (fun g => by fun_prop)
    (fun g => ae_of_all _ fun x => (p.bound _).trans (project_bound ..)) h
    (ae_of_all _ fun x => by fun_prop)

lemma First.mean_bound (h : First μ) (p : Probe d) (g : Orth d) :
    |mean μ V p g| ≤ ∫ x, ‖x‖ ∂μ := by
  refine (abs_integral_le_integral_abs ..).trans ?_
  apply integral_mono (h.probe V p g).abs h
  exact fun x => by dsimp only; rw [← Real.norm_eq_abs]; exact (p.bound _).trans (project_bound ..)

variable (hμ : First μ) (hν : First ν)
include hμ hν

lemma pair_bound (p : Probe d) (g : Orth d) : mean μ V p g - mean ν V p g ≤
    (∫ x, ‖x‖ ∂μ) + ∫ x, ‖x‖ ∂ν := by
  linarith [(abs_le.mp (hμ.mean_bound V p g)).2, (abs_le.mp (hν.mean_bound V p g)).1]

lemma pair_bdd (g : Orth d) : BddAbove (range fun p => mean μ V p g - mean ν V p g) :=
  ⟨_,forall_mem_range.mpr fun p => pair_bound V hμ hν p g⟩

lemma direction_le (g : Orth d) : direction μ ν V g ≤
    (∫ x, ‖x‖ ∂μ) + ∫ x, ‖x‖ ∂ν := ciSup_le fun p => pair_bound V hμ hν p g

lemma direction_nn (g : Orth d) : 0 ≤ direction μ ν V g := by
  refine le_trans ?_ (le_ciSup (pair_bdd V hμ hν g) (default : Probe d))
  simp [mean,default]

lemma direction_int : Integrable (direction μ ν V) (orthHaar d) := by
  have hc : LowerSemicontinuous (direction μ ν V) :=
    lowerSemicontinuous_ciSup (f := fun p g => mean μ V p g - mean ν V p g)
      (pair_bdd V hμ hν) fun p =>
        ((hμ.mean_cont V p).sub (hν.mean_cont V p)).lowerSemicontinuous
  apply Integrable.of_bound hc.measurable.aestronglyMeasurable
    ((∫ x, ‖x‖ ∂μ) + ∫ x, ‖x‖ ∂ν)
  exact ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (direction_nn V hμ hν g)]
    exact direction_le V hμ hν g

lemma average_nn : 0 ≤ average μ ν V := integral_nonneg (direction_nn V hμ hν)

end DistanceBounds

section NormTails

variable {d : ℕ} {q M A p : ℝ}

lemma Tails.first {ρ : Measure (Space d)} [IsProbabilityMeasure ρ]
    (h : Tails ρ q M) (hq : 1 < q) : First ρ :=
  (two_bounds (by fun_prop) (fun _ => norm_nonneg _) zero_lt_one hq
    (Weak.trivial ρ _) h (by norm_num : (0:ℝ) < 1)).1

/-- A bound for the ordinary moment implies the tail hypothesis. -/
lemma Tails.of_moment {d : ℕ} {ρ : Measure (Space d)} [IsProbabilityMeasure ρ]
    (hp : 0 < p) (hf : Integrable (fun x : Space d => ‖x‖^p) ρ) (hA : ∫ x, ‖x‖^p ∂ρ ≤ A) :
    Tails ρ p A := by
  intro t ht
  have hn : 0 ≤ᵐ[ρ] fun x : Space d => ‖x‖^p := ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg x) _
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg hn hf (t^p)).trans hA)
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun _ hx =>
    Real.rpow_le_rpow ht.le hx hp.le)) (by positivity)

lemma Tails.point {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (h : Tails μ q 0) : μ = Measure.dirac 0 := by
  have he : id =ᵐ[μ] fun _ => (0 : Space d) := by
    filter_upwards [Weak.zero h (fun _ => norm_nonneg _)] with x hx
    exact norm_eq_zero.mp hx
  simpa [Measure.map_const] using Measure.map_congr he

end NormTails

end TruthMines.Core.Analysis.SlicedTransport
