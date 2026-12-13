module

public import TruthMines.MomentSlicing.Inverse

/-!
# Sliced first distances on unbounded Euclidean space
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

variable {d : ℕ}

structure Probe (d : ℕ) where
  f : Space d → ℝ
  zero : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ dist x y

instance : Inhabited (Probe d) := ⟨fun _ => 0,rfl,by simp [dist_nonneg]⟩

@[fun_prop] lemma Probe.cont (p : Probe d) : Continuous p.f := by
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using p.lip x y

lemma Probe.bound (p : Probe d) (x : Space d) : ‖p.f x‖ ≤ ‖x‖ := by
  simpa [p.zero,Real.norm_eq_abs] using p.lip x 0

@[fun_prop] lemma project_cont {X : Type*} [TopologicalSpace X] {g : X → Orth d} {u : X → Space d}
    (V : Submodule ℝ (Space d)) (hg : Continuous g) (hu : Continuous u) :
    Continuous (fun t => project V (g t) (u t)) :=
  Vᗮ.starProjection.continuous.comp (back_cont hg hu)

variable (μ ν : Measure (Space d)) (V : Submodule ℝ (Space d))

def mean (p : Probe d) (g : Orth d) := ∫ x, p.f (project V g x) ∂μ

/-- Kantorovich–Rubinstein duality with the additive constant fixed at zero. -/
def direction (g : Orth d) := ⨆ p, mean μ V p g - mean ν V p g

/-- Haar average, with the usual Euclidean distance on every target. -/
def average := ∫ g, direction μ ν V g ∂orthHaar d

def First := Integrable (fun x => ‖x‖) μ

variable {μ ν}

lemma First.probe (h : First μ) (p : Probe d) (g : Orth d) :
    Integrable (fun x => p.f (project V g x)) μ :=
  Integrable.mono' h (by fun_prop)
    (ae_of_all _ fun x => (p.bound _).trans (project_bound ..))

lemma First.mean_cont (h : First μ) (p : Probe d) : Continuous (mean μ V p) := by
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

end TruthMines.MomentSlicing
