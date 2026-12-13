module

public import TruthMines.FourierCritical.Upper
public import TruthMines.SlicingSharpness.Parameters

/-!
# A moment with an arbitrary nondecreasing weight
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

/-- The weight only enters for radii at least one. -/
structure Profile where
  w : ℝ → ℝ
  mono : Monotone w
  one : w 1 = 1

variable {d : ℕ} {p : ℝ}

lemma unit_le_radius (i : ℕ) : 1 ≤ radius i := one_le_pow₀ (by norm_num)

namespace Profile

variable (W : Profile)

def atLevel (i : ℕ) := W.w (radius i)

lemma level_mono : Monotone W.atLevel := fun _ _ h => W.mono (radius_mono h)

lemma level_ge (i : ℕ) : 1 ≤ W.atLevel i := W.one.ge.trans (W.mono (unit_le_radius _))

lemma level_pos (i : ℕ) : 0 < W.atLevel i := zero_lt_one.trans_le (W.level_ge i)

@[simp] lemma level_zero : W.atLevel 0 = 1 := by simp [atLevel,radius,W.one]

def cost (p : ℝ) (x : Space d) := ‖x‖^p * W.w (max 1 ‖x‖)

def Fits (p : ℝ) (μ : Measure (Space d)) : Prop :=
  Integrable (W.cost p) μ ∧ ∫ x, W.cost p x ∂μ ≤ 1

lemma weight_ge (r : ℝ) : 1 ≤ W.w (max 1 r) := W.one.ge.trans (W.mono (le_max_left ..))

lemma unweighted (p : ℝ) (x : Space d) : ‖x‖^p ≤ W.cost p x :=
  le_mul_of_one_le_right (Real.rpow_nonneg (norm_nonneg _) _) (W.weight_ge _)

lemma cost_nn (p : ℝ) (x : Space d) : 0 ≤ W.cost p x :=
  (Real.rpow_nonneg (norm_nonneg _) _).trans (W.unweighted p x)

lemma cost_zero (hp : 0 < p) : W.cost p (0 : Space d) = 0 := by
  simp [cost,Real.zero_rpow hp.ne']

lemma cost_meas (p : ℝ) : Measurable (W.cost (d := d) p) := by
  have hw := W.mono.measurable
  unfold cost
  fun_prop

lemma level_le {i : ℕ} {x : Space d} (h : radius i ≤ ‖x‖) :
    ‖x‖^p * W.atLevel i ≤ W.cost p x :=
  mul_le_mul_of_nonneg_left (W.mono (h.trans (le_max_right ..))) (by positivity)

lemma cost_le {i : ℕ} {x : Space d} (hp : 0 < p) (h : ‖x‖ ≤ radius i) :
    W.cost p x ≤ (radius i)^p * W.atLevel i :=
  mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) h hp.le)
    (W.mono (max_le (unit_le_radius _) h)) (zero_le_one.trans (W.weight_ge _))
    (Real.rpow_nonneg (radius_pos' _).le _)

end Profile

end TruthMines.WeightedFourier
