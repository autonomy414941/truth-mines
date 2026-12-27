module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedRefresh
import Mathlib.Tactic

/-!
# Quadratic and pointwise orders under a refresh

Both comparison orders survive the common refresh parameter.
All operations are on actual probability integrals.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable {K J : Form X} {t : ℝ}

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem energy_smul (t : ℝ) (K : Form X) (f : C(X, ℝ)) :
    energy μ (t • K) f = t * energy μ K f := by
  unfold energy
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem refresh_pos (t : ℝ) (h : Sym K) (hp : Positive μ K) :
    Positive μ (refreshed μ t K) := by
  intro f
  let z := (1-t) * dot μ 1 f
  have e := hp (t • f + z • (1 : C(X, ℝ)))
  rw [evaluate, act_add, act_smul, act_smul, dot_add, dot_smul, dot_smul, dot_right,
    dot_right, dot_comm μ f (t • _), dot_smul, dot_comm μ 1 (t • _), dot_smul,
    dot_comm μ (act μ K f) 1, transpose μ h 1 f, dot_comm μ (act μ K f) f,
    dot_comm μ (act μ K 1) f, ← evaluate μ K 1, ← evaluate μ K f] at e
  have g := energy_smul μ (t^2) (center μ K) f
  have hf : act μ (refreshed μ t K) 1 =
      t • act μ K 1 + ((1-t) * energy μ K 1) • (1 : C(X, ℝ)) := by
    ext x
    simp only [refresh_row, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.one_apply, mul_one]
  rw [← refresh_center, center_energy, refresh_mean, hf, center_energy,
    dot_comm μ f 1, dot_comm μ f (_ + _), dot_add, dot_smul, dot_smul,
    dot_comm μ (act μ K 1) f] at g
  unfold z at e
  linarith only [g,e]

theorem trial_nonneg (h : Nonnegative K) : 0 ≤ energy μ K 1 := by
  rw [← row_average]
  simp only [act_apply, ContinuousMap.one_apply, mul_one]
  exact integral_nonneg fun _ => integral_nonneg fun _ => h _ _

theorem refresh_nn (ht : 0 ≤ t) (ht' : t ≤ 1) (h : Nonnegative K) :
    Nonnegative (refreshed μ t K) := by
  have r (x : X) : 0 ≤ act μ K 1 x := by
    simp only [act_apply, ContinuousMap.one_apply, mul_one]
    exact integral_nonneg fun _ => h _ _
  intro x y
  rw [refreshed_apply]
  exact add_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) (h _ _)) (mul_nonneg
      (mul_nonneg ht (sub_nonneg.mpr ht')) (add_nonneg (r _) (r _))))
    (mul_nonneg (sq_nonneg _) (trial_nonneg μ h))

theorem refresh_mono (ht : 0 ≤ t) (ht' : t ≤ 1) (h : ∀ x y, clip*K (x,y) ≤ J (x,y))
    (x y : X) : clip*refreshed μ t K (x,y) ≤ refreshed μ t J (x,y) := by
  have r (u : X) : clip * act μ K 1 u ≤ act μ J 1 u := by
    simp only [act_apply, ContinuousMap.one_apply, mul_one, ← integral_const_mul]
    exact integral_mono (finite (by fun_prop)) (finite (by fun_prop)) (h u)
  have a : clip * energy μ K 1 ≤ energy μ J 1 := by
    rw [← row_average, ← row_average, ← integral_const_mul]
    exact integral_mono (finite (by fun_prop)) (finite (by fun_prop)) r
  rw [refreshed_apply, refreshed_apply]
  linarith only [mul_le_mul_of_nonneg_left (h x y) (sq_nonneg t),
    mul_le_mul_of_nonneg_left (add_le_add (r x) (r y)) (mul_nonneg ht (sub_nonneg.mpr ht')),
    mul_le_mul_of_nonneg_left a (sq_nonneg (1-t))]

theorem refresh_close (ht : 0 ≤ t) (ht' : t ≤ 1) (h : Close K J) :
    Close (refreshed μ t K) (refreshed μ t J) :=
  ⟨refresh_nn μ ht ht' h.law, refresh_nn μ ht ht' h.companion,
    refresh_mono μ ht ht' h.short, refresh_mono μ ht ht' h.long⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
