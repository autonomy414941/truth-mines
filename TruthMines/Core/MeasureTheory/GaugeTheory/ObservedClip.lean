module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedPositive
import Mathlib.Tactic

/-!
# Multiplicative clipping between two slabs

A pointwise comparison in both directions suffices. The two
bounds are used on different periods. It is the positive
comparison that must have nonnegative quadratic form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def Nonnegative (K : Form X) : Prop := ∀ x y, 0 ≤ K (x,y)

def clip : ℝ := 1-192/10^9

structure Close (K J : Form X) : Prop where
  law : Nonnegative K
  companion : Nonnegative J
  short : ∀ x y, clip * J (x,y) ≤ K (x,y)
  long : ∀ x y, clip * K (x,y) ≤ J (x,y)

variable {K J : Form X}

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem cube_nonneg (h : Nonnegative K) : 0 ≤ cube μ K := by
  unfold cube triple
  exact integral_nonneg fun p => mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)

theorem third_nonneg (h : Nonnegative K) (x y : X) : 0 ≤ slab μ K 2 (x,y) := by
  change 0 ≤ join μ K (join μ K K) (x,y)
  simp only [join_apply]
  exact integral_nonneg fun _ => mul_nonneg (h _ _) (integral_nonneg fun _ =>
    mul_nonneg (h _ _) (h _ _))

theorem third_mono (h : Nonnegative K) (g : Nonnegative J)
    (e : ∀ x y, clip * K (x,y) ≤ J (x,y)) (x y : X) :
    clip^3 * slab μ K 2 (x,y) ≤ slab μ J 2 (x,y) := by
  have hp : 0 ≤ clip := by norm_num [clip]
  change clip^3 * join μ K (join μ K K) (x,y) ≤ join μ J (join μ J J) (x,y)
  rw [join_apply, ← integral_const_mul, join_apply μ J]
  refine integral_mono (finite (by fun_prop)) (finite (by fun_prop)) ?_
  intro u
  dsimp only
  simp only [join_apply, ← integral_const_mul]
  refine integral_mono (finite (by fun_prop)) (finite (by fun_prop)) ?_
  intro v
  dsimp only
  have ht := mul_le_mul (e x u)
    (mul_le_mul (e u v) (e v y) (mul_nonneg hp (h v y)) (g u v))
    (mul_nonneg (mul_nonneg hp (h u v)) (mul_nonneg hp (h v y))) (g x u)
  linarith only [ht]

theorem short_compare (h : Close K J) : clip^3 * cube μ J ≤ cube μ K := by
  rw [cube_diag, cube_diag, ← integral_const_mul]
  exact integral_mono (finite (by fun_prop)) (finite (by fun_prop))
    fun x => third_mono μ h.companion h.law h.short x x

theorem long_compare (h : Close K J) : clip^6 * sixth μ K ≤ sixth μ J := by
  have h0 : 0 ≤ clip := by norm_num [clip]
  unfold sixth hs
  rw [← integral_const_mul]
  refine integral_mono
    (finite (continuous_const.mul (continuousInt μ (by unfold Function.uncurry; fun_prop))))
    (finite (continuousInt μ (by unfold Function.uncurry; fun_prop))) ?_
  intro x
  dsimp only
  rw [← integral_const_mul]
  refine integral_mono (finite (by fun_prop)) (finite (by fun_prop)) ?_
  intro y
  have a := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg h0 3) (third_nonneg μ h.law x y))
    (third_mono μ h.law h.companion h.long x y) 2
  rwa [mul_pow, ← pow_mul] at a

theorem comparison_lower (h : Close K J) (hs : Sym J) (hp : Positive μ J) :
    (1-1152/10^9)^2 * sixth μ K ≤ cube μ K ^ 2 := by
  have h0 : 0 ≤ clip := by norm_num [clip]
  have h6 : (1-1152/10^9)^2 ≤ clip^6 * clip^6 := by norm_num [clip]
  have hg := pow_le_pow_left₀ (mul_nonneg (pow_nonneg h0 3) (cube_nonneg μ h.companion))
    (short_compare μ h) 2
  rw [mul_pow, ← pow_mul] at hg
  apply (mul_le_mul_of_nonneg_right h6 (hs_nonneg μ μ (slab μ K 2))).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((long_compare μ h).trans (positive_lower μ hs hp))
    (pow_nonneg h0 6)).trans hg

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
