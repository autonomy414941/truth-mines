module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedExit
import Mathlib.Tactic

/-!
# A uniform reference bound for any spatial probability

After subtraction of a rank-one term, a pointwise estimate on
a positive reference kernel controls the centered cubic trace.
The actual slab can have very different row sums.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

open WilsonSlabExit

theorem mean_zero (K : Form X) (x : X) :
    dot μ 1 (sectionAt (center μ K) x) = 0 := by
  change (∫ y, (1 : C(X, ℝ)) y * center μ K (x,y) ∂μ) = 0
  simp only [ContinuousMap.one_apply, one_mul, center_apply]
  rw [integral_add (finite (by fun_prop)) (finite (by fun_prop)),
    integral_sub (finite (by fun_prop)) (finite (by fun_prop)),
    integral_sub (finite (by fun_prop)) (finite (by fun_prop)), row_average,
    integral_const, integral_const, probReal_univ]
  simp only [act_apply, ContinuousMap.one_apply, mul_one, one_smul]
  ring

omit [MeasurableSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [BorelSpace X] in
theorem sym_one : Sym (1 : Form X) := fun _ _ => rfl

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem trial_one : energy μ 1 1 = 1 := by simp [energy]

theorem one_cost (f : C(X, ℝ)) : energy μ 1 f = (dot μ 1 f)^2 := by
  have hr : (1 : Form X) = rank 1 1 := by
    ext ⟨x,y⟩
    simp [rank_apply]
  rw [hr, evaluate, act_rank, dot_comm, dot_smul, sq]

variable {μ} {K J G : Form X} {r a z : ℝ}

theorem centered_trial (h : Sym G) (hp : Positive μ (G-1)) :
    cube μ (center μ G) ≤ cube μ (G-1) := by
  have hg : Positive μ G := by
    intro f
    have e := hp f
    rw [energy_sub, one_cost] at e
    exact (sq_nonneg _).trans (sub_nonneg.mp e)
  refine projected (h.sub sym_one) (center_sym μ h) hp (hg.centered h) ?_
  intro x
  rw [energy_sub, energy_sub, one_cost, energy_fluct μ h]
  simp [fluct, mean_zero]

omit [T2Space X] in
theorem uniform_cube (G : Form X) (h : ∀ x y, |G (x,y)| ≤ r) :
    cube μ G ≤ r^3 := by
  have e (p : X × X × X) : walk G G G p ≤ r^3 := by
    refine (le_abs_self _).trans ?_
    rw [walk, abs_mul, abs_mul, pow_succ, sq]
    have hr := (abs_nonneg _).trans (h p.1 p.2.1)
    exact mul_le_mul (mul_le_mul (h _ _) (h _ _) (abs_nonneg _) hr)
      (h _ _) (abs_nonneg _) (mul_nonneg hr hr)
  have ht := integral_mono (integrable_walk μ G G G) (integrable_const _) e
  simpa only [cube, triple, integral_const, probReal_univ, one_smul] using ht

theorem dominate_center (hj : Sym J) (hg : Sym G) (hm : Positive μ (G-J))
    (hp : Positive μ (G-1)) (hb : ∀ x y, |G (x,y)-1| ≤ r) :
    cube μ (center μ J) ≤ r^3 := by
  apply (order (center_sym μ hg) (center_sym μ hj) (center_order hm hg hj)).trans
  apply (centered_trial hg hp).trans
  exact uniform_cube (G-1) hb

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
