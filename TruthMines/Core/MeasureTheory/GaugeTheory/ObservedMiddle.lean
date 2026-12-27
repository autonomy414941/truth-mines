module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedUniform
import Mathlib.Tactic

/-!
# A reflected pair of slabs around a common intermediate law

The spatial boundary probability can be arbitrary. A one-sided
density comparison at the middle controls the centered trace at
the two outer ends.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable (ν : Measure X) [IsProbabilityMeasure ν] {W : Form X}

theorem middle_sym (h : Sym W) : Sym (join ν W W) := by
  intro x y
  rw [join_apply, join_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [h x z, h z y, mul_comm]

theorem middle_action (W : Form X) (f : C(X, ℝ)) :
    act μ (join ν W W) f = act ν W (act μ W f) := by
  ext x
  simp only [act_apply, join_apply, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun y z => W (x,z) * W (z,y) * f y) (μ.prod ν))]
  simp only [mul_assoc]

theorem cross (h : Sym W) (f g : C(X, ℝ)) :
    dot μ f (act ν W g) = dot ν (act μ W f) g := by
  unfold dot
  simp only [act_apply, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap (finite (by unfold Function.uncurry; fun_prop) :
    Integrable (Function.uncurry fun x y => f x * (W (x,y) * g y)) (μ.prod ν))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [h x y]
  ring

theorem middle_energy (h : Sym W) (f : C(X, ℝ)) :
    energy μ (join ν W W) f = dot ν (act μ W f) (act μ W f) := by
  rw [evaluate, middle_action μ ν, cross μ ν h]

theorem middle_positive (h : Sym W) : Positive μ (join ν W W) := by
  intro f
  rw [middle_energy μ ν h]
  exact dot_nn ν _

theorem base_positive (h : Sym W) (h0 : act ν W 1 = 1) :
    Positive μ (join ν W W - 1) := by
  intro f
  rw [energy_sub, middle_energy μ ν h, one_cost, dot_comm μ 1 f, show dot μ f 1 = dot μ f (act ν W 1) by rw [h0], cross μ ν h]
  have t := dot_cs ν (act μ W f) 1
  rw [one_one, mul_one] at t
  exact sub_nonneg.mpr t

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [IsProbabilityMeasure μ] in
theorem middle_scale (K : Form X) (t : ℝ) :
    cube μ (t • K) = t^3 * cube μ K := by
  unfold cube triple
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [walk, ContinuousMap.smul_apply, smul_eq_mul]
  ring

omit [T2Space X] [MeasurableSpace X] [CompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] in
theorem sym_scale {K : Form X} (h : Sym K) (t : ℝ) : Sym (t • K) := by
  intro x y
  simp only [ContinuousMap.smul_apply, h x y]

variable {ν μ} {π : Measure X} [IsProbabilityMeasure π] {r u : ℝ}

theorem price_middle (h : Sym W) (h0 : act ν W 1 = 1)
    (hub : ∀ f, dot π f f ≤ u * dot ν f f)
    (hk : ∀ x y, |join ν W W (x,y)-1| ≤ r) (hu : 0 ≤ u) :
    cube μ (center μ (join π W W)) ≤ (u*r)^3 := by
  have hs := middle_sym ν h
  have hs' := middle_sym π h
  have hz : Positive μ (u • center μ (join ν W W) - center μ (join π W W)) := by
    intro f
    rw [energy_sub, energy_smul, energy_fluct μ hs, energy_fluct μ hs',
      middle_energy μ ν h, middle_energy μ π h]
    exact sub_nonneg.mpr (hub _)
  apply (order (sym_scale (center_sym μ hs) u) (center_sym μ hs') hz).trans
  rw [middle_scale, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hu 3)
  exact (centered_trial hs (base_positive μ ν h h0)).trans (uniform_cube _ hk)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
