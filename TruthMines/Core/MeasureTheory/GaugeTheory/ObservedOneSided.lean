module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedDeficit
import Mathlib.Tactic

/-!
# One-sided density domination at a reflected middle

An averaged diagonal bound on the reference transition suffices.
The reference transition is normalized only at one specified law.
All outer boundary and normalization effects stay in the integrals.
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

variable {μ} {π ν : Measure X} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
  {W : Form X} {P : Pair} {A M z g : ℝ}

theorem one_trial (h : Sym W) (h0 : act ν W 1 = 1) :
    dot ν 1 (act μ W 1) = 1 := by
  rw [cross ν μ h, h0, one_one]

theorem relative_middle (h : Sym W) (h0 : act ν W 1 = 1)
    (hub : ∀ f, dot π f f ≤ M * dot ν f f)
    (hd : diag μ (join ν W W) ≤ 1+A)
    (hg : 0 ≤ g) (ht : M*A ≤ g*(1-(M-1)*A)) (hr : 0 < 1-(M-1)*A) :
    cube μ (center μ (join π W W)) ≤ g^3 * energy μ (join π W W) 1 ^ 3 := by
  have hM : 1 ≤ M := by
    have e := hub 1
    rwa [one_one, one_one, mul_one] at e
  have hm := zero_le_one.trans hM
  have hk := gram_minors μ ν h
  have hz := diag_nn μ hk
  rw [centered_diag] at hz
  apply (center_middle_cost h hub hm).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg hm hz)
  have hv := one_trial (μ := μ) h h0
  have hf := deficit hub (act μ W 1) hv
  have he := dot_cs ν 1 (act μ W 1)
  rw [hv, one_one, one_pow, one_mul] at he
  have hπ := dot_cs π 1 (act μ W 1)
  rw [one_one, one_mul] at hπ
  rw [middle_energy μ π h, middle_energy μ ν h]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hd (le_refl (dot ν (act μ W 1) (act μ W 1)))) hm).trans ?_
  convert one_sided hM (sub_nonneg.mpr he) hg hf hr ht hπ using 1
  ring

theorem Periods.upper_only (hp : Periods μ (join π W W) P)
    (h : Sym W) (h0 : act ν W 1 = 1)
    (hub : ∀ f, dot π f f ≤ M * dot ν f f)
    (hd : diag μ (join ν W W) ≤ 1+A)
    (hg : 0 ≤ g) (ht : M*A ≤ g*(1-(M-1)*A)) (hr : 0 < 1-(M-1)*A)
    (hz : 2*g^3 + z ≤ 0.00990) : Enough P z :=
  hp.positive_enough (middle_sym π h) (middle_positive μ π h) (pow_nonneg hg 3)
    (relative_middle h h0 hub hd hg ht hr) hz

theorem Periods.middle170 (hp : Periods μ (join π W W) P)
    (h : Sym W) (h0 : act ν W 1 = 1)
    (hub : ∀ f, dot π f f ≤ M * dot ν f f)
    (hd : ∀ x, join ν W W (x,x) ≤ 1+A)
    (ht : M*A ≤ 0.17*(1-(M-1)*A)) (hr : 0 < 1-(M-1)*A) :
    Enough P 0.000074 := by
  have hu : diag μ (join ν W W) ≤ 1+A := by
    have e := integral_mono (μ := μ) (finite (by fun_prop)) (integrable_const _) hd
    simpa only [diag, integral_const, probReal_univ, one_smul] using e
  exact hp.upper_only h h0 hub hu (by norm_num : (0:ℝ) ≤ 0.17) ht hr (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
