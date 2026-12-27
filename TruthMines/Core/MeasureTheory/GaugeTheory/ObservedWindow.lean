module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedSpread
import Mathlib.Tactic

/-!
# A range test for the compressed kernel

An entrywise interval gives a scalar variance bound, using only
the ratio of the endpoints. This is useful when the observation
of a frustrated pair hides a large slow component.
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

theorem window_scalar {a m M r : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : (M-m)^2 ≤ 4*m*M*r^2) :
    (M+m-2*a)*a + (a^2-m*M) ≤ (r*a)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*m*M by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),
    sq_nonneg ((m+M)*a-2*m*M)]

omit [T2Space X] in
theorem scatter_integral (K : Form X) :
    scatter μ K = ∫ p, (K p - energy μ K 1)^2 ∂μ.prod μ := by
  rw [integral_prod _ (finite (by fun_prop))]
  simp only [scatter, hs, ContinuousMap.sub_apply, rank_apply, ContinuousMap.smul_apply,
    smul_eq_mul, ContinuousMap.one_apply, mul_one]

variable {K : Form X} {r m M : ℝ}

omit [T2Space X] in
theorem range_scatter (hb : ∀ x y, m ≤ K (x,y) ∧ K (x,y) ≤ M)
    (hm : 0 < m) (hM : 0 < M) (h : (M-m)^2 ≤ 4*m*M*r^2) :
    scatter μ K ≤ (r*energy μ K 1)^2 := by
  let a := energy μ K 1
  have hr (p : X × X) : (K p - a)^2 ≤ (M+m-2*a)*K p + (a^2-m*M) := by
    have hp := hb p.1 p.2
    linarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have ha : (∫ p, K p ∂μ.prod μ) = a := by simp [a,energy]
  rw [scatter_integral]
  have he := integral_mono (μ := μ.prod μ) (finite (by fun_prop)) (finite (by fun_prop)) hr
  rw [integral_add (finite (by fun_prop)) (integrable_const _),integral_const_mul,
    ha,integral_const,probReal_univ,one_smul] at he
  exact he.trans (window_scalar hm hM h)

variable {μ} {P : Pair}

theorem Periods.window (hp : Periods μ K P) (h : Sym K) (p : Positive μ K)
    (hb : ∀ x y, m ≤ K (x,y) ∧ K (x,y) ≤ M)
    (hm : 0 < m) (hM : 0 < M) (hr : 0 ≤ r) (hw : (M-m)^2 ≤ 4*m*M*r^2) :
    P.small^2 / P.big ≤ (1+r^3)^2 := by
  rw [hp.short,hp.long]
  exact scatter_ratio μ h p hr (hp.long ▸ P.b) (hp.short ▸ P.s.le)
    (range_scatter μ hb hm hM hw)

theorem Periods.paired {J : ℝ} (hp : Periods μ K P) (h : Sym K) (p : Positive μ K)
    (hj : 0 < J) (hb : ∀ x y, 0.8*J ≤ K (x,y) ∧ K (x,y) ≤ 1.095*J) :
    P.small^2 / P.big ≤ (1+(0.158:ℝ)^3)^2 := by
  exact hp.window h p hb (by positivity) (by positivity) (by norm_num)
    (by linarith only [sq_nonneg J])


end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
