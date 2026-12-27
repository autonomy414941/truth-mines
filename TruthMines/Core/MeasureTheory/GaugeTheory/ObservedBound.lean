module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedCenter
import Mathlib.Tactic

/-!
# A short to long partition comparison from actual integrals

One test at the constant function and one at a shifted row sum
recover an upper estimate on the short partition function. No
spectral resolution of the transfer kernel is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

variable {K : Form X} {l w : ℝ}

theorem row_gap (h : Sym K) (hl : 0 ≤ l) (hs : sixth μ K ≤ l^6) :
    cube μ K + (l-energy μ K 1)^3/4 ≤ l^3 + cube μ (center μ K) := by
  have e := rayleigh μ h hl hs
    (act μ K 1 + ((l-energy μ K 1)/2) • (1 : C(X, ℝ)))
  rw [offset μ h, offset_square] at e
  rw [center_cube μ h]
  linarith only [e]

theorem comparison_upper (h : Sym K) (hw : 0 ≤ w) (hi : 0 ≤ energy μ K 1)
    (hh : 0 < sixth μ K) (hk : 0 ≤ cube μ K)
    (hc : cube μ (center μ K) ≤ w * energy μ K 1 ^ 3) :
    cube μ K ^ 2 / sixth μ K ≤ (1+w)^2 := by
  let u := (sixth μ K)^((1:ℝ)/6)
  have hu : 0 ≤ u := Real.rpow_nonneg hh.le _
  have he : u^6 = sixth μ K := by
    unfold u
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  have hb := trial_le μ h hu he.ge
  have ht := row_gap μ h hu he.ge
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi hb 3) hw
  have hl : 0 ≤ (u-energy μ K 1)^3 := pow_nonneg (sub_nonneg.mpr hb) _
  have hv : cube μ K ≤ (1+w) * u^3 := by linarith only [ht,hc,hq,hl]
  have hp := pow_le_pow_left₀ hk hv 2
  rw [mul_pow, ← pow_mul, show 3*2=6 by decide, he] at hp
  exact (div_le_iff₀ hh).mpr hp

theorem triangle_integral (A B C : Form X) :
    triple μ A B C = ∫ x, join μ A (join μ B C) (x,x) ∂μ := by
  unfold triple
  rw [integral_prod _ (integrable_walk μ A B C)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_prod _ (finite (by unfold walk; fun_prop))]
  simp only [walk, join_apply, ← integral_const_mul, mul_assoc]

theorem cube_diag (K : Form X) :
    cube μ K = ∫ x, slab μ K 2 (x,x) ∂μ := triangle_integral μ K K K

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
