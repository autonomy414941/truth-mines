module

public import TruthMines.Sandglass.Log
public import TruthMines.SandglassCoupling.Gain
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two upper bounds from binary entropy curvature

The second derivative of binary entropy in nats is at most −4.
The resulting quadratic tangent at one half bounds conditional
variances from below. At one quarter it controls the cost of the
two outputs even when the marginal of the input is biased.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

private def slope (x : ℝ) := log (1-x) - log x + 4*x

private theorem anti : AntitoneOn slope (Set.Ioo 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x ↦ -1/(1-x) - 1/x + 4) (convex_Ioo ..)
  · unfold slope
    exact (((continuousOn_const.sub continuousOn_id).log
      (fun x hx ↦ by change 1-x ≠ 0; linarith [hx.2])).sub
      (continuousOn_id.log (fun x hx ↦ by change x ≠ 0; linarith [hx.1]))).add (by fun_prop)
  · rw [interior_Ioo]
    intro x hx
    have ha := hasDerivAt_id' x
    have hh := (((ha.const_sub 1).log (by linarith [hx.2])).sub
      (ha.log (by linarith [hx.1]))).add (ha.const_mul 4)
    convert hh.hasDerivWithinAt using 1
    · rfl
    ring
  rw [interior_Ioo]
  intro x hx
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1-x := sub_pos.mpr hx.2
  field_simp
  nlinarith only [sq_nonneg (2*x-1)]

theorem quadratic {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ (1-x) * (-log (1-y)) + x * (-log y) - 2*(x-y)^2 := by
  let f (z : ℝ) := binEntropy z + 2*z^2 - slope y * z
  have hc : Continuous f :=
    (binEntropy_continuous.add (by fun_prop)).sub (by fun_prop)
  have hd (z : ℝ) (hz : 0 < z) (hu : z < 1) :
      HasDerivAt f (slope z - slope y) z := by
    have ha := hasDerivAt_id' z
    convert ((hasDerivAt_binEntropy hz.ne' hu.ne).add
      ((ha.pow 2).const_mul 2)).sub (ha.const_mul (slope y)) using 1
    unfold slope
    ring
  suffices f x ≤ f y by
    simp only [f,slope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def] at this ⊢
    linarith only [this]
  rcases le_total x y with h|h
  · have hh : MonotoneOn f (Set.Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z ↦ slope z - slope y)
        (convex_Icc ..) hc.continuousOn
      · rw [interior_Icc]
        exact fun z hz ↦ (hd z hz.1 (hz.2.trans hy')).hasDerivWithinAt
      rw [interior_Icc]
      exact fun _ hz ↦ sub_nonneg.mpr (anti ⟨hz.1,hz.2.trans hy'⟩ ⟨hy,hy'⟩ hz.2.le)
    exact hh ⟨hx,h⟩ ⟨hy.le,le_rfl⟩ h
  have hh : AntitoneOn f (Set.Icc y 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z ↦ slope z - slope y)
      (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun z hz ↦ (hd z (hy.trans hz.1) hz.2).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ hz ↦ sub_nonpos.mpr (anti ⟨hy,hy'⟩ ⟨hy.trans hz.1,hz.2⟩ hz.1.le)
  exact hh ⟨le_rfl,hy'.le⟩ ⟨h,hx'⟩ h

theorem half {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    binEntropy x ≤ 0.193148 + 2 * variance x := by
  have h := quadratic hx hu (y := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div,log_inv] at h
  unfold variance
  linarith only [h,log_two_lt_d9]

theorem quarter {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    binEntropy x ≤ 0.562345 + 1.0986 * (x-1/4) - 2*(x-1/4)^2 := by
  have h := quadratic hx hu (y := 1/4) (by norm_num) (by norm_num)
  have hl : -log (1-1/4) ≤ 0.28769 := by
    rw [← log_inv,show ((1:ℝ)-1/4)⁻¹=4/3 by norm_num]
    have hh := Grid.log_upper (n := 4) (d := 3) (x := 287690000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at hh
    linarith only [hh]
  have hr : -log (1/4) ≤ 1.386295 := by
    rw [one_div,log_inv,neg_neg,show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hr hx,hu]


end TruthMines.RecoveringSets
