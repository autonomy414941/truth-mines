module

public import TruthMines.Results.StrongCancellation.Statement
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# An entropy potential for ordered alphabets

Use the primitive of binary entropy that vanishes at zero.
It can be written using only continuous multiples of logarithms,
including at both endpoints.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

theorem area_cont : Continuous area := by
  have hh : Continuous (fun x : ℝ ↦ 1-x) := by fun_prop
  exact ((continuous_id.add (continuous_id.mul continuous_negMulLog)).sub
    (hh.mul (continuous_negMulLog.comp hh))).div_const 2

@[simp] theorem area_zero : area 0 = 0 := by simp [area]
@[simp] theorem area_one : area 1 = 1/2 := by simp [area]

theorem area_compl (x : ℝ) : area (1-x) = 1/2-area x := by
  unfold area
  rw [sub_sub_cancel]
  ring

theorem area_deriv {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt area (binEntropy x) x := by
  have he := hasDerivAt_id' x
  have hf := he.const_sub 1
  have hg := (hasDerivAt_negMulLog (sub_pos.mpr hu).ne').comp x hf
  convert ((he.add (he.mul (hasDerivAt_negMulLog hx.ne'))).sub
    (hf.mul hg)).div_const 2 using 1
  · rfl
  simp only [Function.comp_def,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  ring

theorem area_nonneg {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ area x := by
  have hm : MonotoneOn area (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := binEntropy) (convex_Icc ..)
      area_cont.continuousOn
    · rw [interior_Icc]
      exact fun _ h ↦ (area_deriv h.1 h.2).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ h ↦ binEntropy_nonneg h.1.le h.2.le
  exact area_zero.ge.trans (hm ⟨le_rfl,zero_le_one⟩ ⟨hx,hu⟩ hx)

/-- Increasing perspective of the logarithm, for a fixed increment. -/
theorem spread {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y) :
    x*(log (x+t)-log x) ≤ y*(log (y+t)-log y) := by
  have hy := hx.trans_le hxy
  have he := strictConcaveOn_log_Ioi.concaveOn.2
    (show (x+t)/x ∈ Set.Ioi (0:ℝ) from div_pos (by positivity) hx)
    (show (1:ℝ) ∈ Set.Ioi 0 from zero_lt_one) (show 0 ≤ x/y by positivity)
    (show 0 ≤ (y-x)/y from div_nonneg (sub_nonneg.mpr hxy) hy.le)
    (by field_simp; ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at he
  rw [show x/y*((x+t)/x)+(y-x)/y * 1 = (y+t)/y by field_simp; ring,
    log_div (by positivity) hx.ne',log_div (by positivity) hy.ne'] at he
  have hh := mul_le_mul_of_nonneg_left he hy.le
  rw [← mul_assoc,mul_div_cancel₀ _ hy.ne'] at hh
  exact hh


end TruthMines.Results.StrongCancellation
