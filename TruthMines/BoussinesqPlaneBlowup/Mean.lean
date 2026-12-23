import TruthMines.BoussinesqPlaneBlowup.ShiftLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Means along a direction

A smooth vector is the sum of a mean of its translates along a segment and a weighted mean of the
translates of its derivative.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [Shift B]

/-- The two weights `1` and `s - 1`. -/
def cut (i : Fin 2) (s : ℝ) : ℝ := if i = 0 then 1 else s - 1

/-- The identity or the derivative in a direction. -/
noncomputable def dirPow (i : Fin 2) (e : Shifts) (x : B) : B := if i = 0 then x else dir e x

theorem continuous_cut (i : Fin 2) : Continuous (cut i) := by
  unfold cut; split_ifs <;> fun_prop

theorem abs_cut_le (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |cut i s| ≤ 1 := by
  unfold cut
  split_ifs
  · simp
  · rw [abs_le]; constructor <;> linarith [hs.1, hs.2]

/-- The weighted mean of the translates along a segment. -/
noncomputable def mean (c : ℝ → ℝ) (e : Shifts) (x : B) : B := ∫ s in (0 : ℝ)..1, c s • shift (s • e) x

theorem IsSmooth.dirPow {x : B} (hx : IsSmooth x) (i : Fin 2) (e : Shifts) :
    IsSmooth (dirPow i e x) := by
  unfold TruthMines.BoussinesqPlaneBlowup.dirPow
  split_ifs
  exacts [hx, hx.dir e]

theorem continuous_shift_of_isSmooth {x : B} (hx : IsSmooth x) : Continuous fun v => shift v x :=
  hx.continuous

theorem mean_sum {ι : Type*} (s : Finset ι) {c : ℝ → ℝ} (hc : Continuous c) (e : Shifts)
    (x : ι → B) (hx : ∀ i ∈ s, Continuous fun v => shift v (x i)) :
    mean c e (∑ i ∈ s, x i) = ∑ i ∈ s, mean c e (x i) := by
  unfold mean
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [map_sum, Finset.smul_sum]
  · intro i hi
    have := hx i hi
    exact (hc.smul (this.comp (by fun_prop : Continuous fun s : ℝ => s • e))).intervalIntegrable _ _

theorem hasDerivAt_shift {x : B} (hx : IsSmooth x) (e : Shifts) (s : ℝ) :
    HasDerivAt (fun s : ℝ => shift (s • e) x) (shift (s • e) (dir e x)) s := by
  have h1 := (hx.hasFDerivAt (s • e)).comp_hasDerivAt s ((hasDerivAt_id s).smul_const e)
  have h2 := congrFun (hx.orb_dir e) (s • e)
  rw [one_smul, ← h2] at h1
  exact h1

/-- Reconstruction of a smooth vector from means along a direction. -/
theorem sum_mean [CompleteSpace B] {x : B} (hx : IsSmooth x) (e : Shifts) :
    ∑ i : Fin 2, mean (cut i) e (dirPow i e x) = x := by
  have hline : Continuous fun s : ℝ => s • e := by fun_prop
  have c1 : Continuous fun s : ℝ => shift (s • e) x := hx.continuous.comp hline
  have c2 : Continuous fun s : ℝ => shift (s • e) (dir e x) := (hx.dir e).continuous.comp hline
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => (s - 1) • shift (s • e) x)
      ((s - 1) • shift (s • e) (dir e x) + (1 : ℝ) • shift (s • e) x) s := fun s _ =>
    ((hasDerivAt_id s).sub_const 1).smul (hasDerivAt_shift hx e s)
  have c3 : Continuous fun s : ℝ => (s - 1) • shift (s • e) (dir e x) := by fun_prop
  have c4 : Continuous fun s : ℝ => (1 : ℝ) • shift (s • e) x := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((c3.add c4).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)] at h
  rw [Fin.sum_univ_two]
  simp only [mean, dirPow, cut, ite_eq_right (one_ne_zero (α := Fin 2)), ite_true]
  rw [add_comm, h, sub_self, zero_smul, zero_smul, shift_zero, zero_sub, zero_sub, neg_smul,
    neg_neg, one_smul]

theorem IsSmooth.continuous_shift {x : B} (hx : IsSmooth x) : Continuous fun v => shift v x :=
  hx.continuous

/-- Reconstruction of a smooth vector from means along three directions. -/
theorem sum_mean₃ [CompleteSpace B] {x : B} (hx : IsSmooth x) (e₁ e₂ e₃ : Shifts) :
    ∑ i : Fin 2, mean (cut i) e₁ (∑ j : Fin 2, mean (cut j) e₂ (∑ l : Fin 2,
      mean (cut l) e₃ (dirPow l e₃ (dirPow j e₂ (dirPow i e₁ x))))) = x := by
  have h1 : ∀ i j, ∑ l : Fin 2, mean (cut l) e₃ (dirPow l e₃ (dirPow j e₂ (dirPow i e₁ x))) =
      dirPow j e₂ (dirPow i e₁ x) := fun i j => sum_mean ((hx.dirPow i e₁).dirPow j e₂) e₃
  have h2 : ∀ i, ∑ j : Fin 2, mean (cut j) e₂ (dirPow j e₂ (dirPow i e₁ x)) = dirPow i e₁ x :=
    fun i => sum_mean (hx.dirPow i e₁) e₂
  simp only [h1, h2, sum_mean hx e₁]

end TruthMines.BoussinesqPlaneBlowup
