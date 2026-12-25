module

public import TruthMines.Results.MontgomeryPairs.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First derivatives at endpoints of short zero gaps

For a multiple ordinate the first derivative vanishes. For a distinct
pair of consecutive ordinates Rolle's theorem gives a zero of the first
derivative between them. The squared derivative at either endpoint
then costs at most the length times the energy on the gap.
-/

@[expose] public section

noncomputable section

open Set Filter Finset MeasureTheory

namespace TruthMines.Results.MontgomeryPairs

private theorem variation {g h : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (h t) t)
    (hc : Continuous h) {a b : ℝ} (hab : a < b) :
    (g b - g a)^2 ≤ (b-a) * (∫ t in a..b, h t ^ 2) := by
  let d := b-a
  let u := g b - g a
  have H := intervalIntegral.integral_nonneg (μ := volume) hab.le
    (f := fun t => d^2 * h t ^ 2 - (2*d*u) * h t + u^2)
    (fun t _ => by nlinarith only [sq_nonneg (d*h t-u)])
  rw [intervalIntegral.integral_add (by exact (Continuous.sub (continuous_const.mul (hc.pow 2))
      (continuous_const.mul hc)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (f := fun t => d^2 * h t ^ 2) (g := fun t => 2*d*u * h t)
      ((continuous_const.mul (hc.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)] at H
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  dsimp only [d,u] at H
  linarith only [H]

variable {z : Spectrum} {K : ℝ → ℝ} {C X : ℝ} {d : Data}

def primitive (d : Data) (X t : ℝ) : ℝ := ∫ u in X..t, (d.f'' u)^2

def cut (X t : ℝ) : ℝ := max X (min t (2*X))

def spent (z : Spectrum) (d : Data) (X : ℝ) (i : ℕ) : ℝ :=
  primitive d X (cut X (z.γ i))

def gapCost (z : Spectrum) (d : Data) (X : ℝ) (i : ℕ) : ℝ :=
  spent z d X (i+1) - spent z d X (i-1)

private theorem Window.diff (h : Window z K C X d) (a b : ℝ) :
    primitive d X b - primitive d X a = ∫ u in a..b, (d.f'' u)^2 := by
  have hi (x y : ℝ) := (h.continuous.pow 2).intervalIntegrable (μ := volume) x y
  unfold primitive
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hi X a) (hi a b)).symm

private theorem Window.increasing (h : Window z K C X d) : Monotone (primitive d X) := by
  intro a b hab
  rw [← sub_nonneg, h.diff]
  exact intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)

private theorem Window.spent_mono (h : Window z K C X d) : Monotone (spent z d X) := by
  intro i j hij
  exact h.increasing (max_le_max le_rfl (min_le_min (z.mono hij) le_rfl))

theorem Window.gapCost_nn (h : Window z K C X d) (i : ℕ) : 0 ≤ gapCost z d X i :=
  sub_nonneg.mpr (h.spent_mono (by omega : i-1 ≤ i+1))

theorem Window.sum_gapCost (h : Window z K C X d) (hX : 0 ≤ X) (n : ℕ) :
    ∑ i ∈ range n, gapCost z d X i ≤ 2 * (C * mainTerm X * scale X ^ 3) := by
  let p := spent z d X
  have H (j : ℕ) : p j - p 0 ≤ C * mainTerm X * scale X ^ 3 := by
    have hu : cut X (z.γ j) ≤ 2*X := max_le (by linarith) (min_le_right _ _)
    have hl : X ≤ cut X (z.γ 0) := le_max_left _ _
    have hb := sub_le_sub (h.increasing hu) (h.increasing hl)
    rw [h.diff X (2*X)] at hb
    exact hb.trans h.energy
  have eq (i : ℕ) : gapCost z d X i = p (i+1) - p i +
      ((fun j => p (j-1)) (i+1) - (fun j => p (j-1)) i) := by
    simp [gapCost,p]
  simp_rw [eq]
  rw [sum_add_distrib, sum_range_sub p, sum_range_sub (fun j => p (j-1)), two_mul]
  exact add_le_add (H _) (H _)

private theorem Window.ends (h : Window z K C X d) {i : ℕ}
    (hl : X ≤ z.γ i) (hu : z.γ (i+1) ≤ 2*X) :
    let a := z.γ i
    let b := z.γ (i+1)
    let e := spent z d X (i+1) - spent z d X i
    d.f' a ^ 2 ≤ (b-a)*e ∧ d.f' b ^ 2 ≤ (b-a)*e := by
  have hab := z.mono (Nat.le_succ i)
  dsimp only
  rcases hab.eq_or_lt with he | ht
  · rw [← he, h.repeated i he]
    simp
  have hc : Continuous d.f := continuous_iff_continuousAt.mpr (fun x => (h.deriv x).continuousAt)
  obtain ⟨c,⟨ha,hb⟩,hz⟩ := exists_hasDerivAt_eq_zero ht hc.continuousOn
    ((h.zero i).trans (h.zero (i+1)).symm) (fun x _ => h.deriv x)
  have he (j : ℕ) (h₁ : X ≤ z.γ j) (h₂ : z.γ j ≤ 2*X) :
      spent z d X j = primitive d X (z.γ j) := by
    rw [spent,cut,min_eq_left h₂,max_eq_right h₁]
  rw [he i hl (hab.trans hu), he (i+1) (hl.trans hab) hu]
  have H₁ := variation h.deriv' h.continuous ha
  have H₂ := variation h.deriv' h.continuous hb
  rw [hz,zero_sub,neg_sq,← h.diff] at H₁
  rw [hz,sub_zero,← h.diff] at H₂
  exact ⟨H₁.trans (mul_le_mul (sub_le_sub_right hb.le _)
      (sub_le_sub_right (h.increasing hb.le) _)
      (sub_nonneg.mpr (h.increasing ha.le)) (sub_nonneg.mpr hab)),
    H₂.trans (mul_le_mul (sub_le_sub_left ha.le _) (sub_le_sub_left (h.increasing ha.le) _)
      (sub_nonneg.mpr (h.increasing hb.le)) (sub_nonneg.mpr hab))⟩

/-- If another index is close, at least one of the two consecutive
gaps at this index is short. Both of these gaps have already been
allowed for in the telescoping energy budget. -/
theorem Window.detector_small (h : Window z K C X d) (hX : 100000 ≤ X)
    (hL : 1 ≤ scale X) {i j : ℕ} (hi : 0 < d.w i) (hne : j ≠ i)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hj : |z.γ i - z.γ j| ≤ δ / scale X) :
    (d.D i).re ^ 2 ≤ δ / scale X ^ 3 * gapCost z d X i := by
  have hp := zero_lt_one.trans_le hL
  have h₀ : δ / scale X ≤ 1 := (div_le_one hp).mpr (hd'.trans hL)
  obtain ⟨hl,hu⟩ := h.support i hi
  have hm : d.f' (z.γ i) ^ 2 ≤ δ / scale X * gapCost z d X i := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hji := z.mono (show j ≤ i-1 by omega)
      have hh : z.γ i - z.γ (i-1) ≤ δ / scale X :=
        (sub_le_sub_left hji _).trans ((le_abs_self _).trans hj)
      have he := h.ends (i := i-1) (by linarith) (by
        rw [show i-1+1 = i by omega]
        linarith)
      rw [show i-1+1 = i by omega] at he
      exact he.2.trans (mul_le_mul hh (sub_le_sub_right (h.spent_mono (Nat.le_succ i)) _)
        (sub_nonneg.mpr (h.spent_mono (Nat.sub_le _ _))) (div_nonneg hd.le hp.le))
    · have hij := z.mono (show i+1 ≤ j by omega)
      have hh : z.γ (i+1) - z.γ i ≤ δ / scale X :=
        (sub_le_sub_right hij _).trans ((le_abs_self _).trans (by rwa [abs_sub_comm]))
      have he := h.ends (i := i) (by linarith) (by linarith)
      exact he.1.trans (mul_le_mul hh (sub_le_sub_left (h.spent_mono (Nat.sub_le i 1)) _)
        (sub_nonneg.mpr (h.spent_mono (Nat.le_succ _))) (div_nonneg hd.le hp.le))
  rw [h.detector, mul_pow, div_mul_eq_mul_div, le_div_iff₀ hp] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp _)]
  linarith only [hm]

end TruthMines.Results.MontgomeryPairs
