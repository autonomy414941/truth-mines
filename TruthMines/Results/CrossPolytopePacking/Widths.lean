module

public import TruthMines.Results.CrossPolytopePacking.Moments
public import TruthMines.Results.CrossPolytopePacking.Balanced
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Entropy of the perturbed logistic blocks

The widths of the blocks are integer parts of `s * breadth j`.
Their geometric mean governs the number of choices. The arithmetic
mean controls the error caused by the two end blocks of an interval.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {d : ℕ}

lemma area_nonneg (j : Fin d) : 0 ≤ area d j.val :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast j.isLt.le))

lemma shape_range (j : Fin d) : 0.86 ≤ shape d j.val ∧ shape d j.val ≤ 2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hc : 0.84 * area d j.val / (d : ℝ)^2 ≤ 0.21 := by
    rw [div_le_iff₀ (by positivity)]
    unfold area
    nlinarith [sq_nonneg ((d : ℝ) - 2 * j.val)]
  unfold shape tilt
  constructor
  · linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.84) (area_nonneg j))
      (sq_nonneg (d : ℝ))]
  · linarith

lemma shape_pos (j : Fin d) : 0 < shape d j.val := by linarith [(shape_range j).1]

def breadth (j : Fin d) : ℝ :=
  d * shape d j.val / (((j.val : ℝ) + 1) * (d - (j.val : ℝ)))

lemma breadth_pos (j : Fin d) : 0 < breadth j := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hl : (0 : ℝ) < d - (j.val : ℝ) := sub_pos.mpr (by exact_mod_cast j.isLt)
  unfold breadth
  have := shape_pos j
  positivity

private lemma log_estimate {z : ℝ} (hz : -0.14 ≤ z) : z - 0.6*z^2 ≤ log (1+z) := by
  let f (x : ℝ) := log (1+x) - (x - 0.6*x^2)
  let g (x : ℝ) := x * (0.2 + 1.2*x) / (1+x)
  have h (x : ℝ) (hx : -0.14 ≤ x) : HasDerivAt f (g x) x := by
    have h₀ : 0 < 1+x := by linarith
    have h₁ := ((hasDerivAt_id' x).const_add 1).log h₀.ne'
    have h₂ := (hasDerivAt_id' x).fun_sub (((hasDerivAt_id' x).pow 2).const_mul 0.6)
    convert h₁.fun_sub h₂ using 1
    unfold g
    norm_num
    field_simp
    ring
  have he : f 0 = 0 := by simp [f]
  apply sub_nonneg.mp
  change 0 ≤ f z
  rw [← he]
  rcases le_total 0 z with h₁ | h₁
  · have hm : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici _)
        (fun x hx => (h x (by have := Set.mem_Ici.mp hx; linarith)).continuousAt.continuousWithinAt)
        (fun x hx => (h x (by have := Set.mem_Ici.mp (interior_subset hx); linarith)).hasDerivWithinAt)
        (fun x hx => ?_)
      have := Set.mem_Ici.mp (interior_subset hx)
      unfold g
      positivity
    exact hm (Set.mem_Ici.mpr le_rfl) h₁ h₁
  · have hm : AntitoneOn f (Set.Icc (-0.14) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
        (fun x hx => (h x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (h x (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx => ?_)
      obtain ⟨hl, hu⟩ := Set.mem_Icc.mp (interior_subset hx)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hu (by linarith)) (by linarith)
    exact hm ⟨hz, h₁⟩ ⟨by norm_num, le_rfl⟩ h₁

private lemma log_shape [NeZero d] (hd : (1000 : ℝ) ≤ d) :
    -0.00236 * (d : ℝ) < ∑ j : Fin d, log (shape d j.val) := by
  have h₀ : (0 : ℝ) < d := by linarith
  calc
    _ < ∑ j : Fin d, (tilt d j.val - 0.6 * (tilt d j.val)^2) := by
      rw [sum_sub_distrib, ← mul_sum, sum_tilt, sum_tilt_sq]
      have h₂ : (1000000 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
      field_simp
      nlinarith only [h₂, mul_le_mul_of_nonneg_right h₂ (sq_nonneg (d : ℝ))]
    _ ≤ _ := sum_le_sum fun j _ => log_estimate (by
      have := (shape_range j).1
      unfold shape at this
      linarith)

private lemma reverse_sum (d : ℕ) (f : ℝ → ℝ) :
    (∑ j : Fin d, f (d - (j.val : ℝ))) = ∑ j : Fin d, f ((j.val : ℝ)+1) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin d => f ((j.val : ℝ)+1))]
  apply sum_congr rfl
  intro j _
  change _ = f ((j.rev.val : ℝ)+1)
  rw [Fin.val_rev, Nat.cast_sub j.isLt, Nat.cast_succ]
  congr 1
  ring

lemma breadth_sum (d : ℕ) : ∑ j : Fin d, breadth j ≤ 4 * (1 + log d) := by
  have h : (∑ j : Fin d, ((j.val : ℝ)+1)⁻¹) = (harmonic d : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ)+1)⁻¹), harmonic]
    push_cast
    rfl
  calc
    _ ≤ ∑ j : Fin d, 2 * (((j.val : ℝ)+1)⁻¹ + (d - (j.val : ℝ))⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      have hl : (0 : ℝ) < d - (j.val : ℝ) := sub_pos.mpr (by exact_mod_cast j.isLt)
      unfold breadth
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (shape_range j).2 (Nat.cast_nonneg (α := ℝ) d)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, reverse_sum d (fun x => x⁻¹), h]
      linarith [harmonic_le_one_add_log d]

lemma log_breadth [NeZero d] (hd : (1000 : ℝ) ≤ d)
    (hl : 4 * (1 + log d) ≤ 0.000001 * d) :
    d * (1.997634 - log d) < ∑ j : Fin d, log (breadth j) := by
  have h₀ : (0 : ℝ) < d := by linarith
  have he (j : Fin d) : log (breadth j) =
      log d + log (shape d j.val) - (log ((j.val : ℝ)+1) + log (d - (j.val : ℝ))) := by
    have hj : (0 : ℝ) < d - (j.val : ℝ) := sub_pos.mpr (by exact_mod_cast j.isLt)
    have := shape_pos j
    rw [breadth, log_div (by positivity) (by positivity), log_mul h₀.ne' this.ne',
      log_mul (by positivity) hj.ne']
  simp_rw [he]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, reverse_sum d log,
    Fin.sum_univ_eq_sum_range (fun j => log ((j : ℝ)+1)), sum_log_add_one_eq_log_factorial]
  have h := sum_log_le (show (1 : ℝ) ≤ d by linarith)
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at h
  linarith only [h, log_shape hd, hl, h₀]

/-- Choose enough blocks to make the price of end blocks negligible. -/
lemma many_blocks : ∀ᶠ d : ℕ in atTop,
    (1000 : ℝ) ≤ d ∧ 4 * (1 + log d) ≤ 0.000001 * d := by
  filter_upwards [polynomial_margin 4 (show (0 : ℝ) < 4 by norm_num)
    (show (0 : ℝ) < 0.000001 by norm_num), eventually_ge_atTop 1000] with d h hd
  have hd' : (1000 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hd', ?_⟩
  linarith [log_le_log (by linarith : (0 : ℝ) < d) (show (d : ℝ) ≤ d + 1 by linarith)]

def width (s : ℝ) (j : Fin d) : ℕ := ⌊s * breadth j⌋₊

lemma width_le {s : ℝ} (hs : 0 ≤ s) (j : Fin d) :
    (width s j : ℝ) ≤ s * breadth j := Nat.floor_le (mul_nonneg hs (breadth_pos j).le)

lemma widths (d : ℕ) : ∀ᶠ s : ℝ in atTop, 0 < s ∧
    (∑ j : Fin d, (width s j : ℝ)) ≤ s^2 ∧
    ∀ j : Fin d, 0 < width s j ∧
      log (breadth j) + (log s - 0.000006) ≤ log (width s j) := by
  have hp : (0 : ℝ) < 1 - exp (-0.000006) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hall : ∀ᶠ s : ℝ in atTop, ∀ j : Fin d,
      (s * breadth j) * exp (-0.000006) ≤ (width s j : ℝ) := by
    refine eventually_all.mpr fun j => ?_
    have hj := breadth_pos j
    filter_upwards [eventually_ge_atTop (1 / (breadth j * (1 - exp (-0.000006))))] with s h
    unfold width
    linarith only [Nat.lt_floor_add_one (s * breadth j),
      (div_le_iff₀ (mul_pos hj hp)).mp h]
  filter_upwards [hall, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (∑ j : Fin d, breadth j)] with s h hs ht
  refine ⟨hs, ?_, ?_⟩
  · rw [sq]
    exact (sum_le_sum (fun j _ => width_le hs.le j)).trans
      ((mul_sum ..).symm.le.trans (mul_le_mul_of_nonneg_left ht hs.le))
  · intro j
    have hj := breadth_pos j
    have hl := log_le_log (by positivity) (h j)
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul hs.ne' hj.ne', log_exp] at hl
    have hpos : (0 : ℝ) < width s j := (show 0 < s * breadth j * exp (-0.000006)
      by positivity).trans_le (h j)
    exact ⟨by exact_mod_cast hpos, by linarith⟩

end TruthMines.Results.CrossPolytopePacking
