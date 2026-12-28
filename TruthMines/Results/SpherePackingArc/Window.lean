module

public import TruthMines.Results.SpherePackingArc.Arc
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A fixed neighborhood on the Peng–Wu boundary

The compact arcs are the images of 257 ≤ |Y| ≤ 259. One open set and one
positive exponent work in every dimension and for every finite family.
The final bound removes the diagonal from the complex sum.
-/

@[expose] public section
noncomputable section

open Real
open scoped ComplexConjugate
namespace SpherePackingArc

/-- Right edge of the crossing strip at nonzero height. -/
def rightEdge (Y : ℝ) : ℂ :=
  (Real.tanh (π*Y/2) / Y : ℝ) + Real.tanh (π*Y/2) * Complex.I

/-- Fixed open rectangles, symmetric under complex conjugation. -/
def window : Set ℂ :=
  {z | 1/1024 < z.re ∧ z.re < 1/256 ∧
    Real.exp (-850) < 1 - |z.im| ∧ 1 - |z.im| < 1/2097152}

theorem isOpen_window : IsOpen window := by
  have h : Continuous (fun z : ℂ => 1 - |z.im|) :=
    continuous_const.sub Complex.continuous_im.abs
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)))

private lemma tanh_diff (x : ℝ) :
    1 - Real.tanh (x/2) = 2 / (Real.exp x + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have e : Real.exp x = Real.exp (x/2) * Real.exp (x/2) := by
    rw [← Real.exp_add, add_halves]
  have hp := Real.exp_pos (x/2)
  rw [e]
  field_simp
  ring

private lemma edge_bounds {Y : ℝ} (hy : 257 ≤ Y) (hy' : Y ≤ 259) :
    Real.exp (-850) < 1 - Real.tanh (π*Y/2) ∧ 1 - Real.tanh (π*Y/2) < 1/2097152 := by
  have h₁ : 700 ≤ π*Y := by nlinarith [Real.pi_gt_three]
  have h₂ : π*Y ≤ 850 := by nlinarith [Real.pi_lt_d2]
  have he : 4194304 < Real.exp (π*Y) := by
    have hh := Real.pow_div_factorial_le_exp 700 (show (0:ℝ) ≤ 700 by norm_num) 3
    norm_num [Nat.factorial] at hh
    exact lt_of_lt_of_le (by linarith : 4194304 < Real.exp 700) (Real.exp_le_exp.mpr h₁)
  rw [tanh_diff]
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_le_exp.mpr h₂]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

private lemma edge_pos {Y : ℝ} (hy : 257 ≤ Y) (hy' : Y ≤ 259) : rightEdge Y ∈ window := by
  obtain ⟨h₁,h₂⟩ := edge_bounds hy hy'
  have ht : 1/2 < Real.tanh (π*Y/2) := by linarith
  have hu : Real.tanh (π*Y/2) < 1 := by linarith [Real.exp_pos (-850)]
  have hp : 0 < Y := by linarith
  simp only [window, Set.mem_ofPred_eq, rightEdge, Complex.add_re, Complex.add_im,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
    add_zero, zero_add, abs_of_pos (show 0 < Real.tanh (π*Y/2) by linarith)]
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), (div_lt_iff₀ hp).mpr (by linarith), h₁, h₂⟩

/-- Both compact subarcs lie strictly inside the same window. -/
theorem rightEdge_mem {Y : ℝ} (hy : 257 ≤ |Y|) (hy' : |Y| ≤ 259) : rightEdge Y ∈ window := by
  rcases le_total 0 Y with h|h
  · rw [abs_of_nonneg h] at hy hy'
    exact edge_pos hy hy'
  · rw [abs_of_nonpos h] at hy hy'
    have hn := edge_pos hy hy'
    simpa only [window, Set.mem_ofPred_eq, rightEdge, Complex.add_re, Complex.add_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
      add_zero, zero_add, mul_neg, neg_div, Real.tanh_neg, div_neg, neg_neg, abs_neg] using hn

/-- Fixed, strictly positive rate for the entire open set. -/
def saving : ℝ := Real.exp (-850) ^ 2 / 8

theorem saving_pos : 0 < saving := by unfold saving; positivity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private lemma theta_abs_im (X : ι → E) (z : ℂ) :
    ‖theta X (z.re + |z.im| * Complex.I)‖ = ‖theta X z‖ := by
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h, Complex.re_add_im]
  · have e : (z.re : ℂ) + ↑|z.im| * Complex.I = conj z := by
      rw [abs_of_nonpos h]
      apply Complex.ext <;> simp
    rw [e]
    have ht : theta X (conj z) = conj (theta X z) := by
      simp only [theta, map_sum, ← Complex.exp_conj, map_mul, map_neg, map_pow,
        Complex.conj_ofReal]
    rw [ht, RCLike.norm_conj]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The same positive rate works on an open neighborhood of both compact
subarcs, uniformly over dimension and cardinality. The subtracted constant
is exactly the sum of the self-pair contributions. -/
theorem off_diagonal_window (X : ι → E) {m : ℕ} (hd : Module.finrank ℝ E = 2*m)
    {z : ℂ} (hz : z ∈ window) :
    z.re ^ m * ‖theta X z - (Fintype.card ι : ℂ)‖ ≤
      3 * control X m * Fintype.card ι * Real.exp (-(m : ℝ) * saving) := by
  obtain ⟨hx,hx',hy,hy'⟩ := hz
  have hx0 : 0 < z.re := by linarith
  have hl : Real.exp (-(7/2)/z.re) ≤ 1 - |z.im| :=
    le_trans (Real.exp_le_exp.mpr ((div_le_iff₀ hx0).mpr (by linarith))) hy.le
  have hh : 1 - |z.im| ≤ z.re ^ 2 / 2 := by nlinarith
  have hb := boundary_arc X hd hx0 hx'.le hl hh
  rw [theta_abs_im] at hb
  have hM := control_pos X m
  have he : -(m : ℝ) * (1 - |z.im|) ^ 2 / 8 ≤ -(m : ℝ) * saving := by
    unfold saving
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hy.le 2) (by norm_num))
      (by simp)
  have hgain : z.re ≤ Real.exp (-saving) := by
    have ht : Real.exp (-850) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hs : saving ≤ 1/8 := by
      unfold saving
      nlinarith [Real.exp_pos (-850)]
    linarith [Real.add_one_le_exp (-saving)]
  have hdiag : z.re ^ m ≤ control X m * Real.exp (-(m : ℝ) * saving) := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ hx0.le hgain m).trans
      (le_mul_of_one_le_left (by positivity) (one_le_control X m))
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_pos hx0 m).le).trans ?_
  rw [mul_add, Complex.norm_natCast]
  refine (add_le_add (hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by positivity))) (mul_le_mul_of_nonneg_right hdiag (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end SpherePackingArc
