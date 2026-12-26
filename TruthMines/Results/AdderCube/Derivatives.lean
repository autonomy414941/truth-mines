module

public import TruthMines.Results.AdderCube.Curvature

/-!
# Differentiating symmetric powers, including at a vanishing summand
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

open AdderSquare (sym sq_power)
open Filter Topology

def grad (q x : ℝ) := x*(x^2)^((q-2)/2)

theorem diff_abs {q : ℝ} (hq : 2 ≤ q) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z|^q) (q*x*|x|^(q-2)) x := by
  simp only [← sq_power]
  convert (((hasDerivAt_id' x).pow 2).rpow_const (p := q/2) (.inr (by linarith))) using 1
  norm_num
  rw [show (q-2)/2 = q/2-1 by ring]
  ring

private theorem diff_power {q : ℝ} (hq : 3 ≤ q) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z|^q) (q*grad q x) x := by
  simpa only [grad, sq_power, mul_assoc] using diff_abs (by linarith : 2 ≤ q) x

private theorem diff_grad {q : ℝ} (hq : 3 ≤ q) (x : ℝ) :
    HasDerivAt (grad q) ((q-1)*|x|^(q-2)) x := by
  by_cases hx : x = 0
  · subst x
    have hp : 0 < (q-2)/2 := by linarith
    have h : Continuous (fun z : ℝ ↦ (z^2)^((q-2)/2)) := by fun_prop
    rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, zero_rpow (by linarith : q-2 ≠ 0),
      mul_zero]
    have ht := (h.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    simp only [zero_pow (by decide : 2 ≠ 0), zero_rpow hp.ne'] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z ≠ 0 := hz
    simp [grad, smul_eq_mul, hn]
  have hp : 0 < x^2 := sq_pos_of_ne_zero hx
  have he : x^2*(x^2)^((q-2)/2-1) = (x^2)^((q-2)/2) := by
    rw [mul_comm, ← rpow_add_one hp.ne', sub_add_cancel]
  rw [← sq_power]
  convert (hasDerivAt_id' x).mul (((hasDerivAt_id' x).pow 2).rpow_const
    (p := (q-2)/2) (.inl hp.ne')) using 1
  · rfl
  norm_num
  linear_combination -(q-2)*he

def symGrad (q x r y : ℝ) := q*r*(grad q (x+r*y)-grad q (x-r*y))/2

theorem symGrad_zero (q x r : ℝ) : symGrad q x r 0 = 0 := by simp [symGrad]

theorem diff_sym {q : ℝ} (hq : 3 ≤ q) (x r y : ℝ) :
    HasDerivAt (fun z ↦ sym q x (r*z)) (symGrad q x r y) y := by
  convert (((diff_power hq (x+r*y)).comp y (((hasDerivAt_id' y).const_mul r).const_add x)).add
    ((diff_power hq (x-r*y)).comp y (((hasDerivAt_id' y).const_mul r).const_sub x))).div_const 2
      using 1
  · rfl
  unfold symGrad
  ring

theorem diff_symGrad {q : ℝ} (hq : 3 ≤ q) (x r y : ℝ) :
    HasDerivAt (symGrad q x r) (q*(q-1)*r^2*sym (q-2) x (r*y)) y := by
  convert ((((diff_grad hq (x+r*y)).comp y (((hasDerivAt_id' y).const_mul r).const_add x)).sub
    ((diff_grad hq (x-r*y)).comp y
      (((hasDerivAt_id' y).const_mul r).const_sub x))).const_mul (q*r)).div_const 2 using 1
  · rfl
  unfold sym
  ring

end TruthMines.Results.AdderCube
