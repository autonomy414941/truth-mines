module

public import TruthMines.Results.AdderRate.Cosh
public import TruthMines.Results.AdderRate.Binary
public import TruthMines.Results.AdderRate.Controls
public import TruthMines.Core.InformationTheory.ExponentialPacking

/-!
# Summing the two orientations of a mark in a real field
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data TruthMines.Core.InformationTheory.ExponentialPacking

def bit (o : Bool) : Letter 0 := if o then 0 else 1

def forced (b : ℝ) : Mark → ℝ
  | none => 0
  | some o => field b (bit o) (bit (!o))

abbrev scale := markScale

def budget (B C r ν β b : ℝ) : Mark → ℝ
  | none => exp (B+(r^2/C-r)*b^2)
  | some o => β*exp (r*forced b (some o)-ν)

theorem scale_nonneg {β : ℝ} (h : 0 ≤ β) (m : Mark) : 0 ≤ scale β m :=
  markScale_nonneg h m

theorem budget_nonneg (B C r ν : ℝ) {β : ℝ} (h : 0 ≤ β) (b : ℝ) (m : Mark) :
    0 ≤ budget B C r ν β b m := by
  cases m <;> simp only [budget] <;> positivity

private theorem mixture (r C d b : ℝ) (hr : 0 ≤ r) (hc : 1 ≤ C) (hc' : C ≤ 3/2)
    (hd : 0 ≤ d) (h : r*(1+2*d*C) ≤ C*(1+d)) :
    exp (r^2/C*b^2)+d*cosh (2*r*b) ≤ (1+d)*exp (r*b^2) := by
  have hp : 0 < C := by linarith
  let z := r^2/C*b^2
  have hl : (2*r*b)^2/6 ≤ z := by
    unfold z
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ r^2*b^2)]
  have hu : z ≤ (2*r*b)^2/2 := by
    unfold z
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ C)
      (by positivity : 0 ≤ r^2*b^2)]
  have lin : 1+d*(1+((2*r*b)^2/2-z)) ≤ (1+d)*(r*b^2-z+1) := by
    unfold z
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r*b^2)]
  calc
    _ ≤ exp z + d*(exp z*(1+((2*r*b)^2/2-z))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (cosh_prefactor _ _ hl hu) hd)
    _ = exp z*(1+d*(1+((2*r*b)^2/2-z))) := by ring
    _ ≤ exp z*((1+d)*exp (r*b^2-z)) := mul_le_mul_of_nonneg_left
      (lin.trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))) (by positivity)
    _ = _ := by rw [mul_left_comm, ← exp_add, add_sub_cancel]

private theorem orientations (B C r ν β b : ℝ) :
    ∑ m, budget B C r ν β b m =
      exp (B-r*b^2)*exp (r^2/C*b^2) +
        β*exp (-(r*b^2))*(2*exp (-ν))*cosh (2*r*b) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  have h₁ : forced b (some true) = -2*b-b^2 := by
    norm_num [forced,field,changeBit,bit]
  have h₂ : forced b (some false) = 2*b-b^2 := by norm_num [forced,field,changeBit,bit]
  simp only [budget, h₁, h₂, cosh_eq]
  rw [show B+(r^2/C-r)*b^2 = (B-r*b^2)+r^2/C*b^2 by ring,
    show r*(-2*b-b^2)-ν = -(r*b^2)+ -ν+ -(2*r*b) by ring,
    show r*(2*b-b^2)-ν = -(r*b^2)+ -ν +2*r*b by ring]
  simp only [exp_add]
  ring

theorem budget_bound {f : Path} {x : ℝ} (h : Bounds f x) (b : ℝ) :
    ∑ m, budget (f.B.val x) (f.C.val x) (f.tax.val x) (f.nu.val x) (f.beta x) b m ≤
      exp (f.cost x) := by
  have hp := h.beta_nonneg
  have hq := h.q_pos
  have hm := mixture _ _ (f.beta x*f.q.val x) b h.t0 h.c0 h.c1
    (by positivity) (by rw [← mul_assoc 2]; exact h.field_bound)
  let r := f.tax.val x
  let B := f.B.val x
  let β := f.beta x
  let q := f.q.val x
  rw [orientations]
  calc
    _ ≤ exp (B-r*b^2)*exp (r^2/f.C.val x*b^2) +
        β*exp (-(r*b^2))*(exp B*q)*cosh (2*r*b) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.allowance (by positivity)) (cosh_pos _).le)
    _ = exp (B-r*b^2)*(exp (r^2/f.C.val x*b^2)+β*q*cosh (2*r*b)) := by
      rw [sub_eq_add_neg, exp_add]
      ring
    _ ≤ exp (B-r*b^2)*((1+β*q)*exp (r*b^2)) :=
      mul_le_mul_of_nonneg_left hm (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← exp_add, sub_add_cancel, Path.cost, exp_add,
        exp_log (by positivity), mul_comm]

end TruthMines.Results.AdderRate
