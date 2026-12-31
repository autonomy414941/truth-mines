/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceData
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Smoothness of the pole-free reference coefficients on the actual
positive-`rho` domain, including both axes and the horizon. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity

def ringRegular : Set E := {x | 0 < sigma0 x}

theorem ringRegular_open : IsOpen ringRegular :=
  isOpen_lt continuous_const continuous_sigma0

theorem ringRegular_eq {ν : ℝ} (hν : 0 < ν) :
    ringRegular = {x | 0 < rho ν x} := by
  ext x
  exact (rho_pos_iff hν x).symm

theorem contDiffOn_sigma0_inv : ContDiffOn ℝ ∞ (fun x => 1 / sigma0 x) ringRegular :=
  contDiffOn_const.div contDiffOn_sigma0 (fun _ h => h.ne')

theorem contDiffOn_ringXi : ContDiffOn ℝ ∞ ringXi ringRegular := by
  exact (show ContDiffOn ℝ ∞ (fun x => -(u1 x+u2 x-1)) ringRegular from by
    unfold u1 u2; fun_prop).mul contDiffOn_sigma0_inv

theorem contDiffOn_ringEta : ContDiffOn ℝ ∞ ringEta ringRegular := by
  exact (show ContDiffOn ℝ ∞ (fun x => -(u1 x+u2 x+1)) ringRegular from by
    unfold u1 u2; fun_prop).mul contDiffOn_sigma0_inv

theorem contDiffOn_rho {ν : ℝ} (hν : 0 < ν) :
    ContDiffOn ℝ ∞ (rho ν) ringRegular := by
  exact contDiffOn_sigma0.div (by unfold u1 u2; fun_prop)
    (fun x _ => (mul_pos hν (sum_u_add_one_pos x)).ne')

theorem contDiffOn_reference {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => reference ν x i j) ringRegular := by
  have hσ := contDiffOn_sigma0
  have hInv := contDiffOn_sigma0_inv
  have hξ := contDiffOn_ringXi
  have hη := contDiffOn_ringEta
  have hu1 : ContDiffOn ℝ ∞ u1 ringRegular := by unfold u1; fun_prop
  have hu2 : ContDiffOn ℝ ∞ u2 ringRegular := by unfold u2; fun_prop
  have hνm : 1-ν ≠ 0 := (sub_pos.mpr hν1).ne'
  have hνm' : ν-1 ≠ 0 := (sub_neg.mpr hν1).ne
  have hνp : 1+ν ≠ 0 := (by linarith : 0 < 1+ν).ne'
  have hνsq : 1-ν^2 ≠ 0 := (by nlinarith [sq_nonneg ν] : 0 < 1-ν^2).ne'
  have hνsqrt : Real.sqrt (1-ν^2) ≠ 0 := (Real.sqrt_pos_of_pos (by nlinarith : 0 < 1-ν^2)).ne'
  have hfpos (x : E) (hx : x ∈ ringRegular) : 0 < 1+2*ν*ringXi x+ν^2 :=
    (sq_pos_of_pos (sub_pos.mpr hν1)).trans_le (ring_fx_bounds hν hx).1
  have hxpos (x : E) (hx : x ∈ ringRegular) : 0 < 1+ν*ringXi x := by
    have hl := (ringXi_bounds hx).1
    nlinarith [mul_le_mul_of_nonneg_left hl hν.le]
  have heneg (x : E) (hx : x ∈ ringRegular) : ringEta x-1 ≠ 0 := by
    have h := ringEta_le_neg_one hx
    exact ne_of_lt (by linarith)
  have hF : ∀ x ∈ ringRegular, 1+2*ν*ringXi x+ν^2 ≠ 0 :=
    fun x hx => (hfpos x hx).ne'
  have hX : ∀ x ∈ ringRegular, (1-ν)*(1+ν*ringXi x) ≠ 0 :=
    fun x hx => mul_ne_zero hνm (hxpos x hx).ne'
  have hY : ∀ x ∈ ringRegular, (1-ν)^2*(ringEta x-1)*(1+2*ν*ringXi x+ν^2) ≠ 0 :=
    fun x hx => mul_ne_zero (mul_ne_zero (pow_ne_zero _ hνm) (heneg x hx)) (hF x hx)
  have hQY : ∀ x ∈ ringRegular, (1-ν)^4*(1+ν)*(ringEta x-1)^2*(1+2*ν*ringXi x+ν^2) ≠ 0 :=
    fun x hx => mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hνm) hνp)
      (pow_ne_zero _ (heneg x hx))) (hF x hx)
  have hC : ∀ x ∈ ringRegular, (1-ν)*(ringEta x-1)*(1+2*ν*ringXi x+ν^2) ≠ 0 :=
    fun x hx => mul_ne_zero (mul_ne_zero hνm (heneg x hx)) (hF x hx)
  have hD : ∀ x ∈ ringRegular, (ν-1)*(1+2*ν*ringXi x+ν^2) ≠ 0 :=
    fun x hx => mul_ne_zero hνm' (hF x hx)
  have eξ (x : E) : -(u1 x+u2 x-1)*(1/sigma0 x)=ringXi x := rfl
  have eη (x : E) : -(u1 x+u2 x+1)*(1/sigma0 x)=ringEta x := rfl
  simp only [reference,eξ,eη]
  fun_prop (disch := assumption)

end TruthMines.Results.BlackRingRigidity
