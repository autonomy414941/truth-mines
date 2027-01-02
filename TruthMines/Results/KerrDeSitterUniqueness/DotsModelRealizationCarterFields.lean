/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterJets
import Mathlib.Tactic

/-! # The exact Carter Gram matrix and its real jets.

The Killing block is the difference of the two actual squared
Carter covectors. Its determinant and inverse are proved without
a nonzero-spin requirement. The rational jet formulas are then
identified with the true derivatives of the coefficient functions. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
open ScalarJet

def baseBlock (a kx ky : ℝ) (r u : OrbitPlane→ℝ) (p : OrbitPlane) : OrbitMatrix :=
  sym2 (kx^2*sig (r p) (u p) a) 0 (ky^2*sig (r p) (u p) a)

def cycBlock (a xi : ℝ) (r u D H : OrbitPlane→ℝ) (p : OrbitPlane) : OrbitMatrix :=
  let R := rad (r p) a
  let b := axis (u p)
  let s := sig (r p) (u p) a
  sym2 ((R^2*H p-a^2*b^2*D p)/(xi^2*s))
    (a*(b*D p-R*H p)/(xi^2*s)) ((a^2*H p-D p)/(xi^2*s))

theorem baseBlock_jet (a kx ky : ℝ) {r u : OrbitPlane→ℝ}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) (p : OrbitPlane) (i j : OrbitSlot) :
    actual (fun z=>baseBlock a kx ky r u z i j) p=baseJet a kx ky (actual r p) (actual u p) i j := by
  have hs : ContDiff ℝ ∞ (fun z=>sig (r z) (u z) a) := by unfold sig; fun_prop
  have H : actual (fun z=>sig (r z) (u z) a) p=sigJ a (actual r p) (actual u p) := by
    unfold sig sigJ
    rw [actual_add (hr.pow 2) (contDiff_const.mul (hu.pow 2)),actual_sq hr,
      actual_mul contDiff_const (hu.pow 2),actual_const,actual_sq hu]
  fin_cases i <;> fin_cases j <;>
    simp [baseBlock,baseJet,jetSym,sym2,actual_mul contDiff_const hs,actual_const,H]

theorem cycBlock_jet (a xi : ℝ) {r u D H : OrbitPlane→ℝ}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u)
    (hD : ContDiff ℝ ∞ D) (hH : ContDiff ℝ ∞ H)
    (hx : xi≠0) (hs : ∀ p,sig (r p) (u p) a≠0)
    (p : OrbitPlane) (i j : OrbitSlot) :
    actual (fun z=>cycBlock a xi r u D H z i j) p=
      cycJet a xi (actual r p) (actual u p) (actual D p) (actual H p) i j := by
  let Rs : OrbitPlane→ℝ := fun z=>rad (r z) a
  let bs : OrbitPlane→ℝ := fun z=>axis (u z)
  let ss : OrbitPlane→ℝ := fun z=>sig (r z) (u z) a
  let den : OrbitPlane→ℝ := fun z=>xi^2*ss z
  have hRs : ContDiff ℝ ∞ Rs := by unfold Rs rad; fun_prop
  have hbs : ContDiff ℝ ∞ bs := by unfold bs axis; fun_prop
  have hss : ContDiff ℝ ∞ ss := by unfold ss sig; fun_prop
  have hden : ContDiff ℝ ∞ den := contDiff_const.mul hss
  have hn : ∀ z,den z≠0 := fun z=>mul_ne_zero (pow_ne_zero _ hx) (hs z)
  have ER : actual Rs p=radJ a (actual r p) := by
    unfold Rs rad radJ
    rw [actual_add (hr.pow 2) contDiff_const,actual_sq hr,actual_const]
  have EB : actual bs p=axisJ (actual u p) := by
    unfold bs axis axisJ
    rw [actual_sub contDiff_const (hu.pow 2),actual_const,actual_sq hu]
  have ES : actual ss p=sigJ a (actual r p) (actual u p) := by
    unfold ss sig sigJ
    rw [actual_add (hr.pow 2) (contDiff_const.mul (hu.pow 2)),actual_sq hr,
      actual_mul contDiff_const (hu.pow 2),actual_const,actual_sq hu]
  have EDen : actual den p=mul (const (xi^2)) (sigJ a (actual r p) (actual u p)) := by
    unfold den
    rw [actual_mul contDiff_const hss,actual_const,ES]
  have E₀ : actual (fun z=>(Rs z^2*H z-a^2*bs z^2*D z)/den z) p =
      div (sub (mul (sq (actual Rs p)) (actual H p))
        (mul (mul (const (a^2)) (sq (actual bs p))) (actual D p))) (actual den p) := by
    rw [actual_div (((hRs.pow 2).mul hH).sub ((contDiff_const.mul (hbs.pow 2)).mul hD)) hden hn,
      actual_sub ((hRs.pow 2).mul hH) ((contDiff_const.mul (hbs.pow 2)).mul hD),
      actual_mul (hRs.pow 2) hH,actual_sq hRs,actual_mul (contDiff_const.mul (hbs.pow 2)) hD,
      actual_mul contDiff_const (hbs.pow 2),actual_const,actual_sq hbs]
  have E₁ : actual (fun z=>a*(bs z*D z-Rs z*H z)/den z) p =
      div (mul (const a) (sub (mul (actual bs p) (actual D p)) (mul (actual Rs p) (actual H p)))) (actual den p) := by
    rw [actual_div (contDiff_const.mul ((hbs.mul hD).sub (hRs.mul hH))) hden hn,
      actual_mul contDiff_const ((hbs.mul hD).sub (hRs.mul hH)),actual_const,
      actual_sub (hbs.mul hD) (hRs.mul hH),actual_mul hbs hD,actual_mul hRs hH]
  have E₂ : actual (fun z=>(a^2*H z-D z)/den z) p =
      div (sub (mul (const (a^2)) (actual H p)) (actual D p)) (actual den p) := by
    rw [actual_div ((contDiff_const.mul hH).sub hD) hden hn,
      actual_sub (contDiff_const.mul hH) hD,actual_mul contDiff_const hH,actual_const]
  simp only [ER,EB,EDen] at E₀ E₁ E₂
  fin_cases i <;> fin_cases j
  · exact E₀
  · exact E₁
  · exact E₁
  · exact E₂

theorem baseBlock_det (a kx ky : ℝ) (r u : OrbitPlane→ℝ) (p : OrbitPlane) :
    (baseBlock a kx ky r u p).det=kx^2*ky^2*(sig (r p) (u p) a)^2 := by
  simp [baseBlock,sym2,Matrix.det_fin_two]
  ring

theorem cycBlock_det (a xi : ℝ) (r u D H : OrbitPlane→ℝ) (p : OrbitPlane)
    (hx : xi≠0) (hs : sig (r p) (u p) a≠0) :
    (cycBlock a xi r u D H p).det= -(D p*H p)/xi^4 := by
  simp [cycBlock,sym2,Matrix.det_fin_two]
  unfold sig at hs
  unfold rad axis sig
  field_simp [hx,hs]
  ring

theorem baseBlock_inv (a kx ky : ℝ) (r u : OrbitPlane→ℝ) (p : OrbitPlane)
    (hx : kx≠0) (hy : ky≠0) (hs : sig (r p) (u p) a≠0) :
    (baseBlock a kx ky r u p)⁻¹=baseInv (r p) (u p) a kx ky := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [baseBlock,baseInv,sym2,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hx,hy,hs]

theorem cycBlock_inv (a xi : ℝ) (r u D H : OrbitPlane→ℝ) (p : OrbitPlane)
    (hx : xi≠0) (hs : sig (r p) (u p) a≠0) (hD : D p≠0) (hH : H p≠0) :
    (cycBlock a xi r u D H p)⁻¹=cycInv (r p) (u p) a xi (D p) (H p) := by
  apply Matrix.inv_eq_left_inv
  unfold sig at hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycBlock,cycInv,sym2,Matrix.mul_apply,Fin.sum_univ_two,rad,axis,sig] <;>
    field_simp [hx,hs,hD,hH] <;> ring

theorem baseBlock_smooth (a kx ky : ℝ) {r u : OrbitPlane→ℝ} (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u)
    (i j : OrbitSlot) : ContDiff ℝ ∞ (fun p=>baseBlock a kx ky r u p i j) := by
  fin_cases i <;> fin_cases j <;> simp [baseBlock,sig,sym2] <;> fun_prop

theorem cycBlock_smooth (a xi : ℝ) {r u D H : OrbitPlane→ℝ}
    (hr : ContDiff ℝ ∞ r) (hu : ContDiff ℝ ∞ u) (hD : ContDiff ℝ ∞ D) (hH : ContDiff ℝ ∞ H)
    (hx : xi≠0) (hs : ∀ p,sig (r p) (u p) a≠0) (i j : OrbitSlot) :
    ContDiff ℝ ∞ (fun p=>cycBlock a xi r u D H p i j) := by
  have hsmooth : ContDiff ℝ ∞ (fun p=>xi^2*sig (r p) (u p) a) := by unfold sig; fun_prop
  fin_cases i <;> fin_cases j <;> simp [cycBlock,sym2] <;>
    apply ContDiff.div _ hsmooth (fun p=>mul_ne_zero (pow_ne_zero _ hx) (hs p)) <;>
    (try simp only [rad,axis])
  all_goals fun_prop

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Carter
