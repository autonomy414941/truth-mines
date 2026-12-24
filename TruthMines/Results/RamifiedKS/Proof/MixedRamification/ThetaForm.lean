module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Hermitian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Hermitian kernel of a polarized period lattice

Scale the given Hermitian polarization by π. The alternating
imaginary term then exponentiates to one on pairs of periods.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

def herm (x y : V) : ℂ := (Real.pi : ℂ) * H.sesq x y

def size (x : V) : ℝ := (herm H x x).re

def phase (x y : V) := herm H x y - herm H y x

theorem herm_symm (x y : V) : conj (herm H x y) = herm H y x := by
  have h : conj (H.sesq x y) = H.sesq y x := H.hermitian.eq x y
  rw [herm,herm,map_mul,conj_ofReal,h]

theorem herm_self (x : V) : herm H x x = (size H x : ℂ) := by
  have h := congrArg Complex.im (herm_symm H x x)
  rw [conj_im] at h
  apply Complex.ext
  · rfl
  · rw [ofReal_im];linarith

theorem size_pos {x : V} (h : x ≠ 0) : 0 < size H x := by
  simp only [size,herm,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_pos Real.pi_pos (H.positive x h)

@[simp] theorem size_zero : size H 0 = 0 := by simp [size,herm]

theorem size_nonneg (x : V) : 0 ≤ size H x := by
  by_cases h : x = 0
  · simp [h]
  exact (size_pos H h).le

theorem herm_add_right (x y z : V) : herm H x (y+z) = herm H x y + herm H x z := by
  simp [herm,mul_add]

theorem herm_add_left (x y z : V) : herm H (x+y) z = herm H x z + herm H y z := by
  simp [herm,mul_add]

theorem herm_sub_right (x y z : V) : herm H x (y-z) = herm H x y - herm H x z := by
  simp [herm,mul_sub]

theorem herm_sub_left (x y z : V) : herm H (x-y) z = herm H x z - herm H y z := by
  simp [herm,mul_sub]

theorem herm_smul_right (x y : V) (c : ℂ) : herm H x (c • y) = c * herm H x y := by
  simp [herm,mul_left_comm]

theorem herm_smul_left (x y : V) (c : ℂ) : herm H (c • x) y = conj c * herm H x y := by
  simp [herm,mul_left_comm]

theorem herm_real_right (x y : V) (c : ℝ) : herm H x (c • y) = c * herm H x y := by
  rw [← Complex.coe_smul,herm_smul_right]

theorem herm_real_left (x y : V) (c : ℝ) : herm H (c • x) y = c * herm H x y := by
  rw [← Complex.coe_smul,herm_smul_left,conj_ofReal]

theorem size_smul (x : V) (c : ℂ) : size H (c • x) = ‖c‖^2 * size H x := by
  unfold size
  rw [herm_smul_left,herm_smul_right,← mul_assoc,conj_mul',← ofReal_pow]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem size_real (x : V) (c : ℝ) : size H (c • x) = c^2 * size H x := by
  rw [← Complex.coe_smul,size_smul,norm_real,Real.norm_eq_abs,sq_abs]

theorem phase_re (x y : V) : (phase H x y).re = 0 := by
  rw [phase,← herm_symm H x y,sub_re,conj_re,sub_self]

theorem phase_lattice (x y : L) : Complex.exp (phase H x y) = 1 := by
  obtain ⟨a,ha⟩ := H.integral x y
  have h : phase H x y = a * (2 * Real.pi * Complex.I) := by
    rw [phase,← herm_symm H x y]
    apply Complex.ext
    · simp
    · simp [herm,← ha]
      ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I]

end Theta

end

end TruthMines.MixedRamification
