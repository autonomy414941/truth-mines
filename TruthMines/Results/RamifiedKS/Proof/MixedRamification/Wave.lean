module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaForm

/-!
# Translation of a normalized holomorphic Gaussian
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

@[simp] theorem phase_self (x : V) : phase H x x = 0 := sub_self _

@[simp] theorem phase_right_zero (x : V) : phase H x 0 = 0 := by simp [phase,herm]
@[simp] theorem phase_left_zero (x : V) : phase H 0 x = 0 := by simp [phase,herm]

theorem phase_swap (x y : V) : phase H x y = -phase H y x := by simp [phase]

theorem phase_add_left (x y z : V) :
    phase H (x+y) z = phase H x z + phase H y z := by
  rw [phase,phase,phase,herm_add_left,herm_add_right]
  ring

theorem phase_add_right (x y z : V) :
    phase H x (y+z) = phase H x y + phase H x z := by
  rw [phase,phase,phase,herm_add_left,herm_add_right]
  ring

theorem phase_sub_left (x y z : V) :
    phase H (x-y) z = phase H x z - phase H y z := by
  rw [phase,phase,phase,herm_sub_left,herm_sub_right]
  ring

theorem phase_sub_right (x y z : V) :
    phase H x (y-z) = phase H x y - phase H x z := by
  rw [phase,phase,phase,herm_sub_left,herm_sub_right]
  ring

theorem phase_scale (x y : V) (c : ℝ) :
    phase H (c • x) y = c * phase H x y := by
  rw [phase,phase,herm_real_left,herm_real_right,mul_sub]

theorem phase_conj (x y : V) : conj (phase H x y) = -phase H x y := by
  rw [phase,map_sub,herm_symm,herm_symm,neg_sub]

def factor (n : ℕ) (x y : V) := Complex.exp (n * phase H x y)

@[simp] theorem factor_norm (n : ℕ) (x y : V) : ‖factor H n x y‖ = 1 := by
  simp [factor,Complex.norm_exp,phase_re]

theorem factor_lattice (n : ℕ) (v w : L) : factor H n v w = 1 := by
  rw [factor,Complex.exp_nat_mul,phase_lattice,one_pow]

def wave (n : ℕ) (a z : V) := Complex.exp
  (n * (2*herm H a z - (size H a : ℂ) - (size H z : ℂ)))

theorem wave_eq (n : ℕ) (a z : V) :
    wave H n a z = factor H n a z * Complex.exp (-(n:ℂ)*size H (z-a)) := by
  rw [wave,factor,← Complex.exp_add,phase,← herm_self,← herm_self,← herm_self,
    herm_sub_left,herm_sub_right,herm_sub_right]
  congr 1
  ring

theorem norm_wave (n : ℕ) (a z : V) :
    ‖wave H n a z‖ = Real.exp (-(n:ℝ)*size H (z-a)) := by
  rw [wave_eq,norm_mul,factor_norm,one_mul,Complex.norm_exp]
  simp

theorem wave_symm (n : ℕ) (a z : V) : conj (wave H n a z) = wave H n z a := by
  rw [wave,wave,← Complex.exp_conj]
  simp only [map_mul,map_sub,map_ofNat,map_natCast,herm_symm,conj_ofReal]
  congr 2
  ring

theorem wave_move (n : ℕ) (a w z : V) :
    wave H n a (z+w) = factor H n w z * (factor H n a w * wave H n (a-w) z) := by
  rw [wave_eq,wave_eq,show z+w-a = z-(a-w) by abel,← mul_assoc (factor H n a w),← mul_assoc,
    factor,factor,factor,factor,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  rw [phase_add_right,phase_sub_left]
  congr 1
  ring

end Theta

end

end TruthMines.MixedRamification
