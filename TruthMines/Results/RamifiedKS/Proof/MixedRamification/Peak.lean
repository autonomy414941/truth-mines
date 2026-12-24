module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Wave
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Gaussian

/-!
# Periodization of a peak section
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

theorem factor_add (n : ℕ) (x y z : V) :
    factor H n x (y+z) = factor H n x y * factor H n x z := by
  rw [factor,phase_add_right,mul_add,Complex.exp_add]
  rfl

theorem factor_sub (n : ℕ) (x y z : V) :
    factor H n (x-y) z = factor H n x z / factor H n y z := by
  rw [factor,phase_sub_left,mul_sub,Complex.exp_sub]
  rfl

theorem factor_neg (n : ℕ) (x y : V) :
    factor H n (-x) y = (factor H n x y)⁻¹ := by
  rw [← zero_sub x,factor_sub]
  simp [factor]

theorem factor_conj (n : ℕ) (x y : V) :
    conj (factor H n x y) = factor H n y x := by
  rw [factor,factor,← Complex.exp_conj,map_mul,map_natCast,phase_conj,phase_swap H y x]

theorem factor_ne (n : ℕ) (x y : V) : factor H n x y ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem size_neg (x : V) : size H (-x) = size H x := by
  simp [size,herm]

theorem size_switch (x y : V) : size H (x-y) = size H (y-x) := by
  rw [← size_neg,neg_sub]

def piece (n : ℕ) (a z : V) (v : L) :=
  factor H n a v * wave H n (a-v.val) z

def peak (n : ℕ) (a z : V) := ∑' v, piece H n a z v

theorem piece_norm (n : ℕ) (a z : V) (v : L) :
    ‖piece H n a z v‖ = Real.exp (-(n:ℝ)*size H (a-z-v.val)) := by
  rw [piece,norm_mul,factor_norm,one_mul,norm_wave,size_switch,
    show a-v.val-z = a-z-v.val by abel]

theorem piece_shift (n : ℕ) (a z : V) (w v : L) :
    piece H n a (z+w.val) v = factor H n w z * piece H n a z (v+w) := by
  rw [piece,piece,wave_move,factor_sub,factor_lattice,div_one,Submodule.coe_add,
    factor_add,sub_sub]
  ring

theorem peak_shift (n : ℕ) (a z : V) (w : L) :
    peak H n a (z+w.val) = factor H n w z * peak H n a z := by
  unfold peak
  rw [← (Equiv.addRight w).tsum_eq (piece H n a z),← tsum_mul_left]
  exact tsum_congr fun v => piece_shift H n a z w v

theorem piece_conj (n : ℕ) (a z : V) (v : L) :
    conj (piece H n a z v) = piece H n z a (-v) := by
  rw [piece,piece,map_mul,factor_conj,wave_symm,sub_eq_add_neg a,wave_move,
    factor_neg,Submodule.coe_neg,← mul_assoc, mul_inv_cancel₀ (factor_ne H n v a),one_mul]

theorem peak_conj (n : ℕ) (a z : V) : conj (peak H n a z) = peak H n z a := by
  unfold peak
  rw [← (Equiv.neg L).tsum_eq (piece H n z a),Complex.conj_tsum]
  exact tsum_congr fun v => piece_conj H n a z v

theorem peak_shift_left (n : ℕ) (a z : V) (w : L) :
    peak H n (a+w.val) z = factor H n a w * peak H n a z := by
  rw [← peak_conj,peak_shift,map_mul,factor_conj,peak_conj]

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem summable_piece {n : ℕ} (hn : 0 < n) (a z : V) :
    Summable (piece H n a z) := by
  apply Summable.of_norm
  simp only [piece_norm]
  exact gaussian H (by exact_mod_cast hn) (a-z)

end Theta

end

end TruthMines.MixedRamification
