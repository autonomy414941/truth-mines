module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Peak

/-!
# The weighted centre in the product of two theta kernels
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

def mix (n m : ℕ) (b a : V) := a + ((n:ℝ)/(n+m:ℝ)) • (b-a)

def rate (n m : ℕ) : ℝ := (n:ℝ)*m/(n+m:ℝ)

def coeff (n m : ℕ) (b a : V) (v : L) :=
  factor H n b v * Complex.exp (-(rate n m : ℂ) * size H (b-v.val-a))

theorem coeff_norm (n m : ℕ) (b a : V) (v : L) :
    ‖coeff H n m b a v‖ = Real.exp (-rate n m * size H (b-v.val-a)) := by
  rw [coeff,norm_mul,factor_norm,one_mul,norm_exp]
  simp

theorem factor_mix {n m : ℕ} (hn : 0 < n) (b a z : V) :
    factor H (n+m) (mix n m b a) z = factor H n b z * factor H m a z := by
  rw [factor,factor,factor,mix,phase_add_left,phase_scale,phase_sub_left,← exp_add]
  push_cast
  congr 1
  have e : (n:ℂ)+m ≠ 0 := by
    exact_mod_cast (by omega : n+m ≠ 0)
  field_simp
  ring

theorem size_mix {n m : ℕ} (hn : 0 < n) (b a : V) :
    ((n:ℂ)+m) * size H (mix n m b a) =
      n * (size H b:ℂ) + m * (size H a:ℂ) - (rate n m:ℂ) * size H (b-a) := by
  simp only [← herm_self,mix,rate,herm_add_left,herm_add_right,
    herm_real_left,herm_real_right,herm_sub_left,herm_sub_right]
  push_cast
  have e : (n:ℂ)+m ≠ 0 := by
    exact_mod_cast (by omega : n+m ≠ 0)
  field_simp
  ring

theorem wave_mix {n m : ℕ} (hn : 0 < n) (b a z : V) :
    wave H n b z * wave H m a z =
      Complex.exp (-(rate n m:ℂ)*size H (b-a)) * wave H (n+m) (mix n m b a) z := by
  rw [wave_eq,wave_eq,wave_eq,factor_mix H hn,mul_mul_mul_comm,← exp_add,
    mul_left_comm (Complex.exp _),← exp_add,
    show z - mix n m b a = mix n m (z-b) (z-a) by
      unfold mix
      rw [show z-b-(z-a) = -(b-a) by abel,smul_neg];abel]
  congr 2
  rw [Nat.cast_add,neg_mul ((n:ℂ)+m),size_mix H hn,show z-b-(z-a) = a-b by abel,size_switch H a b]
  ring

theorem piece_mix {n m : ℕ} (hn : 0 < n) (b a z : V) (v w : L) :
    piece H n b z (v+w) * piece H m a z w =
      coeff H n m b a v * piece H (n+m) (mix n m (b-v.val) a) z w := by
  have ht : mix n m (b-v.val-w.val) (a-w.val) = mix n m (b-v.val) a - w.val := by
    unfold mix
    rw [show b-v.val-w.val-(a-w.val) = b-v.val-a by abel]
    abel
  rw [piece,piece,piece,coeff,Submodule.coe_add,factor_add,← sub_sub,
    mul_mul_mul_comm,wave_mix H hn,ht,factor_mix H hn,factor_sub,factor_lattice,div_one,
    show b-v.val-w.val-(a-w.val) = b-v.val-a by abel]
  ring

theorem rate_ge {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    (n:ℝ)/3 ≤ rate n m := by
  have h : (n:ℝ) ≤ m := by exact_mod_cast hm
  rw [rate,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

end Theta

end

end TruthMines.MixedRamification
