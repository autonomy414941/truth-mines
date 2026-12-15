import TruthMines.CubicSurfaces.GradientCost

/-! # The product of the selected primes and good reduction -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {F : Form} {m K l n : ℕ} {w : Batch F m K l n}

open SquarefreeBoxes (contribution contribution_fin contribution_inf ord ord_nat step_le_ord unit_coprime int_le)

namespace Batch

def modulus (w : Batch F m K l n) := ∏ p ∈ w.primes, p

def parameter (w : Batch F m K l n) := w.size^(2*K+1)

lemma parameter_eq (w : Batch F m K l n) : w.coord none = (w.parameter : ℚ) := by
  simp [coord,params,slope,parameter]

lemma parameter_pos (w : Batch F m K l n) : 0 < w.parameter :=
  pow_pos (show 0 < w.size from lt_of_lt_of_le (by decide) w.pos) _

lemma modulus_pos (w : Batch F m K l n) : 0 < w.modulus :=
  prod_pos fun p hp => (w.good p hp).1.pos

lemma log_modulus (w : Batch F m K l n) : (n : ℝ) * l * log w.size ≤ log w.modulus := by
  have hp : 0 < w.size := lt_of_lt_of_le (by decide) w.pos
  have he : (w.size^l)^n ≤ w.modulus := by
    calc
      _ = ∏ _p ∈ w.primes, w.size^l := by rw [prod_const,w.card]
      _ ≤ w.modulus := prod_le_prod fun p h => (w.good p h).2.1.le
  have hh := log_le_log (show (0 : ℝ) < ((w.size^l)^n : ℕ) by positivity)
    (Nat.cast_le.mpr he)
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,← mul_assoc] at hh
  exact hh

lemma coprime (w : Batch F m K l n) (i : Fin m) :
    IsCoprime (w.modulus : ℤ) ((w.pts i 3) * part F 2 (w.pts i)) := by
  rw [modulus,Nat.cast_prod]
  exact IsCoprime.prod_left fun p hp =>
    (Nat.prime_iff_prime_int.mp (w.good p hp).1).coprime_iff_not_dvd.mpr
      ((w.good p hp).2.2.2 i).1

lemma divides (w : Batch F m K l n) (i j : Fin m) :
    (w.modulus : ℤ) ∣ (label F w.size K (w.pts i)).det (label F w.size K (w.pts j)) := by
  rw [modulus,Nat.cast_prod]
  apply prod_dvd_of_coprime _ (fun p hp => ((w.good p hp).2.2.2 i).2 j)
  exact fun p hp q hq hne => (Nat.coprime_primes (w.good p hp).1
    (w.good q hq).1 |>.mpr hne).isCoprime

variable (v : FinPlace ℚ)

lemma units (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (w.pts i 3) = 1 ∧ v.abv (part F 2 (w.pts i)) = 1 :=
  ⟨unit_coprime v (w.coprime i).of_mul_right_left hv,
    unit_coprime v (w.coprime i).of_mul_right_right hv⟩

lemma grad_unit (h : F.IsHomogeneous 3) (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (grad F w.coord w.last i 2) = 1 := by
  rw [grad,w.lift_eq,value,cast_scale h.pderiv,map_mul,map_pow,map_inv₀,
    (units v hv i).1,inv_one,one_pow,one_mul]
  exact (units v hv i).2

lemma proj_bound (hv : v.abv w.modulus ≠ 1) (i : Fin m) (j : Fin 2) :
    v.abv (w.coord (some (i,j))) ≤ 1 := by
  fin_cases j <;> simp [coord,params,proj,frame,(units v hv i).1,int_le v]

end Batch

end CubicSurfaces
