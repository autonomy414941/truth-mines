module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersArithmetic
public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.Statement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact spectral core and its unitary extension in arbitrary dimension. -/

@[expose] public section

open Matrix Polynomial BigOperators

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

def coreZ : Matrix (Fin 4) (Fin 4) G := sumZ.submatrix Fin.castSucc Fin.castSucc
noncomputable def unitCore : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (vZ i.castSucc j.castSucc : ℂ)/7
def scaleCore (f : Fin 4 → G) (i : Fin 4) : ℂ := 49 * (f i : ℂ)

theorem unitCore_mem : unitCore ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitCore,vZ,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Matrix.one_apply,Fin.sum_univ_succ,Matrix.of_apply]

theorem core_identity : Matrix.diagonal (scaleCore coreA) +
    unitCore * Matrix.diagonal (scaleCore coreB) * star unitCore =
      coreZ.map GaussianInt.toComplex := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [scaleCore,coreA,coreB,coreZ,unitCore,aZ,bZ,vZ,sumZ,gi,Matrix.mul_apply,
      Matrix.diagonal_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Fin.sum_univ_succ,Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply,
      GaussianInt.toComplex_def'] <;> ring

private def valueAt (x : G) := laplace 4 (Matrix.scalar (Fin 4) x + coreZ)
private theorem valueAt_eq (x : G) : (-coreZ).charpoly.eval x = valueAt x := by
  rw [Matrix.eval_charpoly,sub_neg_eq_add,valueAt,laplace_eq_det]

private theorem atZero : valueAt 0 = gi (-49133869660659) (-83409532757992) := by decide
private theorem atOne : valueAt 1 = gi (-49130509929696) (-83525080267552) := by decide
private theorem atNegOne : valueAt (-1) = gi (-49137172821120) (-83294076415872) := by decide
private theorem atTwo : valueAt 2 = gi (-49127093567067) (-83640718978656) := by decide
private theorem atNegTwo : valueAt (-2) = gi (-49140419472219) (-83178711207088) := by decide

private theorem quartic_difference {R : Type*} [CommRing R] (p : R[X]) (h : p.natDegree = 4) :
    12 * p.coeff 1 = 8 * (p.eval 1 - p.eval (-1)) - (p.eval 2 - p.eval (-2)) := by
  have ev (z : R) : p.eval z = ∑ j ∈ Finset.range 5, p.coeff j * z^j := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp [h,Polynomial.eval_finsetSum]
  rw [ev,ev,ev,ev]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  ring

private theorem coreZ_zero :
    (-coreZ).charpoly.coeff 0 = gi (-49133869660659) (-83409532757992) := by
  rw [Polynomial.coeff_zero_eq_eval_zero,valueAt_eq,atZero]

private theorem coreZ_one :
    (-coreZ).charpoly.coeff 1 = gi 3331435520 (-115501920156) := by
  have h := quartic_difference (-coreZ).charpoly (by simp)
  rw [valueAt_eq,valueAt_eq,valueAt_eq,valueAt_eq,atOne,atNegOne,atTwo,atNegTwo] at h
  apply mul_left_cancel₀ (show (12 : G) ≠ 0 by decide)
  exact h.trans (by decide)

theorem core_combined :
    let P := (-(coreZ.map GaussianInt.toComplex)).charpoly
    P.coeff 0 + 49 * (c₀ : ℂ) * P.coeff 1 =
      (gi 19380402923833 94160008385212 : ℂ) := by
  have h : -(coreZ.map GaussianInt.toComplex) = (-coreZ).map GaussianInt.toComplex := by
    ext i j; simp
  dsimp only
  rw [h,Matrix.charpoly_map,Polynomial.coeff_map,Polynomial.coeff_map,coreZ_zero,coreZ_one]
  have hz : gi (-49133869660659) (-83409532757992) +
      49 * c₀ * gi 3331435520 (-115501920156) = gi 19380402923833 94160008385212 := by decide
  simpa only [map_add,map_mul,map_ofNat] using congrArg GaussianInt.toComplex hz

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
