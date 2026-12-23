module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RootFourierWeights
/-! # Exact half-modulus in the real Whittaker rank recursion -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix Set
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def rhoPair (x:Fin n→ℝ):ℂ:=∑i:Fin n,rootShift i*(x i:ℂ)
def radialDelta (x:Fin n→ℝ):ℂ:=Complex.exp (rhoPair x)

theorem logDiagonal_absDet (x:Fin n→ℝ):
    |(positiveDiagonalGL (expPositive x)).val.det|=Real.exp (∑i,x i):=by
  change |(Matrix.diagonal (fun i=>Real.exp (x i))).det|=_
  rw [Matrix.det_diagonal,←Real.exp_sum,abs_of_pos (Real.exp_pos _)]

private def upperLinear (y:Fin n→ℝ):ℝ:=∑i:Fin n,y i*((2:ℝ)*i.val+1-n)
private def fourierLinear (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):ℝ:=
  (∑i:Fin n,((n-i.val:ℕ):ℝ)*y i)-(∑j:Fin (n+1),(j.val:ℝ)*x j)

private theorem logUpperModulus_exp (y:Fin n→ℝ):
    (logUpperModulus y:ℝ)=(2:ℝ)^n*Real.exp (upperLinear y):=by
  change (2:ℝ)^n*rootJacobian (expUnits y)=_
  rw [rootJacobian_powers _ _ (fun i=>Real.exp_pos (y i))]
  congr 1
  unfold upperLinear;rw [Real.exp_sum]
  apply Finset.prod_congr rfl;intro i _
  change (Real.exp (y i))^((2:ℝ)*i.val+1-n)=_
  rw [Real.exp_mul]

private theorem weight_balance (a:Fin (n+1)→ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    (upperLinear y:ℂ)+((∑i,y i:ℝ):ℂ)*(-godementLowerDetExponent a)+(fourierLinear x y:ℂ)+
      ((∑i,x i:ℝ):ℂ)*godementExponent a (Fin.last n)=
      rhoPair x+(((∑i,x i)-(∑i,y i):ℝ):ℂ)*a 0+(-rhoPair y):=by
  have hx:(∑j:Fin (n+1),(x j:ℂ))*godementExponent a (Fin.last n)-
        (∑j:Fin (n+1),(j.val:ℂ)*(x j:ℂ))=rhoPair x+(∑j:Fin (n+1),(x j:ℂ))*a 0:=by
    unfold rhoPair
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _
    simp only [godementExponent,Fin.rev_last,rootShift,Fin.val_zero,Nat.cast_zero,sub_zero,
      Nat.cast_add,Nat.cast_one];ring
  have hy:(∑i:Fin n,(y i:ℂ)*(2*(i.val:ℂ)+1-(n:ℂ)))+
      (∑i:Fin n,(y i:ℂ))*(-godementLowerDetExponent a)+
      (∑i:Fin n,((n-i.val:ℕ):ℂ)*(y i:ℂ))= -((∑i:Fin n,(y i:ℂ))*a 0)-rhoPair y:=by
    unfold rhoPair
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib,
      ←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _
    simp only [godementLowerDetExponent,rootShift,Nat.cast_sub i.isLt.le,Nat.cast_add,Nat.cast_one];ring
  unfold upperLinear fourierLinear
  push_cast
  linear_combination hx+hy

private theorem exp_regroup (A B C D R S T k w:ℂ)(h:A+B+C+D=R+S+T):
    (k*Complex.exp A)*Complex.exp B*(Complex.exp C*w)*Complex.exp D=
      Complex.exp R*(k*Complex.exp S*w)*Complex.exp T:=by
  have H:=congrArg Complex.exp h
  simp only [Complex.exp_add] at H
  calc
    _=k*w*(Complex.exp A*Complex.exp B*Complex.exp C*Complex.exp D):=by ring
    _=_:=by rw [H];ring

/-- The upper Borel density, both determinant characters, and the Fourier
Jacobian give the same half-modulus and the correct signed Gaussian kernel. -/
theorem godement_toda_weight (a:Fin (n+1)→ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    ((logUpperModulus y:ℝ):ℂ)*
      ((|(positiveDiagonalGL (expPositive y)).val.det|:ℝ):ℂ)^(-godementLowerDetExponent a)*
      rootRectValue (fun i=>(Real.exp (y i))⁻¹) (fun j=>Real.exp (x j))*
      ((|(positiveDiagonalGL (expPositive x)).val.det|:ℝ):ℂ)^godementExponent a (Fin.last n)=
      radialDelta x*rankTodaKernel (a 0) x y*(radialDelta y)⁻¹:=by
  rw [logUpperModulus_exp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    logDiagonal_absDet,logDiagonal_absDet,exp_cpow_real,exp_cpow_real,rootRectValue_log]
  unfold radialDelta rankTodaKernel
  rw [←Complex.exp_neg]
  rw [Complex.ofReal_exp,Complex.ofReal_exp]
  exact exp_regroup _ _ _ _ _ _ _ _ _ (weight_balance a x y)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.godement_toda_weight
