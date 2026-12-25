module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementLogPropagation
/-! # Rank-by-rank real Toda propagation kernel in logarithmic coordinates -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
def logEdge (a b:ℝ):ℝ:=Real.exp (2*(a-b))
def rankEnergy (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):ℝ:=
  (∑i:Fin n,logEdge (x i.castSucc) (y i))+∑i:Fin n,logEdge (y i) (x i.succ)

def rankTodaKernel (s:ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ):ℂ:=
  2^n*Complex.exp ((((∑i,x i)-(∑i,y i):ℝ):ℂ)*s)*
    (Real.exp (-Real.pi*rankEnergy x y):ℂ)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
