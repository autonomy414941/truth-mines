module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterChain
/-! # The square Baxter and rectangular Toda kernels in actual logarithmic coordinates

Expanding each chain along its free coordinates gives precisely the
one-dimensional paired potentials of the Baxter exchange. All formulas
include the terminal coordinate and the positive real place normalization. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def logEdge (a b:ℝ):ℝ:=Real.exp (2*(a-b))
private theorem logEdge_factor (a b:ℝ):logEdge a b=Real.exp (2*a)*Real.exp (-(2*b)):=by
  rw [logEdge,mul_sub,sub_eq_add_neg,Real.exp_add]

def squareEnergy : (k:ℕ)→(Fin k→ℝ)→(Fin k→ℝ)→ℝ
  | 0,_,_=>0
  | k+1,z,x=>(∑i:Fin (k+1),logEdge (x i) (z i))+
    ∑i:Fin k,logEdge (z i.castSucc) (x i.succ)

def rankEnergy (x:Fin (n+1)→ℝ)(y:Fin n→ℝ):ℝ:=
  (∑i:Fin n,logEdge (x i.castSucc) (y i))+∑i:Fin n,logEdge (y i) (x i.succ)

def squareTodaKernel (s:ℂ)(z x:Fin n→ℝ):ℂ:=
  2^n*Complex.exp ((((∑i,x i)-(∑i,z i):ℝ):ℂ)*s)*
    (Real.exp (-Real.pi*squareEnergy n z x):ℂ)

def rankTodaKernel (s:ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ):ℂ:=
  2^n*Complex.exp ((((∑i,x i)-(∑i,y i):ℝ):ℂ)*s)*
    (Real.exp (-Real.pi*rankEnergy x y):ℂ)

private theorem energy_high (z x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    squareEnergy (n+1) z x+rankEnergy x y=
      ∑i:Fin (n+1), (chainA z y i*Real.exp (2*x i)+chainB z y i*Real.exp (-(2*x i))):=by
  let T:Fin (n+1)→ℝ:=Fin.snoc (fun i:Fin n=>Real.exp (-(2*y i))) 0
  have S (i:Fin (n+1)):chainA z y i*Real.exp (2*x i)=
      logEdge (x i) (z i)+T i*Real.exp (2*x i):=by
    rw [logEdge_factor,chainA,add_mul];dsimp only [T];ring
  have hT:(∑i:Fin (n+1),T i*Real.exp (2*x i))=∑i:Fin n,logEdge (x i.castSucc) (y i):=by
    rw [Fin.sum_univ_castSucc]
    simp only [T,Fin.snoc_last,Fin.snoc_castSucc,zero_mul,add_zero,logEdge_factor]
    apply Finset.sum_congr rfl;intro i _;ring
  have B (i:Fin n):chainB z y i.succ*Real.exp (-(2*x i.succ))=
      logEdge (z i.castSucc) (x i.succ)+logEdge (y i) (x i.succ):=by
    simp only [chainB_succ,logEdge_factor,add_mul]
  unfold rankEnergy
  simp only [squareEnergy]
  rw [Finset.sum_add_distrib]
  simp_rw [S]
  rw [Finset.sum_add_distrib,hT,Fin.sum_univ_succ (fun i=>chainB z y i*Real.exp (-(2*x i)))]
  simp only [chainB_zero,zero_mul,zero_add,B,Finset.sum_add_distrib]
  ring

private theorem energy_low (z:Fin (n+1)→ℝ)(y v:Fin n→ℝ):
    rankEnergy z v+squareEnergy n v y=
      ∑i:Fin n,(chainA z y i.succ*Real.exp (2*v i)+chainB z y i.succ*Real.exp (-(2*v i))):=by
  cases n with
  | zero=>simp [rankEnergy,squareEnergy]
  | succ k=>
    let T:Fin (k+1+1)→ℝ:=Fin.snoc (fun i:Fin (k+1)=>Real.exp (-(2*y i))) 0
    have S (i:Fin (k+1)):chainA z y i.succ*Real.exp (2*v i)=
        logEdge (v i) (z i.succ)+T i.succ*Real.exp (2*v i):=by
      rw [logEdge_factor,chainA,add_mul];dsimp only [T];ring
    have hT:(∑i:Fin (k+1),T i.succ*Real.exp (2*v i))=∑i:Fin k,logEdge (v i.castSucc) (y i.succ):=by
      rw [Fin.sum_univ_castSucc]
      have cast (i:Fin k):T i.castSucc.succ=Real.exp (-(2*y i.succ)):=by
        change T i.succ.castSucc=_
        simp only [T,Fin.snoc_castSucc]
      have last:T (Fin.last k).succ=0:=by change T (Fin.last (k+1))=0;exact Fin.snoc_last ..
      simp only [last,cast,zero_mul,add_zero,logEdge_factor]
      apply Finset.sum_congr rfl;intro i _;ring
    have B (i:Fin (k+1)):chainB z y i.succ*Real.exp (-(2*v i))=
        logEdge (z i.castSucc) (v i)+logEdge (y i) (v i):=by
      simp only [chainB_succ,logEdge_factor,add_mul]
    unfold rankEnergy
    simp only [squareEnergy]
    rw [Finset.sum_add_distrib]
    simp_rw [S,B]
    rw [Finset.sum_add_distrib,hT,Finset.sum_add_distrib]
    ring

private theorem row_product {k:ℕ}(s:ℂ)(A B x:Fin k→ℝ):
    (∏i:Fin k,baxterRow s (A i) (B i) (x i))=
      Complex.exp ((((∑i:Fin k,x i):ℝ):ℂ)*s)*
      (Real.exp (-Real.pi*∑i:Fin k,(A i*Real.exp (2*x i)+B i*Real.exp (-(2*x i)))):ℂ):=by
  unfold baxterRow
  rw [Finset.prod_mul_distrib,←Complex.exp_sum,←Finset.sum_mul,Complex.ofReal_sum,
    ←Complex.ofReal_prod,←Real.exp_sum,Finset.mul_sum]

theorem square_rank_pointwise (lam μ:ℂ)(z x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    squareTodaKernel lam z x*rankTodaKernel μ x y=
      (2^(n+1)*2^n*Complex.exp (-(((∑i,z i):ℝ):ℂ)*lam-(((∑i,y i):ℝ):ℂ)*μ))*
      ∏i:Fin (n+1),baxterRow (lam+μ) (chainA z y i) (chainB z y i) (x i):=by
  rw [row_product]
  unfold squareTodaKernel rankTodaKernel
  simp only [Complex.ofReal_sub]
  rw [←energy_high]
  rw [mul_add (-Real.pi),Real.exp_add,Complex.ofReal_mul]
  have E (a b c:ℂ):Complex.exp ((b-a)*lam)*Complex.exp ((b-c)*μ)=
      Complex.exp (-a*lam-c*μ)*Complex.exp (b*(lam+μ)):=by
    rw [←Complex.exp_add,←Complex.exp_add];congr 1;ring
  linear_combination (2^(n+1)*2^n*(Real.exp (-Real.pi*squareEnergy (n+1) z x):ℂ)*
    (Real.exp (-Real.pi*rankEnergy x y):ℂ))*E (((∑i,z i):ℝ):ℂ) (((∑i,x i):ℝ):ℂ) (((∑i,y i):ℝ):ℂ)

theorem rank_square_pointwise (lam μ:ℂ)(z:Fin (n+1)→ℝ)(v y:Fin n→ℝ):
    rankTodaKernel μ z v*squareTodaKernel lam v y=
      (2^n*2^n*Complex.exp ((((∑i,z i):ℝ):ℂ)*μ+(((∑i,y i):ℝ):ℂ)*lam))*
      ∏i:Fin n,baxterRow (-(lam+μ)) (chainA z y i.succ) (chainB z y i.succ) (v i):=by
  rw [row_product]
  unfold squareTodaKernel rankTodaKernel
  simp only [Complex.ofReal_sub]
  rw [←energy_low]
  rw [mul_add (-Real.pi),Real.exp_add,Complex.ofReal_mul]
  have E (a b c:ℂ):Complex.exp ((a-b)*μ)*Complex.exp ((c-b)*lam)=
      Complex.exp (a*μ+c*lam)*Complex.exp (b*(-(lam+μ))):=by
    rw [←Complex.exp_add,←Complex.exp_add];congr 1;ring
  linear_combination (2^n*2^n*(Real.exp (-Real.pi*rankEnergy z v):ℂ)*
    (Real.exp (-Real.pi*squareEnergy n v y):ℂ))*E (((∑i,z i):ℝ):ℂ) (((∑i,v i):ℝ):ℂ) (((∑i,y i):ℝ):ℂ)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.square_rank_pointwise
