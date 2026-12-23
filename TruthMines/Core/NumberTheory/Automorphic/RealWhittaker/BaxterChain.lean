module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.BaxterReflection
public import Mathlib.MeasureTheory.Integral.Pi
/-! # All-rank exchange of the real Baxter exponential chain

The unpaired boundary coordinate yields a gamma factor. The remaining
coordinates undergo individual log-reflections. Their scalar factors
telescope *without* a contour displacement. This is the row identity used
in the Baxter--Givental proof of the two Stade evaluations. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def chainA (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin (n+1)):ℝ:=
  Real.exp (-(2*z i))+(Fin.snoc (fun j:Fin n=>Real.exp (-(2*y j))) 0:Fin (n+1)→ℝ) i

def chainB (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin (n+1)):ℝ:=
  (Fin.cons 0 (fun j:Fin n=>Real.exp (2*z j.castSucc)+Real.exp (2*y j)):Fin (n+1)→ℝ) i

@[simp] theorem chainA_cast (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin n):
    chainA z y i.castSucc=Real.exp (-(2*z i.castSucc))+Real.exp (-(2*y i)):=by
  simp [chainA]
@[simp] theorem chainA_last (z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    chainA z y (Fin.last n)=Real.exp (-(2*z (Fin.last n))):=by simp [chainA]
@[simp] theorem chainB_zero (z:Fin (n+1)→ℝ)(y:Fin n→ℝ):chainB z y 0=0:=rfl
@[simp] theorem chainB_succ (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin n):
    chainB z y i.succ=Real.exp (2*z i.castSucc)+Real.exp (2*y i):=rfl

theorem chainA_pos (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin (n+1)):0<chainA z y i:=by
  induction i using Fin.lastCases with
  | last=>rw [chainA_last];positivity
  | cast i=>rw [chainA_cast];positivity
theorem chainB_pos (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin n):0<chainB z y i.succ:=by
  rw [chainB_succ];positivity

private theorem chain_relation (z:Fin (n+1)→ℝ)(y:Fin n→ℝ)(i:Fin n):
    chainB z y i.succ=Real.exp (2*(z i.castSucc+y i))*chainA z y i.castSucc:=by
  rw [chainB_succ,chainA_cast,mul_add 2,Real.exp_add,Real.exp_neg,Real.exp_neg]
  field_simp [Real.exp_ne_zero] <;> ring

private theorem log_centers (z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    -(Real.log (Real.sqrt (chainA z y 0)))+
      ∑i:Fin n,baxterCenter (chainA z y i.succ) (chainB z y i.succ)=
      (∑i:Fin (n+1),z i)+∑j:Fin n,y j:=by
  let q:=fun i:Fin (n+1)=>Real.log (chainA z y i)
  have pair (i:Fin n):
      baxterCenter (chainA z y i.succ) (chainB z y i.succ)=
        z i.castSucc+y i+(q i.castSucc-q i.succ)/2:=by
    rw [baxterCenter,chain_relation,Real.log_mul (Real.exp_ne_zero _) (chainA_pos z y _).ne',
      Real.log_exp]
    dsimp only [q];ring
  have tel:(∑i:Fin n,q i.castSucc)-(∑i:Fin n,q i.succ)=q 0-q (Fin.last n):=by
    have F:(∑i:Fin n,q i.castSucc)+q (Fin.last n)=q 0+∑i:Fin n,q i.succ:=by
      rw [←Fin.sum_univ_castSucc q,Fin.sum_univ_succ]
    linarith
  have last:q (Fin.last n)= -(2*z (Fin.last n)):=by dsimp only [q];rw [chainA_last,Real.log_exp]
  simp_rw [pair]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_sub_distrib,tel,
    Fin.sum_univ_castSucc z,Real.log_sqrt (chainA_pos z y 0).le]
  change -(q 0/2)+((∑i:Fin n,z i.castSucc)+(∑i:Fin n,y i)+(q 0-q (Fin.last n))/2)=_
  rw [last];ring

private theorem chain_constant (s:ℂ)(z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    ((Real.sqrt (chainA z y 0):ℝ):ℂ)^(-s)*
      (∏i:Fin n,Complex.exp ((baxterCenter (chainA z y i.succ) (chainB z y i.succ):ℂ)*s))=
      Complex.exp (((((∑i:Fin (n+1),z i)+∑i:Fin n,y i):ℝ):ℂ)*s):=by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (chainA_pos z y 0)).ne'),
    ←Complex.ofReal_log (Real.sqrt_nonneg _),←Complex.exp_sum,←Finset.sum_mul,←Complex.exp_add]
  have H:=congrArg (fun t:ℝ=>(t:ℂ)) (log_centers z y)
  simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sum] at H
  rw [show ((∑i:Fin (n+1),z i)+∑i:Fin n,y i:ℝ)=_ from (log_centers z y).symm]
  simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sum];congr 1;ring

/-- Exact all-rank row exchange with arbitrary real boundary points, in
the genuine absolute-convergence region of the unpaired boundary gamma. -/
theorem baxter_chain_exchange {s:ℂ}(hs:0<s.re)(z:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    (2:ℂ)^(n+1)*(∫x:Fin (n+1)→ℝ,∏i:Fin (n+1),baxterRow s (chainA z y i) (chainB z y i) (x i))=
    Complex.Gammaℝ s*Complex.exp (((((∑i,z i)+∑j,y j):ℝ):ℂ)*s)*
      ((2:ℂ)^n*(∫v:Fin n→ℝ,∏i:Fin n,baxterRow (-s) (chainA z y i.succ) (chainB z y i.succ) (v i))):=by
  let A:=chainA z y
  let B:=chainB z y
  let f:=fun i:Fin (n+1)=>baxterRow s (A i) (B i)
  let g:=fun i:Fin n=>baxterRow (-s) (A i.succ) (B i.succ)
  have zero:2*(∫x:ℝ,f 0 x)=((Real.sqrt (A 0):ℝ):ℂ)^(-s)*Complex.Gammaℝ s:=
    (baxterRow_boundary hs (chainA_pos z y 0)).2
  have step (i:Fin n):(∫x:ℝ,f i.succ x)=Complex.exp ((baxterCenter (A i.succ) (B i.succ):ℂ)*s)*
      (∫v:ℝ,g i v):=baxterRow_exchange s (chainA_pos z y i.succ) (chainB_pos z y i)
  rw [integral_fintype_prod_volume_eq_prod f,integral_fintype_prod_volume_eq_prod g,
    Fin.prod_univ_succ (fun i:Fin (n+1)=>∫x:ℝ,f i x)]
  simp_rw [step]
  rw [Finset.prod_mul_distrib,pow_succ]
  let c:=fun i:Fin n=>Complex.exp ((baxterCenter (A i.succ) (B i.succ):ℂ)*s)
  let t:=∏i:Fin n,(∫x:ℝ,g i x)
  change (2^n*2)*((∫x:ℝ,f 0 x)*((∏i,c i)*t))=_
  calc
    _=((2*(∫x:ℝ,f 0 x))*(∏i,c i))*(2^n*t):=by ring
    _=(Complex.Gammaℝ s*(((Real.sqrt (A 0):ℝ):ℂ)^(-s)*(∏i,c i)))*(2^n*t):=by rw [zero];ring
    _=_:=by rw [chain_constant]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.baxter_chain_exchange
