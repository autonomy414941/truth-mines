module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.StadeTransfer
/-! # Equal-rank and adjacent-rank real Toda weights

Appending a terminal zero in log coordinates turns the rectangular kernel
into the square Baxter kernel. The missing boundary edge is exactly the
Gaussian Schwartz factor of the equal-rank integral. -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def padZero (y:Fin n→ℝ):Fin (n+1)→ℝ:=Fin.snoc y 0
@[simp] theorem padZero_cast (y:Fin n→ℝ)(i:Fin n):padZero y i.castSucc=y i:=by simp [padZero]
@[simp] theorem padZero_last (y:Fin n→ℝ):padZero y (Fin.last n)=0:=by simp [padZero]
theorem continuous_padZero (n:ℕ):Continuous (@padZero n):=by
  apply continuous_pi;intro i
  induction i using Fin.lastCases with
  | last=>simp only [padZero_last];exact continuous_const
  | cast i=>simp only [padZero_cast];exact continuous_apply _

@[simp] theorem sum_padZero (x:Fin n→ℝ):(∑i:Fin (n+1),padZero x i)=∑i:Fin n,x i:=by
  rw [Fin.sum_univ_castSucc];simp

def adjacentTodaWeight (s:ℂ)(x:Fin n→ℝ):ℂ:=
  2^n*Complex.exp ((((∑i:Fin n,x i):ℝ):ℂ)*s)
def terminalGaussian (x:Fin (n+1)→ℝ):ℝ:=Real.exp (-Real.pi*logEdge (x (Fin.last n)) 0)
def equalTodaWeight (s:ℂ)(x:Fin (n+1)→ℝ):ℂ:=adjacentTodaWeight s x*(terminalGaussian x:ℂ)

theorem continuous_adjacentWeight (s:ℂ)(n:ℕ):Continuous (@adjacentTodaWeight n s):=by
  unfold adjacentTodaWeight;fun_prop
theorem continuous_equalWeight (s:ℂ)(n:ℕ):Continuous (@equalTodaWeight n s):=by
  unfold equalTodaWeight adjacentTodaWeight terminalGaussian logEdge;fun_prop

private theorem square_at_pad (y:Fin n→ℝ)(x:Fin (n+1)→ℝ):
    squareEnergy (n+1) (padZero y) x=rankEnergy x y+logEdge (x (Fin.last n)) 0:=by
  simp only [squareEnergy,rankEnergy,padZero_cast]
  rw [Fin.sum_univ_castSucc (fun i=>logEdge (x i) (padZero y i))]
  simp only [padZero_cast,padZero_last];ring

private theorem rank_at_pad (x y:Fin (n+1)→ℝ):
    rankEnergy (padZero x) y=squareEnergy (n+1) y x+logEdge (y (Fin.last n)) 0:=by
  simp only [squareEnergy,rankEnergy,padZero_cast]
  rw [Fin.sum_univ_castSucc (fun i=>logEdge (y i) (padZero x i.succ))]
  have c (i:Fin n):padZero x i.castSucc.succ=x i.succ:=
    padZero_cast x i.succ
  have l:padZero x (Fin.last n).succ=0:=padZero_last x
  simp only [c,l];ring

theorem equal_weight_step (s mu:ℂ)(x:Fin (n+1)→ℝ)(y:Fin n→ℝ):
    equalTodaWeight s x*rankTodaKernel mu x y=
      adjacentTodaWeight s y*squareTodaKernel (s+mu) (padZero y) x:=by
  unfold equalTodaWeight adjacentTodaWeight rankTodaKernel squareTodaKernel terminalGaussian
  rw [square_at_pad,sum_padZero,mul_add (-Real.pi),Real.exp_add,Complex.ofReal_mul]
  simp only [Complex.ofReal_sub]
  have E (X Y:ℂ):Complex.exp (X*s)*Complex.exp ((X-Y)*mu)=
      Complex.exp (Y*s)*Complex.exp ((X-Y)*(s+mu)):=by
    rw [←Complex.exp_add,←Complex.exp_add];congr 1;ring
  linear_combination (2^(n+1)*2^n*(Real.exp (-Real.pi*rankEnergy x y):ℂ)*
    (Real.exp (-Real.pi*logEdge (x (Fin.last n)) 0):ℂ))*
    E (((∑i,x i):ℝ):ℂ) (((∑j,y j):ℝ):ℂ)

theorem adjacent_weight_step (s mu:ℂ)(x y:Fin (n+1)→ℝ):
    adjacentTodaWeight s x*rankTodaKernel mu (padZero x) y=
      equalTodaWeight s y*squareTodaKernel (s+mu) y x:=by
  unfold equalTodaWeight adjacentTodaWeight rankTodaKernel squareTodaKernel terminalGaussian
  rw [rank_at_pad,sum_padZero,mul_add (-Real.pi),Real.exp_add,Complex.ofReal_mul]
  simp only [Complex.ofReal_sub]
  have E (X Y:ℂ):Complex.exp (X*s)*Complex.exp ((X-Y)*mu)=
      Complex.exp (Y*s)*Complex.exp ((X-Y)*(s+mu)):=by
    rw [←Complex.exp_add,←Complex.exp_add];congr 1;ring
  linear_combination (2^(n+1)*2^(n+1)*(Real.exp (-Real.pi*squareEnergy (n+1) y x):ℂ)*
    (Real.exp (-Real.pi*logEdge (y (Fin.last n)) 0):ℂ))*
    E (((∑i,x i):ℝ):ℂ) (((∑j,y j):ℝ):ℂ)

theorem adjacentWeight_coe_norm (s:ℂ)(x:Fin n→ℝ):
    (‖adjacentTodaWeight s x‖:ℂ)=adjacentTodaWeight (s.re:ℂ) x:=by
  unfold adjacentTodaWeight
  simp only [norm_mul,norm_pow,Complex.norm_two,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_exp]

theorem equalWeight_coe_norm (s:ℂ)(x:Fin (n+1)→ℝ):
    (‖equalTodaWeight s x‖:ℂ)=equalTodaWeight (s.re:ℂ) x:=by
  unfold equalTodaWeight
  rw [norm_mul,Complex.ofReal_mul,adjacentWeight_coe_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0<terminalGaussian x from Real.exp_pos _)]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.adjacent_weight_step
