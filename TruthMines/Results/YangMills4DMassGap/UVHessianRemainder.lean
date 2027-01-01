/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Uniform Hessian remainder in a finite small-field chart

The norm in the hypothesis is the actual absolute sum over the two
remaining indices of every third-derivative row. The segment from
zero to the chosen field lies in the open coordinate chart. No
dimension-dependent conversion from an entrywise bound is used.
-/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.UVRegularity

variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev Field (ι:Type*):=ι→ℝ

def coord (i:ι):Field ι:=Pi.single i 1

theorem sum_coord (X:Field ι):∑ i,X i•coord i=X:=by
  funext j
  simp [coord,Pi.single_apply,Finset.sum_apply,smul_eq_mul,mul_ite]

def hessianEntry (R:Field ι→ℝ)(X:Field ι)(i j:ι):ℝ:=
  fderiv ℝ (fderiv ℝ R) X (coord i) (coord j)

def thirdEntry (R:Field ι→ℝ)(X:Field ι)(i j k:ι):ℝ:=
  fderiv ℝ (fun Y=>hessianEntry R Y i j) X (coord k)

def fieldSq (X:Field ι):ℝ:=∑ i,(X i)^2

def matrixQuadratic (A:ι→ι→ℝ)(v:Field ι):ℝ:=
  ∑ i,∑ j,v i*A i j*v j

def matrixAction (A:ι→ι→ℝ)(v:Field ι):Field ι:=fun i=>∑ j,A i j*v j

theorem hessianEntry_symm {R:Field ι→ℝ}{X:Field ι}
    (hR:ContDiffAt ℝ 2 R X)(i j:ι):hessianEntry R X i j=hessianEntry R X j i:=
  (hR.isSymmSndFDerivAt (by simp)).eq _ _

theorem hessianEntry_smooth {R:Field ι→ℝ}{O:Set (Field ι)}(hO:IsOpen O)
    (hR:ContDiffOn ℝ 3 R O)(i j:ι):ContDiffOn ℝ 1 (fun X=>hessianEntry R X i j) O:=by
  have h1:=hR.fderiv_of_isOpen (m:=2) hO (by norm_num)
  have h2:=h1.fderiv_of_isOpen (m:=1) hO (by norm_num)
  exact (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem thirdEntry_continuous {R:Field ι→ℝ}{O:Set (Field ι)}(hO:IsOpen O)
    (hR:ContDiffOn ℝ 3 R O)(i j k:ι):ContinuousOn (fun X=>thirdEntry R X i j k) O:=by
  have hd:ContDiffOn ℝ 0 (fderiv ℝ (fun X=>hessianEntry R X i j)) O:=
    (hessianEntry_smooth hO hR i j).fderiv_of_isOpen hO (by norm_num)
  exact (hd.clm_apply contDiffOn_const).continuousOn

theorem hessian_quadratic (R:Field ι→ℝ)(X v:Field ι)(hR:ContDiffAt ℝ 2 R X):
    fderiv ℝ (fderiv ℝ R) X v v=matrixQuadratic (hessianEntry R X) v:=by
  conv_lhs => rw [←sum_coord v]
  simp only [map_sum, map_smul, _root_.sum_apply,smul_apply,smul_eq_mul]
  unfold matrixQuadratic hessianEntry
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hs:=hessianEntry_symm hR j i
  unfold hessianEntry at hs
  rw [hs]
  ring

private theorem segmentRate_continuous {R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)(X:Field ι)
    (hseg:∀ t∈Icc (0:ℝ) 1,t•X∈O)(i j:ι):
    ContinuousOn (fun t:ℝ=>∑ k,X k*thirdEntry R (t•X) i j k) (Icc 0 1):=by
  apply continuousOn_finsetSum _
  intro k _
  exact continuousOn_const.mul ((thirdEntry_continuous hO hR i j k).comp
    (continuous_id.smul continuous_const).continuousOn hseg)

/-- Exact segment FTC for the genuine coordinate Hessian entry. -/
theorem hessianEntry_segment_integral {R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)(X:Field ι)
    (hseg:∀ t∈Icc (0:ℝ) 1,t•X∈O)(i j:ι):
    hessianEntry R X i j-hessianEntry R 0 i j=
      ∫ t in (0:ℝ)..1,∑ k,X k*thirdEntry R (t•X) i j k:=by
  have hder(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):HasDerivAt
      (fun t=>hessianEntry R (t•X) i j)
      (∑ k,X k*thirdEntry R (t•X) i j k) t:=by
    have hp:t•X∈O:=hseg t (by simpa [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using ht)
    have hd:=((hessianEntry_smooth hO hR i j).contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)
    have h:=hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const X)
    convert h using 1
    · rfl
    · rw [one_smul]
      have H:=map_sum (fderiv ℝ (fun Y=>hessianEntry R Y i j) (t•X)) (fun k=>X k•coord k) univ
      rw [sum_coord X] at H
      simpa only [map_smul,smul_eq_mul,thirdEntry] using H.symm
  have hI:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((segmentRate_continuous hO hR X hseg i j).intervalIntegrable_of_Icc (by norm_num))
  simpa only [one_smul,zero_smul] using hI.symm

/-- The actual row-summability norm yields the exact dimension-free
Hessian row bound of Lemma 3.1. -/
theorem hessian_row_bound {R:Field ι→ℝ}{O:Set (Field ι)}
    (hO:IsOpen O)(hR:ContDiffOn ℝ 3 R O)(X:Field ι)
    (hseg:∀ t∈Icc (0:ℝ) 1,t•X∈O){M C:ℝ}(hM:0≤M)(_hC:0≤C)
    (hX:∀ k,|X k|≤2*M)(hzero:∀ i j,hessianEntry R 0 i j=0)
    (hthird:∀ t∈Icc (0:ℝ) 1,∀ i,∑ j,∑ k,|thirdEntry R (t•X) i j k|≤C)
    (i:ι):∑ j,|hessianEntry R X i j|≤2*M*C:=by
  let g (j:ι)(t:ℝ):ℝ:=∑ k,X k*thirdEntry R (t•X) i j k
  have hg(j:ι):ContinuousOn (g j) (Icc (0:ℝ) 1):=segmentRate_continuous hO hR X hseg i j
  have hIabs(j:ι):IntervalIntegrable (fun t=>|g j t|) volume 0 1:=by
    exact ((hg j).abs).intervalIntegrable_of_Icc (by norm_num)
  have he(j:ι):hessianEntry R X i j=∫ t in (0:ℝ)..1,g j t:=by
    simpa only [hzero,sub_zero] using hessianEntry_segment_integral hO hR X hseg i j
  have hpoint(t:ℝ)(ht:t∈Icc (0:ℝ) 1):∑ j,|g j t|≤2*M*C:=by
    calc
      _≤∑ j,∑ k,|X k*thirdEntry R (t•X) i j k|:=
        sum_le_sum fun j _=>Finset.abs_sum_le_sum_abs _ _
      _≤∑ j,∑ k,2*M*|thirdEntry R (t•X) i j k|:=sum_le_sum fun j _=>sum_le_sum fun k _=>by
        rw [abs_mul];exact mul_le_mul_of_nonneg_right (hX k) (abs_nonneg _)
      _=2*M*(∑ j,∑ k,|thirdEntry R (t•X) i j k|):=by simp only [mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (hthird t ht i) (by positivity)
  calc
    _≤∑ j,∫ t in (0:ℝ)..1,|g j t|:=sum_le_sum fun j _=>by
      rw [he j]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f:=g j) (by norm_num: (0:ℝ)≤1)
    _=∫ t in (0:ℝ)..1,∑ j,|g j t|:=by
      symm
      exact intervalIntegral.integral_finsetSum (fun j _=>hIabs j)
    _≤∫ _t in (0:ℝ)..1,2*M*C:=
      intervalIntegral.integral_mono_on (by norm_num) ((continuousOn_finsetSum (univ:Finset ι) (fun j _=>(hg j).abs)).intervalIntegrable_of_Icc (by norm_num))
        intervalIntegrable_const hpoint
    _=_:=by simp

omit [DecidableEq ι] in
/-- A real symmetric matrix with the same absolute row and column sum
bound acts with Euclidean squared norm at most eta². This is the
finite Schur estimate, with no size factor. -/
theorem symmetric_schur_square_bound (A:ι→ι→ℝ){eta:ℝ}(heta:0≤eta)
    (hsym:∀i j,A i j=A j i)(hrow:∀i,∑ j,|A i j|≤eta)(v:Field ι):
    fieldSq (matrixAction A v)≤eta^2*fieldSq v:=by
  have hpoint(i:ι):(matrixAction A v i)^2≤eta*(∑ j,|A i j| *(v j)^2):=by
    let a(j:ι):ℝ:=Real.sqrt |A i j|
    let b(j:ι):ℝ:=Real.sqrt |A i j| *|v j|
    have ha:∀j,(a j)^2=|A i j|:=fun j=>Real.sq_sqrt (abs_nonneg _)
    have hb:∀j,(b j)^2=|A i j| *(v j)^2:=by
      intro j;dsimp [b];rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
    have hab:∀j,a j*b j=|A i j*v j|:=by
      intro j;dsimp [a,b];rw [abs_mul,←mul_assoc,Real.mul_self_sqrt (abs_nonneg _)]
    have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι) a b
    simp only [ha,hb,hab] at hcs
    have ht:|matrixAction A v i|≤∑ j,|A i j*v j|:=Finset.abs_sum_le_sum_abs _ _
    calc
      _=|matrixAction A v i|^2:=by rw [sq_abs]
      _≤(∑ j,|A i j*v j|)^2:=pow_le_pow_left₀ (abs_nonneg _) ht 2
      _≤(∑ j,|A i j|)*(∑ j,|A i j| *(v j)^2):=hcs
      _≤_:=mul_le_mul_of_nonneg_right (hrow i) (sum_nonneg fun j _=>by positivity)
  calc
    _≤∑ i,eta*(∑ j,|A i j| *(v j)^2):=sum_le_sum fun i _=>hpoint i
    _=eta*(∑ j,(∑ i,|A i j|)*(v j)^2):=by rw [←mul_sum,sum_comm];simp only [sum_mul]
    _≤eta*(∑ j,eta*(v j)^2):=mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (by simpa only [hsym] using hrow j) (sq_nonneg _)) heta
    _=_:=by unfold fieldSq;rw [←mul_sum];ring

omit [DecidableEq ι] in
/-- Quadratic-form version of the same row estimate. -/
theorem symmetric_schur_quadratic_bound (A:ι→ι→ℝ){eta:ℝ}(_heta:0≤eta)
    (hsym:∀i j,A i j=A j i)(hrow:∀i,∑ j,|A i j|≤eta)(v:Field ι):
    |matrixQuadratic A v|≤eta*fieldSq v:=by
  have hterm(i j:ι):|v i*A i j*v j|≤|A i j| *((v i)^2+(v j)^2)/2:=by
    rw [abs_mul,abs_mul]
    have h:2*|v i| *|v j|≤(v i)^2+(v j)^2:=by nlinarith [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (A i j))]
  have h1:∑ i,∑ j,|A i j| *(v i)^2≤eta*fieldSq v:=by
    unfold fieldSq
    rw [mul_sum]
    apply sum_le_sum;intro i _
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have h2:∑ i,∑ j,|A i j| *(v j)^2≤eta*fieldSq v:=by
    rw [sum_comm];simpa only [hsym] using h1
  calc
    _≤∑ i,∑ j,|v i*A i j*v j|:=(Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _)
    _≤∑ i,∑ j,|A i j| *((v i)^2+(v j)^2)/2:=sum_le_sum fun i _=>sum_le_sum fun j _=>hterm i j
    _=((∑ i,∑ j,|A i j| *(v i)^2)+(∑ i,∑ j,|A i j| *(v j)^2))/2:=by
      simp only [←sum_div,mul_add,sum_add_distrib]
    _≤_:=by linarith

end TruthMines.Results.YangMills4DMassGap.UVRegularity
end
