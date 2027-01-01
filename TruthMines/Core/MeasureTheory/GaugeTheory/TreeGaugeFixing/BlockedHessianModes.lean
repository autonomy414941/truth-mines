/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianTransverseFloor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Literal Fourier gauge decomposition of the stabilized Hessian

The gauge directions are the gradient fibers with vanishing sum of
their coefficients. Their orthogonal complement is characterized by
equality of the sixteen gradient inner products. This is the actual
49-dimensional space at nonzero coarse momentum (the zero momentum
case is handled separately).
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def cellEnergy (v : FourierCell) : ℝ := ∑ l,fourierEnergy (v l)

def cellVec (v : FourierCell) : EuclideanSpace ℂ (Vertex×Axis) :=
  WithLp.toLp 2 (fun p=>v p.1 p.2)

theorem cellVec_normSq (v : FourierCell) : ‖cellVec v‖^2=cellEnergy v := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp [cellVec,cellEnergy,fourierEnergy,Complex.normSq_eq_norm_sq]

theorem cellVec_inner (v w : FourierCell) :
    inner ℂ (cellVec v) (cellVec w)=∑ l,fourierInner (v l) (w l) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [cellVec,fourierInner,RCLike.inner_apply,mul_comm]

theorem cellInner_cauchy (v w : FourierCell) :
    Complex.normSq (∑ l,fourierInner (v l) (w l))≤cellEnergy v*cellEnergy w := by
  rw [← cellVec_inner,Complex.normSq_eq_norm_sq,← cellVec_normSq,← cellVec_normSq]
  have h0 : ‖inner ℂ (cellVec v) (cellVec w)‖≤‖cellVec v‖*‖cellVec w‖ := norm_inner_le_norm _ _
  have h := pow_le_pow_left₀ (norm_nonneg _) h0 2
  rwa [mul_pow] at h

theorem fourierInner_add_left (v w x : FourierLink) :
    fourierInner (v+w) x=fourierInner v x+fourierInner w x := by
  simp only [fourierInner,Pi.add_apply,star_add,add_mul,Finset.sum_add_distrib]

theorem fourierInner_add_right (v w x : FourierLink) :
    fourierInner v (w+x)=fourierInner v w+fourierInner v x := by
  simp only [fourierInner,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem fourierInner_smul_right (v w : FourierLink) (c : ℂ) :
    fourierInner v (c • w)=c*fourierInner v w := by
  simp only [fourierInner,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fourierInner_smul_left (v w : FourierLink) (c : ℂ) :
    fourierInner (c • v) w=star c*fourierInner v w := by
  simp only [fourierInner,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fourierInner_project_left {f v w : FourierLink} (hw : fourierInner f w=0) :
    fourierInner (fourierProject f v) w=fourierInner v w := by
  have he : fourierProject f v=v+(-(fourierInner f v/(fourierEnergy f:ℂ))) • f := by
    funext i
    simp [fourierProject]
    ring
  rw [he,fourierInner_add_left,fourierInner_smul_left,hw,mul_zero,add_zero]

theorem fourierInner_sum_right {I : Type*} (s : Finset I) (v : FourierLink) (w : I→FourierLink) :
    fourierInner v (∑ i∈s,w i)=∑ i∈s,fourierInner v (w i) := by
  simp only [fourierInner,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fourierProject_sum {I : Type*} (s : Finset I) (f : FourierLink) (v : I→FourierLink) :
    fourierProject f (∑ i∈s,v i)=∑ i∈s,fourierProject f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fourierProject_eq_of_inner_zero (by simp [fourierInner])
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,fourierProject_add,ih]

def rawCouplingA (z : FourierLink) (l : Vertex) : FourierLink := fun i=>
  ((4*aliasAv (halfS z) l*aliasC (halfS z) l i:ℝ):ℂ)*aliasGradient z l i

def rawCouplingB (z : FourierLink) (l : Vertex) : FourierLink := fun i=>
  ((coarseDelta z*shapley (aliasC (halfS z) l) i:ℝ):ℂ)*aliasGradient z l i

theorem diagonal_adjoint_gradient {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (l : Vertex) (i : Axis) :
    star (1+aliasPhase z l i)*coarseGradient z i =
      ((4*aliasC (halfS z) l i:ℝ):ℂ)*aliasGradient z l i := by
  have h := congrFun (diagonal_gradient z l) i
  rw [← h]
  unfold linkDiagonal
  rw [← mul_assoc]
  have he : star (1+aliasPhase z l i)*(1+aliasPhase z l i) =
      ((Complex.normSq (1+aliasPhase z l i):ℝ):ℂ) := by
    change starRingEnd ℂ (1+aliasPhase z l i)*(1+aliasPhase z l i)=_
    rw [Complex.normSq_eq_conj_mul_self]
  rw [he]
  have hh := aliasPhase_halfC hz l i
  change Complex.normSq (aliasPhase z l i+1)/4=_ at hh
  rw [add_comm 1]
  congr 1
  exact_mod_cast (show Complex.normSq (aliasPhase z l i+1)=4*aliasC (halfS z) l i by linarith)

theorem blockedSymbol_adjoint_gradient {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (l : Vertex) (v : FourierLink) :
    fourierInner (coarseGradient z) (blockedSymbol (aliasPhase z l) v)=
      fourierInner (rawCouplingA z l+rawCouplingB z l) v := by
  let q := aliasPhase z l
  let f := aliasGradient z l
  let K := coarseGradient z
  let av := aliasAv (halfS z) l
  let G := shapley (aliasC (halfS z) l)
  have hK : coarseGradient q=K := by funext i; simp [q,K,coarseGradient,aliasPhase_square]
  have hC : halfC q=aliasC (halfS z) l := funext (aliasPhase_halfC hz l)
  have hQ : blockedSymbol q v = ((av:ℝ):ℂ) • linkDiagonal z l v+
      (∑ j,star (f j)*((G j:ℝ):ℂ)*v j) • K := by
    funext i
    simp only [blockedSymbol,hK,hC,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change _=((av:ℝ):ℂ)*((1+q i)*v i)+(∑ j,star (f j)*((G j:ℝ):ℂ)*v j)*K i
    dsimp [av,G,f,aliasGradient,q,aliasAv]
    ring
  rw [hQ,fourierInner_add_right,fourierInner_smul_right,fourierInner_smul_right,
    fourierInner_self,fourierInner_add_left]
  have hA : ((av:ℝ):ℂ)*fourierInner K (linkDiagonal z l v)=fourierInner (rawCouplingA z l) v := by
    rw [fourierInner,fourierInner,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg star (diagonal_adjoint_gradient hz l i)
    simp only [star_mul,star_star] at h
    simp only [Complex.star_def,Complex.conj_ofReal] at h
    push_cast at h
    change _=star (((4*av*aliasC (halfS z) l i:ℝ):ℂ)*f i)*v i
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    push_cast
    unfold linkDiagonal
    linear_combination ((av:ℝ):ℂ)*v i*h
  have hB : (∑ j,star (f j)*((G j:ℝ):ℂ)*v j)*(fourierEnergy K:ℂ)=
      fourierInner (rawCouplingB z l) v := by
    rw [Finset.sum_mul,fourierInner]
    apply Finset.sum_congr rfl
    intro j _
    unfold rawCouplingB
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    unfold coarseDelta K G f
    push_cast
    ring
  rw [hA,hB]

theorem transverse_adjoint_inner {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (l : Vertex) (v : FourierLink) (hv : fourierInner (aliasGradient z l) v=0) :
    fourierInner (coarseGradient z) (blockedSymbol (aliasPhase z l) v)=
      fourierInner (couplingA z l+couplingB z l) v := by
  rw [blockedSymbol_adjoint_gradient hz,fourierInner_add_left,fourierInner_add_left]
  unfold couplingA couplingB
  change _=fourierInner (fourierProject (aliasGradient z l) (rawCouplingA z l)) v+
    fourierInner (fourierProject (aliasGradient z l) (rawCouplingB z l)) v
  rw [fourierInner_project_left hv,fourierInner_project_left hv]

def cellBlock (z : FourierLink) (v : FourierCell) : FourierLink :=
  ∑ l,blockedSymbol (aliasPhase z l) (v l)

def cellCurl (z : FourierLink) (v : FourierCell) : ℝ :=
  ∑ l,fourierCurlEnergy (aliasGradient z l) (v l)

def stabilizedHessian (k : ℝ) (z : FourierLink) (v : FourierCell) : ℝ :=
  cellCurl z v+k*fourierEnergy (cellBlock z v)

/-- Actual gauge orthogonality on the sixteen gradient fibers. -/
def longitudinalMatched (z : FourierLink) (v : FourierCell) : Prop :=
  ∀ l,fourierInner (aliasGradient z l) (v l)=fourierInner (aliasGradient z 0) (v 0)

theorem actualHessian_nonzero_bound {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (v : FourierCell)
    (hv : longitudinalMatched z v) {k θ r : ℝ} (hk : 1≤k) (hθ : 0<θ) (hθ1 : θ<1)
    (hrT : r≤15/8-k*(1/θ-1)*(21/8)) (hrL : r≤k*(1-θ)*4) :
    r*cellEnergy v≤stabilizedHessian k z v := by
  let T (l : Vertex) := fourierProject (aliasGradient z l) (v l)
  let C := fourierInner (aliasGradient z 0) (v 0)
  let S := ∑ l,1/aliasDelta z l
  let EL := Complex.normSq C*S
  let K := coarseGradient z
  have hd := aliasDelta_pos hz hRe hK
  have hT (l : Vertex) : fourierInner (aliasGradient z l) (T l)=0 := fourierInner_project (hd l)
  have hsplit (l : Vertex) : v l=T l+(C/(aliasDelta z l:ℂ)) • aliasGradient z l := by
    funext i
    simp [T,fourierProject,aliasDelta]
    have h := hv l
    change fourierInner (aliasGradient z l) (v l)=C at h
    rw [h]
    ring
  have hEsplit : cellEnergy v=cellEnergy T+EL := by
    have h (l : Vertex) : fourierEnergy (v l)=fourierEnergy (T l)+Complex.normSq C/aliasDelta z l := by
      have he := fourierProject_energy (hd l) (v l)
      change fourierEnergy (T l)=fourierEnergy (v l)-Complex.normSq (fourierInner (aliasGradient z l) (v l))/aliasDelta z l at he
      rw [hv l] at he
      linarith
    unfold cellEnergy EL S
    simp_rw [h,Finset.sum_add_distrib,div_eq_mul_inv,Finset.mul_sum,one_mul]
  have hcurl : cellCurl z v=∑ l,aliasDelta z l*fourierEnergy (T l) := by
    unfold cellCurl
    apply Finset.sum_congr rfl
    intro l _
    rw [← fourierCurlEnergy_project, fourierCurlEnergy_eq,show fourierProject (aliasGradient z l) (v l)=T l from rfl,
      hT,Complex.normSq_zero,sub_zero]
    rfl
  have hQ (l : Vertex) : blockedSymbol (aliasPhase z l) (v l)=
      blockedSymbol (aliasPhase z l) (T l)+(C/(aliasDelta z l:ℂ)) • K := by
    rw [hsplit l,blockedSymbol_add,blockedSymbol_smul]
    unfold aliasGradient
    rw [blockedSymbol_gradient (aliasPhase_unit hz l)]
    congr 1
    funext i
    simp [K,coarseGradient,aliasPhase_square]
  have hQsum : cellBlock z v=cellBlock z T+(C*(S:ℂ)) • K := by
    unfold cellBlock
    simp_rw [hQ,Finset.sum_add_distrib]
    congr 1
    funext i
    simp [S,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,← Finset.sum_mul,Finset.mul_sum,div_eq_mul_inv]
  have hP : fourierProject K (cellBlock z v)=∑ l,transverseSymbol z l (T l) := by
    rw [hQsum,fourierProject_add]
    have he : (C*(S:ℂ)) • K=(fun i=>K i*(C*(S:ℂ))) := by funext i; simp [mul_comm]
    rw [he,fourierProject_parallel hK,add_zero]
    unfold cellBlock
    rw [fourierProject_sum]
    apply Finset.sum_congr rfl
    intro l _
    exact projected_blockedSymbol hz hK l (T l)
  let a := ∑ l,fourierInner (couplingA z l+couplingB z l) (T l)
  let b := (coarseDelta z:ℂ)*C*(S:ℂ)
  have hinner : fourierInner K (cellBlock z v)=a+b := by
    rw [hQsum,fourierInner_add_right,fourierInner_smul_right,fourierInner_self]
    unfold cellBlock a b K
    rw [fourierInner_sum_right]
    have hsum : (∑ l,fourierInner (coarseGradient z) (blockedSymbol (aliasPhase z l) (T l)))=
        ∑ l,fourierInner (couplingA z l+couplingB z l) (T l) :=
      Finset.sum_congr rfl fun l _=>transverse_adjoint_inner hz l (T l) (hT l)
    rw [hsum]
    congr 1
    unfold coarseDelta
    ring
  have hEa : Complex.normSq a/coarseDelta z≤21/8*cellEnergy T := by
    have hcs := cellInner_cauchy (fun l=>couplingA z l+couplingB z l) T
    have hh := div_le_div_of_nonneg_right hcs hK.le
    rw [mul_comm, mul_div_assoc] at hh
    refine hh.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (transverseCoupling_cap hz hRe hK)
      (Finset.sum_nonneg (fun l _=>fourierEnergy_nonneg (T l)))
  have hS : 0≤S := Finset.sum_nonneg fun l _=>one_div_nonneg.mpr (hd l).le
  have hEb : 4*EL≤Complex.normSq b/coarseDelta z := by
    have hfloor := longitudinalCoupling_floor hz hRe hK
    have hb : Complex.normSq b/coarseDelta z=coarseDelta z*Complex.normSq C*S^2 := by
      unfold b
      rw [Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal]
      field_simp
    rw [hb]
    unfold EL
    have hh := mul_le_mul_of_nonneg_right hfloor (mul_nonneg (Complex.normSq_nonneg C) hS)
    nlinarith
  have hscalar := weighted_norm_add_lower hθ hθ1 a b
  simp only [← Complex.normSq_eq_norm_sq] at hscalar
  have hbound := div_le_div_of_nonneg_right hscalar hK.le
  rw [sub_div,mul_div_assoc,mul_div_assoc] at hbound
  have hθc : 0≤1/θ-1 := sub_nonneg.mpr ((le_div_iff₀ hθ).2 (by linarith))
  have hθ' : (1-θ)*(4*EL)-(1/θ-1)*(21/8*cellEnergy T)≤Complex.normSq (a+b)/coarseDelta z := by
    have hh := mul_le_mul_of_nonneg_left hEb (sub_nonneg.mpr hθ1.le)
    have hh2 := mul_le_mul_of_nonneg_left hEa hθc
    linarith
  have hks := mul_le_mul_of_nonneg_left hθ' (show 0≤k by linarith)
  have hBT := transverseBlock_floor hz hRe hK T hT
  have hEn := fourierProject_energy hK (cellBlock z v)
  change fourierEnergy (fourierProject K (cellBlock z v))=fourierEnergy (cellBlock z v)-
    Complex.normSq (fourierInner K (cellBlock z v))/coarseDelta z at hEn
  rw [hP,hinner] at hEn
  have hEnk := congrArg (fun e:ℝ=>k*e) hEn
  have hW : fourierEnergy (∑ l,transverseSymbol z l (T l))≤
      k*fourierEnergy (∑ l,transverseSymbol z l (T l)) := by
    have hh := mul_le_mul_of_nonneg_right hk (fourierEnergy_nonneg (∑ l,transverseSymbol z l (T l)))
    simpa using hh
  have hET : 0≤cellEnergy T := Finset.sum_nonneg fun l _=>fourierEnergy_nonneg (T l)
  have hEL : 0≤EL := mul_nonneg (Complex.normSq_nonneg C) hS
  have htr := mul_le_mul_of_nonneg_right hrT hET
  have hlong := mul_le_mul_of_nonneg_right hrL hEL
  unfold stabilizedHessian
  rw [hcurl,hEsplit]
  unfold transverseBlockEnergy at hBT
  change (15/8:ℝ)*cellEnergy T≤_ at hBT
  nlinarith

/-- The Claim 8.2 base stiffness-eight floor. -/
theorem actualHessian_nonzero_floor {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (v : FourierCell)
    (hv : longitudinalMatched z v) : cellEnergy v≤stabilizedHessian 1 z v := by
  simpa using actualHessian_nonzero_bound hz hRe hK v hv (k:=1) (θ:=3/4) (r:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The stronger stiffness-sixteen floor that is needed for tree gauge. -/
theorem actualHessian_nonzero_stiff16 {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (v : FourierCell)
    (hv : longitudinalMatched z v) : (16/15:ℝ)*cellEnergy v≤stabilizedHessian 2 z v :=
  actualHessian_nonzero_bound hz hRe hK v hv (k:=2) (θ:=13/15) (r:=16/15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
