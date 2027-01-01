/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianLaurent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From exact signed path coefficients to the actual block multiplier

The path sum is evaluated through the exact integer Laurent
coefficients. Expansion over the supports of the three unaffected
axes gives the Shapley polynomial, with no approximate trigonometric
identities or momentum samples.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open Wegner

def digitMonomial (z : ℂ) (d : Fin 3) : ℂ :=
  if d=0 then z⁻¹ else if d=1 then 1 else z

def shiftMonomial (z : FourierLink) (q : ShiftVector) : ℂ :=
  ∏ i,digitMonomial (z i) (q i)

def actualPathLaurent (z : FourierLink) (j : Axis) : ℂ :=
  (1/6144:ℂ)*∑ m : ShiftVector,∑ o : AxisOrder,
    ((pathNumerator m*stepSign (m j):ℤ):ℂ)*shiftMonomial z (pathPrefix m o j)

def actualAverageLaurent (z : FourierLink) : ℂ :=
  (1/6144:ℂ)*∑ m : ShiftVector,∑ _o : AxisOrder,
    (pathNumerator m:ℂ)*shiftMonomial z m

theorem actualPathLaurent_coefficients (z : FourierLink) (j : Axis) :
    actualPathLaurent z j=(1/6144:ℂ)*∑ q : ShiftVector,
      (actualPathCoefficient j q:ℂ)*shiftMonomial z q := by
  classical
  unfold actualPathLaurent actualPathCoefficient
  have he (m : ShiftVector) (o : AxisOrder) :
      ((pathNumerator m*stepSign (m j):ℤ):ℂ)*shiftMonomial z (pathPrefix m o j)=
        ∑ q : ShiftVector,((if pathPrefix m o j=q then pathNumerator m*stepSign (m j) else 0:ℤ):ℂ)*
          shiftMonomial z q := by
    rw [Finset.sum_eq_single (pathPrefix m o j)]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  simp_rw [he]
  congr 1
  simp only [Int.cast_sum,Finset.sum_mul]
  let f (m : ShiftVector) (o : AxisOrder) (q : ShiftVector) :=
    ((if pathPrefix m o j=q then pathNumerator m*stepSign (m j) else 0:ℤ):ℂ)*shiftMonomial z q
  change (∑ m,∑ o,∑ q,f m o q)=∑ q,∑ m,∑ o,f m o q
  calc
    _=∑ m,∑ q,∑ o,f m o q := Finset.sum_congr rfl fun m _=>Finset.sum_comm
    _=_ := Finset.sum_comm

def localSupportCoeff (j : Axis) (S : Finset Axis) (i : Axis) (d : Fin 3) : ℤ :=
  if i=j then (if d=0 then -1 else if d=1 then 1 else 0)
  else if i∈S then (if d=1 then 0 else 1) else (if d=1 then 1 else 0)

def supportSet (j : Axis) (q : ShiftVector) : Finset Axis :=
  Finset.univ.filter (fun i=>i≠j ∧ q i≠1)

theorem target_support_expand (j : Axis) (q : ShiftVector) :
    targetPathCoefficient j q=
      ∑ S∈((Finset.univ : Finset Axis).erase j).powerset,
        shapleyLaurentNumerator S.card*(∏ i,localSupportCoeff j S i (q i)) := by
  classical
  let S0 := supportSet j q
  have hs0 : S0∈((Finset.univ : Finset Axis).erase j).powerset := by
    rw [Finset.mem_powerset]
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp [h.1]
  rw [Finset.sum_eq_single S0]
  · have hi (i : Axis) : localSupportCoeff j S0 i (q i)=
        if i=j then (if q j=0 then -1 else if q j=1 then 1 else 0) else 1 := by
      by_cases h : i=j
      · subst i; simp [localSupportCoeff]
      · by_cases hq : q i=1 <;> simp [localSupportCoeff,S0,supportSet,h,hq]
    simp_rw [hi,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    unfold targetPathCoefficient otherActive
    unfold S0 supportSet
    ring
  · intro S hS hne
    have hsub := Finset.mem_powerset.mp hS
    have hdiff : ∃ i,(i∈S ∧ i∉S0) ∨ (i∈S0 ∧ i∉S) := by
      by_contra! hh
      apply hne
      ext i
      exact ⟨(hh i).1,(hh i).2⟩
    obtain ⟨i,hi|hi⟩ := hdiff
    · have hij := (Finset.mem_erase.mp (hsub hi.1)).1
      have hiq : q i=1 := by
        by_contra hq
        exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hq⟩)
      have hz : localSupportCoeff j S i (q i)=0 := by simp [localSupportCoeff,hij,hi.1,hiq]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
    · have hh := (Finset.mem_filter.mp hi.1).2
      have hz : localSupportCoeff j S i (q i)=0 := by simp [localSupportCoeff,hh.1,hi.2,hh.2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
  · exact fun h=>False.elim (h hs0)

theorem localSupport_eval (z : FourierLink) (j : Axis) (S : Finset Axis)
    (hS : j∉S) :
    (∑ q : ShiftVector,((∏ i,localSupportCoeff j S i (q i):ℤ):ℂ)*shiftMonomial z q)=
      (1-(z j)⁻¹)*(∏ i∈S,(z i+(z i)⁻¹)) := by
  unfold shiftMonomial
  simp_rw [Int.cast_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Axis) (d : Fin 3)=>(localSupportCoeff j S i d:ℂ)*digitMonomial (z i) d)]
  have he (i : Axis) : (∑ d : Fin 3,(localSupportCoeff j S i d:ℂ)*digitMonomial (z i) d)=
      (if i=j then 1-(z i)⁻¹ else if i∈S then z i+(z i)⁻¹ else 1) := by
    by_cases hij : i=j
    · norm_num [localSupportCoeff,digitMonomial,hij,Fin.sum_univ_succ]
      ring
    · by_cases hi : i∈S <;> norm_num [localSupportCoeff,digitMonomial,hij,hi,Fin.sum_univ_succ]
      ring
  simp_rw [he]
  have hf (i : Axis) : (if i=j then 1-(z i)⁻¹ else if i∈S then z i+(z i)⁻¹ else 1)=
      (if i=j then 1-(z j)⁻¹ else 1)*(if i∈S then z i+(z i)⁻¹ else 1) := by
    by_cases hij : i=j
    · subst i; simp [hS]
    · simp [hij]
  simp_rw [hf,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  rw [← Finset.prod_filter]
  simp

def complexHalfC (z : FourierLink) (i : Axis) : ℂ := (2+z i+(z i)⁻¹)/4

def complexShapley (c : Axis→ℂ) (i : Axis) : ℂ :=
  1/16+(∑ j∈Finset.univ.erase i,c j)/48+
    (∑ p : PlaneAxes, if i∈planeAxesSet p then 0 else c p.1.1*c p.1.2)/48+
    (∏ j∈Finset.univ.erase i,c j)/16

private theorem planes_univ : (Finset.univ : Finset PlaneAxes) =
    {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
      ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide

private theorem eraseAxis0 : (Finset.univ : Finset Axis).erase 0 = {1,2,3} := by decide
private theorem powersetAxis0 : ((Finset.univ : Finset Axis).erase 0).powerset = {∅,{1},{2},{3},{1,2},{1,3},{2,3},{1,2,3}} := by decide

private theorem supportShapley_0 (z : FourierLink) :
    (∑ S∈((Finset.univ : Finset Axis).erase 0).powerset,
      (shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) =
      6144*complexShapley (complexHalfC z) 0 := by
  rw [powersetAxis0]
  rw [Finset.sum_insert (by decide : (∅:Finset Axis)∉({{1},{2},{3},{1,2},{1,3},{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1}:Finset Axis)∉({{2},{3},{1,2},{1,3},{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({2}:Finset Axis)∉({{3},{1,2},{1,3},{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({3}:Finset Axis)∉({{1,2},{1,3},{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1,2}:Finset Axis)∉({{1,3},{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1,3}:Finset Axis)∉({{2,3},{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({2,3}:Finset Axis)∉({{1,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_singleton]
  norm_num [eraseAxis0,shapleyLaurentNumerator,complexShapley,complexHalfC,planes_univ,planeAxesSet]
  ring

private theorem eraseAxis1 : (Finset.univ : Finset Axis).erase 1 = {0,2,3} := by decide
private theorem powersetAxis1 : ((Finset.univ : Finset Axis).erase 1).powerset = {∅,{0},{2},{3},{0,2},{0,3},{2,3},{0,2,3}} := by decide

private theorem supportShapley_1 (z : FourierLink) :
    (∑ S∈((Finset.univ : Finset Axis).erase 1).powerset,
      (shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) =
      6144*complexShapley (complexHalfC z) 1 := by
  rw [powersetAxis1]
  rw [Finset.sum_insert (by decide : (∅:Finset Axis)∉({{0},{2},{3},{0,2},{0,3},{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0}:Finset Axis)∉({{2},{3},{0,2},{0,3},{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({2}:Finset Axis)∉({{3},{0,2},{0,3},{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({3}:Finset Axis)∉({{0,2},{0,3},{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,2}:Finset Axis)∉({{0,3},{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,3}:Finset Axis)∉({{2,3},{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({2,3}:Finset Axis)∉({{0,2,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_singleton]
  norm_num [eraseAxis1,shapleyLaurentNumerator,complexShapley,complexHalfC,planes_univ,planeAxesSet]
  ring

private theorem eraseAxis2 : (Finset.univ : Finset Axis).erase 2 = {0,1,3} := by decide
private theorem powersetAxis2 : ((Finset.univ : Finset Axis).erase 2).powerset = {∅,{0},{1},{3},{0,1},{0,3},{1,3},{0,1,3}} := by decide

private theorem supportShapley_2 (z : FourierLink) :
    (∑ S∈((Finset.univ : Finset Axis).erase 2).powerset,
      (shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) =
      6144*complexShapley (complexHalfC z) 2 := by
  rw [powersetAxis2]
  rw [Finset.sum_insert (by decide : (∅:Finset Axis)∉({{0},{1},{3},{0,1},{0,3},{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0}:Finset Axis)∉({{1},{3},{0,1},{0,3},{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1}:Finset Axis)∉({{3},{0,1},{0,3},{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({3}:Finset Axis)∉({{0,1},{0,3},{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,1}:Finset Axis)∉({{0,3},{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,3}:Finset Axis)∉({{1,3},{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1,3}:Finset Axis)∉({{0,1,3}}:Finset (Finset Axis)))]
  rw [Finset.sum_singleton]
  norm_num [eraseAxis2,shapleyLaurentNumerator,complexShapley,complexHalfC,planes_univ,planeAxesSet]
  ring

private theorem eraseAxis3 : (Finset.univ : Finset Axis).erase 3 = {0,1,2} := by decide
private theorem powersetAxis3 : ((Finset.univ : Finset Axis).erase 3).powerset = {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide

private theorem supportShapley_3 (z : FourierLink) :
    (∑ S∈((Finset.univ : Finset Axis).erase 3).powerset,
      (shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) =
      6144*complexShapley (complexHalfC z) 3 := by
  rw [powersetAxis3]
  rw [Finset.sum_insert (by decide : (∅:Finset Axis)∉({{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0}:Finset Axis)∉({{1},{2},{0,1},{0,2},{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1}:Finset Axis)∉({{2},{0,1},{0,2},{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({2}:Finset Axis)∉({{0,1},{0,2},{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,1}:Finset Axis)∉({{0,2},{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({0,2}:Finset Axis)∉({{1,2},{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_insert (by decide : ({1,2}:Finset Axis)∉({{0,1,2}}:Finset (Finset Axis)))]
  rw [Finset.sum_singleton]
  norm_num [eraseAxis3,shapleyLaurentNumerator,complexShapley,complexHalfC,planes_univ,planeAxesSet]
  ring

theorem supportShapley_eval (z : FourierLink) (j : Axis) :
    (∑ S∈((Finset.univ : Finset Axis).erase j).powerset,
      (shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) =
      6144*complexShapley (complexHalfC z) j := by
  fin_cases j
  · exact supportShapley_0 z
  · exact supportShapley_1 z
  · exact supportShapley_2 z
  · exact supportShapley_3 z

theorem targetPathLaurent_eval (z : FourierLink) (j : Axis) :
    (∑ q : ShiftVector,(targetPathCoefficient j q:ℂ)*shiftMonomial z q)=
      6144*(1-(z j)⁻¹)*complexShapley (complexHalfC z) j := by
  simp_rw [target_support_expand,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,← Finset.mul_sum]
  have he (S : Finset Axis) (hS : S∈((Finset.univ : Finset Axis).erase j).powerset) :
      (∑ q : ShiftVector,((∏ i,localSupportCoeff j S i (q i):ℤ):ℂ)*shiftMonomial z q)=
        (1-(z j)⁻¹)*(∏ i∈S,(z i+(z i)⁻¹)) :=
    localSupport_eval z j S (fun hj=>(Finset.notMem_erase j Finset.univ) (Finset.mem_powerset.mp hS hj))
  have hsum :
      (∑ S∈((Finset.univ : Finset Axis).erase j).powerset,(shapleyLaurentNumerator S.card:ℂ)*
        (∑ q : ShiftVector,((∏ i,localSupportCoeff j S i (q i):ℤ):ℂ)*shiftMonomial z q)) =
      ∑ S∈((Finset.univ : Finset Axis).erase j).powerset,(shapleyLaurentNumerator S.card:ℂ)*
        ((1-(z j)⁻¹)*(∏ i∈S,(z i+(z i)⁻¹))) :=
    Finset.sum_congr rfl (fun S hS=>by rw [he S hS])
  rw [hsum]
  have hterm (S : Finset Axis) : (shapleyLaurentNumerator S.card:ℂ)*((1-(z j)⁻¹)*(∏ i∈S,(z i+(z i)⁻¹)))=
      (1-(z j)⁻¹)*((shapleyLaurentNumerator S.card:ℂ)*(∏ i∈S,(z i+(z i)⁻¹))) := by ring
  simp_rw [hterm,← Finset.mul_sum,supportShapley_eval]
  ring

theorem unit_inv_star {z : ℂ} (hz : ‖z‖=1) : z⁻¹=star z := by
  have hn : z≠0 := by intro h; rw [h,norm_zero] at hz; norm_num at hz
  have h : star z*z=1 := by
    change starRingEnd ℂ z*z=1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz]
    norm_num
  apply (eq_inv_of_mul_eq_one_left h).symm

theorem halfC_complex {z : FourierLink} (hz : ∀ i,‖z i‖=1) (i : Axis) :
    (halfC z i:ℂ)=complexHalfC z i := by
  unfold complexHalfC halfC
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.normSq_eq_conj_mul_self,unit_inv_star (hz i)]
  have h : star (z i)*z i=1 := by
    change starRingEnd ℂ (z i)*z i=1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz i]
    norm_num
  congr 1
  simp only [map_add,map_one]
  change (star (z i)+1)*(z i+1)=_
  linear_combination h

theorem complexShapley_cast (c : Axis→ℝ) (i : Axis) :
    ((shapley c i:ℝ):ℂ)=complexShapley (fun j=>(c j:ℂ)) i := by
  unfold shapley complexShapley
  have he : (∑ p : PlaneAxes,((if i∈planeAxesSet p then 0 else c p.1.1*c p.1.2:ℝ):ℂ)) =
      ∑ p : PlaneAxes,if i∈planeAxesSet p then 0 else (c p.1.1:ℂ)*(c p.1.2:ℂ) := by
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp
  push_cast
  rw [he]

theorem actualPathLaurent_factor {z : FourierLink} (hz : ∀ i,‖z i‖=1) (j : Axis) :
    actualPathLaurent z j=(1-(z j)⁻¹)*((shapley (halfC z) j:ℝ):ℂ) := by
  rw [actualPathLaurent_coefficients]
  simp_rw [pathCoefficient_exact]
  rw [targetPathLaurent_eval,complexShapley_cast]
  simp_rw [halfC_complex hz]
  ring

theorem actualAverageLaurent_factor {z : FourierLink} (hz : ∀ i,‖z i‖=1) :
    actualAverageLaurent z=((∏ i,halfC z i:ℝ):ℂ) := by
  unfold actualAverageLaurent
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  unfold pathNumerator shiftMonomial
  simp_rw [Int.cast_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Axis) (d : Fin 3)=>(shiftWeight d:ℂ)*digitMonomial (z i) d)]
  have he (i : Axis) : (∑ d : Fin 3,(shiftWeight d:ℂ)*digitMonomial (z i) d)=
      4*complexHalfC z i := by
    norm_num [shiftWeight,digitMonomial,complexHalfC,Fin.sum_univ_succ]
    ring
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp_rw [← halfC_complex hz]
  push_cast
  ring

/-- Actual signed shortest-path linearization, independently of the
factorized formula. It agrees exactly with the block symbol used in the
stabilized Hessian proof. -/
def actualPathBlock (z v : FourierLink) : FourierLink := fun i=>
  actualAverageLaurent z*(1+z i)*v i-
    coarseGradient z i*(∑ j,actualPathLaurent z j*v j)

theorem actualPathBlock_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : FourierLink) :
    actualPathBlock z v=blockedSymbol z v := by
  funext i
  unfold actualPathBlock blockedSymbol
  rw [actualAverageLaurent_factor hz]
  simp_rw [actualPathLaurent_factor hz,unit_inv_star (hz _)]
  have he : (∑ j,(1-star (z j))*((shapley (halfC z) j:ℝ):ℂ)*v j)=
      -(∑ j,star (fineGradient z j)*((shapley (halfC z) j:ℝ):ℂ)*v j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [fineGradient,star_sub,star_one]
    ring
  rw [he]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
