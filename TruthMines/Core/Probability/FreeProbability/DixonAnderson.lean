/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.DirichletSimplex
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Lagrange
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.CauchySchur

/-! # The Dixon–Anderson interlacing integral

For every ordered real node vector and every positive real exponent
vector, the residue coordinates are a bijection from the strictly
interlacing chamber to the open Dirichlet simplex. The actual derivative
has the classical absolute Vandermonde ratio as its determinant. The
native Lebesgue change of variables and the Dirichlet integral give the
complete Dixon–Anderson Gamma product.

Reference: P. J. Forrester, *Log-Gases and Random Matrices* (Princeton
University Press, 2010), Section 4.2.1, equation (4.15).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Polynomial Real
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex

namespace TruthMines.Core.Probability.GaussianSpectral

/-- The strictly interlacing chamber of roots between successive ordered nodes. -/
def dixonInterlacing {n : ℕ} (x : Fin (n+1)→ℝ) : Set (Fin n→ℝ) :=
  {y | ∀ i,x i.castSucc<y i ∧ y i<x i.succ}

theorem measurableSet_dixonInterlacing {n : ℕ} (x : Fin (n+1)→ℝ) :
    MeasurableSet (dixonInterlacing x) := by
  unfold dixonInterlacing
  rw [show {y : Fin n→ℝ | ∀ i,x i.castSucc<y i ∧ y i<x i.succ}=
    ⋂ i,{y | x i.castSucc<y i}∩{y | y i<x i.succ} by ext y; simp]
  exact MeasurableSet.iInter fun i=>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

theorem strictMono_interlacing {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) : StrictMono y := by
  intro i j hij
  have hij' : i.succ≤j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
  exact (hy i).2.trans_le ((hx.monotone hij').trans (hy j).1.le)

/-- Residue weights of the interlacing monic polynomial at all the nodes.
Written as products of paired numerator and denominator factors. -/
def dixonWeights {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) (i : Fin (n+1)) : ℝ :=
  ∏ j : Fin n,(x i-y j)/(x i-x (i.succAbove j))

theorem dixonWeights_pos {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) (i : Fin (n+1)) : 0<dixonWeights x y i := by
  unfold dixonWeights
  apply Finset.prod_pos
  intro j _
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have h' : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp h
    exact div_pos (sub_pos.mpr ((hy j).2.trans_le (hx.monotone h')))
      (sub_pos.mpr (hx h))
  · have h' : i≤j.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h']
    exact div_pos_of_neg_of_neg (sub_neg.mpr ((hx.monotone h').trans_lt (hy j).1))
      (sub_neg.mpr (hx (h'.trans_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl))))

private def dixonRootPoly {n : ℕ} (y : Fin n→ℝ) : ℝ[X] :=
  ∏ j : Fin n,(X-C (y j))

private def dixonNodePoly {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) : ℝ[X] :=
  dixonRootPoly (fun j=>x (i.succAbove j))

private theorem dixonRootPoly_monic {n : ℕ} (y : Fin n→ℝ) : (dixonRootPoly y).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

private theorem dixonRootPoly_natDegree {n : ℕ} (y : Fin n→ℝ) : (dixonRootPoly y).natDegree=n := by
  unfold dixonRootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _=>Polynomial.monic_X_sub_C _)]
  simp

private theorem dixonRootPoly_eval {n : ℕ} (y : Fin n→ℝ) (t : ℝ) :
    (dixonRootPoly y).eval t=∏ j : Fin n,(t-y j) := by
  rw [dixonRootPoly,Polynomial.eval_prod]
  simp

private theorem dixonNodePoly_natDegree {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    (dixonNodePoly x i).natDegree=n := dixonRootPoly_natDegree _

private theorem dixonNodePoly_eval_ne {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) (i : Fin (n+1)) :
    (dixonNodePoly x i).eval (x i)≠0 := by
  rw [dixonNodePoly,dixonRootPoly_eval]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hx.injective.ne (Fin.ne_succAbove i j))

private theorem dixonNodePoly_eval_off {n : ℕ} (x : Fin (n+1)→ℝ) (i k : Fin (n+1)) (h : i≠k) :
    (dixonNodePoly x i).eval (x k)=0 := by
  obtain ⟨j,hj⟩:=Fin.exists_succAbove_eq h.symm
  rw [dixonNodePoly,dixonRootPoly_eval]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj,sub_self])

private theorem dixonWeights_ratio {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) (i : Fin (n+1)) :
    dixonWeights x y i=(dixonRootPoly y).eval (x i)/(dixonNodePoly x i).eval (x i) := by
  rw [dixonWeights,Finset.prod_div_distrib,dixonRootPoly_eval,dixonNodePoly,dixonRootPoly_eval]

private def dixonMixturePoly {n : ℕ} (x : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ) : ℝ[X] :=
  ∑ i,C (w i)*dixonNodePoly x i

private theorem dixonMixturePoly_natDegree_le {n : ℕ} (x : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ) :
    (dixonMixturePoly x w).natDegree≤n := by
  unfold dixonMixturePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (dixonNodePoly_natDegree _ _).le

private theorem dixonMixturePoly_eval_node {n : ℕ} (x : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    (dixonMixturePoly x w).eval (x i)=w i*(dixonNodePoly x i).eval (x i) := by
  unfold dixonMixturePoly
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  rw [Finset.sum_eq_single i]
  · intro j _ h
    rw [dixonNodePoly_eval_off x j i h,mul_zero]
  · simp

private theorem dixonMixturePoly_coeff {n : ℕ} (x : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ) :
    (dixonMixturePoly x w).coeff n=∑ i,w i := by
  unfold dixonMixturePoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  have hm : (dixonNodePoly x i).Monic := dixonRootPoly_monic _
  have hc := hm.coeff_natDegree
  rw [dixonNodePoly_natDegree] at hc
  rw [Polynomial.coeff_C_mul,hc,mul_one]

private theorem dixonRootPoly_eq_mixture {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) (y : Fin n→ℝ) :
    dixonRootPoly y=dixonMixturePoly x (dixonWeights x y) := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s:=Finset.univ) (v:=x) hx.injective.injOn
  · simp only [Finset.card_univ,Fintype.card_fin]
    have hnd : (dixonRootPoly y).natDegree<n+1 := by rw [dixonRootPoly_natDegree]; exact Nat.lt_succ_self n
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnd)
  · simp only [Finset.card_univ,Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (lt_of_le_of_lt (dixonMixturePoly_natDegree_le x (dixonWeights x y)) (Nat.lt_succ_self n)))
  · intro i _
    rw [dixonMixturePoly_eval_node,dixonWeights_ratio,div_mul_cancel₀ _ (dixonNodePoly_eval_ne hx i)]

theorem dixonWeights_sum {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) (y : Fin n→ℝ) :
    ∑ i,dixonWeights x y i=1 := by
  have hc := (dixonRootPoly_monic y).coeff_natDegree
  rw [dixonRootPoly_natDegree] at hc
  rw [← dixonMixturePoly_coeff,← dixonRootPoly_eq_mixture hx y]
  exact hc


/-- Residue coordinates, with the last weight recovered by the unit-sum law. -/
def dixonMap {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>dixonWeights x y i.castSucc

theorem dixonMap_mem_simplex {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) : dixonMap x y∈openDirichletSimplex n := by
  refine ⟨fun i=>dixonWeights_pos hx hy _,?_⟩
  have hs := dixonWeights_sum hx y
  rw [Fin.sum_univ_castSucc] at hs
  change ∑ i : Fin n,dixonWeights x y i.castSucc<1
  linarith [dixonWeights_pos hx hy (Fin.last n)]

private theorem interlacing_same_root {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y z : Fin n→ℝ} (hy : y∈dixonInterlacing x) (hz : z∈dixonInterlacing x)
    {i j : Fin n} (h : y i=z j) : i=j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij|hij
  · have h' := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    linarith [(hy i).2,(hz j).1]
  · have h' := hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    linarith [(hz j).2,(hy i).1]

theorem dixonMap_injOn {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    Set.InjOn (dixonMap x) (dixonInterlacing x) := by
  intro y hy z hz h
  have hs := dixonWeights_sum hx y
  have ht := dixonWeights_sum hx z
  rw [Fin.sum_univ_castSucc] at hs ht
  have he (i : Fin n) : dixonWeights x y i.castSucc=dixonWeights x z i.castSucc := congrFun h i
  have hfull : dixonWeights x y=dixonWeights x z := by
    funext i
    induction i using Fin.lastCases
    · have hsum : (∑ i : Fin n,dixonWeights x y i.castSucc)=∑ i : Fin n,dixonWeights x z i.castSucc :=
        Finset.sum_congr rfl fun i _=>he i
      linarith
    · exact he _
  have hpoly : dixonRootPoly y=dixonRootPoly z := by
    rw [dixonRootPoly_eq_mixture hx y,dixonRootPoly_eq_mixture hx z,hfull]
  funext i
  have hev := congrArg (fun p : ℝ[X]=>p.eval (y i)) hpoly
  simp only [dixonRootPoly_eval] at hev
  have hzero : (∏ j : Fin n,(y i-y j))=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [hzero] at hev
  obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp hev.symm
  have hroot := sub_eq_zero.mp hj
  have hij := interlacing_same_root hx hy hz hroot
  simpa [hij] using hroot


private theorem dixonNodePoly_eval_erase {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) (t : ℝ) :
    (dixonNodePoly x i).eval t=∏ k∈(Finset.univ.erase i),(t-x k) := by
  classical
  have he : (Finset.univ : Finset (Fin n)).image i.succAbove = Finset.univ.erase i := by
    ext k
    simp
  rw [dixonNodePoly,dixonRootPoly_eval,← he,Finset.prod_image]
  intro a _ b _ h
  exact Fin.succAbove_right_inj.mp h

private theorem dixonNodePoly_adjacent_sign {n : ℕ} {x : Fin (n+1)→ℝ}
    (hx : StrictMono x) (k : Fin n) :
    (dixonNodePoly x k.castSucc).eval (x k.castSucc)*
      (dixonNodePoly x k.succ).eval (x k.succ)<0 := by
  classical
  let i := k.castSucc
  let j := k.succ
  have hij : i<j := Fin.castSucc_lt_succ_iff.mpr le_rfl
  let S := ((Finset.univ : Finset (Fin (n+1))).erase i).erase j
  have hS : ((Finset.univ : Finset (Fin (n+1))).erase j).erase i=S := by
    ext a
    simp [S,and_comm]
  have hi : j∈Finset.univ.erase i := by simp [hij.ne']
  have hj : i∈Finset.univ.erase j := by simp [hij.ne]
  change (dixonNodePoly x i).eval (x i)*(dixonNodePoly x j).eval (x j)<0
  rw [dixonNodePoly_eval_erase,dixonNodePoly_eval_erase,
    ← Finset.prod_erase_mul _ _ hi,← Finset.prod_erase_mul _ _ hj,hS]
  change ((∏ a∈S,(x i-x a))*(x i-x j))*((∏ a∈S,(x j-x a))*(x j-x i))<0
  have hprod : 0<∏ a∈S,(x i-x a)*(x j-x a) := by
    apply Finset.prod_pos
    intro a ha
    have han : a≠i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    have ham : a≠j := (Finset.mem_erase.mp ha).1
    rcases lt_or_gt_of_ne han with hlt|hlt
    · exact mul_pos (sub_pos.mpr (hx hlt)) (sub_pos.mpr (hx (hlt.trans hij)))
    · have hlt' : j<a := by
        have hi' : k.val<a.val := hlt
        have hj' : a.val≠k.val+1 := by
          intro h
          apply ham
          exact Fin.ext h
        change k.val+1<a.val
        omega
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx hlt)) (sub_neg.mpr (hx hlt'))
  calc
    _=((∏ a∈S,(x i-x a))*(∏ a∈S,(x j-x a)))*((x i-x j)*(x j-x i)) := by ring
    _=(∏ a∈S,(x i-x a)*(x j-x a))*((x i-x j)*(x j-x i)) := by rw [← Finset.prod_mul_distrib]
    _<0 := mul_neg_of_pos_of_neg hprod (mul_neg_of_neg_of_pos (sub_neg.mpr (hx hij)) (sub_pos.mpr (hx hij)))

private theorem dixonMixturePoly_monic {n : ℕ} (x : Fin (n+1)→ℝ) (w : Fin (n+1)→ℝ)
    (hw : ∑ i,w i=1) :
    (dixonMixturePoly x w).Monic ∧ (dixonMixturePoly x w).natDegree=n := by
  have hc : (dixonMixturePoly x w).coeff n=1 := by rw [dixonMixturePoly_coeff,hw]
  have hn : (dixonMixturePoly x w).natDegree=n :=
    le_antisymm (dixonMixturePoly_natDegree_le _ _) (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  refine ⟨?_,hn⟩
  change (dixonMixturePoly x w).coeff (dixonMixturePoly x w).natDegree=1
  rw [hn,hc]

private theorem dixonMixturePoly_adjacent_sign {n : ℕ} {x : Fin (n+1)→ℝ}
    (hx : StrictMono x) (w : Fin (n+1)→ℝ) (hw : ∀ i,0<w i) (i : Fin n) :
    (dixonMixturePoly x w).eval (x i.castSucc)*(dixonMixturePoly x w).eval (x i.succ)<0 := by
  rw [dixonMixturePoly_eval_node,dixonMixturePoly_eval_node]
  calc
    _=(w i.castSucc*w i.succ)*
        ((dixonNodePoly x i.castSucc).eval (x i.castSucc)*(dixonNodePoly x i.succ).eval (x i.succ)) := by ring
    _<0 := mul_neg_of_pos_of_neg (mul_pos (hw _) (hw _)) (dixonNodePoly_adjacent_sign hx i)

private theorem dixonMixturePoly_root_interv {n : ℕ} {x : Fin (n+1)→ℝ}
    (hx : StrictMono x) (w : Fin (n+1)→ℝ) (hw : ∀ i,0<w i) (i : Fin n) :
    ∃ t∈Set.Ioo (x i.castSucc) (x i.succ),(dixonMixturePoly x w).eval t=0 := by
  let Q := dixonMixturePoly x w
  let l := x i.castSucc
  let r := x i.succ
  have hlr : l<r := hx (Fin.castSucc_lt_succ_iff.mpr le_rfl)
  have hsign : Q.eval l*Q.eval r<0 := dixonMixturePoly_adjacent_sign hx w hw i
  have hcont : Continuous (fun t=>Q.eval t) := Polynomial.continuous _
  have hnonzero₁ : Q.eval l≠0 := by intro h; simp [h] at hsign
  have hnonzero₂ : Q.eval r≠0 := by intro h; simp [h] at hsign
  have h : ∃ t∈Set.Icc l r,Q.eval t=0 := by
    by_cases hl : Q.eval l<0
    · have hr : 0<Q.eval r := by
        by_contra! hr
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hl.le hr)) hsign
      exact intermediate_value_Icc hlr.le hcont.continuousOn (show (0:ℝ)∈Set.Icc (Q.eval l) (Q.eval r) from ⟨hl.le,hr.le⟩)
    · have hl' : 0<Q.eval l := lt_of_le_of_ne (le_of_not_gt hl) hnonzero₁.symm
      have hr : Q.eval r<0 := by
        by_contra! hr
        exact (not_lt_of_ge (mul_nonneg hl'.le hr)) hsign
      exact intermediate_value_Icc' hlr.le hcont.continuousOn (show (0:ℝ)∈Set.Icc (Q.eval r) (Q.eval l) from ⟨hr.le,hl'.le⟩)
  obtain ⟨t,ht,ht0⟩ := h
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,ht0⟩
  · intro h
    apply hnonzero₁
    change l=t at h
    simpa only [h] using ht0
  · intro h
    apply hnonzero₂
    change t=r at h
    simpa only [h] using ht0

theorem dixonMap_image_simplex {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    dixonMap x '' dixonInterlacing x=openDirichletSimplex n := by
  classical
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact dixonMap_mem_simplex hx hy
  · intro hu
    let w : Fin (n+1)→ℝ := Fin.snoc u (1-∑ i,u i)
    have hw : ∀ i,0<w i := by
      intro i
      induction i using Fin.lastCases
      · simpa [w] using sub_pos.mpr hu.2
      · simpa [w] using hu.1 _
    have hws : ∑ i,w i=1 := by
      rw [Fin.sum_univ_castSucc]
      simp [w]
    obtain ⟨hm,hd⟩ := dixonMixturePoly_monic x w hws
    choose y hy hroot using dixonMixturePoly_root_interv hx w hw
    have hy' : y∈dixonInterlacing x := hy
    have hp : dixonMixturePoly x w=dixonRootPoly y := by
      have hde : (dixonMixturePoly x w).degree=(n:WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
      have hde' : (dixonRootPoly y).degree=(n:WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (dixonRootPoly_monic y).ne_zero,dixonRootPoly_natDegree]
      apply Polynomial.eq_of_degree_le_of_eval_index_eq (s:=Finset.univ) (v:=y)
        (strictMono_interlacing hx hy').injective.injOn
      · simp [hde]
      · rw [hde,hde']
      · exact hm.trans (dixonRootPoly_monic y).symm
      · intro i _
        rw [hroot i,dixonRootPoly_eval]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)).symm
    refine ⟨y,hy',?_⟩
    funext i
    have he := congrArg (fun p : ℝ[X]=>p.eval (x i.castSucc)) hp
    rw [dixonMixturePoly_eval_node] at he
    change dixonWeights x y i.castSucc=u i
    rw [dixonWeights_ratio,← he,mul_div_cancel_right₀ _ (dixonNodePoly_eval_ne hx _)]
    simp [w]



private theorem dixon_cross_ne {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) (i : Fin (n+1)) (j : Fin n) :
    x i-y j≠0 := by
  by_cases h : i ≤ j.castSucc
  · exact (sub_neg.mpr ((hx.monotone h).trans_lt (hy j).1)).ne
  · exact (sub_pos.mpr ((hy j).2.trans_le (hx.monotone (Fin.castSucc_lt_iff_succ_le.mp (lt_of_not_ge h))))).ne'

/-- Denominator in the residue formula, the product of differences from the other nodes. -/
def dixonDenom {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) : ℝ :=
  ∏ j : Fin n,(x i-x (i.succAbove j))

private theorem dixonDenom_ne {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) (i : Fin (n+1)) :
    dixonDenom x i≠0 :=
  Finset.prod_ne_zero_iff.mpr fun j _=>sub_ne_zero.mpr (hx.injective.ne (Fin.ne_succAbove i j))

private theorem dixonWeights_prod_div {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) (i : Fin (n+1)) :
    dixonWeights x y i=(∏ j : Fin n,(x i-y j))/dixonDenom x i := by
  rw [dixonWeights,Finset.prod_div_distrib,dixonDenom]

/-- Row of the derivative of the residue coordinates, in the independent root variables. -/
def dixonRowDerivative {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) (i : Fin (n+1)) :
    (Fin n→ℝ)→L[ℝ]ℝ :=
  (dixonDenom x i)⁻¹ • ∑ j : Fin n,
    (∏ k∈(Finset.univ.erase j),(x i-y k)) • (-ContinuousLinearMap.proj j)

private theorem hasFDerivAt_dixonWeights {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) (i : Fin (n+1)) :
    HasFDerivAt (fun z=>dixonWeights x z i) (dixonRowDerivative x y i) y := by
  have h (j : Fin n) : HasFDerivAt (fun z : Fin n→ℝ=>x i-z j)
      (-(ContinuousLinearMap.proj j : (Fin n→ℝ)→L[ℝ]ℝ)) y := by
    have h0 : HasFDerivAt (fun _ : Fin n→ℝ=>x i) (0 : (Fin n→ℝ)→L[ℝ]ℝ) y :=
      hasFDerivAt_const _ _
    have h1 : HasFDerivAt (fun z : Fin n→ℝ=>z j)
        (ContinuousLinearMap.proj j : (Fin n→ℝ)→L[ℝ]ℝ) y :=
      (ContinuousLinearMap.proj j : (Fin n→ℝ)→L[ℝ]ℝ).hasFDerivAt
    convert h0.sub h1 using 1
    simp
  have hp := HasFDerivAt.finsetProd (u:=Finset.univ) (fun j _=>h j)
  have hp' := hp.const_smul (dixonDenom x i)⁻¹
  convert hp' using 1
  · funext z
    rw [dixonWeights_prod_div]
    change (∏ j : Fin n,(x i-z j))/dixonDenom x i=
      (dixonDenom x i)⁻¹*(∏ j : Fin n,(x i-z j))
    rw [div_eq_mul_inv,mul_comm]
  · rfl

/-- Derivative of the residue coordinate map in native independent real coordinates. -/
def dixonDerivative {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) :
    (Fin n→ℝ)→L[ℝ](Fin n→ℝ) :=
  ContinuousLinearMap.pi fun i=>dixonRowDerivative x y i.castSucc

theorem hasFDerivAt_dixonMap {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) :
    HasFDerivAt (dixonMap x) (dixonDerivative x y) y :=
  hasFDerivAt_pi.mpr fun i=>hasFDerivAt_dixonWeights x y i.castSucc

private theorem dixonDerivative_apply {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) (v : Fin n→ℝ) (i : Fin n) :
    dixonDerivative x y v i=∑ j : Fin n,(-(dixonWeights x y i.castSucc)/(x i.castSucc-y j))*v j := by
  classical
  unfold dixonDerivative dixonRowDerivative
  simp only [ContinuousLinearMap.pi_apply,_root_.smul_apply,
    _root_.sum_apply,_root_.neg_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hd := dixonDenom_ne hx i.castSucc
  have he := dixon_cross_ne hx hy i.castSucc j
  rw [dixonWeights_prod_div,← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  field_simp [hd,he]

private def dixonJacobianMatrix {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>-(dixonWeights x y i.castSucc)/(x i.castSucc-y j)

private theorem dixonDerivative_det_matrix {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) :
    (dixonDerivative x y).det=(dixonJacobianMatrix x y).det := by
  change LinearMap.det (dixonDerivative x y).toLinearMap=_
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j
  change dixonDerivative x y (Pi.single j 1) i=_
  rw [dixonDerivative_apply hx hy]
  simp [dixonJacobianMatrix,Pi.single_apply,Finset.sum_ite_eq']



/-- Absolute Vandermonde product in native finite coordinates. -/
def dixonVandermonde {n : ℕ} (x : Fin n→ℝ) : ℝ :=
  |(Matrix.vandermonde x).det|

private theorem dixonVandermonde_shift {n : ℕ} (x : Fin n→ℝ) (c : ℝ) :
    dixonVandermonde (fun i=>x i+c)=dixonVandermonde x := by
  unfold dixonVandermonde
  rw [Matrix.det_vandermonde_add]

private theorem dixonVandermonde_inv {n : ℕ} (a : Fin n→ℝ) (ha : ∀ i,0<a i) :
    dixonVandermonde (fun i=>(a i)⁻¹)=dixonVandermonde a/(∏ i,(a i)^(n-1)) := by
  have hM : Matrix.vandermonde (fun i=>(a i)⁻¹)=
      Matrix.diagonal (fun i=>(a i^(n-1))⁻¹)*
        (Matrix.vandermonde a).submatrix (Equiv.refl _) (Fin.revPerm : Equiv.Perm (Fin n)) := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (a i)⁻¹^j.val=(a i^(n-1))⁻¹*a i^(Fin.rev j).val
    have hj : j.val+(Fin.rev j).val=n-1 := by
      rw [Fin.val_rev]
      have h := j.isLt
      omega
    rw [inv_pow,← hj,pow_add]
    field_simp [(ha i).ne']
  unfold dixonVandermonde
  rw [hM,Matrix.det_mul,Matrix.det_diagonal,abs_mul,Finset.abs_prod,Matrix.abs_det_submatrix_equiv_equiv]
  simp_rw [abs_of_pos (inv_pos.mpr (pow_pos (ha _) _)),Finset.prod_inv_distrib]
  rw [div_eq_mul_inv,mul_comm]

private def cauchyDifferenceMatrix {n : ℕ} (a b : Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>(a i-b j)⁻¹

private theorem abs_cauchyDifference_det_pos_left {n : ℕ} (a b : Fin n→ℝ)
    (ha : ∀ i,0<a i) (hab : ∀ i j,a i-b j≠0) :
    |(cauchyDifferenceMatrix a b).det|=
      dixonVandermonde a*dixonVandermonde b/(∏ i,∏ j,|a i-b j|) := by
  by_cases hn : n=0
  · subst n
    simp [dixonVandermonde]
  have hn' : n=n-1+1 := by omega
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j=>(1-(a i)⁻¹*b j)⁻¹
  have hs (i j : Fin n) : 1-(a i)⁻¹*b j=(a i-b j)/a i := by
    field_simp [(ha i).ne']
  have hne (i j : Fin n) : 1-(a i)⁻¹*b j≠0 := by
    rw [hs]
    exact div_ne_zero (hab _ _) (ha i).ne'
  have hK : K=Matrix.diagonal a*cauchyDifferenceMatrix a b := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (1-(a i)⁻¹*b j)⁻¹=a i*(a i-b j)⁻¹
    rw [hs,inv_div,div_eq_mul_inv]
  have hdet : |K.det|=(∏ i,a i)*|(cauchyDifferenceMatrix a b).det| := by
    rw [hK,Matrix.det_mul,Matrix.det_diagonal,abs_mul,Finset.abs_prod]
    simp_rw [abs_of_pos (ha _)]
  have hprod : (∏ i : Fin n,∏ j : Fin n,|1-(a i)⁻¹*b j|)=
      (∏ i,∏ j,|a i-b j|)/(∏ i,a i^n) := by
    have he (i j : Fin n) : |1-(a i)⁻¹*b j|=|a i-b j|/a i := by
      rw [hs,abs_div,abs_of_pos (ha i)]
    simp_rw [he,Finset.prod_div_distrib]
    have hn (i : Fin n) : (∏ _ : Fin n,a i)=a i^n := by simp
    simp_rw [hn]
  have hp : (∏ i,a i^n)=(∏ i,a i)*(∏ i,a i^(n-1)) := by
    have he (i : Fin n) : a i^n=a i*a i^(n-1) := by
      rw [← pow_succ',← hn']
    simp_rw [he,Finset.prod_mul_distrib]
  have hh := congrArg abs
    (TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.cauchy_det_formula
      (fun i=>(a i)⁻¹) b hne)
  simp only [abs_mul,Finset.abs_prod] at hh
  change |K.det| *(∏ i : Fin n,∏ j : Fin n,|1-(a i)⁻¹*b j|)=
    dixonVandermonde (fun i=>(a i)⁻¹)*dixonVandermonde b at hh
  rw [hdet,hprod,hp,dixonVandermonde_inv a ha] at hh
  have hPn : 0<∏ i,a i := Finset.prod_pos fun i _=>ha i
  have hPn' : 0<∏ i,a i^(n-1) := Finset.prod_pos fun i _=>pow_pos (ha i) _
  have hZ : 0<∏ i,∏ j,|a i-b j| := Finset.prod_pos fun i _=>Finset.prod_pos fun j _=>abs_pos.mpr (hab i j)
  have he : ((∏ i,a i)*|(cauchyDifferenceMatrix a b).det|)*
      ((∏ i,∏ j,|a i-b j|)/((∏ i,a i)*(∏ i,a i^(n-1))))=
      (|(cauchyDifferenceMatrix a b).det| *(∏ i,∏ j,|a i-b j|))/(∏ i,a i^(n-1)) := by
    field_simp [hPn.ne',hPn'.ne']
  rw [he,div_mul_eq_mul_div] at hh
  apply (eq_div_iff hZ.ne').2
  exact (div_left_inj' hPn'.ne').mp hh

private theorem abs_cauchyDifference_det {n : ℕ} (x y : Fin n→ℝ)
    (hxy : ∀ i j,x i-y j≠0) :
    |(cauchyDifferenceMatrix x y).det|=
      dixonVandermonde x*dixonVandermonde y/(∏ i,∏ j,|x i-y j|) := by
  let c := 1+∑ i,|x i|
  let a : Fin n→ℝ := fun i=>x i+c
  let b : Fin n→ℝ := fun i=>y i+c
  have ha (i : Fin n) : 0<a i := by
    have he : |x i|≤∑ j,|x j| :=
      Finset.single_le_sum (fun j _=>abs_nonneg (x j)) (Finset.mem_univ i)
    dsimp [a,c]
    linarith [neg_abs_le (x i)]
  have hd (i j : Fin n) : a i-b j=x i-y j := by unfold a b; ring
  have hc : cauchyDifferenceMatrix a b=cauchyDifferenceMatrix x y := by
    ext i j
    simp [cauchyDifferenceMatrix,hd]
  have h := abs_cauchyDifference_det_pos_left a b ha (fun i j=>by rw [hd]; exact hxy i j)
  have hVa : dixonVandermonde a=dixonVandermonde x := dixonVandermonde_shift x c
  have hVb : dixonVandermonde b=dixonVandermonde y := dixonVandermonde_shift y c
  rw [hc,hVa,hVb] at h
  simpa only [hd] using h



theorem dixonVandermonde_pos {n : ℕ} {x : Fin n→ℝ} (hx : StrictMono x) :
    0<dixonVandermonde x := abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective)

private theorem dixonDenom_abs_erase {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    |dixonDenom x i|=∏ k∈Finset.univ.erase i,|x i-x k| := by
  classical
  have he : (Finset.univ : Finset (Fin n)).image i.succAbove=Finset.univ.erase i := by ext k; simp
  rw [dixonDenom,Finset.abs_prod,← he,Finset.prod_image]
  intro a _ b _ h
  exact Fin.succAbove_right_inj.mp h

private theorem offdiag_abs_prod {m : ℕ} (x : Fin m→ℝ) :
    (∏ i : Fin m,∏ j∈Finset.univ.erase i,|x i-x j|)=dixonVandermonde x^2 := by
  classical
  have hsplit (i : Fin m) : Finset.univ.erase i=Finset.Iio i∪Finset.Ioi i := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_Iio,Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdis (i : Fin m) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact lt_asymm (Finset.mem_Iio.mp hj) (Finset.mem_Ioi.mp hk)
  have hlo (i : Fin m) : Finset.Iio i=Finset.univ.filter (fun j : Fin m=>j < i) := by ext j; simp
  have hhi (i : Fin m) : Finset.Ioi i=Finset.univ.filter (fun j : Fin m=>i < j) := by ext j; simp
  have hflip :
      (∏ i : Fin m,∏ j∈Finset.Iio i,|x i-x j|)=
        ∏ i : Fin m,∏ j∈Finset.Ioi i,|x i-x j| := by
    calc
      _=∏ i : Fin m,∏ j : Fin m,if j < i then |x i-x j| else 1 := by simp_rw [hlo,Finset.prod_filter]
      _=∏ j : Fin m,∏ i : Fin m,if j < i then |x i-x j| else 1 := Finset.prod_comm
      _=_ := by simp_rw [hhi,Finset.prod_filter,abs_sub_comm]
  have hv : (∏ i : Fin m,∏ j∈Finset.Ioi i,|x i-x j|)=dixonVandermonde x := by
    unfold dixonVandermonde
    rw [Matrix.det_vandermonde,Finset.abs_prod]
    simp_rw [Finset.abs_prod,abs_sub_comm]
  simp_rw [hsplit,Finset.prod_union (hdis _),Finset.prod_mul_distrib]
  rw [hflip,hv,pow_two]

private theorem dixonVandermonde_last {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    dixonVandermonde x=
      dixonVandermonde (fun i : Fin n=>x i.castSucc)*(∏ i : Fin n,(x (Fin.last n)-x i.castSucc)) := by
  unfold dixonVandermonde
  have hdet : (Matrix.vandermonde x).det=
      (Matrix.vandermonde (fun i : Fin n=>x i.castSucc)).det*(∏ i : Fin n,(x (Fin.last n)-x i.castSucc)) := by
    rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last n)=∅ := by
      ext j
      simp only [Finset.mem_Ioi,Finset.notMem_empty,iff_false]
      exact not_lt_of_ge (Fin.le_last j)
    rw [hlast,Finset.prod_empty,mul_one]
    have he (i : Fin n) : (∏ j∈Finset.Ioi i.castSucc,(x j-x i.castSucc))=
        (∏ j∈Finset.Ioi i,(x j.castSucc-x i.castSucc))*(x (Fin.last n)-x i.castSucc) := by
      have hset : Finset.Ioi i.castSucc=
          insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_Ioi,Finset.mem_insert,Finset.mem_map,Fin.castSuccEmb_apply]
        constructor
        · intro h
          exact Fin.lastCases (fun _=>Or.inl rfl)
            (fun k hk=>Or.inr ⟨k,Fin.castSucc_lt_castSucc_iff.mp hk,rfl⟩) j h
        · rintro (rfl|⟨k,hk,rfl⟩)
          · exact Fin.castSucc_lt_last i
          · exact Fin.castSucc_lt_castSucc_iff.mpr hk
      have hnot : Fin.last n∉(Finset.Ioi i).map Fin.castSuccEmb := by
        simp only [Finset.mem_map,Finset.mem_Ioi,Fin.castSuccEmb_apply,not_exists,not_and]
        exact fun k _=>(Fin.castSucc_lt_last k).ne
      rw [hset,Finset.prod_insert hnot,Finset.prod_map,mul_comm]
      rfl
    simp_rw [he,Finset.prod_mul_distrib]
  rw [hdet,abs_mul,abs_of_pos (Finset.prod_pos fun i _=>sub_pos.mpr (hx (Fin.castSucc_lt_last i)))]

private theorem dixonDenom_prefix_prod {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    (∏ i : Fin n,|dixonDenom x i.castSucc|)=
        dixonVandermonde (fun i : Fin n=>x i.castSucc)*dixonVandermonde x := by
  let L := ∏ i : Fin n,(x (Fin.last n)-x i.castSucc)
  have hL : 0<L := Finset.prod_pos fun i _=>sub_pos.mpr (hx (Fin.castSucc_lt_last i))
  have hl : |dixonDenom x (Fin.last n)|=L := by
    unfold dixonDenom L
    simp only [Fin.succAbove_last_apply]
    rw [abs_of_pos (Finset.prod_pos fun i _=>sub_pos.mpr (hx (Fin.castSucc_lt_last i)))]
  have h := offdiag_abs_prod x
  simp_rw [← dixonDenom_abs_erase] at h
  rw [Fin.prod_univ_castSucc,hl] at h
  have hv : dixonVandermonde x=dixonVandermonde (fun i : Fin n=>x i.castSucc)*L :=
    dixonVandermonde_last hx
  apply mul_right_cancel₀ hL.ne'
  rw [h,hv]
  ring

/-- Absolute Jacobian determinant of the residue coordinate map in native
Euclidean coordinates, on the complete interior interlacing chamber. -/
theorem dixonJacobian_abs {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) :
    |(dixonDerivative x y).det|=dixonVandermonde y/dixonVandermonde x := by
  let a : Fin n→ℝ := fun i=>x i.castSucc
  have ha : StrictMono a := hx.comp (fun i j h=>Fin.castSucc_lt_castSucc_iff.mpr h)
  have hcross (i j : Fin n) : a i-y j≠0 := dixon_cross_ne hx hy _ _
  let Z := ∏ i : Fin n,∏ j : Fin n,|a i-y j|
  have hZ : 0<Z := Finset.prod_pos fun i _=>Finset.prod_pos fun j _=>abs_pos.mpr (hcross _ _)
  have hJ : dixonJacobianMatrix x y=
      Matrix.diagonal (fun i=>-(dixonWeights x y i.castSucc))*cauchyDifferenceMatrix a y := by
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have hw : (∏ i : Fin n,dixonWeights x y i.castSucc)=
      Z/(∏ i : Fin n,|dixonDenom x i.castSucc|) := by
    have he (i : Fin n) : dixonWeights x y i.castSucc=
        (∏ j : Fin n,|a i-y j|)/|dixonDenom x i.castSucc| := by
      rw [← abs_of_pos (dixonWeights_pos hx hy i.castSucc),dixonWeights_prod_div,abs_div,Finset.abs_prod]
    simp_rw [he,Finset.prod_div_distrib] <;> rfl
  rw [dixonDerivative_det_matrix hx hy,hJ,Matrix.det_mul,abs_mul,Matrix.det_diagonal,Finset.abs_prod]
  simp_rw [abs_neg,abs_of_pos (dixonWeights_pos hx hy _)]
  rw [hw,dixonDenom_prefix_prod hx,abs_cauchyDifference_det a y hcross]
  change Z/(dixonVandermonde a*dixonVandermonde x)*
    (dixonVandermonde a*dixonVandermonde y/Z)=_
  field_simp [(dixonVandermonde_pos ha).ne',(dixonVandermonde_pos hx).ne',hZ.ne']



private theorem dirichletWeight_dixonMap {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) (y : Fin n→ℝ)
    (s : Fin (n+1)→ℝ) :
    dirichletWeight s (dixonMap x y)=∏ i,(dixonWeights x y i)^(s i-1) := by
  have hs := dixonWeights_sum hx y
  rw [Fin.sum_univ_castSucc] at hs
  have hlast : 1-(∑ i,dixonMap x y i)=dixonWeights x y (Fin.last n) := by
    change 1-(∑ i : Fin n,dixonWeights x y i.castSucc)=_
    linarith
  rw [dirichletWeight,hlast,Fin.prod_univ_castSucc]
  rfl

private theorem dixonWeights_abs_ratio {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) (i : Fin (n+1)) :
    dixonWeights x y i=(∏ j : Fin n,|x i-y j|)/|dixonDenom x i| := by
  rw [← abs_of_pos (dixonWeights_pos hx hy i),dixonWeights_prod_div,abs_div,Finset.abs_prod]

/-- The Dixon–Anderson density on the interlacing chamber. -/
def dixonAndersonWeight {n : ℕ} (x : Fin (n+1)→ℝ) (s : Fin (n+1)→ℝ) (y : Fin n→ℝ) : ℝ :=
  dixonVandermonde y*(∏ i,∏ j,|x i-y j| ^(s i-1))

theorem measurable_dixonAndersonWeight {n : ℕ} (x : Fin (n+1)→ℝ) (s : Fin (n+1)→ℝ) :
    Measurable (dixonAndersonWeight x s) := by
  unfold dixonAndersonWeight dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

private def dixonNodeNormalizer {n : ℕ} (x : Fin (n+1)→ℝ) (s : Fin (n+1)→ℝ) : ℝ :=
  dixonVandermonde x*(∏ i,|dixonDenom x i| ^(s i-1))

private theorem dixonNodeNormalizer_pos {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (s : Fin (n+1)→ℝ) : 0<dixonNodeNormalizer x s :=
  mul_pos (dixonVandermonde_pos hx) (Finset.prod_pos fun i _=>
    Real.rpow_pos_of_pos (abs_pos.mpr (dixonDenom_ne hx i)) _)

private theorem dixonWeight_transport {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin n→ℝ} (hy : y∈dixonInterlacing x) (s : Fin (n+1)→ℝ) :
    |(dixonDerivative x y).det| *dirichletWeight s (dixonMap x y)=
      dixonAndersonWeight x s y/dixonNodeNormalizer x s := by
  have hw (i : Fin (n+1)) : (dixonWeights x y i)^(s i-1)=
      (∏ j : Fin n,|x i-y j| ^(s i-1))/|dixonDenom x i| ^(s i-1) := by
    rw [dixonWeights_abs_ratio hx hy,Real.div_rpow (Finset.prod_nonneg fun _ _=>abs_nonneg _) (abs_nonneg _),
      ← Real.finsetProd_rpow _ _ (fun _ _=>abs_nonneg _) _]
  rw [dixonJacobian_abs hx hy,dirichletWeight_dixonMap hx]
  simp_rw [hw,Finset.prod_div_distrib]
  unfold dixonAndersonWeight dixonNodeNormalizer
  rw [div_mul_div_comm]

private theorem dixonAnderson_lintegral_raw {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    (∫⁻ y in dixonInterlacing x,ENNReal.ofReal (dixonAndersonWeight x s y))=
      ENNReal.ofReal (dixonNodeNormalizer x s*((∏ i,Real.Gamma (s i))/Real.Gamma (∑ i,s i))) := by
  let N := dixonNodeNormalizer x s
  let D := (∏ i,Real.Gamma (s i))/Real.Gamma (∑ i,s i)
  have hN := dixonNodeNormalizer_pos hx s
  have hD : 0<D := div_pos (Finset.prod_pos fun i _=>Real.Gamma_pos_of_pos (hs i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _=>hs i) Finset.univ_nonempty))
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Fin n→ℝ))
    (measurableSet_dixonInterlacing x)
    (fun y _=>(hasFDerivAt_dixonMap x y).hasFDerivWithinAt)
    (dixonMap_injOn hx) (fun u=>ENNReal.ofReal (dirichletWeight s u))
  rw [dixonMap_image_simplex hx,dirichletSimplex_lintegral n s hs] at h
  have he (y : Fin n→ℝ) (hy : y∈dixonInterlacing x) :
      ENNReal.ofReal |(dixonDerivative x y).det| *ENNReal.ofReal (dirichletWeight s (dixonMap x y))=
        ENNReal.ofReal N⁻¹*ENNReal.ofReal (dixonAndersonWeight x s y) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _),dixonWeight_transport hx hy,
      div_eq_mul_inv,mul_comm,ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
  have hm : Measurable (fun y : Fin n→ℝ=>ENNReal.ofReal (dixonAndersonWeight x s y)) :=
    ENNReal.measurable_ofReal.comp (measurable_dixonAndersonWeight x s)
  rw [setLIntegral_congr_fun (measurableSet_dixonInterlacing x) he,lintegral_const_mul'' _ hm.aemeasurable] at h
  have hN' : ENNReal.ofReal N*ENNReal.ofReal N⁻¹=1 := by
    rw [← ENNReal.ofReal_mul hN.le,mul_inv_cancel₀ hN.ne',ENNReal.ofReal_one]
  calc
    _=ENNReal.ofReal N*(ENNReal.ofReal N⁻¹*
      (∫⁻ y in dixonInterlacing x,ENNReal.ofReal (dixonAndersonWeight x s y))) := by rw [← mul_assoc,hN',one_mul]
    _=ENNReal.ofReal N*ENNReal.ofReal D := by rw [← h]
    _=_ := by rw [← ENNReal.ofReal_mul hN.le]

/-- The pair-power factor in the classical Dixon–Anderson integral. -/
def dixonPairPower {n : ℕ} (x : Fin n→ℝ) (s : Fin n→ℝ) : ℝ :=
  ∏ i,∏ j∈Finset.Ioi i,(x j-x i)^(s i+s j-1)

theorem dixonVandermonde_pair_prod {n : ℕ} {x : Fin n→ℝ} (hx : StrictMono x) :
    dixonVandermonde x=∏ i : Fin n,∏ j∈Finset.Ioi i,(x j-x i) := by
  unfold dixonVandermonde
  rw [Matrix.det_vandermonde,abs_of_pos (Finset.prod_pos fun i _=>
    Finset.prod_pos fun j hj=>sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))]

private theorem dixonNodeNormalizer_pairPower {n : ℕ} {x : Fin (n+1)→ℝ}
    (hx : StrictMono x) (s : Fin (n+1)→ℝ) :
    dixonNodeNormalizer x s=dixonPairPower x s := by
  classical
  have hd (i : Fin (n+1)) : |dixonDenom x i| ^(s i-1)=
      ∏ j∈Finset.univ.erase i,|x i-x j| ^(s i-1) := by
    rw [dixonDenom_abs_erase,← Real.finsetProd_rpow _ _ (fun _ _=>abs_nonneg _) _]
  have hsplit (i : Fin (n+1)) : Finset.univ.erase i=Finset.Iio i∪Finset.Ioi i := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_Iio,Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdis (i : Fin (n+1)) : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact lt_asymm (Finset.mem_Iio.mp hj) (Finset.mem_Ioi.mp hk)
  have hlo (i : Fin (n+1)) : Finset.Iio i=Finset.univ.filter (fun j : Fin (n+1)=>j < i) := by ext j; simp
  have hhi (i : Fin (n+1)) : Finset.Ioi i=Finset.univ.filter (fun j : Fin (n+1)=>i < j) := by ext j; simp
  have hlower : (∏ i : Fin (n+1),∏ j∈Finset.Iio i,|x i-x j| ^(s i-1))=
      ∏ i : Fin (n+1),∏ j∈Finset.Ioi i,(x j-x i)^(s j-1) := by
    calc
      _=∏ i : Fin (n+1),∏ j : Fin (n+1),if j < i then |x i-x j| ^(s i-1) else 1 := by
        simp_rw [hlo,Finset.prod_filter]
      _=∏ j : Fin (n+1),∏ i : Fin (n+1),if j < i then |x i-x j| ^(s i-1) else 1 := Finset.prod_comm
      _=∏ i : Fin (n+1),∏ j∈Finset.Ioi i,|x j-x i| ^(s j-1) := by simp_rw [hhi,Finset.prod_filter]
      _=_ := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j hj
        rw [abs_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))]
  have hupper : (∏ i : Fin (n+1),∏ j∈Finset.Ioi i,|x i-x j| ^(s i-1))=
      ∏ i : Fin (n+1),∏ j∈Finset.Ioi i,(x j-x i)^(s i-1) := by
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j hj
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hx (Finset.mem_Ioi.mp hj)))]
  unfold dixonNodeNormalizer dixonPairPower
  simp_rw [hd,hsplit,Finset.prod_union (hdis _),Finset.prod_mul_distrib]
  rw [hlower,hupper,dixonVandermonde_pair_prod hx]
  simp_rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  have hpos : 0<x j-x i := sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))
  have he : (x j-x i)*(x j-x i)^(s j-1)*(x j-x i)^(s i-1)=(x j-x i)^(s i+s j-1) := by
    calc
      _=(x j-x i)^(1:ℝ)*(x j-x i)^(s j-1)*(x j-x i)^(s i-1) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hpos,← Real.rpow_add hpos]; congr 1; ring
  simpa [mul_assoc] using he

/-- The classical Dixon–Anderson integral for the full interlacing chamber
and every positive real parameter vector. -/
theorem dixonAnderson_lintegral {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (s : Fin (n+1)→ℝ) (hs : ∀ i,0<s i) :
    (∫⁻ y in dixonInterlacing x,ENNReal.ofReal (dixonAndersonWeight x s y))=
      ENNReal.ofReal (dixonPairPower x s*((∏ i,Real.Gamma (s i))/Real.Gamma (∑ i,s i))) := by
  rw [dixonAnderson_lintegral_raw hx s hs,dixonNodeNormalizer_pairPower hx]



end TruthMines.Core.Probability.GaussianSpectral
