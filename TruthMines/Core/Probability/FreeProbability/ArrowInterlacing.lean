/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.DixonAnderson
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Arrow interlacing coordinates

The roots of a real symmetric arrow matrix strictly interlace its
diagonal minor when all squared couplings are positive. Their coordinates
are the trace shift and the residues of the monic polynomial ratio;
these give a bijection with the positive arrow entries and the absolute
Vandermonde-ratio Jacobian.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Polynomial Real
open scoped ENNReal NNReal
namespace TruthMines.Core.Probability.GaussianSpectral

def arrowChamber {n : ℕ} (x : Fin (n+1)→ℝ) : Set (Fin (n+2)→ℝ) :=
  {y | x∈dixonInterlacing y}

theorem measurableSet_arrowChamber {n : ℕ} (x : Fin (n+1)→ℝ) :
    MeasurableSet (arrowChamber x) := by
  rw [show arrowChamber x=⋂ i:Fin (n+1),{y | y i.castSucc<x i}∩{y | x i<y i.succ} by
    ext y; simp [arrowChamber,dixonInterlacing]]
  exact MeasurableSet.iInter fun i=>
    (measurableSet_lt (measurable_pi_apply i.castSucc) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply i.succ))

theorem strictMono_arrowChamber {n : ℕ} {x : Fin (n+1)→ℝ}
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) : StrictMono y :=
  Fin.strictMono_iff_lt_succ.mpr fun i=>(hy i).1.trans (hy i).2

def arrowCoupling {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) (i : Fin (n+1)) : ℝ :=
  -(∏ j : Fin (n+2),(x i-y j))/dixonDenom x i

def arrowTrace {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) : ℝ :=
  (∑ j,y j)-∑ i,x i

def arrowCoordinates {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) : Fin (n+2)→ℝ :=
  Fin.snoc (arrowCoupling x y) (arrowTrace x y)

def positiveArrowEntries (n : ℕ) : Set (Fin (n+2)→ℝ) :=
  {a | ∀ i:Fin (n+1),0<a i.castSucc}

theorem measurableSet_positiveArrowEntries (n : ℕ) : MeasurableSet (positiveArrowEntries n) := by
  rw [show positiveArrowEntries n=⋂ i:Fin (n+1),{a | 0<a i.castSucc} by ext a;simp [positiveArrowEntries]]
  exact MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply i.castSucc)

@[fun_prop]
theorem continuous_arrowCoordinates {n : ℕ} (x : Fin (n+1)→ℝ) :
    Continuous (arrowCoordinates x) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [arrowCoordinates,Fin.snoc_last,arrowTrace]; fun_prop
  · simp only [arrowCoordinates,Fin.snoc_castSucc,arrowCoupling]; fun_prop

private theorem dixonDenom_eval {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    (dixonNodePoly x i).eval (x i)=dixonDenom x i := by
  rw [dixonNodePoly,dixonRootPoly_eval,dixonDenom]

theorem dixonDenom_erase {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :
    dixonDenom x i=∏ j∈Finset.univ.erase i,(x i-x j) := by
  rw [← dixonDenom_eval,dixonNodePoly_eval_erase]

theorem arrowCoupling_pos {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) (i : Fin (n+1)) :
    0<arrowCoupling x y i := by
  classical
  have hy' := strictMono_arrowChamber hy
  have hp : 0<∏ j∈Finset.univ.erase i,(x i-y j.castSucc)/(x i-x j) := by
    apply Finset.prod_pos
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with h|h
    · exact div_pos (sub_pos.mpr ((hy j).1.trans (hx h))) (sub_pos.mpr (hx h))
    · have hle : i.succ≤j.castSucc := Fin.succ_le_castSucc_iff.mpr h
      exact div_pos_of_neg_of_neg (sub_neg.mpr ((hy i).2.trans_le (hy'.monotone hle)))
        (sub_neg.mpr (hx h))
  have hneg : x i-y (Fin.last (n+1))<0 :=
    sub_neg.mpr ((hy i).2.trans_le (hy'.monotone (Fin.le_last _)))
  have hpos : 0<x i-y i.castSucc := sub_pos.mpr (hy i).1
  rw [arrowCoupling,Fin.prod_univ_castSucc,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),dixonDenom_erase]
  rw [Finset.prod_div_distrib] at hp
  have he : -( (∏ j∈Finset.univ.erase i,(x i-y j.castSucc))*(x i-y i.castSucc)*
      (x i-y (Fin.last (n+1))))/(∏ j∈Finset.univ.erase i,(x i-x j))=
      ((∏ j∈Finset.univ.erase i,(x i-y j.castSucc))/(∏ j∈Finset.univ.erase i,(x i-x j)))*
        (x i-y i.castSucc)*(-(x i-y (Fin.last (n+1)))) := by ring
  rw [he]
  exact mul_pos (mul_pos hp hpos) (neg_pos.mpr hneg)

theorem arrowCoordinates_mem {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    arrowCoordinates x y∈positiveArrowEntries n := by
  intro i
  simpa [arrowCoordinates] using arrowCoupling_pos hx hy i

/-- Monic characteristic polynomial of an arrow matrix with diagonal
minor eigenvalues x, squared couplings v, and corner diagonal c. -/
def arrowPolynomial {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) : ℝ[X] :=
  (X-C c)*dixonRootPoly x-dixonMixturePoly x v

theorem arrowPolynomial_monic {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) :
    (arrowPolynomial x v c).Monic := by
  have hm := (monic_X_sub_C c).mul (dixonRootPoly_monic x)
  have hd : ((X-C c)*dixonRootPoly x).natDegree=n+2 := by
    rw [Polynomial.natDegree_mul (monic_X_sub_C c).ne_zero (dixonRootPoly_monic x).ne_zero,
      natDegree_X_sub_C,dixonRootPoly_natDegree]
    omega
  apply hm.sub_of_left
  rw [Polynomial.degree_eq_natDegree hm.ne_zero,hd]
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (lt_of_le_of_lt (dixonMixturePoly_natDegree_le x v) (show n<n+2 by omega)))

theorem arrowPolynomial_natDegree {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) :
    (arrowPolynomial x v c).natDegree=n+2 := by
  have hd : ((X-C c)*dixonRootPoly x).natDegree=n+2 := by
    rw [Polynomial.natDegree_mul (monic_X_sub_C c).ne_zero (dixonRootPoly_monic x).ne_zero,
      natDegree_X_sub_C,dixonRootPoly_natDegree]
    omega
  unfold arrowPolynomial
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hd]; exact (dixonMixturePoly_natDegree_le x v).trans_lt (by omega)),hd]

theorem dixonRootPoly_coeff_prev {n : ℕ} (x : Fin (n+1)→ℝ) :
    (dixonRootPoly x).coeff n= -∑ i,x i := by
  simpa [dixonRootPoly] using Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ x
    (by simp : 0<(Finset.univ : Finset (Fin (n+1))).card)

theorem arrowPolynomial_coeff_next {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) :
    (arrowPolynomial x v c).coeff (n+1)= -(∑ i,x i)-c := by
  have hc := (dixonRootPoly_monic x).coeff_natDegree
  rw [dixonRootPoly_natDegree] at hc
  rw [arrowPolynomial,Polynomial.coeff_sub,Polynomial.coeff_X_sub_C_mul,
    dixonRootPoly_coeff_prev,hc,Polynomial.coeff_eq_zero_of_natDegree_lt
      ((dixonMixturePoly_natDegree_le x v).trans_lt (Nat.lt_succ_self n))]
  ring

theorem arrowPolynomial_eval_node {n : ℕ} (x v : Fin (n+1)→ℝ) (c : ℝ) (i : Fin (n+1)) :
    (arrowPolynomial x v c).eval (x i)= -v i*dixonDenom x i := by
  have hz : (dixonRootPoly x).eval (x i)=0 := by
    rw [dixonRootPoly_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [arrowPolynomial,Polynomial.eval_sub,Polynomial.eval_mul,hz,mul_zero,
    dixonMixturePoly_eval_node,dixonDenom_eval]
  ring

theorem arrowPolynomial_coordinates {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (y : Fin (n+2)→ℝ) : arrowPolynomial x (arrowCoupling x y) (arrowTrace x y)=dixonRootPoly y := by
  let P := arrowPolynomial x (arrowCoupling x y) (arrowTrace x y)
  let Q := dixonRootPoly y
  have hp : P.natDegree=n+2 := arrowPolynomial_natDegree _ _ _
  have hq : Q.natDegree=n+2 := dixonRootPoly_natDegree _
  have hmP := (arrowPolynomial_monic x (arrowCoupling x y) (arrowTrace x y)).coeff_natDegree
  have hmQ := (dixonRootPoly_monic y).coeff_natDegree
  change P.coeff P.natDegree=1 at hmP
  change Q.coeff Q.natDegree=1 at hmQ
  rw [hp] at hmP; rw [hq] at hmQ
  have hnext : P.coeff (n+1)=Q.coeff (n+1) := by
    change (arrowPolynomial x (arrowCoupling x y) (arrowTrace x y)).coeff (n+1)=_
    rw [arrowPolynomial_coeff_next,dixonRootPoly_coeff_prev,arrowTrace]
    ring
  have hdeg : (P-Q).natDegree≤n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    by_cases h1 : k=n+1
    · rw [h1,hnext,sub_self]
    by_cases h2 : k=n+2
    · rw [h2,hmP,hmQ,sub_self]
    have hgt : n+2<k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hp]; exact hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq]; exact hgt),sub_self]
  have he : P-Q=0 := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s:=Finset.univ) (v:=x) hx.injective.injOn
    · simp only [Finset.card_univ,Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hdeg.trans_lt (Nat.lt_succ_self n)))
    · simp
    · intro i _
      rw [Polynomial.eval_zero]
      change (P-Q).eval (x i)=0
      rw [Polynomial.eval_sub]
      change (arrowPolynomial x (arrowCoupling x y) (arrowTrace x y)).eval (x i)-
        (dixonRootPoly y).eval (x i)=0
      rw [arrowPolynomial_eval_node,arrowCoupling,dixonRootPoly_eval]
      field_simp [dixonDenom_ne hx i]
      <;> ring
  exact sub_eq_zero.mp he

private theorem arrow_same_root {n : ℕ} {x : Fin (n+1)→ℝ}
    {y z : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) (hz : z∈arrowChamber x)
    {i j : Fin (n+2)} (h : y i=z j) : i=j := by
  by_contra hn
  have hy' := strictMono_arrowChamber hy
  have hz' := strictMono_arrowChamber hz
  rcases lt_or_gt_of_ne hn with hij|hij
  · have hi : i≠Fin.last (n+1) := ne_of_lt (hij.trans_le (Fin.le_last _))
    let k := i.castPred hi
    have hk : k.castSucc=i := Fin.castSucc_castPred i hi
    have hkj : k.succ ≤ j := Fin.castSucc_lt_iff_succ_le.mp (by rwa [hk])
    have hh := (hy k).1
    rw [hk] at hh
    linarith [hh,(hz k).2,hz'.monotone hkj]
  · have hj : j≠Fin.last (n+1) := ne_of_lt (hij.trans_le (Fin.le_last _))
    let k := j.castPred hj
    have hk : k.castSucc=j := Fin.castSucc_castPred j hj
    have hki : k.succ ≤ i := Fin.castSucc_lt_iff_succ_le.mp (by rwa [hk])
    have hh := (hz k).1
    rw [hk] at hh
    linarith [hh,(hy k).2,hy'.monotone hki]

theorem arrowCoordinates_injOn {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    Set.InjOn (arrowCoordinates x) (arrowChamber x) := by
  intro y hy z hz h
  have hv : arrowCoupling x y=arrowCoupling x z := by
    funext i
    simpa [arrowCoordinates] using congrFun h i.castSucc
  have hc : arrowTrace x y=arrowTrace x z := by
    simpa [arrowCoordinates] using congrFun h (Fin.last (n+1))
  have hp : dixonRootPoly y=dixonRootPoly z := by
    rw [← arrowPolynomial_coordinates hx y,← arrowPolynomial_coordinates hx z,hv,hc]
  funext i
  have he := congrArg (fun p : ℝ[X]=>p.eval (y i)) hp
  simp only [dixonRootPoly_eval] at he
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (y i))] at he
  obtain ⟨j,_,hj⟩:=Finset.prod_eq_zero_iff.mp he.symm
  have hroot := sub_eq_zero.mp hj
  simpa [arrow_same_root hy hz hroot] using hroot

/-- A negative value of a polynomial of nonnegative leading coefficient
forces a real root strictly to its right. -/
private theorem root_gt_of_eval_neg (P : ℝ[X]) (hl : 0≤P.leadingCoeff) (t : ℝ)
    (ht : P.eval t<0) : ∃ r,t<r ∧ P.IsRoot r := by
  by_contra! hh
  have hroots : ∀ r, P.IsRoot r → r < t := by
    intro r hr
    have hle : r≤t := le_of_not_gt (fun h=>hh r h hr)
    exact lt_of_le_of_ne hle (by intro h; rw [h] at hr; exact (ne_of_lt ht) hr)
  exact (not_lt_of_ge (Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots hl).le) ht

private theorem root_between_of_sign (P : ℝ[X]) {a b : ℝ} (hab : a<b)
    (h : P.eval a*P.eval b<0) : ∃ r∈Set.Ioo a b,P.IsRoot r := by
  have hcont : Continuous P.eval := Polynomial.continuous _
  have hn₁ : P.eval a≠0 := by intro h0; simp [h0] at h
  have hn₂ : P.eval b≠0 := by intro h0; simp [h0] at h
  have hr : ∃ r∈Set.Icc a b,P.eval r=0 := by
    by_cases ha : P.eval a<0
    · have hb : 0<P.eval b := by
        by_contra! hb
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos ha.le hb)) h
      exact intermediate_value_Icc hab.le hcont.continuousOn (show (0:ℝ)∈Set.Icc (P.eval a) (P.eval b) from ⟨ha.le,hb.le⟩)
    · have ha' : 0<P.eval a := lt_of_le_of_ne (le_of_not_gt ha) hn₁.symm
      have hb : P.eval b<0 := by
        by_contra! hb
        exact (not_lt_of_ge (mul_nonneg ha'.le hb)) h
      exact intermediate_value_Icc' hab.le hcont.continuousOn (show (0:ℝ)∈Set.Icc (P.eval b) (P.eval a) from ⟨hb.le,ha'.le⟩)
  obtain ⟨r,hr₁,hr₂⟩:=hr
  refine ⟨r,⟨lt_of_le_of_ne hr₁.1 ?_,lt_of_le_of_ne hr₁.2 ?_⟩,hr₂⟩
  · intro h0; exact hn₁ (by simpa [h0] using hr₂)
  · intro h0; exact hn₂ (by simpa [← h0] using hr₂)

private theorem arrowPoly_rightRoot {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (v : Fin (n+1)→ℝ) (hv : ∀ i,0<v i) (c : ℝ) :
    ∃ r,x (Fin.last n)<r ∧ (arrowPolynomial x v c).IsRoot r := by
  apply root_gt_of_eval_neg _ (by rw [(arrowPolynomial_monic x v c).leadingCoeff]; norm_num)
  rw [arrowPolynomial_eval_node]
  have hden : 0<dixonDenom x (Fin.last n) := by
    unfold dixonDenom
    apply Finset.prod_pos
    intro j _
    rw [Fin.succAbove_last]
    exact sub_pos.mpr (hx (Fin.castSucc_lt_last _))
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hv _)) hden

private theorem arrowPoly_leftRoot {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (v : Fin (n+1)→ℝ) (hv : ∀ i,0<v i) (c : ℝ) :
    ∃ r,r<x 0 ∧ (arrowPolynomial x v c).IsRoot r := by
  let P := arrowPolynomial x v c
  let Q := C ((-1:ℝ)^(n+2))*P.comp (-X)
  have hsign : ((-1:ℝ)^(n+2))*((-1:ℝ)^(n+2))=1 := by
    rw [← mul_pow]; norm_num
  have hQ : Q.leadingCoeff=1 := by
    unfold Q
    rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.comp_neg_X_leadingCoeff_eq]
    change (-1:ℝ)^(n+2)*((-1)^P.natDegree*P.leadingCoeff)=1
    rw [show P.natDegree=n+2 from arrowPolynomial_natDegree _ _ _,
      show P.leadingCoeff=1 from (arrowPolynomial_monic x v c).leadingCoeff,mul_one,hsign]
  have hden : dixonDenom x 0=(-1:ℝ)^n*∏ j:Fin n,(x j.succ-x 0) := by
    unfold dixonDenom
    simp only [Fin.succAbove_zero]
    simp_rw [show ∀ j : Fin n,x 0-x j.succ=(-1:ℝ)*(x j.succ-x 0) from fun j=>by ring,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hp : 0<∏ j:Fin n,(x j.succ-x 0) := Finset.prod_pos fun j _=>sub_pos.mpr (hx (Fin.succ_pos j))
  have hQneg : Q.eval (-(x 0))<0 := by
    unfold Q
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,neg_neg]
    change (-1:ℝ)^(n+2)*(arrowPolynomial x v c).eval (x 0)<0
    rw [arrowPolynomial_eval_node,hden]
    have hh : (-1:ℝ)^(n+2)*(-v 0*((-1)^n*∏ j:Fin n,(x j.succ-x 0)))=
      -(v 0*∏ j:Fin n,(x j.succ-x 0)) := by
      have hpow : (-1:ℝ)^n*(-1)^n=1 := by rw [← mul_pow];norm_num
      rw [pow_add]
      norm_num
      calc
        _=v 0*(((-1:ℝ)^n*(-1)^n)*∏ j:Fin n,(x j.succ-x 0)) := by ring
        _=_ := by rw [hpow,one_mul]
    rw [hh]
    exact neg_neg_of_pos (mul_pos (hv _) hp)
  obtain ⟨r,hr,hroot⟩ := root_gt_of_eval_neg Q (by rw [hQ];norm_num) _ hQneg
  refine ⟨-r,by linarith,?_⟩
  change Q.eval r=0 at hroot
  unfold Q at hroot
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_neg,
    Polynomial.eval_X] at hroot
  exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ (by norm_num))

private theorem arrowPoly_innerRoot {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (v : Fin (n+1)→ℝ) (hv : ∀ i,0<v i) (c : ℝ) (k : Fin n) :
    ∃ r∈Set.Ioo (x k.castSucc) (x k.succ),(arrowPolynomial x v c).IsRoot r := by
  apply root_between_of_sign _ (hx (Fin.castSucc_lt_succ_iff.mpr le_rfl))
  rw [arrowPolynomial_eval_node,arrowPolynomial_eval_node,← dixonDenom_eval,← dixonDenom_eval]
  have h := dixonNodePoly_adjacent_sign hx k
  rw [show -v k.castSucc*(dixonNodePoly x k.castSucc).eval (x k.castSucc)*
      (-v k.succ*(dixonNodePoly x k.succ).eval (x k.succ))=
        (v k.castSucc*v k.succ)*((dixonNodePoly x k.castSucc).eval (x k.castSucc)*
          (dixonNodePoly x k.succ).eval (x k.succ)) by ring]
  exact mul_neg_of_pos_of_neg (mul_pos (hv _) (hv _)) h

theorem arrowPolynomial_has_interlacing_roots {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    (v : Fin (n+1)→ℝ) (hv : ∀ i,0<v i) (c : ℝ) :
    ∃ y∈arrowChamber x,arrowPolynomial x v c=dixonRootPoly y := by
  let P := arrowPolynomial x v c
  obtain ⟨l,hl,hlroot⟩ := arrowPoly_leftRoot hx v hv c
  obtain ⟨r,hr,hrroot⟩ := arrowPoly_rightRoot hx v hv c
  choose m hm hmroot using arrowPoly_innerRoot hx v hv c
  let y : Fin (n+2)→ℝ := Fin.snoc (Fin.cons l m) r
  have hy : y∈arrowChamber x := by
    intro i
    constructor
    · refine Fin.cases ?_ (fun j=>?_) i
      · exact hl
      · change y j.succ.castSucc<x j.succ
        simpa only [y,Fin.snoc_castSucc,Fin.cons_succ] using (hm j).2
    · refine Fin.lastCases ?_ (fun j=>?_) i
      · change x (Fin.last n)<y (Fin.last (n+1))
        simpa only [y,Fin.snoc_last] using hr
      · change x j.castSucc<y j.succ.castSucc
        simpa only [y,Fin.snoc_castSucc,Fin.cons_succ] using (hm j).1
  have hroot (i : Fin (n+2)) : P.IsRoot (y i) := by
    refine Fin.lastCases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i <;>
      simp only [P,y,Fin.snoc_last,Fin.snoc_castSucc,Fin.cons_zero,Fin.cons_succ]
    · exact hrroot
    · exact hlroot
    · exact hmroot k
  refine ⟨y,hy,?_⟩
  have hde : P.degree=((n+2 : ℕ):WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (arrowPolynomial_monic x v c).ne_zero,arrowPolynomial_natDegree]
  have hde' : (dixonRootPoly y).degree=((n+2:ℕ):WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (dixonRootPoly_monic y).ne_zero,dixonRootPoly_natDegree]
  change P=dixonRootPoly y
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (s:=Finset.univ) (v:=y)
    (strictMono_arrowChamber hy).injective.injOn
  · simp [hde]
  · rw [hde,hde']
  · exact (arrowPolynomial_monic x v c).trans (dixonRootPoly_monic y).symm
  · intro i _
    change P.eval (y i)=_
    rw [show P.eval (y i)=0 from hroot i,dixonRootPoly_eval]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)).symm

theorem arrowCoordinates_image {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x) :
    arrowCoordinates x '' arrowChamber x=positiveArrowEntries n := by
  ext a
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact arrowCoordinates_mem hx hy
  · intro ha
    let v : Fin (n+1)→ℝ := fun i=>a i.castSucc
    let c := a (Fin.last (n+1))
    obtain ⟨y,hy,hp⟩ := arrowPolynomial_has_interlacing_roots hx v ha c
    refine ⟨y,hy,?_⟩
    have hc := congrArg (fun p : ℝ[X]=>p.coeff (n+1)) hp
    rw [arrowPolynomial_coeff_next,dixonRootPoly_coeff_prev] at hc
    have htrace : arrowTrace x y=c := by unfold arrowTrace; linarith
    have hcouple (i : Fin (n+1)) : arrowCoupling x y i=v i := by
      have he := congrArg (fun p : ℝ[X]=>p.eval (x i)) hp
      rw [arrowPolynomial_eval_node,dixonRootPoly_eval] at he
      rw [arrowCoupling,← he]
      field_simp [dixonDenom_ne hx i]
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [arrowCoordinates,c] using htrace
    · simpa [arrowCoordinates,v] using hcouple j

def arrowCouplingDerivative {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ)
    (i : Fin (n+1)) : (Fin (n+2)→ℝ)→L[ℝ]ℝ :=
  (dixonDenom x i)⁻¹ • ∑ j : Fin (n+2),
    (∏ k∈Finset.univ.erase j,(x i-y k)) • ContinuousLinearMap.proj j

private theorem hasFDerivAt_arrowCoupling {n : ℕ} (x : Fin (n+1)→ℝ)
    (y : Fin (n+2)→ℝ) (i : Fin (n+1)) :
    HasFDerivAt (fun z=>arrowCoupling x z i) (arrowCouplingDerivative x y i) y := by
  have h (j : Fin (n+2)) : HasFDerivAt (fun z : Fin (n+2)→ℝ=>x i-z j)
      (-(ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ)) y := by
    have h0 : HasFDerivAt (fun _ : Fin (n+2)→ℝ=>x i) (0 : (Fin (n+2)→ℝ)→L[ℝ]ℝ) y :=
      hasFDerivAt_const _ _
    have h1 : HasFDerivAt (fun z : Fin (n+2)→ℝ=>z j)
        (ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ) y :=
      (ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ).hasFDerivAt
    convert h0.sub h1 using 1
    simp
  have hp := HasFDerivAt.finsetProd (u:=Finset.univ) (fun j _=>h j)
  have hp' := hp.const_smul (-(dixonDenom x i)⁻¹)
  convert hp' using 1
  · funext z
    change -(∏ j:Fin (n+2),(x i-z j))/dixonDenom x i=_
    simp [div_eq_mul_inv,mul_comm]
  · simp [arrowCouplingDerivative,smul_neg,Finset.sum_neg_distrib]

def arrowDerivative {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) :
    (Fin (n+2)→ℝ)→L[ℝ](Fin (n+2)→ℝ) :=
  ContinuousLinearMap.pi (Fin.snoc (arrowCouplingDerivative x y)
    (∑ j : Fin (n+2),ContinuousLinearMap.proj j))

theorem hasFDerivAt_arrowCoordinates {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) :
    HasFDerivAt (arrowCoordinates x) (arrowDerivative x y) y := by
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [arrowCoordinates,arrowDerivative,Fin.snoc_last,arrowTrace]
    have hproj (j : Fin (n+2)) : HasFDerivAt (fun z : Fin (n+2)→ℝ=>z j)
        (ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ) y :=
      (ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ).hasFDerivAt
    have hs : HasFDerivAt (fun z : Fin (n+2)→ℝ=>∑ j,z j)
        (∑ j : Fin (n+2),(ContinuousLinearMap.proj j : (Fin (n+2)→ℝ)→L[ℝ]ℝ)) y :=
      HasFDerivAt.fun_sum (u:=Finset.univ) fun j _=>hproj j
    convert hs.sub_const (∑ i,x i) using 1
  · simpa [arrowCoordinates,arrowDerivative] using hasFDerivAt_arrowCoupling x y j

private def arrowJacobianMatrix {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  fun i j=>Fin.lastCases 1 (fun k=>(dixonNodePoly y j).eval (x k)/dixonDenom x k) i

private theorem arrowDerivative_matrix {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) :
    (arrowDerivative x y).det=(arrowJacobianMatrix x y).det := by
  classical
  change LinearMap.det (arrowDerivative x y).toLinearMap=_
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j : 1
  change arrowDerivative x y (Pi.single j 1) i=_
  refine Fin.lastCases ?_ (fun k=>?_) i
  · simp [arrowDerivative,arrowJacobianMatrix,Pi.single_apply,Finset.sum_ite_eq']
  · simp [arrowDerivative,arrowCouplingDerivative,arrowJacobianMatrix,Pi.single_apply,
      Finset.sum_ite_eq',dixonNodePoly_eval_erase,div_eq_mul_inv,mul_comm]

private def nodeCoefficientMatrix {m : ℕ} (y : Fin (m+1)→ℝ) :
    Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun k j=>(dixonNodePoly y j).coeff k.val

private theorem eval_nodeCoeff {m : ℕ} (y : Fin (m+1)→ℝ) (j : Fin (m+1)) (t : ℝ) :
    (∑ k : Fin (m+1),t^k.val*nodeCoefficientMatrix y k j)=(dixonNodePoly y j).eval t := by
  change (∑ k : Fin (m+1),t^k.val*(dixonNodePoly y j).coeff k.val)=_
  rw [Polynomial.eval_eq_sum_range' (by rw [dixonNodePoly_natDegree]; exact Nat.lt_succ_self m),
    Fin.sum_univ_eq_sum_range (fun k : ℕ=>t^k*(dixonNodePoly y j).coeff k)]
  apply Finset.sum_congr rfl
  intro k hk
  simp [nodeCoefficientMatrix,mul_comm]

private theorem nodeCoefficientMatrix_top {m : ℕ} (y : Fin (m+1)→ℝ) (j : Fin (m+1)) :
    nodeCoefficientMatrix y (Fin.last m) j=1 := by
  have h := (dixonRootPoly_monic (fun k=>y (j.succAbove k))).coeff_natDegree
  change (dixonNodePoly y j).coeff (dixonNodePoly y j).natDegree=1 at h
  simpa [nodeCoefficientMatrix,dixonNodePoly_natDegree] using h

private theorem dixonDenom_product_abs {m : ℕ} (x : Fin (m+1)→ℝ) :
    (∏ i,|dixonDenom x i|)=dixonVandermonde x^2 := by
  simp_rw [dixonDenom_abs_erase]
  exact offdiag_abs_prod x

private theorem nodeCoefficientMatrix_absdet {m : ℕ} {y : Fin (m+1)→ℝ} (hy : StrictMono y) :
    |(nodeCoefficientMatrix y).det|=dixonVandermonde y := by
  have hV : Matrix.vandermonde y*nodeCoefficientMatrix y=Matrix.diagonal (dixonDenom y) := by
    ext i j : 1
    rw [Matrix.mul_apply]
    change (∑ k : Fin (m+1),y i^k.val * nodeCoefficientMatrix y k j)=_
    rw [eval_nodeCoeff]
    by_cases h : i=j
    · subst j
      rw [Matrix.diagonal_apply_eq,dixonDenom_eval]
    · rw [Matrix.diagonal_apply_ne _ h,dixonNodePoly_eval_off _ _ _ (Ne.symm h)]
  have he := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ=>|A.det|) hV
  rw [Matrix.det_mul,abs_mul,Matrix.det_diagonal,Finset.abs_prod,dixonDenom_product_abs] at he
  change dixonVandermonde y*|(nodeCoefficientMatrix y).det|=dixonVandermonde y^2 at he
  rw [pow_two] at he
  exact mul_left_cancel₀ (dixonVandermonde_pos hy).ne' he

private def evaluationLeadMatrix {n : ℕ} (x : Fin (n+1)→ℝ) :
    Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  fun i j=>Fin.lastCases ((Pi.single (Fin.last (n+1)) (1:ℝ) : Fin (n+2)→ℝ) j)
    (fun k=>x k^j.val) i

private theorem evaluationLeadMatrix_det {n : ℕ} (x : Fin (n+1)→ℝ) :
    (evaluationLeadMatrix x).det=(Matrix.vandermonde x).det := by
  let E := evaluationLeadMatrix x
  change E.det=_
  rw [Matrix.det_succ_row E (Fin.last (n+1)),Fin.sum_univ_castSucc]
  have hsub : E.submatrix Fin.castSucc Fin.castSucc=Matrix.vandermonde x := by
    ext i j : 1
    simp [E,evaluationLeadMatrix,Matrix.vandermonde_apply]
  simp [E,evaluationLeadMatrix,Pi.single_apply,Fin.castSucc_ne_last,← pow_add,← two_mul]
  change (E.submatrix Fin.castSucc Fin.castSucc).det=_
  rw [hsub]

private theorem arrowJacobian_factor {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin (n+2)→ℝ) :
    arrowJacobianMatrix x y=
      Matrix.diagonal (Fin.snoc (fun i=>(dixonDenom x i)⁻¹) 1)*
        (evaluationLeadMatrix x*nodeCoefficientMatrix y) := by
  classical
  ext i j : 1
  rw [Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun k=>?_) i
  · simp [arrowJacobianMatrix,evaluationLeadMatrix,Matrix.mul_apply,Pi.single_apply,
      Finset.sum_ite_eq',nodeCoefficientMatrix_top,eq_comm]
  · simp only [arrowJacobianMatrix,Fin.lastCases_castSucc,Fin.snoc_castSucc,Matrix.mul_apply,
      evaluationLeadMatrix]
    rw [eval_nodeCoeff]
    ring

theorem arrowJacobian_abs {n : ℕ} {x : Fin (n+1)→ℝ} (hx : StrictMono x)
    {y : Fin (n+2)→ℝ} (hy : y∈arrowChamber x) :
    |(arrowDerivative x y).det|=dixonVandermonde y/dixonVandermonde x := by
  rw [arrowDerivative_matrix,arrowJacobian_factor,Matrix.det_mul,Matrix.det_mul,abs_mul,abs_mul,
    Matrix.det_diagonal,Fin.prod_univ_castSucc,Fin.snoc_last,mul_one,Finset.abs_prod]
  simp_rw [Fin.snoc_castSucc,abs_inv,Finset.prod_inv_distrib]
  rw [dixonDenom_product_abs,evaluationLeadMatrix_det,nodeCoefficientMatrix_absdet (strictMono_arrowChamber hy)]
  change (dixonVandermonde x^2)⁻¹*(dixonVandermonde x*dixonVandermonde y)=_
  field_simp [(dixonVandermonde_pos hx).ne']

end TruthMines.Core.Probability.GaussianSpectral
