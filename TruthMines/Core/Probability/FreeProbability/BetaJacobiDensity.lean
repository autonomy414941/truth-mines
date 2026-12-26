/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.BetaJacobiMatrix
public import TruthMines.Core.Probability.FreeProbability.BetaLaguerreDensity
public import Mathlib.Probability.Distributions.Beta

/-! # The canonical Beta-coordinate transport for the beta-Jacobi model

The actual canonical-moment Cholesky derivative has a Schur-complement
determinant. Composing it with the native Laguerre Cholesky chart
gives the exact beta-Jacobi matrix law as a spectral tilt of the
already established beta-Hermite matrix law.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped Ring ENNReal NNReal
open _root_.MeasureTheory _root_.MeasureTheory.Measure ProbabilityTheory Set Real
open TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianSpectral.Laguerre
open TruthMines.Core.MeasureTheory.GaugeTheory
namespace TruthMines.Core.Probability.GaussianSpectral.Jacobi

def canonicalCholesky {n : ℕ} (z : Coord n→ℝ) : Coord n→ℝ :=
  Sum.elim (canonicalT (tCoord z) (sCoord z)) (canonicalS (tCoord z) (sCoord z))

def canonicalDerivative {n : ℕ} (z : Coord n→ℝ) : (Coord n→ℝ)→L[ℝ](Coord n→ℝ) :=
  ContinuousLinearMap.pi (Sum.elim
    (fun i=>(1-previousEven (sCoord z) i) • ContinuousLinearMap.proj (Sum.inl i)+
      (-tCoord z i) • Fin.cases 0 (fun j=>ContinuousLinearMap.proj (Sum.inr j)) i)
    (fun j=>(1-tCoord z j.castSucc) • ContinuousLinearMap.proj (Sum.inr j)+
      (-sCoord z j) • ContinuousLinearMap.proj (Sum.inl j.castSucc)))

theorem hasFDerivAt_canonicalCholesky {n : ℕ} (z : Coord n→ℝ) :
    HasFDerivAt canonicalCholesky (canonicalDerivative z) z := by
  have H (i : Coord n) : HasFDerivAt (fun x : Coord n→ℝ=>x i) (ContinuousLinearMap.proj i) z :=
    (ContinuousLinearMap.proj i : (Coord n→ℝ)→L[ℝ]ℝ).hasFDerivAt
  have K : HasFDerivAt (fun _ : Coord n→ℝ=>(1:ℝ)) (0 : (Coord n→ℝ)→L[ℝ]ℝ) z := hasFDerivAt_const _ _
  change HasFDerivAt (fun x i=>canonicalCholesky x i) (canonicalDerivative z) z
  unfold canonicalDerivative
  apply hasFDerivAt_pi.mpr
  intro i
  cases i with
  | inl i =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [canonicalCholesky,canonicalT,previousEven] using H (Sum.inl 0)
    · have h:=(K.sub (H (Sum.inr j))).mul (H (Sum.inl j.succ))
      convert h using 1
      · funext x;rfl
      · ext v
        simp [previousEven,sub_eq_add_neg,add_comm, mul_comm, mul_left_comm]
  | inr j =>
    have h:=(K.sub (H (Sum.inl j.castSucc))).mul (H (Sum.inr j))
    convert h using 1
    · funext x;rfl
    · ext v
      simp [sub_eq_add_neg,add_comm,mul_comm,mul_left_comm]

def canonicalA {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.diagonal (fun i=>1-previousEven (sCoord z) i)

def canonicalB {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  fun i j=>if i=j.succ then -tCoord z i else 0

def canonicalC {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun i j=>if j=i.castSucc then -sCoord z i else 0

def canonicalD {n : ℕ} (z : Coord n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i=>1-tCoord z i.castSucc)

theorem canonical_derivative_mat {n : ℕ} (z : Coord n→ℝ) :
    (canonicalDerivative z).det=(Matrix.fromBlocks (canonicalA z) (canonicalB z)
      (canonicalC z) (canonicalD z)).det := by
  classical
  change LinearMap.det (canonicalDerivative z).toLinearMap=_
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j : 1
  change canonicalDerivative z (Pi.single j 1) i=_
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      refine Fin.cases ?_ (fun k=>?_) i <;>
        simp [canonicalDerivative,Pi.single_apply,Matrix.fromBlocks,canonicalA,Matrix.diagonal_apply,previousEven,eq_comm]
    | inr j =>
      refine Fin.cases ?_ (fun k=>?_) i <;>
        simp [canonicalDerivative,Pi.single_apply,Matrix.fromBlocks,canonicalB,previousEven,eq_comm]
  | inr i =>
    cases j with
    | inl j =>
      simp [canonicalDerivative,Pi.single_apply,Matrix.fromBlocks,canonicalC,eq_comm]
    | inr j =>
      simp [canonicalDerivative,Pi.single_apply,Matrix.fromBlocks,canonicalD,Matrix.diagonal_apply,eq_comm]

theorem canonicalA_pos {n : ℕ} {z : Coord n→ℝ}
    (hz : ∀ i : Coord n,z i∈Set.Ioo 0 1) (i : Fin (n+1)) :
    0<1-previousEven (sCoord z) i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · norm_num [previousEven]
  · exact sub_pos.mpr (hz (Sum.inr j)).2

theorem canonical_derivative_det {n : ℕ} {z : Coord n→ℝ}
    (hz : ∀ i : Coord n,z i∈Set.Ioo 0 1) :
    (canonicalDerivative z).det=(∏ i : Fin (n+1), (1 - previousEven (sCoord z) i)) *
      (∏ i : Fin n, (1 - tCoord z i.castSucc)) := by
  classical
  let A:=canonicalA z
  let B:=canonicalB z
  let C:=canonicalC z
  let D:=canonicalD z
  have hA : IsUnit A := by
    unfold A canonicalA
    rw [Matrix.isUnit_diagonal]
    exact Pi.isUnit_iff.mpr fun i=>isUnit_iff_ne_zero.mpr (canonicalA_pos hz i).ne'
  letI := hA.invertible
  rw [canonical_derivative_mat]
  change (Matrix.fromBlocks A B C D).det=_
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  let v : Fin (n+1)→ℝ := (fun i : Fin (n+1)=>1-previousEven (sCoord z) i)⁻¹ʳ
  have hi : A⁻¹=Matrix.diagonal v := by
    unfold A canonicalA v
    rw [Matrix.inv_diagonal]
  rw [hi]
  let M:=D-C*Matrix.diagonal v*B
  have hz' (i j : Fin n) (hij : i≤j) : (C*Matrix.diagonal v*B) i j=0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.mul_diagonal]
    by_cases hk : k=i.castSucc
    · subst k
      have hn : i.castSucc≠j.succ := by
        intro h
        have he:=congrArg Fin.val h
        simp only [Fin.val_castSucc,Fin.val_succ] at he
        have hij' : i.val≤j.val:=hij
        omega
      simp [B,canonicalB,hn]
    · simp [C,canonicalC,hk]
  have hM : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i<j:=hij
    simp [M,D,canonicalD,Matrix.diagonal_apply,ne_of_lt hij',hz' i j hij'.le]
  change A.det*M.det=_
  rw [Matrix.det_of_isLowerTriangular _ hM]
  have hAd : A.det=∏ i : Fin (n+1), (1 - previousEven (sCoord z) i) := by
    simp [A,canonicalA,Matrix.det_diagonal]
  rw [hAd]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [M,D,canonicalD,hz' i i le_rfl]



def canonicalK {n : ℕ} (α : ℝ) (i : Fin (n+1)) : ℝ := ((n-i.val:ℕ):ℝ)*α

theorem canonical_density_powers {n : ℕ} (α A B : ℝ) (o : Fin (n+1)→ℝ) (e : Fin n→ℝ)
    (ho : ∀ i,o i∈Set.Ioo 0 1) (he : ∀ i,e i∈Set.Ioo 0 1) :
    (∏ i : Fin (n+1),(1-previousEven e i))*
      (∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,canonicalT o e i.castSucc)*
      ((∏ i,canonicalT o e i)^(A-1))*((∏ i,canonicalU o e i)^(B-1))*
      (∏ i,(lagOff (canonicalT o e) (canonicalS o e) i)^(offShape α i-1))=
      (∏ i,(o i)^(A+canonicalK α i-1)*(1-o i)^(B+canonicalK α i-1))*
      (∏ i,(e i)^(offShape α i-1)*(1-e i)^(A+B+(((n-i.val-1:ℕ):ℝ)*α)-1)) := by
  let w : Fin (n+1)→ℝ:=fun i=>1-previousEven e i
  let k := canonicalK (n:=n) α
  let t := canonicalT o e
  let u := canonicalU o e
  let r := lagOff t (canonicalS o e)
  have hw (i : Fin (n+1)) : 0<w i := by
    refine Fin.cases ?_ (fun j=>?_) i
    · norm_num [w,previousEven]
    · exact sub_pos.mpr (he j).2
  have ht (i : Fin (n+1)) : 0<t i:=canonicalT_pos ho he i
  have hu (i : Fin (n+1)) : 0<u i:=canonicalT_pos (fun j=>reflected_mem (ho j)) he i
  have hb (i : Fin n) : offShape α i=k i.castSucc := rfl
  let F : Fin (n+1)→ℝ:=fun i=>w i^(A+B-1)*(o i)^(A-1)*(1-o i)^(B-1)
  let G : Fin (n+1)→ℝ:=fun i=>w i^(k i)*(o i)^(k i)*(1-o i)^(k i)
  have h1 : (∏ i,w i)*((∏ i,t i)^(A-1))*((∏ i,u i)^(B-1))=∏ i,F i := by
    rw [← Real.finsetProd_rpow _ _ (fun i _=>(ht i).le),← Real.finsetProd_rpow _ _ (fun i _=>(hu i).le),
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    change w i*((w i*o i)^(A-1))*((w i*(1-o i))^(B-1))=F i
    rw [Real.mul_rpow (hw i).le (ho i).1.le,Real.mul_rpow (hw i).le (sub_nonneg.mpr (ho i).2.le)]
    have hp : w i*(w i)^(A-1)*(w i)^(B-1)=w i^(A+B-1) := by
      nth_rw 1 [← Real.rpow_one (w i)]
      rw [← Real.rpow_add (hw i),← Real.rpow_add (hw i)]
      congr 1;ring
    unfold F
    calc
      _=(w i*(w i)^(A-1)*(w i)^(B-1))*((o i)^(A-1)*(1-o i)^(B-1)) := by ring
      _=_ := by rw [hp];ring
  have h2 : (∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,t i.castSucc)*
      (∏ i,r i^(offShape α i-1))=
      (∏ i : Fin n,G i.castSucc)*(∏ i,(e i)^(offShape α i-1)) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    let j:=i.castSucc
    change (1-o j)*(w j*o j)*((w j*o j)*((1-o j)*e i))^(offShape α i-1)=
      G j*(e i)^(offShape α i-1)
    have hw' : 0<w j:=hw j
    have ho' : 0<o j:=(ho j).1
    have hc' : 0<1-o j:=sub_pos.mpr (ho j).2
    have he' : 0<e i:=(he i).1
    rw [Real.mul_rpow (mul_nonneg hw'.le ho'.le) (mul_nonneg hc'.le he'.le),
      Real.mul_rpow hw'.le ho'.le,Real.mul_rpow hc'.le he'.le,hb]
    have hp (x : ℝ) (hx : 0<x) : x*x^(k j-1)=x^(k j) := by
      rw [mul_comm,← Real.rpow_add_one hx.ne']
      congr 1;ring
    unfold G
    calc
      _=(w j*w j^(k j-1))*(o j*(o j)^(k j-1))*((1-o j)*(1-o j)^(k j-1))*(e i)^(k j-1) := by ring
      _=_ := by rw [hp _ hw',hp _ ho',hp _ hc']
  have hG : (∏ i : Fin n,G i.castSucc)=∏ i,G i := by
    rw [Fin.prod_univ_castSucc]
    simp [G,k,canonicalK]
  have hFG : (∏ i,F i)*(∏ i,G i)=
      (∏ i,w i^(A+B+ k i-1))*(∏ i,(o i)^(A+k i-1)*(1-o i)^(B+k i-1)) := by
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold F G
    have hw' : 0<w i:=hw i
    have ho' : 0<o i:=(ho i).1
    have hc' : 0<1-o i:=sub_pos.mpr (ho i).2
    calc
      _=(w i^(A+B-1)*w i^(k i))*((o i)^(A-1)*(o i)^(k i))*((1-o i)^(B-1)*(1-o i)^(k i)) := by ring
      _=_ := by
        rw [← Real.rpow_add hw',← Real.rpow_add ho',← Real.rpow_add hc']
        rw [show A+B-1+k i=A+B+k i-1 by ring,
          show A-1+k i=A+k i-1 by ring,show B-1+k i=B+k i-1 by ring]
        ring
  have hW : (∏ i,w i^(A+B+k i-1))=
      ∏ i : Fin n,(1-e i)^(A+B+(((n-i.val-1:ℕ):ℝ)*α)-1) := by
    rw [Fin.prod_univ_succ]
    simp [w,previousEven,k,canonicalK,Nat.sub_sub]
  change (∏ i,w i)*(∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,t i.castSucc)*
    ((∏ i,t i)^(A-1))*((∏ i,u i)^(B-1))*(∏ i,r i^(offShape α i-1))=_
  calc
    _=((∏ i,w i)*((∏ i,t i)^(A-1))*((∏ i,u i)^(B-1)))*
      ((∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,t i.castSucc)*(∏ i,r i^(offShape α i-1))) := by ring
    _=_ := by
      rw [h1,h2,hG,← mul_assoc,hFG,hW]
      simp_rw [Finset.prod_mul_distrib]
      ring




def unitCube (n : ℕ) : Set (Coord n→ℝ) := {z | ∀ i,z i∈Set.Ioo 0 1}

def intervalMatrix (n : ℕ) : Set (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  {A | A.PosDef ∧ (1-A).PosDef}

def intervalJacobi (n : ℕ) : Set (Coord n→ℝ) :=
  {z | jacobiMap z∈intervalMatrix n ∧ ∀ i,0<sCoord z i}

theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) := by
  rw [show unitCube n=⋂ i : Coord n,{z | z i∈Set.Ioo 0 1} by ext z;simp [unitCube]]
  exact MeasurableSet.iInter fun i=>measurableSet_Ioo.preimage (measurable_pi_apply i)

theorem measurableSet_intervalMatrix (n : ℕ) : MeasurableSet (intervalMatrix n) := by
  change MeasurableSet ({A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ | A.PosDef}∩
    ((fun A=>1-A) ⁻¹' {A | A.PosDef}))
  exact (measurableSet_posDef n).inter ((measurableSet_posDef n).preimage (by fun_prop))

theorem measurableSet_intervalJacobi (n : ℕ) : MeasurableSet (intervalJacobi n) := by
  rw [show intervalJacobi n=jacobiMap ⁻¹' intervalMatrix n∩(⋂ i : Fin n,{z | 0<sCoord z i}) by
    ext z;simp [intervalJacobi]]
  exact ((measurableSet_intervalMatrix n).preimage (continuous_jacobiMap n).measurable).inter
    (MeasurableSet.iInter fun i=>measurableSet_lt measurable_const (measurable_pi_apply _))

def canonicalChart {n : ℕ} : (Coord n→ℝ)→(Coord n→ℝ) := transform∘canonicalCholesky

theorem canonicalChart_t {n : ℕ} (z : Coord n→ℝ) :
    tCoord (canonicalChart z)=lagDiag (canonicalT (tCoord z) (sCoord z)) (canonicalS (tCoord z) (sCoord z)) := rfl

theorem canonicalChart_s {n : ℕ} (z : Coord n→ℝ) :
    sCoord (canonicalChart z)=lagOff (canonicalT (tCoord z) (sCoord z)) (canonicalS (tCoord z) (sCoord z)) := rfl

theorem canonicalChart_mem {n : ℕ} {z : Coord n→ℝ} (hz : z∈unitCube n) :
    canonicalChart z∈intervalJacobi n := by
  refine ⟨?_,?_⟩
  · change (jacobiMap (canonicalChart z)).PosDef ∧ (1-jacobiMap (canonicalChart z)).PosDef
    rw [jacobiMap,canonicalChart_t,canonicalChart_s]
    exact canonical_interval_pos (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i))
  · intro i
    rw [canonicalChart_s]
    exact mul_pos (canonicalT_pos (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i)) _)
      (canonicalS_pos (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i)) _)

theorem canonicalChart_image (n : ℕ) : canonicalChart '' unitCube n=intervalJacobi n := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩;exact canonicalChart_mem hy
  · intro hz
    obtain ⟨o,e,ho,he,hd,hr⟩:=canonical_interval_image (tCoord z) (sCoord z) hz.2 hz.1.1 hz.1.2
    refine ⟨Sum.elim o e,?_,?_⟩
    · intro i;cases i with | inl i=>exact ho i | inr i=>exact he i
    · funext i;cases i with | inl i=>exact congrFun hd i | inr i=>exact congrFun hr i

theorem canonicalChart_injOn (n : ℕ) : InjOn canonicalChart (unitCube n) := by
  intro x hx y hy h
  obtain ⟨ho,he⟩:=canonical_interval_inj (fun i=>hx (Sum.inl i)) (fun i=>hy (Sum.inl i))
    (fun i=>hx (Sum.inr i)) (fun i=>hy (Sum.inr i)) (congrArg tCoord h) (congrArg sCoord h)
  funext i;cases i with | inl i=>exact congrFun ho i | inr i=>exact congrFun he i

def chartDerivative {n : ℕ} (z : Coord n→ℝ) : (Coord n→ℝ)→L[ℝ](Coord n→ℝ) :=
  (derivative (canonicalCholesky z)).comp (canonicalDerivative z)

theorem hasFDerivAt_canonicalChart {n : ℕ} (z : Coord n→ℝ) :
    HasFDerivAt canonicalChart (chartDerivative z) z :=
  (hasFDerivAt_transform (canonicalCholesky z)).comp z (hasFDerivAt_canonicalCholesky z)

theorem continuous_canonicalChart (n : ℕ) : Continuous (canonicalChart (n:=n)) :=
  continuous_iff_continuousAt.mpr fun z=>(hasFDerivAt_canonicalChart z).continuousAt

theorem canonicalChart_det {n : ℕ} {z : Coord n→ℝ} (hz : z∈unitCube n) :
    (chartDerivative z).det=(∏ i : Fin (n+1),(1-previousEven (sCoord z) i))*
      (∏ i : Fin n,(1-tCoord z i.castSucc))*
      (∏ i : Fin n,canonicalT (tCoord z) (sCoord z) i.castSucc) := by
  change LinearMap.det ((derivative (canonicalCholesky z)).toLinearMap.comp (canonicalDerivative z).toLinearMap)=_
  rw [LinearMap.det_comp]
  change (derivative (canonicalCholesky z)).det*(canonicalDerivative z).det=_
  rw [derivative_det,canonical_derivative_det hz]
  change (∏ i : Fin n,canonicalT (tCoord z) (sCoord z) i.castSucc) * _=_
  ring

def oddShapeA {n : ℕ} (α A : ℝ) (i : Fin (n+1)) : ℝ := A+canonicalK α i
def evenShapeB {n : ℕ} (α A B : ℝ) (i : Fin n) : ℝ :=
  A+B+(((n-i.val-1:ℕ):ℝ)*α)

def betaShapeLeft {n : ℕ} (α A : ℝ) : Coord n→ℝ := Sum.elim (oddShapeA α A) (offShape α)
def betaShapeRight {n : ℕ} (α A B : ℝ) : Coord n→ℝ := Sum.elim (oddShapeA α B) (evenShapeB α A B)

theorem oddShapeA_pos {n : ℕ} {α A : ℝ} (hα : 0<α) (hA : 0<A) (i : Fin (n+1)) :
    0<oddShapeA α A i := by unfold oddShapeA canonicalK;positivity

theorem evenShapeB_pos {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) (i : Fin n) :
    0<evenShapeB α A B i := by unfold evenShapeB;positivity

theorem betaShapeLeft_pos {n : ℕ} {α A : ℝ} (hα : 0<α) (hA : 0<A) (i : Coord n) :
    0<betaShapeLeft α A i := by cases i with | inl i=>exact oddShapeA_pos hα hA i | inr i=>exact offShape_pos hα i

theorem betaShapeRight_pos {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) (i : Coord n) :
    0<betaShapeRight α A B i := by cases i with | inl i=>exact oddShapeA_pos hα hB i | inr i=>exact evenShapeB_pos hα hA hB i

def canonicalEntryPDF {n : ℕ} (α A B : ℝ) (z : Coord n→ℝ) : ℝ≥0∞ :=
  ∏ i,betaPDF (betaShapeLeft α A i) (betaShapeRight α A B i) (z i)

def canonicalEntryLaw (n : ℕ) (α A B : ℝ) : Measure (Coord n→ℝ) :=
  Measure.pi (fun i=>betaMeasure (betaShapeLeft α A i) (betaShapeRight α A B i))

private theorem measurable_beta_pdf (a b : ℝ) : Measurable (betaPDF a b) :=
  ENNReal.measurable_ofReal.comp (measurable_betaPDFReal a b)

theorem measurable_canonicalEntryPDF (n : ℕ) (α A B : ℝ) :
    Measurable (canonicalEntryPDF (n:=n) α A B) := by
  apply Finset.measurable_prod
  intro i _
  exact (measurable_beta_pdf _ _).comp (measurable_pi_apply i)

theorem canonicalEntryLaw_probability {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    IsProbabilityMeasure (canonicalEntryLaw n α A B) := by
  haveI (i : Coord n) : IsProbabilityMeasure (betaMeasure (betaShapeLeft α A i) (betaShapeRight α A B i)) :=
    isProbabilityMeasureBeta (betaShapeLeft_pos hα hA i) (betaShapeRight_pos hα hA hB i)
  unfold canonicalEntryLaw
  infer_instance

theorem canonicalEntryLaw_density {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    canonicalEntryLaw n α A B=volume.withDensity (canonicalEntryPDF α A B) := by
  let f : Coord n→ℝ→ℝ≥0∞ := fun i=>betaPDF (betaShapeLeft α A i) (betaShapeRight α A B i)
  have hf (i : Coord n) : Measurable (f i) := measurable_beta_pdf _ _
  have hσ (i : Coord n) : SigmaFinite ((volume:Measure ℝ).withDensity (f i)) := by
    haveI := isProbabilityMeasureBeta (betaShapeLeft_pos hα hA i) (betaShapeRight_pos hα hA hB i)
    change SigmaFinite (betaMeasure (betaShapeLeft α A i) (betaShapeRight α A B i))
    infer_instance
  change Measure.pi (fun i=>(volume:Measure ℝ).withDensity (f i))=volume.withDensity (fun z=>∏ i,f i (z i))
  simpa only [volume_pi] using
    (@finite_pi_withDensity (Coord n) ℝ inferInstance inferInstance (volume:Measure ℝ) inferInstance f hf hσ)

theorem canonicalEntryPDF_zero {n : ℕ} {α A B : ℝ} {z : Coord n→ℝ} (hz : z∉unitCube n) :
    canonicalEntryPDF α A B z=0 := by
  obtain ⟨i,hi⟩ : ∃ i,z i∉Set.Ioo (0:ℝ) 1 := not_forall.mp hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by
    rw [betaPDF_eq,if_neg (show ¬(0<z i ∧ z i<1) from hi),ENNReal.ofReal_zero])

def canonicalNormalizer (n : ℕ) (α A B : ℝ) : ℝ :=
  (∏ i : Fin (n+1),ProbabilityTheory.beta (oddShapeA α A i) (oddShapeA α B i))*
  (∏ i : Fin n,ProbabilityTheory.beta (offShape α i) (evenShapeB α A B i))

theorem canonicalNormalizer_pos {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    0<canonicalNormalizer n α A B :=
  mul_pos (Finset.prod_pos fun i _=>beta_pos (oddShapeA_pos hα hA i) (oddShapeA_pos hα hB i))
    (Finset.prod_pos fun i _=>beta_pos (offShape_pos hα i) (evenShapeB_pos hα hA hB i))

theorem beta_product_formula {I : Type*} [Fintype I] (a b x : I→ℝ)
    (ha : ∀ i,0<a i) (hb : ∀ i,0<b i) (hx : ∀ i,x i∈Set.Ioo 0 1) :
    (∏ i,betaPDF (a i) (b i) (x i))=
      ENNReal.ofReal ((∏ i,(x i)^(a i-1)*(1-x i)^(b i-1))/(∏ i,ProbabilityTheory.beta (a i) (b i))) := by
  calc
    _=∏ i,ENNReal.ofReal ((x i)^(a i-1)*(1-x i)^(b i-1)/ProbabilityTheory.beta (a i) (b i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [betaPDF_eq,if_pos (show 0<x i ∧ x i<1 from hx i)]
      congr 1
      ring
    _=ENNReal.ofReal (∏ i,(x i)^(a i-1)*(1-x i)^(b i-1)/ProbabilityTheory.beta (a i) (b i)) :=
      (ENNReal.ofReal_prod_of_nonneg fun i _=>div_nonneg
        (mul_nonneg (Real.rpow_nonneg (hx i).1.le _) (Real.rpow_nonneg (sub_nonneg.mpr (hx i).2.le) _))
        (beta_pos (ha i) (hb i)).le).symm
    _=_ := by rw [Finset.prod_div_distrib]

theorem canonicalEntryPDF_formula {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B)
    {z : Coord n→ℝ} (hz : z∈unitCube n) :
    canonicalEntryPDF α A B z=ENNReal.ofReal
      ((∏ i,(tCoord z i)^(oddShapeA α A i-1)*(1-tCoord z i)^(oddShapeA α B i-1))*
        (∏ i,(sCoord z i)^(offShape α i-1)*(1-sCoord z i)^(evenShapeB α A B i-1))/
        canonicalNormalizer n α A B) := by
  rw [canonicalEntryPDF,Fintype.prod_sum_type]
  change (∏ i,betaPDF (oddShapeA α A i) (oddShapeA α B i) (tCoord z i))*
    (∏ i,betaPDF (offShape α i) (evenShapeB α A B i) (sCoord z i))=_
  rw [beta_product_formula _ _ _ (oddShapeA_pos hα hA) (oddShapeA_pos hα hB) (fun i=>hz (Sum.inl i)),
    beta_product_formula _ _ _ (offShape_pos hα) (evenShapeB_pos hα hA hB) (fun i=>hz (Sum.inr i)),
    ← ENNReal.ofReal_mul (div_nonneg (Finset.prod_nonneg fun i _=>mul_nonneg
      (Real.rpow_nonneg (hz (Sum.inl i)).1.le _)
      (Real.rpow_nonneg (sub_nonneg.mpr (hz (Sum.inl i)).2.le) _))
      (Finset.prod_nonneg fun i _=>(beta_pos (oddShapeA_pos hα hA i) (oddShapeA_pos hα hB i)).le))]
  congr 1
  unfold canonicalNormalizer
  ring

def jacobiTilt {n : ℕ} (α A B : ℝ) (J : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : ℝ≥0∞ :=
  (intervalMatrix n).indicator (fun X=>ENNReal.ofReal
    (normalNormalizer n*offNormalizer n α/canonicalNormalizer n α A B*
      X.det^(A-1)*(1-X).det^(B-1)*Real.exp ((X^2).trace/2))) J

theorem measurable_jacobiTilt {n : ℕ} (α A B : ℝ) : Measurable (jacobiTilt (n:=n) α A B) := by
  unfold jacobiTilt
  apply Measurable.indicator _ (measurableSet_intervalMatrix n)
  fun_prop

theorem canonical_density_transform {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B)
    {z : Coord n→ℝ} (hz : z∈unitCube n) :
    canonicalEntryPDF α A B z=ENNReal.ofReal |(chartDerivative z).det| *
      (hermiteEntryPDF α (canonicalChart z)*jacobiTilt α A B (jacobiMap (canonicalChart z))) := by
  let o:=tCoord z
  let e:=sCoord z
  let t:=canonicalT o e
  let s:=canonicalS o e
  let u:=canonicalU o e
  let v:=canonicalV o e
  let d:=lagDiag t s
  let r:=lagOff t s
  let J:=betaHermiteMatrix n d r
  have ho (i : Fin (n+1)) : o i∈Set.Ioo 0 1:=hz (Sum.inl i)
  have he (i : Fin n) : e i∈Set.Ioo 0 1:=hz (Sum.inr i)
  have ht (i : Fin (n+1)) : 0<t i:=canonicalT_pos ho he i
  have hs (i : Fin n) : 0<s i:=canonicalS_pos ho he i
  have hu (i : Fin (n+1)) : 0<u i:=canonicalT_pos (fun j=>reflected_mem (ho j)) he i
  have hv (i : Fin n) : 0<v i:=canonicalS_pos (fun j=>reflected_mem (ho j)) he i
  have hr (i : Fin n) : 0<r i:=mul_pos (ht _) (hs _)
  have hdom:=canonicalChart_mem hz
  have hdet : J.det=∏ i,t i := by
    unfold J d r
    rw [← betaLaguerreB_gram (fun i=>(ht i).le) (fun i=>(hs i).le),betaLaguerreB_gram_det (fun i=>(ht i).le)]
  have hdet' : (1-J).det=∏ i,u i := by
    unfold J d r
    rw [complement_det,← canonical_reflectedDiag,← canonical_reflectedOff,
      ← betaLaguerreB_gram (fun i=>(hu i).le) (fun i=>(hv i).le),
      betaLaguerreB_gram_det (fun i=>(hu i).le)]
  have htr2 : (J^2).trace=hermiteEnergy d+2*∑ i,r i :=
    hermiteMatrix_trace_sq d r (fun i=>(hr i).le)
  have hjac : 0≤(chartDerivative z).det := by
    rw [canonicalChart_det hz]
    exact mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _=>(canonicalA_pos hz i).le)
      (Finset.prod_nonneg fun i _=>sub_nonneg.mpr (ho i.castSucc).2.le))
      (Finset.prod_nonneg fun i _=>(ht i.castSucc).le)
  rw [canonicalEntryPDF_formula hα hA hB hz,abs_of_nonneg hjac,canonicalChart_det hz,
    hermiteEntryPDF_formula hα hdom.2,jacobiTilt,Set.indicator_of_mem hdom.1]
  simp only [jacobiMap,canonicalChart_t,canonicalChart_s]
  change ENNReal.ofReal
    ((∏ i,(o i)^(oddShapeA α A i-1)*(1-o i)^(oddShapeA α B i-1))*
      (∏ i,(e i)^(offShape α i-1)*(1-e i)^(evenShapeB α A B i-1))/canonicalNormalizer n α A B)=
    ENNReal.ofReal ((∏ i, (1 - previousEven e i)) * (∏ i : Fin n, (1 - o i.castSucc))*
      (∏ i : Fin n,t i.castSucc))*
      (ENNReal.ofReal ((∏ i,(r i)^(offShape α i-1))*Real.exp (-hermiteEnergy d/2-∑ i,r i)/
        (normalNormalizer n*offNormalizer n α))*
       ENNReal.ofReal (normalNormalizer n*offNormalizer n α/canonicalNormalizer n α A B*
         J.det^(A-1)*(1-J).det^(B-1)*Real.exp ((J^2).trace/2)))
  have hprev (i : Fin (n+1)) : 0<1-previousEven e i:=canonicalA_pos hz i
  rw [hdet,hdet',htr2,← ENNReal.ofReal_mul
    (div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _=>Real.rpow_nonneg (hr i).le _) (Real.exp_pos _).le)
      (mul_nonneg (normalNormalizer_pos n).le (offNormalizer_pos hα).le)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
      (Finset.prod_nonneg fun i _=>(hprev i).le)
      (Finset.prod_nonneg fun i _=>sub_nonneg.mpr (ho i.castSucc).2.le))
      (Finset.prod_nonneg fun i _=>(ht i.castSucc).le))]
  congr 1
  have hpow:=canonical_density_powers α A B o e ho he
  change (∏ i,(1-previousEven e i))*(∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,t i.castSucc)*
      ((∏ i,t i)^(A-1))*((∏ i,u i)^(B-1))*(∏ i,r i^(offShape α i-1))=
      (∏ i,(o i)^(oddShapeA α A i-1)*(1-o i)^(oddShapeA α B i-1))*
        (∏ i,(e i)^(offShape α i-1)*(1-e i)^(evenShapeB α A B i-1)) at hpow
  rw [← hpow]
  have hexp : Real.exp (-hermiteEnergy d/2-∑ i,r i)*Real.exp ((hermiteEnergy d+2*∑ i,r i)/2)=1 := by
    rw [← Real.exp_add,show -hermiteEnergy d/2-∑ i,r i+(hermiteEnergy d+2*∑ i,r i)/2=0 by ring,Real.exp_zero]
  let P : ℝ := (∏ i,(1-previousEven e i))*(∏ i : Fin n,(1-o i.castSucc))*(∏ i : Fin n,t i.castSucc)*
      ((∏ i,t i)^(A-1))*((∏ i,u i)^(B-1))*(∏ i,r i^(offShape α i-1))
  change P/canonicalNormalizer n α A B=_
  calc
    _=P*(Real.exp (-hermiteEnergy d/2-∑ i,r i)*Real.exp ((hermiteEnergy d+2*∑ i,r i)/2))/
      canonicalNormalizer n α A B := by rw [hexp,mul_one]
    _=_ := by
      unfold P
      field_simp [(normalNormalizer_pos n).ne',(offNormalizer_pos hα).ne',(canonicalNormalizer_pos hα hA hB).ne']
      <;> ring

def betaJacobiMatrixLaw (α A B : ℝ) (n : ℕ) : Measure (Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :=
  Measure.map (jacobiMap∘canonicalChart) (canonicalEntryLaw n α A B)

theorem betaJacobiMatrixLaw_probability {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    IsProbabilityMeasure (betaJacobiMatrixLaw α A B n) := by
  haveI:=canonicalEntryLaw_probability (n:=n) hα hA hB
  exact (Measure.isProbabilityMeasure_map_iff ((continuous_jacobiMap n).comp (continuous_canonicalChart n)).measurable.aemeasurable).2 inferInstance

theorem canonicalEntryLaw_ae_cube {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    ∀ᵐ z ∂canonicalEntryLaw n α A B,z∈unitCube n := by
  rw [canonicalEntryLaw_density hα hA hB,ae_iff,show {z : Coord n→ℝ | z∉unitCube n}=(unitCube n)ᶜ by rfl,
    withDensity_apply _ (measurableSet_unitCube n).compl]
  rw [setLIntegral_congr_fun (g:=fun _=>0) (measurableSet_unitCube n).compl]
  · simp
  · intro z hz;exact canonicalEntryPDF_zero hz

/-- The actual canonical-moment matrix law is the native bidiagonal
Gram matrix on its positive input coordinates. -/
theorem betaJacobiMatrixLaw_gram {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    betaJacobiMatrixLaw α A B n=
      Measure.map (fun z : Coord n→ℝ=>
        betaLaguerreB n (canonicalT (tCoord z) (sCoord z)) (canonicalS (tCoord z) (sCoord z))*
          (betaLaguerreB n (canonicalT (tCoord z) (sCoord z)) (canonicalS (tCoord z) (sCoord z)))ᵀ)
        (canonicalEntryLaw n α A B) := by
  unfold betaJacobiMatrixLaw
  apply Measure.map_congr
  filter_upwards [canonicalEntryLaw_ae_cube hα hA hB] with z hz
  exact (betaLaguerreB_gram (fun i=>(canonicalT_pos (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i)) i).le)
    (fun i=>(canonicalS_pos (fun i=>hz (Sum.inl i)) (fun i=>hz (Sum.inr i)) i).le)).symm

theorem betaJacobiMatrixLaw_tilt {n : ℕ} {α A B : ℝ} (hα : 0<α) (hA : 0<A) (hB : 0<B) :
    betaJacobiMatrixLaw α A B n=(betaHermiteMatrixLaw α n).withDensity (jacobiTilt α A B) := by
  rw [betaJacobiMatrixLaw,← hermite_matrix_of_entries hα]
  apply Measure.ext_of_lintegral
  intro f hf
  have hF : Measurable (fun z : Coord n→ℝ=>hermiteEntryPDF α z*
      (jacobiTilt α A B (jacobiMap z)*f (jacobiMap z))) :=
    (measurable_hermiteEntryPDF n α).mul (((measurable_jacobiTilt α A B).comp (continuous_jacobiMap n).measurable).mul
      (hf.comp (continuous_jacobiMap n).measurable))
  rw [lintegral_map hf ((continuous_jacobiMap n).comp (continuous_canonicalChart n)).measurable,
    canonicalEntryLaw_density hα hA hB]
  change (∫⁻ z : Coord n→ℝ,f (jacobiMap (canonicalChart z)) ∂(volume.withDensity (canonicalEntryPDF α A B)))=_
  have h1 : Measurable (fun z : Coord n→ℝ=>f (jacobiMap (canonicalChart z))) :=
    hf.comp ((continuous_jacobiMap n).comp (continuous_canonicalChart n)).measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_canonicalEntryPDF n α A B) h1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_jacobiTilt α A B) hf]
  have h2 : Measurable (fun X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ=>jacobiTilt α A B X*f X) :=
    (measurable_jacobiTilt α A B).mul hf
  change _=∫⁻ X,(fun X=>jacobiTilt α A B X*f X) X ∂Measure.map jacobiMap (hermiteEntryLaw n α)
  rw [lintegral_map h2 (continuous_jacobiMap n).measurable,hermiteEntryLaw_density hα]
  have h3 : Measurable (fun z : Coord n→ℝ=>jacobiTilt α A B (jacobiMap z)*f (jacobiMap z)) :=
    h2.comp (continuous_jacobiMap n).measurable
  change _=∫⁻ z,(fun z=>jacobiTilt α A B (jacobiMap z)*f (jacobiMap z)) z ∂volume.withDensity (hermiteEntryPDF α)
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_hermiteEntryPDF n α) h3]
  change (∫⁻ z,canonicalEntryPDF α A B z*f (jacobiMap (canonicalChart z)))=
    ∫⁻ z,hermiteEntryPDF α z*(jacobiTilt α A B (jacobiMap z)*f (jacobiMap z))
  let F := fun z : Coord n→ℝ=>hermiteEntryPDF α z*(jacobiTilt α A B (jacobiMap z)*f (jacobiMap z))
  have hchange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume:Measure (Coord n→ℝ)) (measurableSet_unitCube n)
    (fun z _=>(hasFDerivAt_canonicalChart z).hasFDerivWithinAt) (canonicalChart_injOn n) F
  rw [canonicalChart_image] at hchange
  change _=∫⁻ z,F z
  have hR : (∫⁻ z,F z)=∫⁻ z in intervalJacobi n,F z := by
    rw [← lintegral_indicator (measurableSet_intervalJacobi n)]
    apply lintegral_congr
    intro z
    by_cases hz : z∈intervalJacobi n
    · simp [hz]
    · rw [Set.indicator_of_notMem hz]
      by_cases hp : jacobiMap z∈intervalMatrix n
      · obtain ⟨i,hi⟩ : ∃ i,¬0<sCoord z i := by simpa [intervalJacobi,hp,not_forall] using hz
        simp [F,hermiteEntryPDF_zero hi]
      · simp [F,jacobiTilt,hp]
  rw [hR,hchange,← lintegral_indicator (measurableSet_unitCube n)]
  apply lintegral_congr
  intro z
  by_cases hz : z∈unitCube n
  · rw [Set.indicator_of_mem hz,canonical_density_transform hα hA hB hz]
    simp only [F]
    ac_rfl
  · simp [hz,canonicalEntryPDF_zero hz]

end TruthMines.Core.Probability.GaussianSpectral.Jacobi
