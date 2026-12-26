/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.DixonAnderson
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Fin.Tuple

/-! # Selberg's integral for arbitrary positive real parameters

Integrate a genuine joint interlacing density in both orders using the
Dixon–Anderson theorem. The resulting rank recurrence yields the ordered
Gamma product; permutation chambers account for exactly n! copies of the
ordered region. At positive interaction parameter the density vanishes
on coordinate collisions, so the integral is the full classical unit
cube integral without any residual boundary restriction.

Reference: P. J. Forrester, *Log-Gases and Random Matrices* (Princeton
University Press, 2010), equations (4.1), (4.3), Proposition 4.2.2 and
equations (4.16)–(4.17). Our parameters a,b,g correspond to
lambda_1 + 1, lambda_2 + 1, lambda, respectively; all three are positive
real numbers. No new external result is claimed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Finset Matrix Polynomial Real
open scoped ENNReal NNReal
open TruthMines.Core.Probability.DirichletSimplex

namespace TruthMines.Core.Probability.GaussianSpectral

/-- The ordered open unit cube, with all coordinate collisions excluded. -/
def selbergOrderedCube (n : ℕ) : Set (Fin n→ℝ) :=
  {x | StrictMono x ∧ ∀ i,x i∈Set.Ioo (0:ℝ) 1}

theorem measurableSet_selbergOrderedCube (n : ℕ) : MeasurableSet (selbergOrderedCube n) := by
  classical
  unfold selbergOrderedCube
  change MeasurableSet ({x : Fin n→ℝ | StrictMono x} ∩ {x | ∀ i,x i∈Set.Ioo (0:ℝ) 1})
  apply MeasurableSet.inter
  · rw [show {x : Fin n→ℝ | StrictMono x}=
      ⋂ i : Fin n,⋂ j : Fin n,if i < j then {x | x i < x j} else Set.univ by
        ext x
        simp only [Set.mem_ofPred_eq,Set.mem_iInter]
        constructor
        · intro h i j
          by_cases hij : i < j
          · simp [hij,h hij]
          · simp [hij]
        · intro h i j hij
          simpa [hij] using h i j]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    split
    · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    · exact MeasurableSet.univ
  · rw [show {x : Fin n→ℝ | ∀ i,x i∈Set.Ioo (0:ℝ) 1}=
      ⋂ i : Fin n,(fun x=>x i)⁻¹' Set.Ioo (0:ℝ) 1 by ext x; simp]
    exact MeasurableSet.iInter fun i=>measurable_pi_apply i measurableSet_Ioo

private def selbergEndNodes {n : ℕ} (y : Fin n→ℝ) : Fin (n+2)→ℝ :=
  Fin.cons 0 (Fin.snoc y 1)

private def selbergEndShape (n : ℕ) (a b g : ℝ) : Fin (n+2)→ℝ :=
  Fin.cons a (Fin.snoc (fun _ : Fin n=>g) b)

private theorem strictMono_snoc_of {n : ℕ} {f : Fin n→ℝ} (hf : StrictMono f) {a : ℝ} (ha : ∀ i,f i<a) :
    StrictMono (Fin.snoc f a) := by
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_ge (Fin.le_last _) hij).elim
  · simpa using ha _
  · simpa using hf (Fin.castSucc_lt_castSucc_iff.mp hij)

private theorem selbergEndNodes_strictMono {n : ℕ} {y : Fin n→ℝ} (hy : y∈selbergOrderedCube n) :
    StrictMono (selbergEndNodes y) := by
  apply Fin.strictMono_cons.mpr
  refine ⟨?_,strictMono_snoc_of hy.1 (fun i=>(hy.2 i).2)⟩
  intro i
  induction i using Fin.lastCases
  · norm_num
  · simpa using (hy.2 _).1

private theorem selberg_interlace_domains {n : ℕ} (x : Fin (n+1)→ℝ) (y : Fin n→ℝ) :
    (x∈selbergOrderedCube (n+1) ∧ y∈dixonInterlacing x) ↔
      (y∈selbergOrderedCube n ∧ x∈dixonInterlacing (selbergEndNodes y)) := by
  constructor
  · rintro ⟨hx,hy⟩
    have hy' : y∈selbergOrderedCube n := by
      refine ⟨strictMono_interlacing hx.1 hy,?_⟩
      intro j
      exact ⟨(hx.2 j.castSucc).1.trans (hy j).1,(hy j).2.trans (hx.2 j.succ).2⟩
    refine ⟨hy',?_⟩
    intro i
    constructor
    · induction i using Fin.cases
      · simpa [selbergEndNodes] using (hx.2 0).1
      · rename_i j
        simpa [selbergEndNodes,← Fin.succ_castSucc] using (hy j).2
    · induction i using Fin.lastCases
      · simpa [selbergEndNodes] using (hx.2 (Fin.last n)).2
      · rename_i j
        simpa [selbergEndNodes] using (hy j).1
  · rintro ⟨hy,hx⟩
    have hx' : x∈selbergOrderedCube (n+1) := by
      refine ⟨strictMono_interlacing (selbergEndNodes_strictMono hy) hx,?_⟩
      intro i
      constructor
      · have hl := (hx i).1
        induction i using Fin.cases
        · simpa [selbergEndNodes] using hl
        · rename_i j
          exact (hy.2 j).1.trans (by simpa [selbergEndNodes,← Fin.succ_castSucc] using hl)
      · have hr := (hx i).2
        induction i using Fin.lastCases
        · simpa [selbergEndNodes] using hr
        · rename_i j
          exact (by simpa [selbergEndNodes] using hr : x j.castSucc<y j).trans (hy.2 j).2
    refine ⟨hx',?_⟩
    intro j
    exact ⟨by simpa [selbergEndNodes] using (hx j.castSucc).2,
      by simpa [selbergEndNodes,← Fin.succ_castSucc] using (hx j.succ).1⟩

private theorem dixonPairPower_const {n : ℕ} {x : Fin n→ℝ} (hx : StrictMono x) (g : ℝ) :
    dixonPairPower x (fun _=>g)=dixonVandermonde x^(2*g-1) := by
  rw [dixonVandermonde_pair_prod hx,← Real.finsetProd_rpow _ _
    (fun i _=>Finset.prod_nonneg fun j hj=>(sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))).le) _]
  unfold dixonPairPower
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.finsetProd_rpow _ _
    (fun j hj=>(sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))).le) _]
  simp_rw [show g+g-1=2*g-1 by ring]

private theorem dixonPairPower_snoc {n : ℕ} (x s : Fin n→ℝ) (a b : ℝ) :
    dixonPairPower (Fin.snoc x a) (Fin.snoc s b)=
      dixonPairPower x s*(∏ i,(a-x i)^(s i+b-1)) := by
  unfold dixonPairPower
  rw [Fin.prod_univ_castSucc]
  have hlast : Finset.Ioi (Fin.last n)=∅ := by
    ext j
    simp only [Finset.mem_Ioi,Finset.notMem_empty,iff_false]
    exact not_lt_of_ge (Fin.le_last j)
  rw [hlast,Finset.prod_empty,mul_one]
  have he (i : Fin n) :
      (∏ j∈Finset.Ioi i.castSucc,((Fin.snoc x a : Fin (n+1)→ℝ) j-(Fin.snoc x a : Fin (n+1)→ℝ) i.castSucc)^
        ((Fin.snoc s b : Fin (n+1)→ℝ) i.castSucc+(Fin.snoc s b : Fin (n+1)→ℝ) j-1))=
        (∏ j∈Finset.Ioi i,(x j-x i)^(s i+s j-1))*(a-x i)^(s i+b-1) := by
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
    rw [hset,Finset.prod_insert hnot,Finset.prod_map]
    simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSuccEmb_apply]
    rw [mul_comm]
  simp_rw [he,Finset.prod_mul_distrib]

private theorem dixonPairPower_cons {n : ℕ} (x s : Fin n→ℝ) (a b : ℝ) :
    dixonPairPower (Fin.cons a x) (Fin.cons b s)=
      (∏ j,(x j-a)^(b+s j-1))*dixonPairPower x s := by
  classical
  unfold dixonPairPower
  rw [Fin.prod_univ_succ]
  have hset : Finset.Ioi (0:Fin (n+1))=(Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by
    ext j
    induction j using Fin.cases <;> simp
  rw [hset,Finset.prod_map]
  simp only [Fin.cons_zero,Fin.cons_succ]
  have he (i : Fin n) :
      (∏ j∈Finset.Ioi i.succ,((Fin.cons a x : Fin (n+1)→ℝ) j-x i)^(s i+(Fin.cons b s : Fin (n+1)→ℝ) j-1))=
        ∏ j∈Finset.Ioi i,(x j-x i)^(s i+s j-1) := by
    rw [← Fin.map_succEmb_Ioi,Finset.prod_map]
    simp
  simp_rw [he]
  congr 1

/-- Product of the endpoint weights of the Jacobi log-gas. -/
def selbergBoundaryWeight {n : ℕ} (a b : ℝ) (x : Fin n→ℝ) : ℝ :=
  ∏ i,x i^(a-1)*(1-x i)^(b-1)

/-- The classical positive-interaction Selberg density on the native cube. -/
def selbergWeight {n : ℕ} (a b g : ℝ) (x : Fin n→ℝ) : ℝ :=
  selbergBoundaryWeight a b x*dixonVandermonde x^(2*g)

private theorem selbergWeight_nonneg {n : ℕ} (a b g : ℝ) (x : Fin n→ℝ) (hx : ∀ i,x i∈Set.Ioo (0:ℝ) 1) :
    0≤selbergWeight a b g x := by
  unfold selbergWeight selbergBoundaryWeight dixonVandermonde
  exact mul_nonneg (Finset.prod_nonneg fun i _=>mul_nonneg
    (Real.rpow_nonneg (hx i).1.le _) (Real.rpow_nonneg (sub_nonneg.mpr (hx i).2.le) _))
      (Real.rpow_nonneg (abs_nonneg _) _)

private theorem selbergEndPairPower {n : ℕ} {y : Fin n→ℝ} (hy : y∈selbergOrderedCube n) (a b g : ℝ) :
    dixonVandermonde y*dixonPairPower (selbergEndNodes y) (selbergEndShape n a b g)=
      selbergWeight (a+g) (b+g) g y := by
  unfold selbergEndNodes selbergEndShape
  rw [dixonPairPower_cons,dixonPairPower_snoc,dixonPairPower_const hy.1]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,sub_zero,Real.one_rpow,mul_one]
  unfold selbergWeight selbergBoundaryWeight
  rw [Finset.prod_mul_distrib]
  have hv := dixonVandermonde_pos hy.1
  have he : dixonVandermonde y*dixonVandermonde y^(2*g-1)=dixonVandermonde y^(2*g) := by
    calc
      _=dixonVandermonde y^(1:ℝ)*dixonVandermonde y^(2*g-1) := by rw [Real.rpow_one]
      _=_ := by rw [← Real.rpow_add hv]; congr 1; ring
  rw [show b+g=g+b by ring,← he]
  ring



private def selbergLeftFactor (n : ℕ) (g : ℝ) : ℝ :=
  (∏ _ : Fin (n+1),Real.Gamma g)/Real.Gamma (∑ _ : Fin (n+1),g)

private def selbergRightFactor (n : ℕ) (a b g : ℝ) : ℝ :=
  (∏ i,Real.Gamma (selbergEndShape n a b g i))/Real.Gamma (∑ i,selbergEndShape n a b g i)

private theorem selbergEndShape_pos (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    ∀ i,0<selbergEndShape n a b g i := by
  intro i
  induction i using Fin.cases
  · exact ha
  · rename_i i
    induction i using Fin.lastCases
    · simpa [selbergEndShape] using hb
    · simpa [selbergEndShape] using hg

private theorem selbergLeftFactor_eq (n : ℕ) (g : ℝ) :
    selbergLeftFactor n g=Real.Gamma g^(n+1)/Real.Gamma (((n:ℝ)+1)*g) := by
  simp [selbergLeftFactor]

private theorem selbergRightFactor_eq (n : ℕ) (a b g : ℝ) :
    selbergRightFactor n a b g=
      (Real.Gamma a*Real.Gamma b*Real.Gamma g^n)/Real.Gamma (a+b+(n:ℝ)*g) := by
  unfold selbergRightFactor
  rw [Fin.prod_univ_succ,Fin.sum_univ_succ,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [selbergEndShape,Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc,
    Finset.prod_const,Fintype.card_fin,Finset.card_univ,Finset.sum_const,nsmul_eq_mul]
  rw [show a+((n:ℝ)*g+b)=a+b+(n:ℝ)*g by ring]
  ring

private theorem selbergLeftFactor_pos (n : ℕ) (g : ℝ) (hg : 0<g) : 0<selbergLeftFactor n g := by
  rw [selbergLeftFactor_eq]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos hg) _) (Real.Gamma_pos_of_pos (by positivity))

private theorem selbergRightFactor_pos (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    0<selbergRightFactor n a b g := by
  rw [selbergRightFactor_eq]
  exact div_pos (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb))
    (pow_pos (Real.Gamma_pos_of_pos hg) _)) (Real.Gamma_pos_of_pos (by positivity))

private def selbergJointDomain (n : ℕ) : Set ((Fin (n+1)→ℝ)×(Fin n→ℝ)) :=
  {p | p.1∈selbergOrderedCube (n+1) ∧ p.2∈dixonInterlacing p.1}

private theorem measurableSet_selbergJointDomain (n : ℕ) : MeasurableSet (selbergJointDomain n) := by
  unfold selbergJointDomain dixonInterlacing
  change MeasurableSet ((Prod.fst ⁻¹' selbergOrderedCube (n+1)) ∩
    {p : (Fin (n+1)→ℝ)×(Fin n→ℝ) | ∀ i,p.1 i.castSucc<p.2 i ∧ p.2 i<p.1 i.succ})
  apply MeasurableSet.inter (measurable_fst (measurableSet_selbergOrderedCube _))
  rw [show {p : (Fin (n+1)→ℝ)×(Fin n→ℝ) | ∀ i,p.1 i.castSucc<p.2 i ∧ p.2 i<p.1 i.succ}=
      ⋂ i,{p | p.1 i.castSucc<p.2 i}∩{p | p.2 i<p.1 i.succ} by ext p; simp]
  exact MeasurableSet.iInter fun i=>
    (measurableSet_lt ((measurable_pi_apply i.castSucc).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i.succ).comp measurable_fst))

private def selbergJointWeight {n : ℕ} (a b g : ℝ) (p : (Fin (n+1)→ℝ)×(Fin n→ℝ)) : ℝ :=
  selbergBoundaryWeight a b p.1*dixonVandermonde p.1*dixonAndersonWeight p.1 (fun _=>g) p.2

private def selbergJointIntegrand {n : ℕ} (a b g : ℝ) : ((Fin (n+1)→ℝ)×(Fin n→ℝ))→ℝ≥0∞ :=
  (selbergJointDomain n).indicator (fun p=>ENNReal.ofReal (selbergJointWeight a b g p))

private theorem measurable_selbergJointIntegrand {n : ℕ} (a b g : ℝ) :
    Measurable (selbergJointIntegrand (n:=n) a b g) := by
  unfold selbergJointIntegrand
  apply Measurable.indicator _ (measurableSet_selbergJointDomain _)
  unfold selbergJointWeight selbergBoundaryWeight dixonAndersonWeight dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

private theorem measurable_selbergWeight {n : ℕ} (a b g : ℝ) :
    Measurable (selbergWeight (n:=n) a b g) := by
  unfold selbergWeight selbergBoundaryWeight dixonVandermonde
  simp_rw [Matrix.det_vandermonde]
  fun_prop

private theorem selbergJointWeight_reverse {n : ℕ} (a b g : ℝ) {x : Fin (n+1)→ℝ}
    (hx : x∈selbergOrderedCube (n+1)) (y : Fin n→ℝ) :
    selbergJointWeight a b g (x,y)=
      dixonVandermonde y*dixonAndersonWeight (selbergEndNodes y) (selbergEndShape n a b g) x := by
  unfold selbergJointWeight dixonAndersonWeight selbergBoundaryWeight selbergEndNodes selbergEndShape
  have he (i : Fin (n+1)) :
      (∏ j : Fin (n+2),|(Fin.cons (0:ℝ) (Fin.snoc y 1) : Fin (n+2)→ℝ) j-x i| ^((Fin.cons a (Fin.snoc (fun _ : Fin n=>g) b) : Fin (n+2)→ℝ) j-1))=
        (x i^(a-1)*(1-x i)^(b-1))*(∏ j : Fin n,|x i-y j| ^(g-1)) := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last,zero_sub,
      abs_neg,abs_of_pos (hx.2 i).1,abs_of_pos (sub_pos.mpr (hx.2 i).2)]
    have hp : (∏ j : Fin n,|y j-x i| ^(g-1))=∏ j : Fin n,|x i-y j| ^(g-1) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [abs_sub_comm]
    rw [hp]
    ring
  conv_rhs => rw [Finset.prod_comm]
  simp_rw [he,Finset.prod_mul_distrib]
  ring

private theorem selbergJoint_innerLeft (n : ℕ) (a b g : ℝ) (hg : 0<g) (x : Fin (n+1)→ℝ) :
    (∫⁻ y : Fin n→ℝ,selbergJointIntegrand a b g (x,y))=
      (selbergOrderedCube (n+1)).indicator (fun x=>ENNReal.ofReal (selbergLeftFactor n g)*
        ENNReal.ofReal (selbergWeight a b g x)) x := by
  classical
  by_cases hx : x∈selbergOrderedCube (n+1)
  · let A := selbergBoundaryWeight a b x*dixonVandermonde x
    have hA : 0<A := mul_pos (Finset.prod_pos fun i _=>mul_pos
      (Real.rpow_pos_of_pos (hx.2 i).1 _) (Real.rpow_pos_of_pos (sub_pos.mpr (hx.2 i).2) _))
      (dixonVandermonde_pos hx.1)
    have he (y : Fin n→ℝ) : selbergJointIntegrand a b g (x,y)=
        (dixonInterlacing x).indicator (fun y=>ENNReal.ofReal (A*dixonAndersonWeight x (fun _=>g) y)) y := by
      by_cases hy : y∈dixonInterlacing x <;> simp [selbergJointIntegrand,selbergJointDomain,hx,hy,selbergJointWeight,A]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_dixonInterlacing _),Set.indicator_of_mem hx]
    simp_rw [ENNReal.ofReal_mul hA.le]
    have hm : Measurable (fun y : Fin n→ℝ=>ENNReal.ofReal (dixonAndersonWeight x (fun _=>g) y)) :=
      ENNReal.measurable_ofReal.comp (measurable_dixonAndersonWeight _ _)
    rw [lintegral_const_mul'' _ hm.aemeasurable,dixonAnderson_lintegral hx.1 (fun _=>g) (fun _=>hg),
      dixonPairPower_const hx.1]
    change ENNReal.ofReal A*ENNReal.ofReal (dixonVandermonde x^(2*g-1)*selbergLeftFactor n g)=_
    rw [← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_mul (selbergLeftFactor_pos n g hg).le]
    congr 1
    have hv := dixonVandermonde_pos hx.1
    have he' : dixonVandermonde x*dixonVandermonde x^(2*g-1)=dixonVandermonde x^(2*g) := by
      calc
        _=dixonVandermonde x^(1:ℝ)*dixonVandermonde x^(2*g-1) := by rw [Real.rpow_one]
        _=_ := by rw [← Real.rpow_add hv]; congr 1; ring
    unfold A selbergWeight
    rw [← he']
    ring
  · have he (y : Fin n→ℝ) : selbergJointIntegrand a b g (x,y)=0 := by
      simp [selbergJointIntegrand,selbergJointDomain,hx]
    simp_rw [he,lintegral_zero,Set.indicator_of_notMem hx]

private theorem selbergJoint_innerRight (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g)
    (y : Fin n→ℝ) :
    (∫⁻ x : Fin (n+1)→ℝ,selbergJointIntegrand a b g (x,y))=
      (selbergOrderedCube n).indicator (fun y=>ENNReal.ofReal (selbergRightFactor n a b g)*
        ENNReal.ofReal (selbergWeight (a+g) (b+g) g y)) y := by
  classical
  by_cases hy : y∈selbergOrderedCube n
  · have he (x : Fin (n+1)→ℝ) : selbergJointIntegrand a b g (x,y)=
        (dixonInterlacing (selbergEndNodes y)).indicator
          (fun x=>ENNReal.ofReal (dixonVandermonde y*dixonAndersonWeight
            (selbergEndNodes y) (selbergEndShape n a b g) x)) x := by
      by_cases hx : x∈dixonInterlacing (selbergEndNodes y)
      · have h := (selberg_interlace_domains x y).mpr ⟨hy,hx⟩
        simp [selbergJointIntegrand,selbergJointDomain,h.1,h.2,hx,selbergJointWeight_reverse a b g h.1]
      · have h : ¬(x∈selbergOrderedCube (n+1)∧ y∈dixonInterlacing x) :=
          fun h=>hx ((selberg_interlace_domains x y).mp h).2
        simp [selbergJointIntegrand,selbergJointDomain,h,hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_dixonInterlacing _),Set.indicator_of_mem hy]
    have hv := dixonVandermonde_pos hy.1
    simp_rw [ENNReal.ofReal_mul hv.le]
    have hm : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (dixonAndersonWeight
        (selbergEndNodes y) (selbergEndShape n a b g) x)) :=
      ENNReal.measurable_ofReal.comp (measurable_dixonAndersonWeight _ _)
    rw [lintegral_const_mul'' _ hm.aemeasurable,dixonAnderson_lintegral
      (selbergEndNodes_strictMono hy) _ (selbergEndShape_pos n a b g ha hb hg)]
    change ENNReal.ofReal (dixonVandermonde y)*ENNReal.ofReal
      (dixonPairPower (selbergEndNodes y) (selbergEndShape n a b g)*selbergRightFactor n a b g)=_
    rw [← ENNReal.ofReal_mul hv.le,← ENNReal.ofReal_mul (selbergRightFactor_pos n a b g ha hb hg).le]
    congr 1
    rw [← selbergEndPairPower hy a b g]
    ring
  · have he (x : Fin (n+1)→ℝ) : selbergJointIntegrand a b g (x,y)=0 := by
      have h : ¬(x∈selbergOrderedCube (n+1)∧ y∈dixonInterlacing x) :=
        fun h=>hy ((selberg_interlace_domains x y).mp h).1
      simp [selbergJointIntegrand,selbergJointDomain,h]
    simp_rw [he,lintegral_zero,Set.indicator_of_notMem hy]

/-- Selberg's complete positive-real-parameter rank recurrence on the ordered
cube, obtained by integrating the same joint density in both directions. -/
theorem selbergOrdered_recurrence (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    (∫⁻ x in selbergOrderedCube (n+1),ENNReal.ofReal (selbergWeight a b g x))=
      ENNReal.ofReal (Real.Gamma a*Real.Gamma b*Real.Gamma (((n:ℝ)+1)*g)/
        (Real.Gamma g*Real.Gamma (a+b+(n:ℝ)*g)))*
      (∫⁻ y in selbergOrderedCube n,ENNReal.ofReal (selbergWeight (a+g) (b+g) g y)) := by
  let L := selbergLeftFactor n g
  let R := selbergRightFactor n a b g
  have hL := selbergLeftFactor_pos n g hg
  have hR := selbergRightFactor_pos n a b g ha hb hg
  have hswap := lintegral_lintegral_swap
    (μ:=(volume : Measure (Fin (n+1)→ℝ))) (ν:=(volume : Measure (Fin n→ℝ)))
    (f:=fun x y=>selbergJointIntegrand a b g (x,y))
    (measurable_selbergJointIntegrand (n:=n) a b g).aemeasurable
  simp_rw [selbergJoint_innerLeft n a b g hg,selbergJoint_innerRight n a b g ha hb hg] at hswap
  have hm₁ : Measurable (fun x : Fin (n+1)→ℝ=>ENNReal.ofReal (selbergWeight a b g x)) :=
    ENNReal.measurable_ofReal.comp (measurable_selbergWeight _ _ _)
  have hm₂ : Measurable (fun y : Fin n→ℝ=>ENNReal.ofReal (selbergWeight (a+g) (b+g) g y)) :=
    ENNReal.measurable_ofReal.comp (measurable_selbergWeight _ _ _)
  rw [lintegral_indicator (measurableSet_selbergOrderedCube (n+1)),
    lintegral_indicator (measurableSet_selbergOrderedCube n),
    lintegral_const_mul'' _ hm₁.aemeasurable,lintegral_const_mul'' _ hm₂.aemeasurable] at hswap
  have he : ENNReal.ofReal L⁻¹*ENNReal.ofReal L=1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),inv_mul_cancel₀ hL.ne',ENNReal.ofReal_one]
  have hratio : L⁻¹*R=Real.Gamma a*Real.Gamma b*Real.Gamma (((n:ℝ)+1)*g)/
      (Real.Gamma g*Real.Gamma (a+b+(n:ℝ)*g)) := by
    unfold L R
    rw [selbergLeftFactor_eq,selbergRightFactor_eq,pow_succ]
    field_simp [(Real.Gamma_pos_of_pos hg).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0<((n:ℝ)+1)*g)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0<a+b+(n:ℝ)*g)).ne']
  calc
    _=ENNReal.ofReal L⁻¹*(ENNReal.ofReal L*
      (∫⁻ x in selbergOrderedCube (n+1),ENNReal.ofReal (selbergWeight a b g x))) := by rw [← mul_assoc,he,one_mul]
    _=ENNReal.ofReal L⁻¹*(ENNReal.ofReal R*
      (∫⁻ y in selbergOrderedCube n,ENNReal.ofReal (selbergWeight (a+g) (b+g) g y))) := by rw [hswap]
    _=_ := by rw [← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),hratio]



/-- Exact ordered Selberg normalizer, expressed by its rank recursion. -/
def selbergOrderedNormalizer : ℕ→ℝ→ℝ→ℝ→ℝ
  | 0,_,_,_=>1
  | n+1,a,b,g=>Real.Gamma a*Real.Gamma b*Real.Gamma (((n:ℝ)+1)*g)/
      (Real.Gamma g*Real.Gamma (a+b+(n:ℝ)*g))*
        selbergOrderedNormalizer n (a+g) (b+g) g

theorem selbergOrderedNormalizer_pos (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    0<selbergOrderedNormalizer n a b g := by
  induction n generalizing a b with
  | zero => simp [selbergOrderedNormalizer]
  | succ n ih =>
    rw [selbergOrderedNormalizer]
    exact mul_pos (div_pos
      (mul_pos (mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)) (Real.Gamma_pos_of_pos (by positivity)))
      (mul_pos (Real.Gamma_pos_of_pos hg) (Real.Gamma_pos_of_pos (by positivity))))
        (ih (a+g) (b+g) (add_pos ha hg) (add_pos hb hg))

theorem selbergOrdered_lintegral (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    (∫⁻ x in selbergOrderedCube n,ENNReal.ofReal (selbergWeight a b g x))=
      ENNReal.ofReal (selbergOrderedNormalizer n a b g) := by
  induction n generalizing a b with
  | zero =>
    have hU : selbergOrderedCube 0=Set.univ := by
      ext x
      simp [selbergOrderedCube,StrictMono]
    have hW (x : Fin 0→ℝ) : selbergWeight a b g x=1 := by
      simp [selbergWeight,selbergBoundaryWeight,dixonVandermonde]
    rw [hU,setLIntegral_univ]
    simp_rw [hW,ENNReal.ofReal_one,lintegral_const,one_mul,volume_pi,Measure.pi_univ]
    simp [selbergOrderedNormalizer]
  | succ n ih =>
    rw [selbergOrdered_recurrence n a b g ha hb hg,
      ih (a+g) (b+g) (add_pos ha hg) (add_pos hb hg),selbergOrderedNormalizer]
    exact (ENNReal.ofReal_mul (by positivity)).symm

theorem selbergOrderedNormalizer_eq_product (n : ℕ) (a b g : ℝ) :
    selbergOrderedNormalizer n a b g=
      ∏ j : Fin n,Real.Gamma (a+(j.val:ℝ)*g)*Real.Gamma (b+(j.val:ℝ)*g)*
        Real.Gamma (((n:ℝ)-(j.val:ℝ))*g)/
        (Real.Gamma g*Real.Gamma (a+b+((n:ℝ)+(j.val:ℝ)-1)*g)) := by
  induction n generalizing a b with
  | zero => simp [selbergOrderedNormalizer]
  | succ n ih =>
    rw [selbergOrderedNormalizer,Fin.prod_univ_succ,ih]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero,sub_zero,Nat.cast_succ,add_sub_cancel_right]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.val_succ,Nat.cast_succ]
    rw [show a+g+(i.val:ℝ)*g=a+((i.val:ℝ)+1)*g by ring,
      show b+g+(i.val:ℝ)*g=b+((i.val:ℝ)+1)*g by ring,
      show (n:ℝ)-(i.val:ℝ)=(n:ℝ)+1-((i.val:ℝ)+1) by ring,
      show a+g+(b+g)+((n:ℝ)+(i.val:ℝ)-1)*g=a+b+((n:ℝ)+1+((i.val:ℝ)+1)-1)*g by ring]

/-- The full open unit cube of the classical Selberg integral. -/
def selbergCube (n : ℕ) : Set (Fin n→ℝ) :=
  {x | ∀ i,x i∈Set.Ioo (0:ℝ) 1}

theorem measurableSet_selbergCube (n : ℕ) : MeasurableSet (selbergCube n) := by
  unfold selbergCube
  rw [show {x : Fin n→ℝ | ∀ i,x i∈Set.Ioo (0:ℝ) 1}=
    ⋂ i : Fin n,(fun x=>x i)⁻¹' Set.Ioo (0:ℝ) 1 by ext x; simp]
  exact MeasurableSet.iInter fun i=>measurable_pi_apply i measurableSet_Ioo

private def selbergPermutationChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (Fin n→ℝ) :=
  (fun x=>x∘σ)⁻¹' selbergOrderedCube n

private theorem measurable_permCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (fun x : Fin n→ℝ=>x∘σ) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_apply _

private theorem preserving_permCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n→ℝ=>x∘σ) volume volume := by
  have he : (fun x : Fin n→ℝ=>x∘σ)=
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n=>ℝ) σ.symm) := by
    funext x i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n=>ℝ) σ.symm x (σ i)).symm
  rw [he]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin n=>ℝ) σ.symm

private theorem measurableSet_selbergPermutationChamber {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (selbergPermutationChamber σ) :=
  measurable_permCoord σ (measurableSet_selbergOrderedCube n)

private theorem selbergPermutationChamber_subset {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Fin n→ℝ}
    (h : x∈selbergPermutationChamber σ) : x∈selbergCube n := by
  intro i
  have he := h.2 (σ.symm i)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he

private theorem selbergWeight_perm {n : ℕ} (a b g : ℝ) (x : Fin n→ℝ) (σ : Equiv.Perm (Fin n)) :
    selbergWeight a b g (x∘σ)=selbergWeight a b g x := by
  classical
  unfold selbergWeight selbergBoundaryWeight dixonVandermonde
  have hb : (∏ i,(x∘σ) i^(a-1)*(1-(x∘σ) i)^(b-1))=
      ∏ i,x i^(a-1)*(1-x i)^(b-1) := by
    simpa only [Function.comp_apply] using
      (Equiv.prod_comp (σ : Fin n≃Fin n) (fun i : Fin n=>x i^(a-1)*(1-x i)^(b-1)))
  have hv : Matrix.vandermonde (x∘σ)=
      (Matrix.vandermonde x).submatrix σ (Equiv.refl _) := by ext i j; rfl
  rw [hb,hv,Matrix.abs_det_submatrix_equiv_equiv]

private theorem exists_strictMono_perm {n : ℕ} (x : Fin n→ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n),StrictMono (x∘σ) := by
  classical
  let A := (Finset.univ : Finset (Fin n)).image x
  have hA : A.card=n := by
    rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]
  let e : Fin n≃A := Equiv.ofBijective (fun i=>⟨x i,by simp [A]⟩) (by
    constructor
    · intro i j h
      exact hx (congrArg Subtype.val h)
    · intro z
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp z.property
      exact ⟨i,Subtype.ext hi⟩)
  let ord := A.orderIsoOfFin hA
  let σ : Equiv.Perm (Fin n) := ord.toEquiv.trans e.symm
  refine ⟨σ,?_⟩
  have he (i : Fin n) : x (σ i)=(ord i).val := congrArg Subtype.val (e.apply_symm_apply (ord i))
  intro i j hij
  change x (σ i)<x (σ j)
  rw [he,he]
  exact ord.strictMono hij

private theorem strictMono_perm_unique {n : ℕ} (x : Fin n→ℝ) (σ τ : Equiv.Perm (Fin n))
    (hs : StrictMono (x∘σ)) (ht : StrictMono (x∘τ)) : σ=τ := by
  let ρ := σ.trans τ.symm
  have hρ : StrictMono (ρ : Fin n→Fin n) := by
    intro i j hij
    apply ht.lt_iff_lt.mp
    simpa [ρ,Function.comp_apply] using hs hij
  have he := hρ.eq_id
  apply Equiv.ext
  intro i
  have hii := congrFun he i
  change τ.symm (σ i)=i at hii
  have := congrArg τ hii
  simpa using this

private theorem selbergWeight_noninjective {n : ℕ} (a b g : ℝ) (hg : 0<g) (x : Fin n→ℝ)
    (hx : ¬Function.Injective x) : selbergWeight a b g x=0 := by
  have hd : (Matrix.vandermonde x).det=0 := not_ne_iff.mp (fun h=>hx (Matrix.det_vandermonde_ne_zero_iff.mp h))
  simp [selbergWeight,dixonVandermonde,hd,Real.zero_rpow (by positivity : 2*g≠0)]

private theorem selberg_integrand_partition {n : ℕ} (a b g : ℝ) (hg : 0<g) (x : Fin n→ℝ) :
    (selbergCube n).indicator (fun x=>ENNReal.ofReal (selbergWeight a b g x)) x=
      ∑ σ : Equiv.Perm (Fin n),
        (selbergPermutationChamber σ).indicator (fun x=>ENNReal.ofReal (selbergWeight a b g x)) x := by
  classical
  by_cases hc : x∈selbergCube n
  · rw [Set.indicator_of_mem hc]
    by_cases hi : Function.Injective x
    · obtain ⟨σ,hs⟩:=exists_strictMono_perm x hi
      have hσ : x∈selbergPermutationChamber σ := ⟨hs,fun i=>hc (σ i)⟩
      rw [Finset.sum_eq_single σ,Set.indicator_of_mem hσ]
      · intro τ _ hne
        have ht : x∉selbergPermutationChamber τ := fun h=>hne (strictMono_perm_unique x τ σ h.1 hσ.1)
        rw [Set.indicator_of_notMem ht]
      · simp
    · have hw := selbergWeight_noninjective a b g hg x hi
      simp [Set.indicator_apply,hw]
  · have he (σ : Equiv.Perm (Fin n)) : x∉selbergPermutationChamber σ :=
      fun h=>hc (selbergPermutationChamber_subset σ h)
    simp [Set.indicator_of_notMem hc,he]

theorem selbergCube_lintegral_factorial (n : ℕ) (a b g : ℝ) (hg : 0<g) :
    (∫⁻ x in selbergCube n,ENNReal.ofReal (selbergWeight a b g x))=
      (n.factorial:ℝ≥0∞)*(∫⁻ x in selbergOrderedCube n,ENNReal.ofReal (selbergWeight a b g x)) := by
  classical
  have hm : Measurable (fun x : Fin n→ℝ=>ENNReal.ofReal (selbergWeight a b g x)) :=
    ENNReal.measurable_ofReal.comp (measurable_selbergWeight a b g)
  rw [← lintegral_indicator (measurableSet_selbergCube n)]
  simp_rw [selberg_integrand_partition a b g hg]
  rw [lintegral_finsetSum _ (fun σ _=>hm.indicator (measurableSet_selbergPermutationChamber σ))]
  simp_rw [lintegral_indicator (measurableSet_selbergPermutationChamber _)]
  have he (σ : Equiv.Perm (Fin n)) :
      (∫⁻ x in selbergPermutationChamber σ,ENNReal.ofReal (selbergWeight a b g x))=
        ∫⁻ x in selbergOrderedCube n,ENNReal.ofReal (selbergWeight a b g x) := by
    have h := setLIntegral_map (μ:=(volume : Measure (Fin n→ℝ))) (s:=selbergOrderedCube n)
      (measurableSet_selbergOrderedCube _) hm (measurable_permCoord σ)
    rw [(preserving_permCoord σ).map_eq] at h
    simp_rw [selbergWeight_perm] at h
    exact h.symm
  simp_rw [he]
  simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_perm]



/-- The original Selberg Gamma product for the density on the full cube,
with arbitrary positive real interaction parameter. -/
def selbergGammaProduct (n : ℕ) (a b g : ℝ) : ℝ :=
  ∏ j : Fin n,Real.Gamma (a+(j.val:ℝ)*g)*Real.Gamma (b+(j.val:ℝ)*g)*
    Real.Gamma (1+((j.val:ℝ)+1)*g)/
    (Real.Gamma (a+b+((n:ℝ)+(j.val:ℝ)-1)*g)*Real.Gamma (1+g))

private theorem factorial_eq_fin_real_prod (n : ℕ) :
    (∏ j : Fin n,((j.val:ℝ)+1))=(n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring

theorem selbergGammaProduct_factorial_ordered (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    selbergGammaProduct n a b g=(n.factorial:ℝ)*selbergOrderedNormalizer n a b g := by
  let P (j : Fin n) :=
    Real.Gamma (a+(j.val:ℝ)*g)*Real.Gamma (b+(j.val:ℝ)*g)/
      (Real.Gamma g*Real.Gamma (a+b+((n:ℝ)+(j.val:ℝ)-1)*g))
  let Q (j : Fin n) := Real.Gamma (((j.val:ℝ)+1)*g)
  let R (j : Fin n) := Real.Gamma (((n:ℝ)-(j.val:ℝ))*g)
  have hR : (∏ j,R j)=∏ j,Q j := by
    calc
      _=∏ j,R (Fin.rev j) := (Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin n)) R).symm
      _=_ := by
        apply Finset.prod_congr rfl
        intro j _
        have hj : j.val<n := j.isLt
        have he : (n:ℝ)-((Fin.rev j).val:ℝ)=(j.val:ℝ)+1 := by
          have hn : (Fin.rev j).val+j.val+1=n := by rw [Fin.val_rev]; omega
          have hnr : ((Fin.rev j).val:ℝ)+(j.val:ℝ)+1=(n:ℝ) := by exact_mod_cast hn
          linarith
        simp [Q,R]
  have hOrdered (j : Fin n) :
      Real.Gamma (a+(j.val:ℝ)*g)*Real.Gamma (b+(j.val:ℝ)*g)*
        Real.Gamma (((n:ℝ)-(j.val:ℝ))*g)/
        (Real.Gamma g*Real.Gamma (a+b+((n:ℝ)+(j.val:ℝ)-1)*g))=P j*R j := by
    unfold P R
    ring
  have hFull (j : Fin n) :
      Real.Gamma (a+(j.val:ℝ)*g)*Real.Gamma (b+(j.val:ℝ)*g)*
        Real.Gamma (1+((j.val:ℝ)+1)*g)/
        (Real.Gamma (a+b+((n:ℝ)+(j.val:ℝ)-1)*g)*Real.Gamma (1+g))=
        ((j.val:ℝ)+1)*P j*Q j := by
    unfold P Q
    have hN : (1:ℝ)≤n := by
      have hn : 1≤n := by have h := j.isLt; omega
      exact_mod_cast hn
    have harg : 0<a+b+((n:ℝ)+(j.val:ℝ)-1)*g := by
      have hnon : 0≤(n:ℝ)+(j.val:ℝ)-1 := by linarith [Nat.cast_nonneg (α:=ℝ) j.val]
      positivity
    rw [show 1+((j.val:ℝ)+1)*g=((j.val:ℝ)+1)*g+1 by ring,
      Real.Gamma_add_one (by positivity : ((j.val:ℝ)+1)*g≠0),
      show 1+g=g+1 by ring,Real.Gamma_add_one hg.ne']
    field_simp [(Real.Gamma_pos_of_pos hg).ne',(Real.Gamma_pos_of_pos harg).ne',hg.ne']
  rw [selbergOrderedNormalizer_eq_product]
  unfold selbergGammaProduct
  simp_rw [hFull,hOrdered,Finset.prod_mul_distrib,factorial_eq_fin_real_prod,hR]
  ring

/-- Faithfulness to the usual pair-distance form of the Selberg integrand. -/
theorem selbergWeight_eq_classical {n : ℕ} (a b g : ℝ) (x : Fin n→ℝ) :
    selbergWeight a b g x=
      (∏ i,x i^(a-1)*(1-x i)^(b-1))*∏ i : Fin n,∏ j∈Finset.Ioi i,|x j-x i|^(2*g) := by
  unfold selbergWeight selbergBoundaryWeight dixonVandermonde
  rw [Matrix.det_vandermonde,Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [← Real.finsetProd_rpow _ _ (fun _ _=>Finset.prod_nonneg fun _ _=>abs_nonneg _) _]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.finsetProd_rpow _ _ (fun _ _=>abs_nonneg _) _]

/-- Selberg's full classical integral for every rank and every positive
real endpoint and interaction parameter. The integral is on the full cube
of native independent real coordinates with Lebesgue product measure. -/
theorem selberg_lintegral (n : ℕ) (a b g : ℝ) (ha : 0<a) (hb : 0<b) (hg : 0<g) :
    (∫⁻ x in selbergCube n,ENNReal.ofReal (selbergWeight a b g x))=
      ENNReal.ofReal (selbergGammaProduct n a b g) := by
  rw [selbergCube_lintegral_factorial n a b g hg,selbergOrdered_lintegral n a b g ha hb hg,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← selbergGammaProduct_factorial_ordered n a b g ha hb hg]


end TruthMines.Core.Probability.GaussianSpectral
