/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarWordLimits

/-! # Exact expansion of a centered alternating word

The leading term is the original word. Every other term inserts at
least one unit in an actual block and has a scalar coefficient formed
only from separate marginal traces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

variable {S T : StarSubalgebra ℂ MatrixSequence}

abbrev ExpansionTerm (S T : StarSubalgebra ℂ MatrixSequence) := List (S×T) × List (S⊕T)

def blockMean (x : S⊕T) (n : ℕ) : ℂ :=
  Sum.elim (fun a : S => matrixMean (a.val n)) (fun b : T => matrixMean (b.val n)) x

def dropWeight (d : List (S⊕T)) (n : ℕ) : ℂ :=
  (d.map fun x => -blockMean x n).prod

def prependTerm (p : S×T) (d : List (S⊕T)) (r : ExpansionTerm S T) : ExpansionTerm S T :=
  (p::r.1,d++r.2)

def droppedChoices (p : S×T) : List ((S×T) × List (S⊕T)) :=
  [((1,p.2),[Sum.inl p.1]),((p.1,1),[Sum.inr p.2]),
    ((1,1),[Sum.inl p.1,Sum.inr p.2])]

def centeredTerms (w : List (S×T)) : List (ExpansionTerm S T) :=
  match w with
  | [] => [([],[])]
  | p::w => ((p,[])::droppedChoices p).flatMap (fun c =>
      (centeredTerms w).map (prependTerm c.1 c.2))

def properTerms (w : List (S×T)) : List (ExpansionTerm S T) :=
  match w with
  | [] => []
  | p::w => (properTerms w).map (prependTerm p []) ++
      (droppedChoices p).flatMap (fun c => (centeredTerms w).map (prependTerm c.1 c.2))

theorem centeredTerms_eq (w : List (S×T)) : centeredTerms w=(w,[])::properTerms w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change (centeredTerms w).map (prependTerm p []) ++ _ = _
    rw [ih]
    simp [properTerms,prependTerm,centeredTerms,ih,List.flatMap]

theorem centeredTerms_length (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈centeredTerms w) : r.1.length=w.length := by
  induction w generalizing r with
  | nil =>
    simp only [centeredTerms,List.mem_singleton] at hr
    rw [hr]
  | cons p w ih =>
    rw [centeredTerms,List.mem_flatMap] at hr
    obtain ⟨c,_,hc⟩ := hr
    obtain ⟨r',hr',he⟩ := List.mem_map.1 hc
    rw [← he,prependTerm,List.length_cons,List.length_cons,ih r' hr']

/-- An expansion word carries a unit in at least one of its pairs. -/
def ContainsUnitPair (w : List (S×T)) : Prop :=
  ∃ p∈w, p.1=1 ∨ p.2=1

theorem properTerms_containsUnit (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈properTerms w) : ContainsUnitPair r.1 := by
  induction w generalizing r with
  | nil => simp [properTerms] at hr
  | cons p w ih =>
    rw [properTerms,List.mem_append] at hr
    rcases hr with hr|hr
    · obtain ⟨r',hr',he⟩ := List.mem_map.1 hr
      obtain ⟨q,hq,hunit⟩ := ih r' hr'
      rw [← he,prependTerm]
      exact ⟨q,List.mem_cons_of_mem _ hq,hunit⟩
    · obtain ⟨c,hc,hr'⟩ := List.mem_flatMap.1 hr
      obtain ⟨r',_,he⟩ := List.mem_map.1 hr'
      rw [← he,prependTerm]
      refine ⟨c.1,List.mem_cons_self,?_⟩
      simp only [droppedChoices,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with h₁|h₂|h₃
      · rw [h₁]; exact Or.inl rfl
      · rw [h₂]; exact Or.inr rfl
      · rw [h₃]; exact Or.inl rfl

theorem properTerms_length (w : List (S×T)) (r : ExpansionTerm S T)
    (hr : r∈properTerms w) : r.1.length=w.length := by
  apply centeredTerms_length w r
  rw [centeredTerms_eq]
  exact List.mem_cons_of_mem _ hr

private theorem evaluateCenteredPair_expand (p : S×T) (n : ℕ) (g : UN (n+1)) :
    evaluateCenteredPair p n g =
      evaluatePair p n g+
      (-blockMean (Sum.inl p.1 : S⊕T) n) • evaluatePair (S:=S) (1,p.2) n g+
      (-blockMean (Sum.inr p.2 : S⊕T) n) • evaluatePair (T:=T) (p.1,1) n g+
      ((-blockMean (Sum.inl p.1 : S⊕T) n)*(-blockMean (Sum.inr p.2 : S⊕T) n)) •
        evaluatePair (S:=S) (T:=T) (1,1) n g := by
  have hS : (↑(1:S) : MatrixSequence) n = 1 := rfl
  have hT : (↑(1:T) : MatrixSequence) n = 1 := rfl
  unfold evaluateCenteredPair centerMatrix evaluatePair blockMean
  rw [hS,hT]
  simp only [Sum.elim_inl,Sum.elim_inr,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,neg_mul,mul_neg,neg_neg,neg_smul,one_mul,mul_one]
  rw [mul_comm (matrixMean (p.2.val n)) (matrixMean (p.1.val n))]
  abel

private def evaluateTerm (r : ExpansionTerm S T) (n : ℕ) (g : UN (n+1)) : RankMatrix n :=
  dropWeight r.2 n • pairWordMatrix r.1 n g

private theorem evaluateTerm_prepend (c : (S×T)×List (S⊕T)) (r : ExpansionTerm S T)
    (n : ℕ) (g : UN (n+1)) :
    evaluateTerm (prependTerm c.1 c.2 r) n g =
      (dropWeight c.2 n • evaluatePair c.1 n g)*evaluateTerm r n g := by
  unfold evaluateTerm dropWeight prependTerm pairWordMatrix
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm (List.map (fun x => -blockMean x n) r.2).prod]

private theorem evaluateTerm_map_prepend_sum (c : (S×T)×List (S⊕T))
    (ts : List (ExpansionTerm S T)) (n : ℕ) (g : UN (n+1)) :
    ((ts.map (prependTerm c.1 c.2)).map (fun r => evaluateTerm r n g)).sum =
      (dropWeight c.2 n • evaluatePair c.1 n g)*(ts.map (fun r => evaluateTerm r n g)).sum := by
  induction ts with
  | nil => simp
  | cons r ts ih =>
    simp only [List.map_cons,List.sum_cons,evaluateTerm_prepend c r n g,ih,mul_add]

private theorem centeredWordMatrix_expand (w : List (S×T)) (n : ℕ) (g : UN (n+1)) :
    (w.map (fun p => evaluateCenteredPair p n g)).prod =
      ((centeredTerms w).map (fun r => evaluateTerm r n g)).sum := by
  induction w with
  | nil => simp [centeredTerms,evaluateTerm,dropWeight,pairWordMatrix]
  | cons p w ih =>
    let c₀ : (S×T)×List (S⊕T) := (p,[])
    let c₁ : (S×T)×List (S⊕T) := ((1,p.2),[Sum.inl p.1])
    let c₂ : (S×T)×List (S⊕T) := ((p.1,1),[Sum.inr p.2])
    let c₃ : (S×T)×List (S⊕T) := ((1,1),[Sum.inl p.1,Sum.inr p.2])
    have he : centeredTerms (p::w) =
        (centeredTerms w).map (prependTerm c₀.1 c₀.2) ++
        ((centeredTerms w).map (prependTerm c₁.1 c₁.2) ++
        ((centeredTerms w).map (prependTerm c₂.1 c₂.2) ++
        (centeredTerms w).map (prependTerm c₃.1 c₃.2))) := by
      simp only [centeredTerms,droppedChoices,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    rw [List.map_cons,List.prod_cons,he]
    rw [ih,evaluateCenteredPair_expand]
    simp only [List.map_append,List.sum_append,evaluateTerm_map_prepend_sum c₀,
      evaluateTerm_map_prepend_sum c₁,evaluateTerm_map_prepend_sum c₂,
      evaluateTerm_map_prepend_sum c₃]
    dsimp [c₀,c₁,c₂,c₃]
    simp only [dropWeight,List.map_nil,List.prod_nil,one_smul,List.map_cons,List.prod_cons,mul_one,add_mul]
    abel


private theorem matrixMean_list_sum {n : ℕ} (l : List (RankMatrix n)) :
    matrixMean l.sum=(l.map matrixMean).sum := by
  induction l with
  | nil => simp [matrixMean]
  | cons x l ih => simp only [List.sum_cons,matrixMean_add,ih,List.map_cons]

/-- The centered product expansion at an actual matrix evaluation. -/
theorem centeredWordMoment_expand (w : List (S×T)) (n : ℕ) (g : UN (n+1)) :
    centeredWordMoment w n g=pairWordMoment w n g+
      ((properTerms w).map (fun r => dropWeight r.2 n*pairWordMoment r.1 n g)).sum := by
  unfold centeredWordMoment
  rw [centeredWordMatrix_expand,centeredTerms_eq,List.map_cons,List.sum_cons,matrixMean_add,
    matrixMean_list_sum,List.map_map]
  have he (r : ExpansionTerm S T) :
      matrixMean (evaluateTerm r n g)=dropWeight r.2 n*pairWordMoment r.1 n g := by
    unfold evaluateTerm pairWordMoment
    exact matrixMean_smul _ _
  simp_rw [Function.comp_def,he]
  simp [dropWeight]

theorem dropWeight_limit (hS : HasMarginalMoments S) (hT : HasMarginalMoments T)
    (d : List (S⊕T)) : ∃ l : ℂ, Tendsto (dropWeight d) atTop (𝓝 l) := by
  induction d with
  | nil =>
    exact ⟨1,tendsto_const_nhds⟩
  | cons x d ih =>
    obtain ⟨z,hz⟩ := ih
    have h : ∃ y, Tendsto (blockMean x) atTop (𝓝 y) := by
      cases x with
      | inl x => exact hS x
      | inr x => exact hT x
    obtain ⟨y,hy⟩ := h
    exact ⟨-y*z,hy.neg.mul hz⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
