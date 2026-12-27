module

public import TruthMines.Results.VacuumCumulativeContinuation.Cubic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Cancellation of spatial frame rotation, including the derivative index -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation


def rot (v : Triple) (X : Pair) : Pair := (spin v X.1,spin v X.2)
def tilt (u : Triple) (X : Pair) : Pair := (spin u X.2,-spin u X.1)

def mix (C : Axes) (X : Idx → Pair) (i : Idx) := ∑ b, C i b • X b

def flow (X : Pair) (i : Idx) := work X X i / 2

theorem split_act (v u : Triple) (X : Pair) : act v u X = rot v X + tilt u X := by
  simp [act,rot,tilt,sub_eq_add_neg]

theorem split_gen (v u : Triple) :
    generator v u = generator v 0 + generator 0 u := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [generator]

theorem work_add (X Y Z : Pair) (a : Idx) :
    work X (Y+Z) a = work X Y a + work X Z a := by
  induction a using Fin.cases
  · simp only [work,Fin.cases_zero,pairDot,inn,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  · rename_i a
    simp only [work,Fin.cases_succ,← neg_add,← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [column,cross,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    ring

theorem work_smul (X Y : Pair) (a : Idx) (c : ℝ) :
    work X (c • Y) a = c * work X Y a := by
  have h1 (i j : J) : (c • Y).1 i j = c * Y.1 i j := rfl
  have h2 (i j : J) : (c • Y).2 i j = c * Y.2 i j := rfl
  induction a using Fin.cases
  · simp only [work,Fin.cases_zero,pairDot,inn,h1,h2,mul_add,Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> ring
  · rename_i a
    simp only [work,Fin.cases_succ,mul_neg,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [column,cross,h1,h2]
    ring

theorem work_symm (X Y : Pair) (a : Idx) :
    work X Y a = work Y X a := by
  induction a using Fin.cases
  · simp only [work,Fin.cases_zero,pairDot,inn,mul_comm]
  · simp only [work,Fin.cases_succ,add_comm]

theorem work_mix (C : Axes) (X : Idx → Pair) (a i : Idx) :
    work (X i) (mix C X i) a = ∑ b, C i b * work (X i) (X b) a := by
  simp only [mix,Fin.sum_univ_four,work_add,work_smul]

theorem work_skew (v : Triple) (X : Idx → Pair) (a : Idx) :
    ∑ i, work (X i) (mix (generator v 0) X i) a = 0 := by
  let C := generator v 0
  have h (i j) : C i j = -C j i := by
    fin_cases i <;> fin_cases j <;> norm_num [C,generator]
  simp_rw [work_mix]
  let f (i j : Idx) := C i j * work (X i) (X j) a
  have e (i j) : f i j = -f j i := by
    unfold f
    rw [h i j,work_symm (X i),neg_mul]
  have he : ∑ i, ∑ j, f i j = -(∑ i, ∑ j, f i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => e j i
  change ∑ i, ∑ j, f i j = 0
  linarith only [he]

theorem work_rot (E B : STF) (v : Triple) (a : Idx) :
    let X := blocks E B
    work X (rot v X) a + ∑ b, generator v 0 b a * flow X b = 0 := by
  intro X
  rw [Fin.sum_univ_succ]
  induction a using Fin.cases
  · simp only [flow,work,Fin.cases_succ,Fin.cases_zero]
    norm_num [rot,X,blocks,spin,oneSide,STF.val,pairDot,inn,generator,Fin.sum_univ_three]
    ring
  · rename_i a
    simp only [flow,work,Fin.cases_succ,Fin.cases_zero]
    fin_cases a <;>
      norm_num [rot,X,blocks,spin,oneSide,STF.val,pairDot,inn,generator,
        column,cross,Fin.sum_univ_three] <;> ring

end TruthMines.Results.VacuumCumulativeContinuation
