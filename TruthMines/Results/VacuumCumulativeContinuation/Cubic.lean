module

public import TruthMines.Results.VacuumCumulativeContinuation.Bend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Cubic correction with two magnetic factors in the remainder -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation


def cycle (X Y Z : A3) : ℝ :=
  ∑ i, ∑ j, ∑ k, X i j * Y j k * Z k i

def cubic (X : Pair) :=
  cycle X.1 X.1 X.1 + 3 * cycle X.1 X.2 X.2

def changeCubic (X V : Pair) :=
  3*(cycle V.1 X.1 X.1 + cycle V.1 X.2 X.2 +
     cycle V.2 X.1 X.2 + cycle V.2 X.2 X.1)

theorem cycle_rotate (X Y Z : A3) : cycle X Y Z = cycle Y Z X := by
  unfold cycle
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem cycle_add (X Y U V : A3) :
    cycle (X+Y) U V = cycle X U V + cycle Y U V := by
  simp only [cycle,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem cubic_add (X Y Z : Pair) :
    changeCubic X (Y+Z) = changeCubic X Y + changeCubic X Z := by
  simp only [changeCubic,Prod.fst_add,Prod.snd_add,cycle_add]
  ring

private theorem marked_product (E : STF) (X Y : A3) :
    inn E.val (product X Y) = cycle E.val X Y := by
  have h (i j : J) : E.val i j = E.val j i := by
    fin_cases i <;> fin_cases j <;> rfl
  unfold inn
  rw [Finset.sum_comm]
  simp only [cycle, product, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]

private theorem marked_deviate (E : STF) (X : A3) :
    inn E.val (deviate X) = 3 * inn E.val X := by
  norm_num [deviate,inn,STF.val,Fin.sum_univ_three]
  ring

theorem corrected_drive (X : Pair) (E B : STF) :
    pairDot (blocks E B) (square X) =
    changeCubic X (blocks E B) - 6*cycle E.val X.2 X.2 := by
  have ha (A Y Z : A3) : inn A (Y+Z) = inn A Y + inn A Z := by
    simp only [inn,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have hs (A Y Z : A3) : inn A (Y-Z) = inn A Y - inn A Z := by
    simp only [inn,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  simp only [changeCubic,pairDot,blocks,square,marked_deviate,ha,hs,marked_product]
  ring

private theorem cycle_comm (A X Y Z : A3) :
    cycle (product A X - product X A) Y Z +
    cycle (product A Y - product Y A) Z X +
    cycle (product A Z - product Z A) X Y = 0 := by
  have hs (X Y U V : A3) : cycle (X-Y) U V = cycle X U V - cycle Y U V := by
    simp only [cycle,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have e (X Y Z : A3) : cycle (product X A) Y Z = cycle (product A Y) Z X := by
    have aux (A X Y Z : A3) :
        cycle (product A X) Y Z = cycle A (product X Y) Z := by
      simp only [cycle, product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    rw [aux X A Y Z,cycle_rotate X]
  rw [hs,hs,hs,e X Y Z,e Y Z X,e Z X Y]
  ring
private theorem spin_comm (v : Triple) (E : STF) :
    let A : A3 := ![![0,v 2,-v 1],![-v 2,0,v 0],![v 1,-v 0,0]]
    spin v E.val = product A E.val - product E.val A := by
  intro A
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spin,oneSide,product,Fin.sum_univ_three,STF.val,A] <;> ring

theorem cubic_rotation (E B : STF) (v : Triple) :
    changeCubic (blocks E B) (spin v E.val,spin v B.val) = 0 := by
  let A : A3 := ![![0,v 2,-v 1],![-v 2,0,v 0],![v 1,-v 0,0]]
  simp only [changeCubic,blocks,spin_comm]
  linarith only [cycle_comm A E.val E.val E.val,cycle_comm A E.val B.val B.val]

end TruthMines.Results.VacuumCumulativeContinuation
