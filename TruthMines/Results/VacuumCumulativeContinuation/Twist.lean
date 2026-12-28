module

public import TruthMines.Results.VacuumCumulativeContinuation.Bend
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The cofactor cancellation for a trace-free three by three matrix -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.Results.VacuumCumulativeContinuation.Polar

def twist (M : A3) (a : J) : A3 := fun i j => turn a M i j + turn a M j i

def exchange (X : Pair) : Pair := (-X.2,X.1)

def twisted (X : Pair) (a : J) : Pair := (twist X.1 a, twist X.2 a)

def squared (X : Pair) : Pair :=
  (product X.1 X.1 - product X.2 X.2, product X.1 X.2 + product X.2 X.1)

private theorem spin_square (E : STF) (a : J) :
    spin (column E.val a) E.val = - twist (product E.val E.val) a := by
  funext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [column,spin,oneSide,twist,turn,product,STF.val,Fin.sum_univ_three] <;> ring

private theorem spin_product (E B : STF) (a : J) :
    spin (column E.val a) B.val + spin (column B.val a) E.val =
      - twist (product E.val B.val + product B.val E.val) a := by
  funext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [column,spin,oneSide,twist,turn,product,STF.val,Fin.sum_univ_three] <;> ring

private theorem twist_sub (X Y : A3) (a : J) :
    twist (X-Y) a = twist X a - twist Y a := by
  funext i j
  simp only [twist,turn,Pi.sub_apply]
  split_ifs <;> ring

private theorem spin_neg (v : Triple) (A : A3) :
    spin (-v) A = -spin v A := by
  funext i j
  simp only [spin,oneSide,Pi.neg_apply]
  ring

theorem comm_time (E B : STF) (l : J) :
    readPair (replace (bend (expand (pair E B)) 0 l.succ) (expand (pair E B))) =
      exchange (twisted (squared (blocks E B)) l) := by
  rw [bend_time,read_replace]
  apply Prod.ext
  · exact spin_product B E l |>.trans (by rw [add_comm];rfl)
  change spin (column B.val l) B.val - spin (column E.val l) E.val =
    twist (product E.val E.val - product B.val B.val) l
  rw [spin_square,spin_square,twist_sub]
  abel

theorem comm_space (E B : STF) (l : J) :
    readPair (replace (bend (expand (pair E B)) (l+1).succ (l+2).succ) (expand (pair E B))) =
      twisted (squared (blocks E B)) l := by
  rw [bend_space,read_replace]
  apply Prod.ext
  · change spin (-column E.val l) E.val + spin (column B.val l) B.val =
      twist (product E.val E.val - product B.val B.val) l
    rw [spin_neg,spin_square,spin_square,twist_sub]
    abel
  change spin (-column E.val l) B.val - spin (column B.val l) E.val =
    twist (product E.val B.val + product B.val E.val) l
  rw [spin_neg,sub_eq_add_neg,← neg_add,spin_product,neg_neg]

end TruthMines.Results.VacuumCumulativeContinuation
