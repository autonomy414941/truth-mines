module

public import TruthMines.Results.VacuumCumulativeContinuation.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Infinitesimal Lorentz action on the vacuum curvature -/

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

/-- The first argument is the input index. The second is the coefficient
of the axis in the resulting vector. -/
abbrev Axes := Idx → Idx → ℝ

def generator (v u : Triple) : Axes :=
  ![![0,u 0,u 1,u 2],![u 0,0,v 2,-v 1],
    ![u 1,-v 2,0,v 0],![u 2,v 1,-v 0,0]]

def block (C : Idx → Idx → ℝ) : Triple := fun i => C (i+1).succ (i+2).succ

def boost (C : Axes) : Triple := fun i => C 0 i.succ

def sign (i : Idx) : ℝ := if i = 0 then -1 else 1

theorem skew_frame (C : Axes)
    (h : ∀ i j, sign j * C i j + sign i * C j i = 0) :
    C = generator (block C) (boost C) := by
  funext i j
  have hi := h i j
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals norm_num [sign,generator,block,boost] at hi ⊢; linarith only [hi]

def oneSide (w : Triple) (A : A3) : A3 :=
  fun i j => w (i+2)*A (i+1) j - w (i+1)*A (i+2) j

def spin (w : Triple) (A : A3) : A3 :=
  fun i j => oneSide w A i j + oneSide w A j i

def act (v u : Triple) (X : Pair) : Pair :=
  (spin v X.1 + spin u X.2, spin v X.2 - spin u X.1)

/-- Action on the four covariant slots by changing each of the inputs. -/
def replace (C : Axes) (A : Entries) : Entries := fun i j k l =>
  ∑ d, (C i d * A d j k l + C j d * A i d k l +
    C k d * A i j d l + C l d * A i j k d)

theorem read_replace (v u : Triple) (E B : STF) :
    readPair (replace (generator v u) (expand (pair E B))) =
    act v u (blocks E B) := by
  apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [act,spin,oneSide,blocks,STF.val,readPair,replace,generator,expand,pair,
      skew,Fin.sum_univ_four] <;> ring

/-- Curvature acting on a covariant slot in a signed frame. -/
def bend (A : Entries) (a b : Idx) : Axes :=
  fun i j => -sign j * A j i a b

theorem bend_time (E B : STF) (l : J) :
    bend (expand (pair E B)) 0 l.succ =
      generator (column B.val l) (column E.val l) := by
  funext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    norm_num [bend,expand,skew,pair,sign,generator,column,STF.val] <;> ring

theorem bend_space (E B : STF) (l : J) :
    bend (expand (pair E B)) (l+1).succ (l+2).succ =
      generator (-column E.val l) (column B.val l) := by
  funext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    norm_num [bend,expand,skew,pair,sign,generator,column,STF.val] <;> ring

end TruthMines.Results.VacuumCumulativeContinuation
