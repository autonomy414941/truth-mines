module

public import TruthMines.Results.VacuumCumulativeContinuation.Bridge
public import TruthMines.Results.VacuumCumulativeContinuation.WeylBlocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Electric and magnetic modes and the derivative current -/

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

abbrev J := Fin 3
abbrev A3 := J → J → ℝ
abbrev Pair := A3 × A3
abbrev Triple := J → ℝ

def blocks (E B : STF) : Pair := (E.val,B.val)

def readPair (W : Entries) : Pair :=
  (fun i j => W 0 i.succ 0 j.succ, fun i j => W (i+1).succ (i+2).succ 0 j.succ)

theorem read_expand (E B : STF) : readPair (expand (pair E B)) = blocks E B := by
  apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl

def column (X : A3) (i : J) : Triple := fun j => X j i

def cross (x y : Triple) (i : J) := x (i+1)*y (i+2)-x (i+2)*y (i+1)

def inn (X Y : A3) := ∑ i, ∑ j, X i j * Y i j

def pairDot (X Y : Pair) := inn X.1 Y.1 + inn X.2 Y.2

def product (X Y : A3) : A3 := fun i j => ∑ k, X i k * Y k j

def deviate (M : A3) : A3 := fun i j =>
  3*M i j - if i = j then ∑ k, M k k else 0

/-- Real and imaginary parts of three times the trace-free square. -/
def square (X : Pair) : Pair :=
  (deviate (product X.1 X.1 - product X.2 X.2),
   deviate (product X.1 X.2 + product X.2 X.1))

def curl (A : Idx → A3) : A3 := fun i j =>
  A (i+1).succ (i+2) j - A (i+2).succ (i+1) j

def source (V : Idx → Pair) : Pair :=
  ((V 0).1 + curl (fun a => (V a).2), (V 0).2 - curl (fun a => (V a).1))

/-- The action on one spatial index, with axes ordered cyclically. -/
def turn (i : J) (M : A3) : A3 := fun j k =>
  if j = i+1 then M (i+2) k else if j = i+2 then -M (i+1) k else 0

def drive (P : Pair) (d : Idx) : Pair :=
  Fin.cases (-P) (fun i => (-turn i P.2,turn i P.1)) d

/-- Variation of the algebraic Bel–Robinson energy and momentum. -/
def work (X Y : Pair) (d : Idx) : ℝ :=
  Fin.cases (pairDot X Y) (fun i =>
    - ∑ j, (cross (column Y.1 j) (column X.2 j) i +
      cross (column X.1 j) (column Y.2 j) i)) d

theorem work_source (X : Pair) (V : Idx → Pair) :
    ∑ d, work X (V d) d = pairDot X (source V) := by
  rw [Fin.sum_univ_succ]
  norm_num [work,pairDot,source,curl,inn,column,cross,Fin.sum_univ_three]
  ring

private theorem turn_sum (M : A3) (V : Idx → A3) :
    ∑ i, inn (V i.succ) (turn i M) = inn (curl V) M := by
  norm_num [turn,inn,curl,Fin.sum_univ_three]
  ring

/-- The spatial commutators contribute as much as the time commutator. -/
theorem drive_sum (P : Pair) (V : Idx → Pair) (h : source V = 0) :
    ∑ d, pairDot (V d) (drive P d) = -2 * pairDot (V 0) P := by
  have he : curl (fun a => (V a).2) = -(V 0).1 :=
    eq_neg_of_add_eq_zero_right (congrArg Prod.fst h)
  have hb : curl (fun a => (V a).1) = (V 0).2 :=
    (sub_eq_zero.mp (congrArg Prod.snd h)).symm
  have neg (X Y : A3) : inn X (-Y) = -inn X Y := by
    simp [inn,Finset.sum_neg_distrib]
  have neg' (X Y : A3) : inn (-X) Y = -inn X Y := by
    simp [inn,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_succ]
  simp only [drive, Fin.cases_zero, Fin.cases_succ, pairDot, Prod.fst_neg, Prod.snd_neg,
    neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [turn_sum P.2 (fun a => (V a).1),turn_sum P.1 (fun a => (V a).2),he,hb,neg']
  ring

end TruthMines.Results.VacuumCumulativeContinuation
