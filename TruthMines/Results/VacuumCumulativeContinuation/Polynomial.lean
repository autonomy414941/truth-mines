module

public import TruthMines.Results.VacuumCumulativeContinuation.Differential
public import TruthMines.Results.VacuumCumulativeContinuation.Principal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Differentiation of the current and its cubic correction -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {p : V} {a : Idx} {X Y Z : V → A3} {A B C : A3}

theorem MatRate.inner (hx : MatRate g p a X A) (hy : MatRate g p a Y B) :
    Rate g p a (fun q => inn (X q) (Y q)) (inn A (Y p) + inn (X p) B) := by
  have hh := Rate.sum fun i => Rate.sum fun j => (hx i j).mul (hy i j)
  exact hh.congr (by simp only [inn,Finset.sum_add_distrib])

theorem MatRate.triple (hx : MatRate g p a X A) (hy : MatRate g p a Y B)
    (hz : MatRate g p a Z C) :
    Rate g p a (fun q => cycle (X q) (Y q) (Z q))
      (cycle A (Y p) (Z p) + cycle (X p) B (Z p) + cycle (X p) (Y p) C) := by
  have hh := Rate.sum fun i => Rate.sum fun j => Rate.sum fun k =>
    ((hx i j).mul (hy j k)).mul (hz k i)
  exact hh.congr (by simp only [cycle,add_mul,Finset.sum_add_distrib])

theorem MatRate.spin_product (hx : MatRate g p a X A) (hy : MatRate g p a Y B)
    (i j : J) :
    Rate g p a (fun q => cross (column (X q) j) (column (Y q) j) i)
      (cross (column A j) (column (Y p) j) i + cross (column (X p) j) (column B j) i) :=
  (((hx (i+1) j).mul (hy (i+2) j)).sub ((hx (i+2) j).mul (hy (i+1) j))).congr
    (by simp only [cross,column];ring)

variable {F : V → Pair} {D : Pair}

theorem PairRate.quadratic (hf : PairRate g p a F D) (b : Idx) :
    Rate g p a (fun q => flow (F q) b) (work (F p) D b) := by
  cases b using Fin.cases with
  | zero =>
    have e (X : Pair) : flow X 0 = (1/2) * (inn X.1 X.1 + inn X.2 X.2) := by
      simp [flow,work,pairDot];ring
    simp_rw [e]
    have hh := ((hf.electric.inner hf.electric).add
      (hf.magnetic.inner hf.magnetic)).scale (1/2)
    refine hh.congr ?_
    have hs : pairDot D (F p) = pairDot (F p) D := work_symm D (F p) 0
    change (1/2) * ((inn D.1 (F p).1 + inn (F p).1 D.1) +
        (inn D.2 (F p).2 + inn (F p).2 D.2)) = pairDot (F p) D
    unfold pairDot at *
    linarith only [hs]
  | succ i =>
    have e (X : Pair) : flow X i.succ =
        -(∑ j, cross (column X.1 j) (column X.2 j) i) := by
      simp only [flow,work,Fin.cases_succ,Finset.sum_add_distrib]
      ring
    simp_rw [e]
    exact (Rate.sum fun j => hf.electric.spin_product hf.magnetic i j).neg

theorem PairRate.third (hf : PairRate g p a F D) :
    Rate g p a (fun q => cubic (F q)) (changeCubic (F p) D) := by
  have hh := (hf.electric.triple hf.electric hf.electric).add
    ((hf.electric.triple hf.magnetic hf.magnetic).scale 3)
  refine hh.congr ?_
  let E := (F p).1
  let B := (F p).2
  simp only [changeCubic]
  linarith only [cycle_rotate E E D.1,cycle_rotate E D.1 E,cycle_rotate E B D.2,
    cycle_rotate B D.2 E,cycle_rotate E D.2 B]

end TruthMines.Results.VacuumCumulativeContinuation
