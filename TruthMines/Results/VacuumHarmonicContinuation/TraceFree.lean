module

public import TruthMines.Results.VacuumHarmonicContinuation.VacuumTraces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Harmonic Hessian, vanishing divergence and the vacuum curl -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem hessian_sym (h : Region g U) (hp : p ∈ U) : curl (T g 2 p) = 0 := by
  rw [commute h hp 0]
  funext I
  simp [twist,slots]

theorem third_sym (h : Region g U) (hp : p ∈ U) (a i j : Idx) :
    T g 3 p ![a,i,j] = T g 3 p ![a,j,i] := by
  have hh : curl (row (T g 3 p) a) = 0 :=
    para_curl.row_zero h hp (A := T g 2) (B := T g 3)
      (fun _ hq => stepT h hq 2) (fun _ hq => hessian_sym h hq) a
  exact sub_eq_zero.mp (congrFun hh ![i,j])

theorem third_tail (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) (i : Idx) :
    ∑ a, sign a * T g 3 p ![i,a,a] = 0 := by
  have hz : tr (row (T g 3 p) i) = 0 :=
    para_tr.row_zero h hp (A := T g 2) (B := T g 3)
      (fun _ hq => stepT h hq 2) (fun _ hq => harmonic h hq hw) i
  exact congrFun hz Fin.elim0

theorem third_swap (h : Region g U) (hp : p ∈ U) (a b i : Idx) :
    T g 3 p ![a,b,i] - T g 3 p ![b,a,i] =
      ∑ j, bend (entries (field g 0 p)) a b i j * T g 1 p ![j] :=
  (congrFun (commute h hp 1) ![a,b,i]).trans (twist_one _ _ a b i)

theorem third_trace (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) :
    tr (T g 3 p) = 0 := by
  funext I
  have he : I = ![I 0] := by funext k; fin_cases k; rfl
  rw [he]
  let i := I 0
  change (∑ a, sign a * T g 3 p ![a,a,i]) = 0
  have hs (a : Idx) : T g 3 p ![a,a,i] = T g 3 p ![i,a,a] +
      ∑ j, bend (entries (field g 0 p)) a i a j * T g 1 p ![j] := by
    rw [third_sym h hp a a i]
    linarith only [third_swap h hp a i a]
  simp_rw [hs,mul_add,Finset.sum_add_distrib,third_tail h hp hw i,zero_add,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,bend_ricci h hp,zero_mul,Finset.sum_const_zero]

theorem fourth_zero (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) (b i : Idx) :
    (∑ a, sign a * T g 4 p ![b,a,a,i]) = 0 :=
  congrFun (para_tr.row_zero h hp (A := T g 3) (B := T g 4)
    (fun _ hq => stepT h hq 3) (fun _ hq => third_trace h hq hw) b) ![i]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
