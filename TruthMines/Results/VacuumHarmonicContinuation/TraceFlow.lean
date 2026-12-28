module

public import TruthMines.Results.VacuumHarmonicContinuation.SpatialSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spatial projection of the third jet with two normal slots -/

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

def traceFlow (g : Sym2Field4) (p : V) := tangent (tracePart (T g 3 p))

def traceFlowD (g : Sym2Field4) (p : V) (d : Idx) := tangent (tracePart (delta g 3 p d))

def traceLen (g : Sym2Field4) (p : V) := Real.sqrt (normSq (traceFlow g p))

def traceSqD (g : Sym2Field4) (p : V) (d : Idx) :=
  2 * ∑ i, traceFlow g p i * traceFlowD g p d i

theorem trace_len_nn (g : Sym2Field4) (p : V) : 0 ≤ traceLen g p := Real.sqrt_nonneg _

theorem trace_len_sq (g : Sym2Field4) (p : V) :
    traceLen g p ^ 2 = normSq (traceFlow g p) :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem trace_zero (g : Sym2Field4) (p : V) : traceFlow g p 0 = 0 := rfl

theorem trace_entry (g : Sym2Field4) (p : V) (i : Idx) :
    |traceFlow g p i| ≤ traceLen g p := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => traceFlow g p j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem trace_len_le (g : Sym2Field4) (p : V) : traceLen g p ≤ side (T g 3 p) := by
  apply (sq_le_sq₀ (trace_len_nn g p) (side_nn _)).mp
  rw [trace_len_sq,normSq,Fin.sum_univ_succ,trace_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add,side_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [traceFlow,tangent_succ,tracePart,neg_sq]
  exact (sq_abs _).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) (fits_size (row (T g 3 p) i.succ) ![0,0]) _)

theorem trace_step (h : Region g U) (hp : p ∈ U) (d : Idx) :
    VecStep g p d (traceFlow g) (traceFlowD g p d) := by
  apply VecStep.tangent
  intro i
  have he := ((spinT h hp 3 d).cut i).time.time Fin.elim0
  simp only [slots,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  refine he.neg.congr ?_
  simp only [tracePart,Pi.add_apply,rotateHead,row,mul_neg,Finset.sum_neg_distrib]
  rw [← neg_add]
  rfl

theorem trace_sq_rate (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Rate g p d (fun q => traceLen g q ^ 2) (traceSqD g p d) := by
  simp_rw [trace_len_sq]
  exact (trace_step h hp d).square h hp

theorem trace_derivative_le (g : Sym2Field4) (p : V) (d i : Idx) :
    |traceFlowD g p d i| ≤ size (delta g 3 p d) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [traceFlowD,tangent_zero,abs_zero]
    exact size_nn _
  rw [traceFlowD,tangent_succ,tracePart,abs_neg]
  exact fits_size _ _

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
