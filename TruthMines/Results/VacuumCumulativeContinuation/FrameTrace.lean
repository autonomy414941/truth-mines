module

public import TruthMines.Results.VacuumCumulativeContinuation.Relabel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Contraction, alternating sum, and the Lorentzian trace in the adapted frame -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ}

abbrev inverseForm (g : Sym2Field4) (p : V) : Axes := fun i j => (g p)⁻¹ i j
def eta : Axes := fun i j => if i = j then sign i else 0

theorem Region.inverseForm_sum (h : Region g U) (hp : p ∈ U) (i j : Idx) :
    inverseForm g p i j = ∑ a, sign a * adapted g p a i * adapted g p a j := by
  have hm := (lorentzOrthonormalFrame_props h.vacuum.lorentzian hp
    (h.ortho p hp)).2.2.1
  have he : ∑ a, adapted g p a i * adapted g p a j =
      inverseForm g p i j + 2 * adapted g p 0 i * adapted g p 0 j :=
    by simpa only [Matrix.mul_apply, Matrix.transpose_apply,unitObserverInv4,
      Matrix.of_apply,inverseForm] using congrFun (congrFun hm i) j
  simp only [Fin.sum_univ_succ,sign,Fin.succ_ne_zero,ite_false,ite_true,one_mul] at he ⊢
  linarith only [he]

theorem Region.view_trace (h : Region g U) (hp : p ∈ U)
    (A : GenTensorVal4 (r+2)) (K : Fin r → Idx) :
    view (adapted g p) (traceHead2Val4 (inverseForm g p) A) K =
      traceHead2Val4 eta (view (adapted g p) A) K := by
  let E := adapted g p
  let f (μ ν : Idx) := view E (row (row A μ) ν) K
  have eq : view E (traceHead2Val4 (inverseForm g p) A) K =
      ∑ μ, ∑ ν, inverseForm g p μ ν * f μ ν := by
    unfold traceHead2Val4 f view row
    rw [genFrameTransform4_finset_sum]
    simp_rw [genFrameTransform4_finset_sum,genFrameTransform4_smul]
  rw [eq]
  have he : traceHead2Val4 eta (view (adapted g p) A) K =
      ∑ a, sign a * (∑ μ, E a μ * ∑ ν, E a ν * f μ ν) := by
    unfold traceHead2Val4 eta
    simp only [ite_mul, zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  rw [he]
  simp_rw [h.inverseForm_sum hp,Finset.sum_mul,Finset.mul_sum]
  trans ∑ μ, ∑ a, ∑ ν, sign a * E a μ * E a ν * f μ ν
  · exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν _ => ?_
  ring

def cyclic (A : GenTensorVal4 (r+3)) : GenTensorVal4 (r+3) :=
  curlLastGen4 (r := r) (row A)

def contract (G : Axes) (A : GenTensorVal4 (r+3)) : GenTensorVal4 (r+1) :=
  divLastGen4 G (r := r) (row A)

theorem view_cyclic (E : Axes) (A : GenTensorVal4 (r+3)) :
    view E (cyclic A) = cyclic (view E A) := by
  have eq (B : GenTensorVal4 (r+3)) : cyclic B = fun I =>
      reindexVal4 (curlBasePermEquiv4 r) B I +
      reindexVal4 ((curlBasePermEquiv4 r).trans (cycleLast3Equiv4 r)) B I +
      reindexVal4 ((curlBasePermEquiv4 r).trans
        ((cycleLast3Equiv4 r).trans (cycleLast3Equiv4 r))) B I :=
    funext (curlLastGen4_eq_reindex_sum B)
  rw [eq,eq]
  funext I
  unfold view
  simp only [genFrameTransform4_add,genFrameTransform4_reindexVal4]
  rfl

theorem Region.view_contract (h : Region g U) (hp : p ∈ U)
    (A : GenTensorVal4 (r+3)) :
    view (adapted g p) (contract (inverseForm g p) A) =
      contract eta (view (adapted g p) A) := by
  have eq (G : Axes) (B : GenTensorVal4 (r+3)) :
      contract G B = traceHead2Val4 G (reindexVal4 (divPermEquiv4 r) B) :=
    funext (divLastGen4_eq_traceHead2_reindex G B)
  rw [eq,eq]
  funext K
  rw [h.view_trace hp]
  congr 1
  funext I
  exact genFrameTransform4_reindexVal4 _ _ _ _

end TruthMines.Results.VacuumCumulativeContinuation
