module

public import TruthMines.Results.VacuumCumulativeContinuation.FrameSize
public import TruthMines.Results.VacuumCumulativeContinuation.FourFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The energies on the normal are exactly a sixteenth of the geometric squares -/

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

variable {g : Sym2Field4} {U : Set V} {p : V}

private theorem six (w : Fin 6 → ℝ) :
    (∑ i, ∑ j, skew w i j ^ 2) = 2 * ∑ k, w k ^ 2 := by
  norm_num [skew,Fin.sum_univ_four,Fin.sum_univ_six]
  ring

private theorem blocks_norm (E B : STF) :
    (∑ a, ∑ b, pair E B a b ^ 2) = 2 * pairDot (blocks E B) (blocks E B) := by
  norm_num [pair,pairDot,blocks,inn,STF.val,Fin.sum_univ_six,Fin.sum_univ_three]
  ring

private theorem sum_ij (f : Entries) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  let h (a b : Idx × Idx) := f a.1 a.2 b.1 b.2
  simpa only [Fintype.sum_prod_type,h] using
    (Finset.sum_comm (f := h) (s := Finset.univ) (t := Finset.univ))

theorem expansion_sq (U : Blocks) :
    (∑ i, ∑ j, ∑ k, ∑ l, expand U i j k l ^ 2) = 4 * ∑ a, ∑ b, U a b ^ 2 := by
  rw [sum_ij (fun i j k l => expand U i j k l ^ 2)]
  unfold expand
  simp_rw [fun k l => six (fun a => skew (U a) k l),← Finset.mul_sum]
  have he : ∑ k, ∑ l, ∑ a, skew (U a) k l ^ 2 = ∑ a, ∑ k, ∑ l, skew (U a) k l ^ 2 := by
    rw [Finset.sum_comm (f := fun a k => ∑ l, skew (U a) k l ^ 2)]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [he]
  simp_rw [six,← Finset.mul_sum]
  ring

theorem sum_quadruple (A : GenTensorVal4 4) :
    (∑ K, A K ^ 2) = ∑ i, ∑ j, ∑ k, ∑ l, entries A i j k l ^ 2 := by
  simp only [sum_fin_fun_succ4,Fintype.sum_unique]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  apply congrArg (fun I => A I ^ 2)
  funext a
  fin_cases a <;> rfl

theorem time_entry (A : GenTensorVal4 4) (ha : ∃ E B, entries A = expand (pair E B)) :
    ∑ K, A K ^ 2 = 16 * flow (readPair (entries A)) 0 := by
  obtain ⟨E,B,he⟩ := ha
  rw [sum_quadruple,he,expansion_sq,blocks_norm,read_expand]
  change _ = 16 * (pairDot (blocks E B) (blocks E B) / 2)
  ring

theorem Region.base_size (h : Region g U) (hp : p ∈ U) :
    curvNormSq4 g 0 p = 16 * baseFlux g p 0 := by
  unfold curvNormSq4
  rw [h.square_norm hp]
  exact time_entry (field g 0 p) (h.weyl hp)

theorem Region.first_size (h : Region g U) (hp : p ∈ U) :
    curvNormSq4 g 1 p = 16 * ∑ d, firstFlux g d p 0 := by
  unfold curvNormSq4
  rw [h.square_norm hp,sum_fin_fun_succ4,Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => time_entry (row (field g 1 p) d) (h.weyl_d hp d)

end TruthMines.Results.VacuumCumulativeContinuation
