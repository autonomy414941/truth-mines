module

public import TruthMines.Results.VacuumCumulativeContinuation.NormalForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Varying the two tangent slots of the normal deformation -/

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

def spinBoth (v : Triple) (M : A3) : A3 := fun i j =>
  oneSide v M i j + oneSide v (fun l k => M k l) j i

def shapeSlots (C X : Axes) (i j : Idx) :=
  (∑ b, C i b * X b j) + ∑ b, C j b * X i b

def projectedShape (X : Axes) : A3 := fun i j => X i.succ j.succ

def shapeTilt (u : Triple) (X : Axes) : A3 := fun i j => u i * X 0 j.succ

theorem spinBoth_symmetric (v : Triple) (E : STF) : spinBoth v E.val = spin v E.val := by
  have ht : (fun l k => E.val k l) = E.val := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  unfold spinBoth spin
  rw [ht]

theorem shapeSlots_split (v u : Triple) (X : Axes) (hx : ∀ i, X i 0 = 0)
    (i j : J) :
    shapeSlots (generator v u) X i.succ j.succ =
      spinBoth v (projectedShape X) i j + shapeTilt u X i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [shapeSlots,spinBoth,oneSide,projectedShape,shapeTilt,
      generator,Fin.sum_univ_four,hx] <;> ring

theorem Region.shape_rate (h : Region g U) (hp : p ∈ U) (a i j : Idx) :
    Rate g p a (fun q => shape g q i j)
      (derivativeShape g p a i j + shapeSlots (gamma g p a) (shape g p) i j) := by
  have hc := h.deform_reg 1
  have hf := h.rate hp (deform g)
    (fun I => differentiableAt_of_contDiffOn h.domain (le_refl 1) (hc I) hp) a (Fin.cons i ![j])
  have hs : slots (gamma g p a) (components g (deform g) p) (Fin.cons i ![j]) =
      shapeSlots (gamma g p a) (shape g p) i j := by
    rw [slots_cons]
    congr 1
    simp only [slots,Fin.sum_univ_one,Matrix.cons_val_zero,row]
    have hu (k : Idx) : Function.update ![j] 0 k = ![k] := by
      funext d; fin_cases d; simp
    simp only [hu]
    rfl
  rw [hs] at hf
  exact ⟨(smooth_view (e := adapted g) (fun i j => (h.axes i j).of_le (by simp))
    hc (Fin.cons i ![j])).contDiffAt (h.domain.mem_nhds hp),hf⟩

def shapeD (g : Sym2Field4) (p : V) (a : Idx) : A3 :=
  fun i j => derivativeShape g p a i.succ j.succ

theorem Region.spatial_rate (h : Region g U) (hp : p ∈ U) (a : Idx) :
    MatRate g p a (spatialShape g)
      (shapeD g p a + (spinBoth (spinAt g p a) (spatialShape g p) +
        shapeTilt (pushAt g p a) (shape g p))) := by
  intro i j
  refine (h.shape_rate hp a i.succ j.succ).congr ?_
  rw [h.generate' hp a,shapeSlots_split _ _ _ (h.shape_zero hp)]
  rfl

end TruthMines.Results.VacuumCumulativeContinuation
