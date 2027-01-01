/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverTorus
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.PlanePeriods

/-!
# The period coordinates of cubical cohomology

The evaluation on a coordinate subtorus vanishes on every coboundary and
recovers its corresponding seam coefficient exactly. In particular, the preceding
cochain decomposition has a unique sector, not just an existence statement.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open scoped BigOperators

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneSite shiftEquiv)

variable {A : Type*} [AddCommGroup A] {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

private def shiftPlane {I : Finset (Fin 4)} {i : Fin 4} (hi : i ∈ I) :
    PlaneSite L I ≃ PlaneSite L I where
  toFun x := ⟨shiftEquiv i x.1, fun j hj => by
    have hn : j ≠ i := fun e => hj (e ▸ hi)
    simpa [shiftEquiv,shiftSite,Function.update_of_ne hn] using x.2 j hj⟩
  invFun x := ⟨(shiftEquiv i).symm x.1, fun j hj => by
    have hn : j ≠ i := fun e => hj (e ▸ hi)
    simpa [shiftEquiv,Function.update_of_ne hn] using x.2 j hj⟩
  left_inv x := Subtype.ext ((shiftEquiv i).left_inv x.1)
  right_inv x := Subtype.ext ((shiftEquiv i).right_inv x.1)

/-- Sum of a cochain over the coordinate subtorus of the specified axes. -/
noncomputable def planeEval (I : Finset (Fin 4)) (f : Form L A) : A :=
  ∑ x : PlaneSite L I, f I x.1

theorem planeEval_add (I : Finset (Fin 4)) (f g : Form L A) :
    planeEval I (f+g) = planeEval I f + planeEval I g := by
  simp [planeEval,Finset.sum_add_distrib]

theorem planeEval_delta (I : Finset (Fin 4)) (f : Form L A) :
    planeEval I (delta f) = 0 := by
  unfold planeEval delta
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.smul_sum]
  simp only [axisDiff,Finset.sum_sub_distrib]
  have e : (∑ x : PlaneSite L I, f (I.erase i) (shiftSite x.1 i)) =
      ∑ x : PlaneSite L I, f (I.erase i) x.1 :=
    (shiftPlane (L:=L) hi).sum_comp (fun x => f (I.erase i) x.1)
  rw [e,sub_self,zsmul_zero]

theorem planeEval_sectorForm (a : Finset (Fin 4) → A) (I : Finset (Fin 4)) :
    planeEval I (sectorForm a : Form L A) = a I := by
  classical
  let c : PlaneSite L I := ⟨corner I,fun i hi => by simp [corner,hi]⟩
  unfold planeEval
  rw [Finset.sum_eq_single c]
  · exact sectorForm_corner a I
  · intro x hx hne
    have hn : ¬ ∀ i ∈ I, (x.1 i).val+1 = L i := by
      intro h
      apply hne
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · apply ZMod.val_injective
        have := corner_seam (L:=L) I hi
        have := h i hi
        change (x.1 i).val = ((corner I : Site4D L) i).val
        omega
      · simpa [c,corner,hi] using x.2 i hi
    unfold sectorForm
    rw [ite_eq_right hn]
  · simp

/-- Every closed homogeneous cochain is a coboundary plus its canonical
period representative. The periods completely determine its cohomology
class. -/
theorem closed_period_split {k : ℕ} (f : Form L A) (hf : homogeneous (k+1) f)
    (hc : delta f = 0) :
    ∃ h : Form L A, homogeneous k h ∧ f = sectorForm (fun I => planeEval I f) + delta h := by
  obtain ⟨a,h,ha,hh,he⟩ := closed_sector_split f hf hc
  have e (I : Finset (Fin 4)) : planeEval I f = a I := by
    nth_rw 1 [he]
    rw [planeEval_add,planeEval_delta,add_zero,planeEval_sectorForm]
  exact ⟨h,hh,by simpa only [e] using he⟩

end TruthMines.Results.YangMills4DMassGap.CenterCover
