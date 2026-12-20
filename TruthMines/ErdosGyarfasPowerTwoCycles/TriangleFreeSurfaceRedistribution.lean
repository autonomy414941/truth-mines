module

public import TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurfaceChargeFlow
public import TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurfaceFaceAdjacency

/-!
# Pentagonal discharging on a polyhedral rotation system

There are three ways to spend a pentagon's charge: an incident noncubic
vertex, adjacent large faces, or the far ends of the five spokes. The last
case deliberately spends five units instead of four.
-/

@[expose] public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface

open scoped BigOperators

noncomputable def routedWeight {A I : Type*} (s : Finset A) (target : A → I)
    (w : ℤ) (i : I) : ℤ := by
  classical
  exact ∑ x ∈ s, if target x = i then w else 0

theorem sum_routedWeight {A I : Type*} [Fintype I] (s : Finset A) (target : A → I) (w : ℤ) :
    (∑ i, routedWeight s target w i) = (s.card : ℤ) * w := by
  classical
  unfold routedWeight
  rw [Finset.sum_comm]
  simp

theorem routedWeight_nonnegative {A I : Type*} (s : Finset A) (target : A → I) {w : ℤ}
    (hw : 0 ≤ w) (i : I) : 0 ≤ routedWeight s target w i := by
  classical
  unfold routedWeight
  exact Finset.sum_nonneg fun x _ => by split <;> omega

namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def ClassCubic (f : R.Face) : Prop := R.IsCubicFace (R.repFaceDart f)

variable [Fintype V] [DecidableRel G.Adj]

noncomputable def faceDarts (f : R.Face) : Finset G.Dart := by
  classical
  exact Finset.univ.filter fun e => R.faceDartClass e = f

theorem mem_faceDarts (f : R.Face) (e : G.Dart) :
    e ∈ R.faceDarts f ↔ R.faceDartClass e = f := by
  classical
  simp [faceDarts]

theorem faceDarts_card (f : R.Face) : (R.faceDarts f).card = R.classFaceLength f := by
  classical
  rw [R.classFaceLength_eq_card, Nat.card_eq_fintype_card, Fintype.card_of_subtype _ (R.mem_faceDarts f)]

noncomputable def faceLongDarts (f : R.Face) : Finset G.Dart := by
  classical
  exact (R.faceDarts f).filter fun e => 7 ≤ R.faceSize e.symm

theorem mem_faceLongDarts (f : R.Face) (e : G.Dart) :
    e ∈ R.faceLongDarts f ↔ R.faceDartClass e = f ∧ 7 ≤ R.faceSize e.symm := by
  classical
  simp [faceLongDarts, R.mem_faceDarts]

theorem exists_dirtyCorner (f : R.Face) (h : ¬ R.ClassCubic f) :
    ∃ v, R.faceHasVertex (R.repFaceDart f) v ∧ G.degree v ≠ 3 := by
  classical
  have h' := mt (R.isCubicFace_iff_degrees (R.repFaceDart f)).2 h
  push Not at h'
  exact h'

noncomputable def dirtyCorner (f : R.Face) (h : ¬ R.ClassCubic f) : V :=
  Classical.choose (R.exists_dirtyCorner f h)

theorem dirtyCorner_spec (f : R.Face) (h : ¬ R.ClassCubic f) :
    R.faceHasVertex (R.repFaceDart f) (R.dirtyCorner f h) ∧ G.degree (R.dirtyCorner f h) ≠ 3 := by
  exact Classical.choose_spec (R.exists_dirtyCorner f h)

noncomputable def semireceiver (e : G.Dart) : V ⊕ R.Face :=
  if G.degree (R.spoke e).snd = 3 then Sum.inr (R.faceDartClass (R.next (R.spoke e).symm).symm)
  else Sum.inl (R.spoke e).snd

noncomputable def pentagonTransfers (f : R.Face) (i : V ⊕ R.Face) : ℤ := by
  classical
  exact
    if R.classFaceLength f = 5 then
      if dirty : ¬ R.ClassCubic f then
        if i = Sum.inl (R.dirtyCorner f dirty) then 4 else 0
      else if (R.faceLongDarts f).card = 0 then
        routedWeight (R.faceDarts f) R.semireceiver 1 i
      else
        routedWeight (R.faceLongDarts f) (fun e => Sum.inr (R.faceDartClass e.symm))
          (if (R.faceLongDarts f).card = 1 then 4 else 2) i
    else 0

noncomputable def pentagonTransfer : (V ⊕ R.Face) → (V ⊕ R.Face) → ℤ :=
  Sum.elim (fun _ _ => 0) R.pentagonTransfers

theorem pentagonTransfer_nonnegative (a b : V ⊕ R.Face) : 0 ≤ R.pentagonTransfer a b := by
  classical
  cases a with
  | inl v => exact le_rfl
  | inr f =>
    simp only [pentagonTransfer, Sum.elim_inr, pentagonTransfers]
    split <;> try omega
    split <;> try (split <;> omega)
    split
    · exact routedWeight_nonnegative _ _ (by omega) _
    · apply routedWeight_nonnegative
      split <;> omega

noncomputable def spentBudget (f : R.Face) : ℤ := by
  classical
  exact
    if R.classFaceLength f = 5 then
      if ¬ R.ClassCubic f then 4
      else if (R.faceLongDarts f).card = 0 then 5
      else if (R.faceLongDarts f).card = 1 then 4
      else (R.faceLongDarts f).card * 2
    else 0

theorem pentagonTransfer_outgoing [Fintype R.Face] (f : R.Face) :
    (∑ a, R.pentagonTransfer (Sum.inr f) a) = R.spentBudget f := by
  classical
  simp only [pentagonTransfer, Sum.elim_inr, pentagonTransfers, spentBudget]
  by_cases hf : R.classFaceLength f = 5
  · simp only [if_pos hf]
    by_cases hd : ¬ R.ClassCubic f
    · simp only [dif_pos hd, if_pos hd]
      simp
    · simp only [dif_neg hd, if_neg hd]
      by_cases hn : (R.faceLongDarts f).card = 0
      · simp only [if_pos hn, sum_routedWeight, R.faceDarts_card, hf, Nat.cast_ofNat, mul_one]
      · simp only [if_neg hn, sum_routedWeight]
        split <;> simp_all
  · simp [hf]

theorem face_spent_before_receipt_nonpositive [Fintype R.Face] [DecidableEq V] (f : R.Face)
    (hMin : 5 ≤ R.classFaceLength f) :
    R.surfaceCharge (Sum.inr f) - (∑ a, R.pentagonTransfer (Sum.inr f) a) ≤ 0 := by
  classical
  simp only [surfaceCharge, Sum.elim_inr, R.pentagonTransfer_outgoing, spentBudget]
  by_cases hf : R.classFaceLength f = 5
  · simp only [hf, eq_self_iff_true, ite_true, Nat.cast_ofNat]
    split <;> omega
  · simp only [if_neg hf]
    omega

end CyclicNeighbors
end TruthMines.ErdosGyarfasPowerTwoCycles.TriangleFreeSurface
