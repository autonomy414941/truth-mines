module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceChargeFlow
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceAdjacency

/-!
# Face dart sets, noncubic corners, and semireceivers

This module defines the per-face dart sets (`faceDarts`, `faceLongDarts`), the
cubic-face predicate (`ClassCubic`), selected noncubic corners (`dirtyCorner`),
and spoke-endpoint semireceivers (`semireceiver`) used by the dart-level
discharging proof in `TriangleFreeSurfaceEventFlow.lean` and
`TriangleFreeSurfaceMixedCharges.lean`.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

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

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
