module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceChain
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceSpokedBoundary

/-!
# Neighbor slots of a face

A directed boundary orbit enumerates the neighboring face classes without
duplicates in a polyhedral rotation system. At cubic vertices consecutive
slots touch, and 7/7/6 chains force the remaining adjacency.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem faceDartClass_eq_iff {x y : G.Dart} :
    R.faceDartClass x = R.faceDartClass y ↔ R.faceStep.SameCycle x y :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (Equiv.Perm.SameCycle.setoid R.faceStep) x y h⟩

theorem classFaceLength_of_class {d : G.Dart} {a : R.Face} (h : R.faceDartClass d = a) :
    R.faceSize d = R.classFaceLength a := by rw [← h]; rfl

noncomputable def repFaceDart (a : R.Face) : G.Dart := Quotient.out a

theorem repFaceDart_class (a : R.Face) : R.faceDartClass (R.repFaceDart a) = a := Quotient.out_eq a

def ClassTouches (a b : R.Face) : Prop :=
  ∃ d, R.faceDartClass d = a ∧ R.faceDartClass d.symm = b

theorem classTouches_symm {a b : R.Face} (h : R.ClassTouches a b) : R.ClassTouches b a := by
  obtain ⟨d, h₁, h₂⟩ := h
  exact ⟨d.symm, h₂, by rwa [SimpleGraph.Dart.symm_symm]⟩

theorem classTouches_irrefl (hR : R.IsPolyhedral) {a : R.Face} (hLen : 3 ≤ R.classFaceLength a) :
    ¬ R.ClassTouches a a := by
  rintro ⟨d, h₁, h₂⟩
  have hD := R.classFaceLength_of_class h₁
  exact R.face_step_other_side_distinct hR d (by omega) (R.faceDartClass_eq_iff.1 (h₁.trans h₂.symm))

theorem no_two_touching_pentagon_classes (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    {a b : R.Face} (ha : R.classFaceLength a = 5) (hb : R.classFaceLength b = 5) :
    ¬ R.ClassTouches a b := by
  rintro ⟨d, h₁, h₂⟩
  exact hNo8 (R.adjacent_pentagons_C8 hR d ((R.classFaceLength_of_class h₁).trans ha)
    ((R.classFaceLength_of_class h₂).trans hb))

noncomputable def classNeighbor (a : R.Face) (i : ℕ) : R.Face :=
  R.faceDartClass (R.faceDart i (R.repFaceDart a)).symm

theorem classNeighbor_touch (a : R.Face) (i : ℕ) : R.ClassTouches a (R.classNeighbor a i) :=
  ⟨_, (R.faceDartClass_eq_iff.2 (R.faceDart_sameCycle i (R.repFaceDart a))).symm.trans
    (R.repFaceDart_class a), rfl⟩

theorem classNeighbor_mod (a : R.Face) (i : ℕ) :
    R.classNeighbor a (i % R.classFaceLength a) = R.classNeighbor a i := by
  rw [classNeighbor, classNeighbor, ← R.classFaceLength_of_class (R.repFaceDart_class a), R.faceDart_mod]

theorem classNeighbor_cover {a b : R.Face} (hPos : 0 < R.classFaceLength a)
    (h : R.ClassTouches a b) : ∃ i : Fin (R.classFaceLength a), R.classNeighbor a i.val = b := by
  obtain ⟨d, hd, he⟩ := h
  have hLen := R.classFaceLength_of_class (R.repFaceDart_class a)
  have hc := R.faceDartClass_eq_iff.1 ((R.repFaceDart_class a).trans hd.symm)
  obtain ⟨i, hi⟩ := R.exists_faceDart_of_sameCycle (by omega) hc
  refine ⟨i.cast hLen, ?_⟩
  change R.faceDartClass (R.faceDart i.val (R.repFaceDart a)).symm = b
  rwa [hi]

theorem classNeighbor_inj (hR : R.IsPolyhedral) {a : R.Face} (hLen : 3 ≤ R.classFaceLength a) :
    Function.Injective (fun i : Fin (R.classFaceLength a) => R.classNeighbor a i.val) := by
  let d := R.repFaceDart a
  have hSize : R.faceSize d = R.classFaceLength a := R.classFaceLength_of_class (R.repFaceDart_class a)
  intro i j hEq
  have hc := R.faceDartClass_eq_iff.1 hEq
  have hs := (R.faceDart_sameCycle i.val d).symm.trans (R.faceDart_sameCycle j.val d)
  have he : R.faceDart i.val d = R.faceDart j.val d := by
    by_contra h
    have hLen' := R.faceSize_sameCycle (R.faceDart_sameCycle i.val d)
    have hLi : 3 ≤ R.faceSize (R.faceDart i.val d) := by
      rw [R.faceSize_faceDart d (by omega)]
      omega
    exact R.distinct_boundary_edges_have_distinct_opposite_faces hR hLi hs h hc
  exact Fin.ext (R.faceIndex_eq_of_vertex_eq hR d (lt_of_lt_of_eq i.isLt hSize.symm)
    (lt_of_lt_of_eq j.isLt hSize.symm) (congrArg (fun e : G.Dart => e.fst) he))

variable [Fintype V] [DecidableRel G.Adj]

theorem classNeighbor_next_touch (hCubic : ∀ v, G.degree v = 3) (a : R.Face) (i : ℕ) :
    R.ClassTouches (R.classNeighbor a i) (R.classNeighbor a (i + 1)) := by
  let d := R.faceDart i (R.repFaceDart a)
  let e := R.faceDart (i + 1) (R.repFaceDart a)
  have he : R.faceStep d = e := R.faceDart_add i 1 (R.repFaceDart a)
  let s := R.spoke e
  have hs : R.faceStep s.symm = d.symm := by
    have hh := R.opposite_face_uses_next_spoke ((R.next_period_eq_degree d.symm).trans (hCubic _))
    rwa [he] at hh
  have hS₁ := R.faceDart_sameCycle 1 s.symm
  change R.faceStep.SameCycle s.symm (R.faceStep s.symm) at hS₁
  rw [hs] at hS₁
  have hS₂ := R.faceDart_sameCycle 1 e.symm
  change R.faceStep.SameCycle e.symm (R.faceStep e.symm) at hS₂
  rw [R.faceStep_symm] at hS₂
  exact ⟨s.symm, R.faceDartClass_eq_iff.2 hS₁,
    by rw [SimpleGraph.Dart.symm_symm]; exact R.faceDartClass_eq_iff.2 hS₂.symm⟩

theorem class_chain_forces_touch (hR : R.IsPolyhedral) (hCubic : ∀ v, G.degree v = 3)
    (hNo16 : ¬ HasCycleLength G 16) {a b c : R.Face}
    (hA : 3 ≤ R.classFaceLength a) (hB : 3 ≤ R.classFaceLength b) (hC : 3 ≤ R.classFaceLength c)
    (h₁ : R.ClassTouches a b) (h₂ : R.ClassTouches a c) (hNe : b ≠ c)
    (hLen : R.classFaceLength a + R.classFaceLength b + R.classFaceLength c = 20) :
    R.ClassTouches b c := by
  obtain ⟨x, hxa, hxb⟩ := h₁
  obtain ⟨y, hya, hyc⟩ := h₂
  have hM := R.faceDartClass_eq_iff.1 (hxa.trans hya.symm)
  have hX := R.classFaceLength_of_class hxa
  have hB' := R.classFaceLength_of_class hxb
  have hC' := R.classFaceLength_of_class hyc
  have hDiff : ¬ R.faceStep.SameCycle x.symm y.symm := by
    intro h
    exact hNe (hxb.symm.trans ((R.faceDartClass_eq_iff.2 h).trans hyc))
  obtain ⟨d, hd, he⟩ := R.cubic_face_chain_forces_touch hR hCubic hNo16 hM
    (by omega) (by omega) (by omega) hDiff (by omega)
  exact ⟨d, (R.faceDartClass_eq_iff.2 hd).symm.trans hxb, (R.faceDartClass_eq_iff.2 he).symm.trans hyc⟩

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
