module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFacePorts

/-!
# Local vertex receiving slots

Each pentagon incident at a vertex reserves its two boundary edges there.
No two different pentagons reserve the same edge. A unit transfer from a
spoke of a pentagon surrounded by hexagons uses an edge outside all the
reserved corners.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def ClassHasVertex (f : R.Face) (v : V) : Prop := R.faceHasVertex (R.repFaceDart f) v

theorem classHasVertex_iff {d : G.Dart} {f : R.Face} (h : R.faceDartClass d = f) (v : V) :
    R.ClassHasVertex f v ↔ R.faceHasVertex d v :=
  R.faceHasVertex_congr (R.faceDartClass_eq_iff.1 ((R.repFaceDart_class f).trans h.symm))

noncomputable def vertexCorner (f : R.Face) (v : V) : G.Dart := by
  classical
  exact if h : R.ClassHasVertex f v then Classical.choose h else R.repFaceDart f

theorem vertexCorner_spec {f : R.Face} {v : V} (h : R.ClassHasVertex f v) :
    R.faceDartClass (R.vertexCorner f v) = f ∧ (R.vertexCorner f v).fst = v := by
  classical
  unfold vertexCorner
  simp only [h, dite_true]
  have hP := Classical.choose_spec h
  exact ⟨(R.faceDartClass_eq_iff.2 hP.1.symm).trans (R.repFaceDart_class f), hP.2⟩

theorem preceding_reverse_edge_same_orbit (d : G.Dart) :
    R.faceStep.SameCycle (R.next.symm d).symm d := by
  have h := R.faceDart_sameCycle 1 (R.next.symm d).symm
  change R.faceStep.SameCycle (R.next.symm d).symm (R.next (R.next.symm d)) at h
  simpa only [Equiv.apply_symm_apply] using h

theorem prevVertex_port_tail (d : G.Dart) : (R.next.symm d).fst = d.fst := by
  have h := R.preservesTail (R.next.symm d)
  simpa only [Equiv.apply_symm_apply] using h.symm

variable [Fintype V] [DecidableRel G.Adj]

noncomputable def dartsAt (_R : CyclicNeighbors G) (v : V) : Finset G.Dart := by
  classical
  exact Finset.univ.filter (fun d => d.fst = v)

theorem mem_dartsAt (v : V) (d : G.Dart) : d ∈ R.dartsAt v ↔ d.fst = v := by
  classical
  simp [dartsAt]

theorem dartsAt_card (v : V) : (R.dartsAt v).card = G.degree v := by
  classical
  let e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v :=
    { toFun := fun d => ⟨d.val.snd, by
        change G.Adj v d.val.snd
        exact Eq.mp (congrArg (fun a : V => G.Adj a d.val.snd) d.property) d.val.adj⟩
      invFun := fun x => ⟨⟨(v, x.val), x.property⟩, rfl⟩
      left_inv := fun d => Subtype.ext (SimpleGraph.Dart.ext _ _ (Prod.ext d.property.symm rfl))
      right_inv := fun _ => rfl }
  rw [← Fintype.card_of_subtype (R.dartsAt v) (R.mem_dartsAt v), Fintype.card_congr e,
    G.card_neighborSet_eq_degree]

theorem semireceiver_vertex_spec {d : G.Dart} {v : V}
    (h : R.semireceiver d = Sum.inl v) :
    G.degree (R.spoke d).snd ≠ 3 ∧ (R.spoke d).snd = v := by
  unfold semireceiver at h
  split at h
  · cases h
  · next hCube => exact ⟨hCube, Sum.inl.inj h⟩

theorem actual_semi_spoke_sides_hex (hR : R.IsPolyhedral) (d : G.Dart)
    (hD : R.faceSize d = 5) (hC : R.IsCubicFace d) (hMin : ∀ v, 3 ≤ G.degree v)
    (hHex : ∀ j : Fin 5, R.faceSize (R.pentagonDart d j).symm = 6) :
    R.faceSize (R.spoke d) = 6 ∧ R.faceSize (R.spoke d).symm = 6 := by
  let B := R.spokedFamily hR d hD hC (fun _ => R.faceSize_at_least_three _ hMin)
  have h₀ : R.faceStep.SameCycle d.symm (R.spoke d) := R.faceDart_sameCycle 1 d.symm
  have hstep : R.faceStep (R.pentagonDart d 4) = d := (R.pentagonDart_step d hD 4).symm
  have h₄ : R.faceStep.SameCycle (R.pentagonDart d 4).symm (R.spoke d).symm := by
    have hh := (B 4).next_spoke_face
    rwa [hstep] at hh
  exact ⟨(R.faceSize_sameCycle h₀).symm.trans (hHex 0), (R.faceSize_sameCycle h₄).symm.trans (hHex 4)⟩

theorem pentagons_and_semis_at_vertex_fit (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G)
    (v : V) (P : Finset R.Face) (hP : ∀ f ∈ P, R.classFaceLength f = 5 ∧ R.ClassHasVertex f v) :
    2 * P.card + (R.incomingSemi (Sum.inl v)).card ≤ G.degree v := by
  classical
  let S := R.incomingSemi (Sum.inl v)
  let p := fun f => R.vertexCorner f v
  let q := fun f => R.next.symm (p f)
  let r := fun d => (R.spoke d).symm
  have hp (f : R.Face) (hf : f ∈ P) := R.vertexCorner_spec (hP f hf).2
  have hq (f : R.Face) (hf : f ∈ P) : R.faceDartClass (q f).symm = f :=
    (R.faceDartClass_eq_iff.2 (R.preceding_reverse_edge_same_orbit (p f))).trans (hp f hf).1
  have hS (d : G.Dart) (hd : d ∈ S) := (R.mem_incomingSemi (Sum.inl v) d).1 hd
  have hHex (d : G.Dart) (hd : d ∈ S) : R.faceSize (r d) = 6 ∧ R.faceSize (r d).symm = 6 := by
    have h := hS d hd
    have hP : R.faceSize d = 5 := h.1.1.1
    have hC := (R.classCubic_iff_isCubicFace rfl).1 h.1.1.2
    have hc := R.actual_semi_spoke_sides_hex hR d hP hC hMin
      (R.no_large_neighbors_all_hex hR d hP hMin hNo3 hShort h.1.2)
    exact ⟨hc.2, by simpa only [r, SimpleGraph.Dart.symm_symm] using hc.1⟩
  rw [← R.dartsAt_card v]
  refine two_plus_one_port_count P S (R.dartsAt v) p q r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact (R.mem_dartsAt v _).2 (hp f hf).2
  · intro f hf
    exact (R.mem_dartsAt v _).2 ((R.prevVertex_port_tail (p f)).trans (hp f hf).2)
  · intro d hd
    exact (R.mem_dartsAt v _).2 (R.semireceiver_vertex_spec (hS d hd).2).2
  · intro f hf g hg h
    exact (hp f hf).1.symm.trans ((congrArg R.faceDartClass h).trans (hp g hg).1)
  · intro f hf g hg h
    have he : p f = p g := R.next.symm.injective h
    exact (hp f hf).1.symm.trans ((congrArg R.faceDartClass he).trans (hp g hg).1)
  · intro a _ b _ h
    exact R.next.injective ((reverseDart (G := G)).injective h)
  · intro f hf g hg h
    have hL := (R.classFaceLength_of_class (hp f hf).1).trans (hP f hf).1
    have hM := (R.classFaceLength_of_class (hq g hg)).trans (hP g hg).1
    have hF : R.faceSize (p f).symm = 5 := by rw [h]; exact hM
    exact hShort (Or.inr (Or.inl (R.adjacent_pentagons_C8 hR (p f) hL hF)))
  · intro f hf d hd h
    have hL := (R.classFaceLength_of_class (hp f hf).1).trans (hP f hf).1
    have hN := (hHex d hd).1
    rw [← h] at hN
    exact (by decide : (5 : ℕ) ≠ 6) (hL.symm.trans hN)
  · intro f hf d hd h
    have hL := (R.classFaceLength_of_class (hq f hf)).trans (hP f hf).1
    have hN := (hHex d hd).2
    rw [← h] at hN
    exact (by decide : (5 : ℕ) ≠ 6) (hL.symm.trans hN)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
