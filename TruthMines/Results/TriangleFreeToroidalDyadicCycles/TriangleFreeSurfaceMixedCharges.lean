module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceVertexPorts
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCubicProof

/-!
# Discharging at vertices of arbitrary degree

A noncubic pentagon sends four units to its selected noncubic corner.
The boundary-port count applies to the received pentagons and unit
transfers jointly. In the equality case the only noncubic degree is four.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (R : CyclicNeighbors G)

def IsDirtyPentagon (f : R.Face) : Prop := R.classFaceLength f = 5 ∧ ¬ R.ClassCubic f

noncomputable def dirtyDest (f : R.Face) : V ⊕ R.Face := by
  classical
  exact if h : ¬ R.ClassCubic f then Sum.inl (R.dirtyCorner f h) else Sum.inr f

theorem dirtyDest_eq {f : R.Face} (h : ¬ R.ClassCubic f) :
    R.dirtyDest f = Sum.inl (R.dirtyCorner f h) := by
  classical
  simp [dirtyDest, h]

variable [Fintype R.Face]

noncomputable def dirtyFaces : Finset R.Face := by
  classical
  exact Finset.univ.filter R.IsDirtyPentagon

omit [Fintype V] [DecidableRel G.Adj] in
theorem mem_dirtyFaces (f : R.Face) : f ∈ R.dirtyFaces ↔ R.IsDirtyPentagon f := by
  classical
  simp [dirtyFaces]

noncomputable def dirtySend (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.dirtyFaces Sum.inr (fun _ => 4) a

noncomputable def dirtyGet (a : V ⊕ R.Face) : ℤ :=
  routeTotal R.dirtyFaces R.dirtyDest (fun _ => 4) a

noncomputable def incomingDirty (v : V) : Finset R.Face := by
  classical
  exact R.dirtyFaces.filter (fun f => R.dirtyDest f = Sum.inl v)

theorem mem_incomingDirty (v : V) (f : R.Face) :
    f ∈ R.incomingDirty v ↔ R.IsDirtyPentagon f ∧ R.dirtyDest f = Sum.inl v := by
  classical
  simp [incomingDirty, R.mem_dirtyFaces]

theorem incomingDirty_spec {v : V} {f : R.Face} (h : f ∈ R.incomingDirty v) :
    R.classFaceLength f = 5 ∧ R.ClassHasVertex f v ∧ G.degree v ≠ 3 := by
  have hf := (R.mem_incomingDirty v f).1 h
  have he : R.dirtyCorner f hf.1.2 = v := Sum.inl.inj ((R.dirtyDest_eq hf.1.2).symm.trans hf.2)
  exact ⟨hf.1.1, he ▸ (R.dirtyCorner_spec f hf.1.2).1, he ▸ (R.dirtyCorner_spec f hf.1.2).2⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem dirtySend_zero_vertex (v : V) : R.dirtySend (Sum.inl v) = 0 := by
  classical
  simp [dirtySend, routeTotal]

omit [Fintype V] [DecidableRel G.Adj] in
open Classical in
theorem dirtySend_face (f : R.Face) :
    R.dirtySend (Sum.inr f) = if f ∈ R.dirtyFaces then 4 else 0 := by
  classical
  simp [dirtySend, routeTotal]

theorem dirtyGet_vertex (v : V) : R.dirtyGet (Sum.inl v) = ((R.incomingDirty v).card : ℤ) * 4 := by
  classical
  rw [dirtyGet, routeTotal_eq_filter]
  simp [incomingDirty]

theorem dirtyGet_zero_face (f : R.Face) : R.dirtyGet (Sum.inr f) = 0 := by
  classical
  unfold dirtyGet routeTotal
  apply Finset.sum_eq_zero
  intro x hx
  have he := (R.mem_dirtyFaces x).1 hx
  simp [R.dirtyDest_eq he.2]

theorem dirty_incoming_is_empty_at_cubic (v : V) (h : G.degree v = 3) :
    R.incomingDirty v = ∅ :=
  Finset.eq_empty_iff_forall_notMem.2 fun _ hf => (R.incomingDirty_spec hf).2.2 h

variable [DecidableEq V]

noncomputable def finalCharge (a : V ⊕ R.Face) : ℤ :=
  R.dartFinalCharge a - R.dirtySend a + R.dirtyGet a

theorem sum_finalCharge : (∑ a, R.finalCharge a) = 24 * R.eulerCharacteristic := by
  classical
  simp only [finalCharge, Finset.sum_add_distrib, Finset.sum_sub_distrib, R.sum_dartFinalCharge,
    dirtySend, dirtyGet, sum_routeTotal]
  omega

theorem finalCharge_vertex (v : V) :
    R.finalCharge (Sum.inl v) = 24 - 8 * (G.degree v : ℤ) +
      ((R.incomingDirty v).card : ℤ) * 4 + ((R.incomingSemi (Sum.inl v)).card : ℤ) := by
  rw [finalCharge, dartFinalCharge, R.directSend_vertex_zero, R.semiSend_vertex_zero,
    R.directGet_vertex_zero, R.dirtySend_zero_vertex, R.dirtyGet_vertex, R.semiGet_eq_card]
  simp [surfaceCharge]
  omega

theorem finalCharge_nondirty_face (f : R.Face) (h : ¬ R.IsDirtyPentagon f) :
    R.finalCharge (Sum.inr f) = R.dartFinalCharge (Sum.inr f) := by
  simp [finalCharge, R.dirtySend_face, R.dirtyGet_zero_face, R.mem_dirtyFaces, h]

theorem finalCharge_dirty_face (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G)
    (f : R.Face) (h : R.IsDirtyPentagon f) : R.finalCharge (Sum.inr f) = 0 := by
  have hS := R.nonclean_face_sends_zero f (fun hx => h.2 hx.2)
  have hI := R.face_incoming_direct_zero_if_short f (by have := h.1; omega)
  have hJ := R.face_incoming_semi_zero_if_short hR hMin hNo3 hShort f (Or.inl h.1)
  norm_num [finalCharge, dartFinalCharge, surfaceCharge, hS.1, hS.2, hI, hJ,
    R.directGet_eq_sum, R.semiGet_eq_card, h.1, R.dirtySend_face, R.dirtyGet_zero_face, R.mem_dirtyFaces, h]

theorem finalCharge_all_nonpositive (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G) :
    ∀ a, R.finalCharge a ≤ 0 := by
  intro a
  cases a with
  | inl v =>
    have hv := hMin v
    by_cases hC : G.degree v = 3
    · have hs := R.semiGet_vertex_zero_of_cubic v hC
      rw [R.semiGet_eq_card] at hs
      rw [R.finalCharge_vertex, hC, R.dirty_incoming_is_empty_at_cubic v hC, hs]
      norm_num
    · have hP := R.pentagons_and_semis_at_vertex_fit hR hMin hNo3 hShort v (R.incomingDirty v)
        (fun f hf => ⟨(R.incomingDirty_spec hf).1, (R.incomingDirty_spec hf).2.1⟩)
      rw [R.finalCharge_vertex]
      omega
  | inr f =>
    by_cases hD : R.IsDirtyPentagon f
    · rw [R.finalCharge_dirty_face hR hMin hNo3 hShort f hD]
    rw [R.finalCharge_nondirty_face f hD]
    by_cases hp : R.classFaceLength f = 5
    · have hc : R.ClassCubic f := by by_contra hn; exact hD ⟨hp, hn⟩
      exact R.clean_pentagon_nonpositive hR hMin hNo3 hShort f ⟨hp, hc⟩
    · exact (R.nonpent_face_charge hR hMin hNo3 hShort f hp).1

theorem polyhedral_positive_euler_has_dyadic (hR : R.IsPolyhedral)
    (hMin : ∀ v, 3 ≤ G.degree v) (hNo3 : ¬ HasCycleLength G 3)
    (hEuler : 0 < R.eulerCharacteristic) : HasShortDyadicCycle G := by
  by_contra hShort
  have hTotal : (∑ a, R.finalCharge a) ≤ 0 :=
    Finset.sum_nonpos (fun a _ => R.finalCharge_all_nonpositive hR hMin hNo3 hShort a)
  rw [R.sum_finalCharge] at hTotal
  omega

theorem neutral_high_vertex_data (hR : R.IsPolyhedral) (hMin : ∀ v, 3 ≤ G.degree v)
    (hNo3 : ¬ HasCycleLength G 3) (hShort : ¬ HasShortDyadicCycle G) {v : V}
    (hV : 4 ≤ G.degree v) (hZero : R.finalCharge (Sum.inl v) = 0) :
    G.degree v = 4 ∧ (R.incomingDirty v).card = 2 ∧ (R.incomingSemi (Sum.inl v)).card = 0 := by
  have hP := R.pentagons_and_semis_at_vertex_fit hR hMin hNo3 hShort v (R.incomingDirty v)
      (fun f hf => ⟨(R.incomingDirty_spec hf).1, (R.incomingDirty_spec hf).2.1⟩)
  rw [R.finalCharge_vertex] at hZero
  omega

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
